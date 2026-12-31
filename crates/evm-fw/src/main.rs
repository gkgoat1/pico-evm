//! Firmware image for the Thumb EVM.
//!
//! QEMU (MPS2 AN385) is the machine this file is tested on. It checks the
//! assembly ABI, runs opcode programs, then runs the Solidity fixtures against
//! the in-image Merkle root with an external code oracle and an encrypted
//! storage map.

#![cfg_attr(target_arch = "arm", no_std)]
#![cfg_attr(target_arch = "arm", no_main)]

#[cfg(target_arch = "arm")]
extern crate alloc;

#[cfg(target_arch = "arm")]
mod fw {
    use core::ffi::c_void;
    use core::mem::MaybeUninit;

    use cortex_m_rt::entry;
    use cortex_m_semihosting::debug::{self, EXIT_FAILURE, EXIT_SUCCESS};
    use cortex_m_semihosting::hprintln;
    use embedded_alloc::LlffHeap;

    use evm_rt::abi::thumb_frame_offsets;
    use evm_rt::bc::Bc;
    use evm_rt::fixtures::{self, tagged};
    use evm_rt::keccak::calldata;
    use evm_rt::limits::{MAX_CODE, MAX_PROOF, ST_BAD_JUMP, ST_STATIC};
    use evm_rt::machine::{
        set_aot_lookup, set_code_source, CodeArena, ExecPool, Fault, Machine, NativeCtx, Outcome,
        Status, VerifyMode,
    };
    use evm_rt::spec::{Load, Step};
    use evm_rt::word::{self, Word};

    #[cfg(feature = "lwe-device")]
    mod lwe_device;
    #[cfg(feature = "lwe-m4")]
    mod lwe_m4;

    const CODE_ROOT: [u8; 32] = *include_bytes!("../../../fixtures/ROOT.bin");
    const RAW_ADDR: [u8; 20] = raw_addr(1);
    const CUSTOM_ADDR: [u8; 20] = raw_addr(2);
    const PIPE_ADDR: [u8; 20] = raw_addr(3);
    const PROTO_ADDR: [u8; 20] = raw_addr(4);
    const RV_ADDR: [u8; 20] = raw_addr(5);
    /// Native id 2. The contract calls this sentinel to move one pipe frame.
    const PIPE_CODE: [u8; 8] = [0xFE, b'S', b'N', b'T', 0x00, 0x00, 0x00, 0x02];
    const PROTO_CODE: &[u8] = include_bytes!("../../../fixtures/Protocol.bin");
    const RV_CODE: &[u8] = include_bytes!("../../../fixtures/Rv.bin");
    const SHA256_EMPTY: [u8; 32] = [
        0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9,
        0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52,
        0xb8, 0x55,
    ];

    const fn raw_addr(tag: u8) -> [u8; 20] {
        let mut a = [0u8; 20];
        a[0] = 0xB0;
        a[19] = tag;
        a
    }

    #[global_allocator]
    static HEAP: LlffHeap = LlffHeap::empty();

    static mut HEAP_MEM: [MaybeUninit<u8>; 64 * 1024] = [MaybeUninit::uninit(); 64 * 1024];
    static mut POOL: MaybeUninit<ExecPool> = MaybeUninit::uninit();
    static mut CODES: MaybeUninit<CodeArena> = MaybeUninit::uninit();
    static mut MACH: MaybeUninit<Machine> = MaybeUninit::uninit();
    static mut RAW: [u8; 512] = [0; 512];
    static mut CALLEE: [u8; 128] = [0; 128];
    static mut FAR: [u8; 4224] = [0; 4224];
    #[cfg(feature = "prod")]
    static mut FILE_MEM: [u8; 8192] = [0; 8192];
    #[cfg(feature = "prod")]
    static mut FILE_USED: usize = 0;
    /// Duplex the pipe sentinel reads. The suite preloads server frames here.
    static mut LINK: evm_pipe::Duplex<512> = evm_pipe::Duplex::new();
    static mut STEP: &'static str = "boot";

    struct CodeEnt {
        used: bool,
        addr: [u8; 20],
        ptr: *const u8,
        len: u32,
        proof: [u8; MAX_PROOF],
        proof_len: u32,
    }

    impl CodeEnt {
        const EMPTY: Self = Self {
            used: false,
            addr: [0; 20],
            ptr: core::ptr::null(),
            len: 0,
            proof: [0; MAX_PROOF],
            proof_len: 0,
        };
    }

    struct StoreEnt {
        used: bool,
        key: [u8; 32],
        data: [u8; 64],
        len: u32,
    }

    impl StoreEnt {
        const EMPTY: Self = Self {
            used: false,
            key: [0; 32],
            data: [0; 64],
            len: 0,
        };
    }

    struct World {
        codes: [CodeEnt; 16],
        store: [StoreEnt; 80],
        reads: u32,
        bad_proof: bool,
    }

    impl World {
        const EMPTY: Self = Self {
            codes: [CodeEnt::EMPTY; 16],
            store: [StoreEnt::EMPTY; 80],
            reads: 0,
            bad_proof: false,
        };
    }

    static mut WORLD: World = World::EMPTY;

    unsafe extern "C" {
        fn evm_abi_stamp() -> u32;
        fn evm_abi_table_addr() -> *const u32;
        fn evm_u256_add(dst: *mut u8, a: *const u8, b: *const u8);
    }

    fn world() -> &'static mut World {
        unsafe { &mut *core::ptr::addr_of_mut!(WORLD) }
    }

    fn step(name: &'static str) {
        unsafe { STEP = name };
        let _ = hprintln!(".. {}", name);
    }

    fn dump(tag: &str, o: &Outcome) {
        let _ = match o.status {
            Status::Success => hprintln!("FAIL {} success len {}", tag, o.output_len),
            Status::Revert => hprintln!("FAIL {} revert len {}", tag, o.output_len),
            Status::Halt(c) => hprintln!("FAIL {} halt {} len {}", tag, c, o.output_len),
            Status::BadCode => hprintln!("FAIL {} bad code", tag),
            Status::InsufficientBalance => hprintln!("FAIL {} balance", tag),
            Status::Pending => hprintln!("FAIL {} pending", tag),
        };
        let n = o.output_len.min(32);
        if n == 0 {
            return;
        }
        let mut hex = [0u8; 64];
        const DIG: &[u8] = b"0123456789abcdef";
        for i in 0..n {
            let b = o.bytes()[i];
            hex[i * 2] = DIG[(b >> 4) as usize];
            hex[i * 2 + 1] = DIG[(b & 0xf) as usize];
        }
        if let Ok(s) = core::str::from_utf8(&hex[..n * 2]) {
            let _ = hprintln!("{}", s);
        }
    }

    fn fail(tag: &'static str, o: &Outcome) -> Result<(), &'static str> {
        dump(tag, o);
        Err(tag)
    }

    fn expect_status(tag: &'static str, o: &Outcome, status: Status) -> Result<(), &'static str> {
        if o.status != status {
            return fail(tag, o);
        }
        Ok(())
    }

    fn expect_word(tag: &'static str, o: &Outcome, word: &Word) -> Result<(), &'static str> {
        if o.status != Status::Success || o.output_len != 32 || o.bytes() != word.0 {
            return fail(tag, o);
        }
        Ok(())
    }

    fn expect_bytes(tag: &'static str, o: &Outcome, bytes: &[u8]) -> Result<(), &'static str> {
        if o.status != Status::Success || o.bytes() != bytes {
            return fail(tag, o);
        }
        Ok(())
    }

    extern "C" fn fetch(
        user: *mut c_void,
        addr: *const u8,
        code: *mut u8,
        code_cap: u32,
        code_len: *mut u32,
        proof: *mut u8,
        proof_cap: u32,
        proof_len: *mut u32,
    ) -> i32 {
        let w = unsafe { &mut *(user as *mut World) };
        let mut a = [0u8; 20];
        unsafe { core::ptr::copy_nonoverlapping(addr, a.as_mut_ptr(), 20) };
        for ent in &w.codes {
            if !ent.used || ent.addr != a {
                continue;
            }
            if ent.len as usize > MAX_CODE || ent.proof_len > proof_cap {
                return -1;
            }
            let n = (ent.len as usize).min(code_cap as usize);
            unsafe {
                if n > 0 && !ent.ptr.is_null() {
                    core::ptr::copy_nonoverlapping(ent.ptr, code, n);
                }
                if ent.proof_len > 0 {
                    core::ptr::copy_nonoverlapping(
                        ent.proof.as_ptr(),
                        proof,
                        ent.proof_len as usize,
                    );
                }
                if w.bad_proof && ent.proof_len > 6 {
                    *proof.add(6) ^= 0xff;
                }
                *code_len = ent.len;
                *proof_len = ent.proof_len;
            }
            set_code_source(ent.ptr, ent.len as usize);
            return 0;
        }
        1
    }

    extern "C" fn sread(
        user: *mut c_void,
        key: *const u8,
        out: *mut u8,
        out_cap: u32,
        out_len: *mut u32,
    ) -> i32 {
        let w = unsafe { &mut *(user as *mut World) };
        w.reads = w.reads.wrapping_add(1);
        let mut k = [0u8; 32];
        unsafe { core::ptr::copy_nonoverlapping(key, k.as_mut_ptr(), 32) };
        for ent in &w.store {
            if ent.used && ent.key == k {
                if ent.len > out_cap {
                    return -1;
                }
                unsafe {
                    core::ptr::copy_nonoverlapping(ent.data.as_ptr(), out, ent.len as usize);
                    *out_len = ent.len;
                }
                return 0;
            }
        }
        1
    }

    extern "C" fn swrite(user: *mut c_void, key: *const u8, data: *const u8, len: u32) -> i32 {
        let w = unsafe { &mut *(user as *mut World) };
        if len as usize > 64 {
            return -1;
        }
        let mut k = [0u8; 32];
        unsafe { core::ptr::copy_nonoverlapping(key, k.as_mut_ptr(), 32) };
        let mut slot = None;
        for i in 0..w.store.len() {
            if w.store[i].used && w.store[i].key == k {
                slot = Some(i);
                break;
            }
            if slot.is_none() && !w.store[i].used {
                slot = Some(i);
            }
        }
        let Some(i) = slot else { return -1 };
        let ent = &mut w.store[i];
        ent.used = true;
        ent.key = k;
        ent.len = len;
        ent.data = [0; 64];
        unsafe { core::ptr::copy_nonoverlapping(data, ent.data.as_mut_ptr(), len as usize) };
        0
    }

    fn upsert(addr: [u8; 20], ptr: *const u8, len: usize, proof: &[u8]) {
        let w = world();
        let mut slot = None;
        for i in 0..w.codes.len() {
            if w.codes[i].used && w.codes[i].addr == addr {
                slot = Some(i);
                break;
            }
            if slot.is_none() && !w.codes[i].used {
                slot = Some(i);
            }
        }
        let Some(slot) = slot else {
            let n = w.codes.iter().filter(|e| e.used).count();
            let _ = hprintln!("oracle full, used {}", n);
            panic!("oracle full");
        };
        let ent = &mut w.codes[slot];
        ent.used = true;
        ent.addr = addr;
        ent.ptr = ptr;
        ent.len = len as u32;
        ent.proof_len = proof.len() as u32;
        ent.proof[..proof.len()].copy_from_slice(proof);
    }

    fn install_raw(code: &[u8]) {
        unsafe {
            let raw = &mut *core::ptr::addr_of_mut!(RAW);
            raw[..code.len()].copy_from_slice(code);
            let ptr = raw.as_ptr();
            upsert(RAW_ADDR, ptr, code.len(), &[]);
        }
    }

    fn native_add(ctx: &NativeCtx, out: &mut [u8]) -> Result<usize, ()> {
        if ctx.input.len() < 64 || out.len() < 32 {
            return Err(());
        }
        let mut a = [0u8; 32];
        let mut b = [0u8; 32];
        a.copy_from_slice(&ctx.input[..32]);
        b.copy_from_slice(&ctx.input[32..64]);
        let (sum, _) = word::add(&Word(a), &Word(b));
        out[..32].copy_from_slice(&sum.0);
        Ok(32)
    }

    /// One 32-byte word on the duplex. Calldata is three ABI words: direction
    /// (1 toward the server, 0 toward the device), session, and the word.
    fn native_pipe(ctx: &NativeCtx, out: &mut [u8]) -> Result<usize, ()> {
        if ctx.input.len() < 96 || out.len() < 32 {
            return Err(());
        }
        let dir = be_u32(&ctx.input[..32])?;
        let session = be_u32(&ctx.input[32..64])?;
        if dir > 1 {
            return Err(());
        }
        let mut word = [0u8; 32];
        word.copy_from_slice(&ctx.input[64..96]);
        let link = unsafe { &mut *core::ptr::addr_of_mut!(LINK) };
        let mut req = evm_pipe::IoReq {
            direction: dir,
            session,
            ptr: word.as_mut_ptr(),
            len: 32,
        };
        if evm_pipe::io_poll(link, &mut req) != evm_pipe::OK {
            return Err(());
        }
        if dir == 0 && (req.len != 32 || req.session != session) {
            return Err(());
        }
        out[..32].copy_from_slice(&word);
        Ok(32)
    }

    fn be_u32(word: &[u8]) -> Result<u32, ()> {
        if word.len() < 32 || word[..28].iter().any(|b| *b != 0) {
            return Err(());
        }
        Ok(u32::from_be_bytes([word[28], word[29], word[30], word[31]]))
    }

    fn alice() -> [u8; 20] {
        let mut a = [0u8; 20];
        a[0] = 0xA1;
        a[19] = 0xCE;
        a
    }

    fn precompile(id: u8) -> [u8; 20] {
        let mut a = [0u8; 20];
        a[19] = id;
        a
    }

    fn neg(n: u8) -> [u8; 32] {
        let mut w = [0xffu8; 32];
        w[31] = 0u8.wrapping_sub(n);
        w
    }

    fn run_code(m: &mut Machine, code: &[u8], input: &[u8], value: Word) -> Outcome {
        install_raw(code);
        m.clear_code_cache();
        m.transact(&alice(), &RAW_ADDR, value, input, false)
    }

    fn run_bc(m: &mut Machine, bc: &Bc, input: &[u8], value: Word) -> Outcome {
        run_code(m, bc.as_slice(), input, value)
    }

    fn check_abi() -> Result<(), &'static str> {
        step("abi");
        let stamp = unsafe { evm_abi_stamp() };
        if stamp != 0x4556_4D31 {
            let _ = hprintln!("stamp {:x}", stamp);
            return Err("abi stamp");
        }
        let table = unsafe { evm_abi_table_addr() };
        let expect = thumb_frame_offsets();
        for (i, off) in expect.iter().enumerate() {
            let got = unsafe { core::ptr::read_volatile(table.add(i)) };
            if got != *off {
                let _ = hprintln!("abi[{}] {} != {}", i, got, off);
                return Err("abi table");
            }
        }
        Ok(())
    }

    fn check_pipe() -> Result<(), &'static str> {
        step("pipe");
        let mut duplex = evm_pipe::Duplex::<128>::new();
        let mut ingress = evm_pipe::Ingress::<4>::new();
        if duplex.server_send(11, b"slot") != evm_pipe::OK {
            return Err("pipe send");
        }
        if ingress.poll(&mut duplex) != evm_pipe::OK {
            return Err("pipe poll");
        }
        let ev = match ingress.pop() {
            Some(ev) => ev,
            None => return Err("pipe empty"),
        };
        if ev.session != 11 || &ev.data[..ev.len as usize] != b"slot" {
            return Err("pipe event");
        }
        if ingress.poll(&mut duplex) != evm_pipe::PENDING {
            return Err("pipe idle");
        }
        Ok(())
    }

    fn check_add_primitive() -> Result<(), &'static str> {
        step("u256-add");
        let mut a = [0u8; 32];
        let mut b = [0u8; 32];
        let mut d = [0u8; 32];
        a[31] = 2;
        b[31] = 3;
        unsafe { evm_u256_add(d.as_mut_ptr(), a.as_ptr(), b.as_ptr()) };
        if d[31] != 5 || d[..31].iter().any(|x| *x != 0) {
            return Err("u256 add");
        }
        Ok(())
    }

    fn word_u(n: u64) -> Word {
        Word::from_u64(n)
    }

    #[inline(never)]
    fn op_suite(m: &mut Machine) -> Result<(), &'static str> {
        m.set_mode(VerifyMode::Custom, Some(accept_all));

        step("staticcall");
        let mut b = Bc::new();
        b.push1(3).push1(0).push1(32).op(0x37);
        b.push1(3)
            .push1(0)
            .push1(3)
            .push1(32)
            .push1(4)
            .push1(0)
            .op(0xfa);
        b.op(0x50).push1(0).op(0x51).ret_top();
        let o = run_bc(m, &b, b"abc", Word::ZERO);
        if o.status != Status::Success || o.output_len != 32 || &o.bytes()[..3] != b"abc" {
            return fail("staticcall", &o);
        }

        step("staticcall-wide");
        b.len = 0;
        let mut wide = [0u8; 32];
        wide[12] = 0x11;
        wide[31] = 0x22;
        b.push1(0x20).push1(0x80).push1(4).push1(0x80);
        b.push_word(&wide).op(0x5a).op(0xfa).ret_top();
        expect_word(
            "staticcall-wide",
            &run_bc(m, &b, &[], Word::ZERO),
            &word_u(1),
        )?;

        step("add");
        b.len = 0;
        b.push1(2).push1(3).op(0x01).ret_top();
        expect_word("add", &run_bc(m, &b, &[], Word::ZERO), &word_u(5))?;

        step("sub");
        b.len = 0;
        b.push1(3).push1(5).op(0x03).ret_top();
        expect_word("sub", &run_bc(m, &b, &[], Word::ZERO), &word_u(2))?;

        step("mul");
        b.len = 0;
        b.push1(0xff).push1(0xff).op(0x02).ret_top();
        expect_word("mul", &run_bc(m, &b, &[], Word::ZERO), &word_u(0xfe01))?;

        step("mul-wrap");
        b.len = 0;
        let max = [0xff; 32];
        b.push_word(&max).push_word(&max).op(0x02).ret_top();
        expect_word("mul-wrap", &run_bc(m, &b, &[], Word::ZERO), &word_u(1))?;

        step("mul-high-bit");
        b.len = 0;
        let mut high_bit = [0; 32];
        high_bit[0] = 0x80;
        b.push_word(&high_bit).push1(2).op(0x02).ret_top();
        expect_word("mul-high-bit", &run_bc(m, &b, &[], Word::ZERO), &Word::ZERO)?;

        step("mul-middle");
        b.len = 0;
        let mut a = [0; 32];
        a[15] = 1;
        a[31] = 1;
        b.push_word(&a).push_word(&a).op(0x02).ret_top();
        a[15] = 2;
        expect_word("mul-middle", &run_bc(m, &b, &[], Word::ZERO), &Word(a))?;

        step("div");
        b.len = 0;
        b.push1(7).push1(100).op(0x04).ret_top();
        expect_word("div", &run_bc(m, &b, &[], Word::ZERO), &word_u(14))?;

        step("sdiv");
        b.len = 0;
        b.push1(2).push_word(&neg(5)).op(0x05).ret_top();
        expect_word("sdiv", &run_bc(m, &b, &[], Word::ZERO), &Word(neg(2)))?;

        step("smod");
        b.len = 0;
        b.push1(2).push_word(&neg(5)).op(0x07).ret_top();
        expect_word("smod", &run_bc(m, &b, &[], Word::ZERO), &Word(neg(1)))?;

        step("addmod");
        b.len = 0;
        b.push1(7).push1(6).push1(5).op(0x08).ret_top();
        expect_word("addmod", &run_bc(m, &b, &[], Word::ZERO), &word_u(4))?;

        step("mulmod");
        b.len = 0;
        b.push1(7).push1(5).push1(3).op(0x09).ret_top();
        expect_word("mulmod", &run_bc(m, &b, &[], Word::ZERO), &word_u(1))?;

        step("lt");
        b.len = 0;
        b.push1(5).push1(3).op(0x10).ret_top();
        expect_word("lt", &run_bc(m, &b, &[], Word::ZERO), &word_u(1))?;

        step("gt");
        b.len = 0;
        b.push1(3).push1(5).op(0x11).ret_top();
        expect_word("gt", &run_bc(m, &b, &[], Word::ZERO), &word_u(1))?;

        step("eq");
        b.len = 0;
        b.push1(3).push1(3).op(0x14).ret_top();
        expect_word("eq", &run_bc(m, &b, &[], Word::ZERO), &word_u(1))?;

        step("iszero");
        b.len = 0;
        b.push1(0).op(0x15).ret_top();
        expect_word("iszero", &run_bc(m, &b, &[], Word::ZERO), &word_u(1))?;

        step("shl");
        b.len = 0;
        b.push1(1).push1(4).op(0x1b).ret_top();
        expect_word("shl", &run_bc(m, &b, &[], Word::ZERO), &word_u(0x10))?;

        step("shr");
        b.len = 0;
        b.push1(0x10).push1(4).op(0x1c).ret_top();
        expect_word("shr", &run_bc(m, &b, &[], Word::ZERO), &word_u(1))?;

        step("sar");
        b.len = 0;
        b.push_word(&neg(2)).push1(1).op(0x1d).ret_top();
        expect_word("sar", &run_bc(m, &b, &[], Word::ZERO), &Word(neg(1)))?;

        step("jump");
        b.len = 0;
        let imm = b.len + 1;
        b.push1(0).op(0x56).op(0xfe);
        let dest = b.len as u8;
        b.buf[imm] = dest;
        b.op(0x5b).push1(1).ret_top();
        expect_word("jump", &run_bc(m, &b, &[], Word::ZERO), &word_u(1))?;

        step("jumpi-skip");
        b.len = 0;
        b.push1(0);
        let imm = b.len + 1;
        b.push1(0).op(0x57).push1(1).ret_top();
        b.buf[imm] = b.len as u8;
        b.op(0xfe);
        expect_word("jumpi-skip", &run_bc(m, &b, &[], Word::ZERO), &word_u(1))?;

        step("jumpi-take");
        b.len = 0;
        b.push1(1);
        let imm = b.len + 1;
        b.push1(0).op(0x57).push1(2).ret_top();
        b.buf[imm] = b.len as u8;
        b.op(0x5b).push1(1).ret_top();
        expect_word("jumpi-take", &run_bc(m, &b, &[], Word::ZERO), &word_u(1))?;

        step("bad-jump");
        b.len = 0;
        b.push1(0).op(0x56);
        expect_status(
            "bad-jump",
            &run_bc(m, &b, &[], Word::ZERO),
            Status::Halt(ST_BAD_JUMP),
        )?;

        step("revert");
        b.len = 0;
        b.push1(0xab).push1(0).op(0x52).push1(1).push1(31).op(0xfd);
        let o = run_bc(m, &b, &[], Word::ZERO);
        if o.status != Status::Revert || o.bytes() != [0xab] {
            return fail("revert", &o);
        }

        step("msize-rounds-memory");
        b.len = 0;
        b.push1(0x2a).push1(0).op(0x53).op(0x59).ret_top();
        expect_word(
            "msize-rounds-memory",
            &run_bc(m, &b, &[], Word::ZERO),
            &word_u(32),
        )?;

        step("calldata");
        b.len = 0;
        b.push1(0).op(0x35).ret_top();
        let mut input = [0u8; 32];
        input[31] = 0x11;
        expect_word(
            "calldata",
            &run_bc(m, &b, &input, Word::ZERO),
            &word_u(0x11),
        )?;

        step("caller");
        b.len = 0;
        b.op(0x33).ret_top();
        expect_word(
            "caller",
            &run_bc(m, &b, &[], Word::ZERO),
            &word::address_word(&alice()),
        )?;

        step("chainid");
        b.len = 0;
        b.op(0x46).ret_top();
        expect_word("chainid", &run_bc(m, &b, &[], Word::ZERO), &word_u(1))?;

        step("callvalue");
        m.credit(&alice(), word_u(1000));
        b.len = 0;
        b.op(0x34).ret_top();
        expect_word("callvalue", &run_bc(m, &b, &[], word_u(5)), &word_u(5))?;

        step("selfbalance");
        b.len = 0;
        b.op(0x47).ret_top();
        expect_word("selfbalance", &run_bc(m, &b, &[], Word::ZERO), &word_u(5))?;

        step("store");
        world().reads = 0;
        b.len = 0;
        b.push1(7)
            .push1(0)
            .op(0x55)
            .push1(0)
            .op(0x54)
            .push1(0)
            .op(0x54)
            .ret_top();
        expect_word("store", &run_bc(m, &b, &[], Word::ZERO), &word_u(7))?;
        if world().reads != 1 {
            let _ = hprintln!("reads {}", world().reads);
            return Err("store cache");
        }
        let plain = word_u(7);
        let saw_plain = world()
            .store
            .iter()
            .any(|e| e.used && e.len == 33 && e.data[0] == 0x00 && e.data[1..33] == plain.0);
        if !saw_plain {
            return Err("plain record");
        }

        step("store-reload");
        m.clear_slot_cache();
        let before = world().reads;
        b.len = 0;
        b.push1(0).op(0x54).ret_top();
        expect_word("store-reload", &run_bc(m, &b, &[], Word::ZERO), &word_u(7))?;
        if world().reads != before + 1 {
            return Err("store reload");
        }

        step("store-revert");
        b.len = 0;
        b.push1(9).push1(1).op(0x55).push1(0).push1(0).op(0xfd);
        expect_status(
            "store-revert",
            &run_bc(m, &b, &[], Word::ZERO),
            Status::Revert,
        )?;
        b.len = 0;
        b.push1(1).op(0x54).ret_top();
        expect_word(
            "store-revert-load",
            &run_bc(m, &b, &[], Word::ZERO),
            &word_u(0),
        )?;
        b.len = 0;
        b.push1(0).op(0x54).ret_top();
        expect_word("store-kept", &run_bc(m, &b, &[], Word::ZERO), &word_u(7))?;

        step("sload-pending");
        m.clear_slot_cache();
        let before = world().reads;
        m.set_io_fulfill(Some(fill_from_store), core::ptr::null_mut());
        m.set_yield_reads(true);
        b.len = 0;
        b.push1(0).op(0x54).ret_top();
        expect_word("sload-pending", &run_bc(m, &b, &[], Word::ZERO), &word_u(7))?;
        m.set_yield_reads(false);
        if world().reads != before + 1 {
            let _ = hprintln!("reads {}", world().reads);
            return Err("sload-pending reads");
        }

        step("sload-pending-call");
        {
            let mut callee = Bc::new();
            callee
                .push1(9)
                .push1(0)
                .op(0x55)
                .push1(0)
                .op(0x54)
                .ret_top();
            unsafe {
                let buf = &mut *core::ptr::addr_of_mut!(CALLEE);
                buf[..callee.len].copy_from_slice(callee.as_slice());
                let ptr = buf.as_ptr();
                let n = callee.len;
                upsert(CUSTOM_ADDR, ptr, n, &[]);
            }
            m.clear_code_cache();
            let o = m.transact(&alice(), &CUSTOM_ADDR, Word::ZERO, &[], false);
            expect_word("callee.store", &o, &word_u(9))?;
            m.clear_slot_cache();
            m.set_yield_reads(true);
            b.len = 0;
            b.push1(32).push1(0).push1(0).push1(0).push1(0);
            b.push_word(&word::address_word(&CUSTOM_ADDR).0);
            b.push1(0).op(0xf1).op(0x50).push1(32).push1(0).op(0xf3);
            expect_word(
                "sload-pending-call",
                &run_bc(m, &b, &[], Word::ZERO),
                &word_u(9),
            )?;
            m.set_yield_reads(false);
            m.set_io_fulfill(None, core::ptr::null_mut());
        }

        step("static-store");
        b.len = 0;
        b.push1(1).push1(0).op(0x55);
        install_raw(b.as_slice());
        m.clear_code_cache();
        let o = m.transact(&alice(), &RAW_ADDR, Word::ZERO, &[], true);
        expect_status("static-store", &o, Status::Halt(ST_STATIC))?;

        step("call-identity");
        b.len = 0;
        b.push1(3).push1(0).push1(32).op(0x37);
        b.push1(3)
            .push1(0)
            .push1(3)
            .push1(32)
            .push1(0)
            .push1(4)
            .push1(0)
            .op(0xf1);
        b.op(0x50).push1(0).op(0x51).ret_top();
        let o = run_bc(m, &b, b"abc", Word::ZERO);
        if o.status != Status::Success || o.output_len != 32 || &o.bytes()[..3] != b"abc" {
            return fail("call-identity", &o);
        }

        step("keccakf1600");
        // EIP-8563 vector 1: all-zero 200-byte state, memory[0:200] -> first word.
        b.len = 0;
        b.push1(0).op(0x21).push1(0).op(0x51).ret_top();
        let want_kf: [u8; 32] = [
            0xe7, 0xdd, 0xe1, 0x40, 0x79, 0x8f, 0x25, 0xf1, 0x8a, 0x47, 0xc0, 0x33, 0xf9, 0xcc,
            0xd5, 0x84, 0xee, 0xa9, 0x5a, 0xa6, 0x1e, 0x26, 0x98, 0xd5, 0x4d, 0x49, 0x80, 0x6f,
            0x30, 0x47, 0x15, 0xbd,
        ];
        expect_word(
            "keccakf1600",
            &run_bc(m, &b, &[], Word::ZERO),
            &Word(want_kf),
        )?;

        step("keccakf1600-msize");
        b.len = 0;
        b.push1(1).op(0x21).op(0x59).ret_top();
        expect_word(
            "keccakf1600-msize",
            &run_bc(m, &b, &[], Word::ZERO),
            &word_u(224),
        )?;

        step("call-sha256");
        b.len = 0;
        b.push1(32)
            .push1(0)
            .push1(0)
            .push1(0)
            .push1(0)
            .push1(2)
            .push1(0)
            .op(0xf1);
        b.op(0x50).push1(0).op(0x51).ret_top();
        expect_word(
            "call-sha256",
            &run_bc(m, &b, &[], Word::ZERO),
            &Word(SHA256_EMPTY),
        )?;

        step("identity");
        let o = m.transact(&alice(), &precompile(4), Word::ZERO, b"abc", false);
        expect_bytes("identity", &o, b"abc")?;

        step("sha256");
        let o = m.transact(&alice(), &precompile(2), Word::ZERO, &[], false);
        expect_word("sha256", &o, &Word(SHA256_EMPTY))?;

        step("kzg");
        let o = m.transact(&alice(), &precompile(10), Word::ZERO, &[], false);
        expect_status("kzg", &o, Status::Revert)?;

        mpc_driver(m)?;
        Ok(())
    }

    fn word_u128(n: u128) -> [u8; 32] {
        let mut w = [0u8; 32];
        w[16..].copy_from_slice(&n.to_be_bytes());
        w
    }

    fn drive(m: &mut Machine, sig: &str, words: &[[u8; 32]]) -> Outcome {
        let cd = calldata(sig, words);
        m.transact(&alice(), &PROTO_ADDR, Word::ZERO, cd.as_slice(), false)
    }

    fn rv_drive(m: &mut Machine, sig: &str, words: &[[u8; 32]]) -> Outcome {
        let cd = calldata(sig, words);
        m.transact(&alice(), &RV_ADDR, Word::ZERO, cd.as_slice(), false)
    }

    fn link() -> &'static mut evm_pipe::Duplex<512> {
        unsafe { &mut *core::ptr::addr_of_mut!(LINK) }
    }

    fn pop_frame(expect_session: u32, expect: &[u8; 32]) -> Result<(), &'static str> {
        let mut session = 0u32;
        let mut out = [0u8; 32];
        let mut len = 0u32;
        let rc = link().server_recv(&mut session, &mut out, &mut len);
        if rc != evm_pipe::OK || session != expect_session || len != 32 || out != *expect {
            return Err("mpc frame");
        }
        Ok(())
    }

    const RV_BEGIN: &str = "begin(address,address,uint256,uint256,uint256,uint256,uint256)";
    const RV_FEED: &str = "feed(address,address,uint256,uint256,uint256,uint256)";

    struct Ex {
        n: u8,
        send: [u32; 4],
        reply: [u32; 4],
    }

    struct Trip {
        rd: u32,
        pc: u32,
        done: u32,
    }

    fn ex_new() -> Ex {
        Ex {
            n: 0,
            send: [0; 4],
            reply: [0; 4],
        }
    }

    fn ex_push(e: &mut Ex, send: u32, reply: u32) {
        e.send[e.n as usize] = send;
        e.reply[e.n as usize] = reply;
        e.n += 1;
    }

    /// All-ones device triple, zero server triple. Returns `(device, server)` product.
    fn beaver(xd: u32, xs: u32, yd: u32, ys: u32, e: &mut Ex) -> (u32, u32) {
        let sd = xd ^ 0xffff_ffff;
        let se = yd ^ 0xffff_ffff;
        ex_push(e, sd, xs);
        ex_push(e, se, ys);
        let od = sd ^ xs;
        let oe = se ^ ys;
        let out = 0xffff_ffff ^ od ^ oe ^ (od & oe);
        (out, 0)
    }

    fn bit(w: u32, i: u32) -> u32 {
        (w >> i) & 1
    }

    fn enc_r(f7: u32, rs2: u32, rs1: u32, f3: u32, rd: u32, op: u32) -> u32 {
        (f7 << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | op
    }

    fn enc_i(imm: i32, rs1: u32, f3: u32, rd: u32, op: u32) -> u32 {
        let imm = (imm as u32) & 0xfff;
        (imm << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | op
    }

    fn enc_b(imm: i32, rs2: u32, rs1: u32, f3: u32) -> u32 {
        let imm = imm as u32;
        let b12 = (imm >> 12) & 1;
        let b10_5 = (imm >> 5) & 0x3f;
        let b4_1 = (imm >> 1) & 0xf;
        let b11 = (imm >> 11) & 1;
        (b12 << 31)
            | (b10_5 << 25)
            | (rs2 << 20)
            | (rs1 << 15)
            | (f3 << 12)
            | (b4_1 << 8)
            | (b11 << 7)
            | 0x63
    }

    fn enc_u(imm20: u32, rd: u32, op: u32) -> u32 {
        (imm20 << 12) | (rd << 7) | op
    }

    fn enc_s(imm: i32, rs2: u32, rs1: u32, f3: u32) -> u32 {
        let imm = imm as u32;
        let lo = imm & 0x1f;
        let hi = (imm >> 5) & 0x7f;
        (hi << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | (lo << 7) | 0x23
    }

    fn enc_j(imm: i32, rd: u32) -> u32 {
        let imm = imm as u32;
        let b20 = (imm >> 20) & 1;
        let b10_1 = (imm >> 1) & 0x3ff;
        let b11 = (imm >> 11) & 1;
        let b19_12 = (imm >> 12) & 0xff;
        (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | (rd << 7) | 0x6f
    }

    fn imm_b(inst: u32) -> u32 {
        let imm = ((inst & 0x8000_0000) >> 19)
            | ((inst & 0x80) << 4)
            | ((inst >> 20) & 0x7e0)
            | ((inst >> 7) & 0x1e);
        ((imm as i32) << 19 >> 19) as u32
    }

    fn begin_words(pc: u32, insn: u32, rs1: u32, rs2: u32) -> [[u8; 32]; 7] {
        [
            word::address_word(&PROTO_ADDR).0,
            word::address_word(&PIPE_ADDR).0,
            word_u(7).0,
            word_u(pc as u64).0,
            word_u(insn as u64).0,
            word_u(rs1 as u64).0,
            word_u(rs2 as u64).0,
        ]
    }

    fn feed_words() -> [[u8; 32]; 6] {
        [
            word::address_word(&PROTO_ADDR).0,
            word::address_word(&PIPE_ADDR).0,
            word_u(7).0,
            word_u(0xffff_ffff).0,
            word_u(0xffff_ffff).0,
            word_u(0xffff_ffff).0,
        ]
    }

    fn low32(w: &[u8]) -> Result<u32, &'static str> {
        if w.len() != 32 || w[..28].iter().any(|b| *b != 0) {
            return Err("rv-wide");
        }
        Ok(u32::from_be_bytes([w[28], w[29], w[30], w[31]]))
    }

    fn trip_of(o: &Outcome) -> Result<Trip, &'static str> {
        if o.status != Status::Success || o.output_len != 96 {
            dump("rv-call", o);
            return Err("rv-call");
        }
        Ok(Trip {
            rd: low32(&o.bytes()[0..32])?,
            pc: low32(&o.bytes()[32..64])?,
            done: low32(&o.bytes()[64..96])?,
        })
    }

    fn check_trip(
        tag: &'static str,
        t: &Trip,
        rd: u32,
        pc: u32,
        done: u32,
    ) -> Result<(), &'static str> {
        if t.rd != rd || t.pc != pc || t.done != done {
            let _ = hprintln!(
                "{} rd {:x} pc {:x} done {} want {:x} {:x} {}",
                tag,
                t.rd,
                t.pc,
                t.done,
                rd,
                pc,
                done
            );
            return Err(tag);
        }
        Ok(())
    }

    fn take_frame(expect: u32) -> Result<(), &'static str> {
        let mut session = 0u32;
        let mut out = [0u8; 32];
        let mut len = 0u32;
        let rc = link().server_recv(&mut session, &mut out, &mut len);
        let want = word_u(expect as u64).0;
        if rc != evm_pipe::OK || session != 7 || len != 32 || out != want {
            let got = u32::from_be_bytes([out[28], out[29], out[30], out[31]]);
            let _ = hprintln!(
                "frame rc {} sess {} len {} got {:08x} want {:08x}",
                rc,
                session,
                len,
                got,
                expect
            );
            return Err("rv-frame");
        }
        Ok(())
    }

    #[inline(never)]
    fn play(
        m: &mut Machine,
        begin: bool,
        words: &[[u8; 32]],
        ex: &Ex,
    ) -> Result<Trip, &'static str> {
        link().clear();
        for i in 0..ex.n as usize {
            if link().server_send(7, &word_u(ex.reply[i] as u64).0) != evm_pipe::OK {
                return Err("rv preload");
            }
        }
        let o = rv_drive(m, if begin { RV_BEGIN } else { RV_FEED }, words);
        let t = trip_of(&o)?;
        for i in 0..ex.n as usize {
            take_frame(ex.send[i])?;
        }
        let mut session = 0u32;
        let mut buf = [0u8; 32];
        let mut len = 0u32;
        if link().server_recv(&mut session, &mut buf, &mut len) != evm_pipe::PENDING {
            return Err("rv-pipe");
        }
        Ok(t)
    }

    fn local(
        m: &mut Machine,
        tag: &'static str,
        pc: u32,
        insn: u32,
        rs1: u32,
        rs2: u32,
        rd: u32,
        npc: u32,
    ) -> Result<(), &'static str> {
        let words = begin_words(pc, insn, rs1, rs2);
        let t = play(m, true, &words, &ex_new())?;
        check_trip(tag, &t, rd, npc, 1)
    }

    /// One ripple feed. `invert_y` is set for every kind except ADD.
    fn ripple_bit(
        xd: u32,
        xs: u32,
        yd: u32,
        ys: u32,
        i: u32,
        cin_d: &mut u32,
        cin_s: &mut u32,
        acc_d: &mut u32,
        acc_s: &mut u32,
        invert_y: bool,
        e: &mut Ex,
    ) {
        let xb = bit(xd, i);
        let xsb = bit(xs, i);
        let mut yb = bit(yd, i);
        let ysb = bit(ys, i);
        if invert_y {
            yb ^= 1;
        }
        let anded = beaver(xb ^ *cin_d, xsb ^ *cin_s, yb ^ *cin_d, ysb ^ *cin_s, e);
        *acc_d |= ((xb ^ yb ^ *cin_d) & 1) << i;
        *acc_s |= ((xsb ^ ysb ^ *cin_s) & 1) << i;
        let cd = *cin_d;
        let cs = *cin_s;
        *cin_d = (anded.0 ^ cd) & 1;
        *cin_s = (anded.1 ^ cs) & 1;
    }

    fn run_ripple(
        m: &mut Machine,
        tag: &'static str,
        pc: u32,
        insn: u32,
        mut xd: u32,
        xs: u32,
        mut yd: u32,
        ys: u32,
        kind: u8,
        f3: u32,
        expect_clear: u32,
    ) -> Result<(), &'static str> {
        let start = begin_words(pc, insn, xd, yd);
        let t = play(m, true, &start, &ex_new())?;
        let next = pc.wrapping_add(4);
        check_trip(tag, &t, 0, next, 0)?;
        if kind == 4 || (kind == 10 && (f3 == 4 || f3 == 5)) {
            xd ^= 0x8000_0000;
            yd ^= 0x8000_0000;
        }
        let invert_y = kind != 1;
        let mut cin_d: u32 = if kind == 1 { 0 } else { 1 };
        let mut cin_s = 0u32;
        let mut acc_d = 0u32;
        let mut acc_s = 0u32;
        let feed = feed_words();
        for i in 0..32 {
            let mut e = ex_new();
            ripple_bit(
                xd, xs, yd, ys, i, &mut cin_d, &mut cin_s, &mut acc_d, &mut acc_s, invert_y, &mut e,
            );
            let (rd, npc, done) = if i < 31 {
                (0, next, 0)
            } else if kind == 10 {
                let lt_d = cin_d ^ 1;
                let lt_s = cin_s;
                let mut pred_d = lt_d;
                let pred_s = lt_s;
                if f3 == 5 || f3 == 7 {
                    pred_d ^= 1;
                }
                ex_push(&mut e, pred_d, pred_s);
                let opened = (pred_d ^ pred_s) & 1;
                let imm = imm_b(insn);
                let target = if opened == 1 {
                    pc.wrapping_add(imm)
                } else {
                    next
                };
                ex_push(&mut e, target, 0);
                (0, target, 1)
            } else if kind == 3 || kind == 4 {
                (cin_d ^ 1, next, 1)
            } else {
                (acc_d, next, 1)
            };
            let t = play(m, false, &feed, &e)?;
            check_trip(tag, &t, rd, npc, done)?;
        }
        let (got_d, got_s) = if kind == 3 || kind == 4 {
            (cin_d ^ 1, cin_s)
        } else {
            (acc_d, acc_s)
        };
        if kind != 10 && got_d ^ got_s != expect_clear {
            let _ = hprintln!("{} open {:x} want {:x}", tag, got_d ^ got_s, expect_clear);
            return Err(tag);
        }
        Ok(())
    }

    fn run_mul(
        m: &mut Machine,
        tag: &'static str,
        xd: u32,
        xs: u32,
        yd: u32,
        ys: u32,
        expect: u32,
    ) -> Result<(), &'static str> {
        let insn = enc_r(1, 2, 1, 0, 1, 0x33);
        let start = begin_words(0, insn, xd, yd);
        let t = play(m, true, &start, &ex_new())?;
        check_trip(tag, &t, 0, 4, 0)?;
        let feed = feed_words();
        let mut acc_d = 0u32;
        let mut acc_s = 0u32;
        for idx in 0..32 {
            let mut e = ex_new();
            let mask_d = if bit(yd, idx) == 1 { 0xffff_ffff } else { 0 };
            let mask_s = if bit(ys, idx) == 1 { 0xffff_ffff } else { 0 };
            let shifted_d = xd << idx;
            let shifted_s = xs << idx;
            let term = beaver(shifted_d, shifted_s, mask_d, mask_s, &mut e);
            let t = play(m, false, &feed, &e)?;
            check_trip(tag, &t, 0, 4, 0)?;
            let term_d = term.0;
            let term_s = term.1;
            let mut cin_d = 0u32;
            let mut cin_s = 0u32;
            let mut aux_d = 0u32;
            let mut aux_s = 0u32;
            for bit_i in 0..32 {
                let mut e = ex_new();
                ripple_bit(
                    acc_d, acc_s, term_d, term_s, bit_i, &mut cin_d, &mut cin_s, &mut aux_d,
                    &mut aux_s, false, &mut e,
                );
                let last = idx == 31 && bit_i == 31;
                let rd = if last { aux_d } else { 0 };
                let done = if last { 1 } else { 0 };
                let t = play(m, false, &feed, &e)?;
                check_trip(tag, &t, rd, 4, done)?;
            }
            acc_d = aux_d;
            acc_s = aux_s;
        }
        if acc_d ^ acc_s != expect {
            let _ = hprintln!("{} open {:x} want {:x}", tag, acc_d ^ acc_s, expect);
            return Err(tag);
        }
        Ok(())
    }

    fn run_div(
        m: &mut Machine,
        tag: &'static str,
        n_d: u32,
        n_s: u32,
        d_d: u32,
        d_s: u32,
        remu: bool,
        expect: u32,
    ) -> Result<(), &'static str> {
        let insn = enc_r(1, 2, 1, if remu { 7 } else { 5 }, 1, 0x33);
        let start = begin_words(0, insn, n_d, d_d);
        let t = play(m, true, &start, &ex_new())?;
        check_trip(tag, &t, 0, 4, 0)?;
        let feed = feed_words();
        let mut rem_d = 0u32;
        let mut rem_s = 0u32;
        let mut q_d = 0u32;
        let mut q_s = 0u32;
        for step in (0..32).rev() {
            let hi_d = bit(rem_d, 31);
            let hi_s = bit(rem_s, 31);
            let lo_d = (rem_d << 1) | bit(n_d, step);
            let lo_s = (rem_s << 1) | bit(n_s, step);
            let mut diff_d = 0u32;
            let mut diff_s = 0u32;
            let mut cin_d = 1u32;
            let mut cin_s = 0u32;
            for bit_i in 0..32 {
                let mut e = ex_new();
                ripple_bit(
                    lo_d,
                    lo_s,
                    d_d,
                    d_s,
                    bit_i,
                    &mut cin_d,
                    &mut cin_s,
                    &mut diff_d,
                    &mut diff_s,
                    true,
                    &mut e,
                );
                let t = play(m, false, &feed, &e)?;
                check_trip(tag, &t, 0, 4, 0)?;
            }
            let mut e = ex_new();
            let both = beaver(hi_d, hi_s, cin_d, cin_s, &mut e);
            let ge_d = (hi_d ^ cin_d ^ (both.0 & 1)) & 1;
            let ge_s = (hi_s ^ cin_s ^ (both.1 & 1)) & 1;
            let t = play(m, false, &feed, &e)?;
            check_trip(tag, &t, 0, 4, 0)?;
            let mut e = ex_new();
            let spread_d = if ge_d == 1 { 0xffff_ffff } else { 0 };
            let spread_s = if ge_s == 1 { 0xffff_ffff } else { 0 };
            let picked = beaver(lo_d ^ diff_d, lo_s ^ diff_s, spread_d, spread_s, &mut e);
            rem_d = lo_d ^ picked.0;
            rem_s = lo_s ^ picked.1;
            q_d |= ge_d << step;
            q_s |= ge_s << step;
            let last = step == 0;
            let (rd, done) = if last {
                (if remu { rem_d } else { q_d }, 1)
            } else {
                (0, 0)
            };
            let t = play(m, false, &feed, &e)?;
            check_trip(tag, &t, rd, 4, done)?;
        }
        let (got_d, got_s) = if remu { (rem_d, rem_s) } else { (q_d, q_s) };
        if got_d ^ got_s != expect {
            let _ = hprintln!("{} open {:x} want {:x}", tag, got_d ^ got_s, expect);
            return Err(tag);
        }
        Ok(())
    }

    fn spread(bit: u32) -> u32 {
        if bit == 1 {
            0xffff_ffff
        } else {
            0
        }
    }

    fn mux_share(
        m: &mut Machine,
        tag: &'static str,
        feed: &[[u8; 32]],
        keep_d: u32,
        keep_s: u32,
        alt_d: u32,
        alt_s: u32,
        sel_d: u32,
        sel_s: u32,
    ) -> Result<(u32, u32), &'static str> {
        let mut e = ex_new();
        let picked = beaver(
            keep_d ^ alt_d,
            keep_s ^ alt_s,
            spread(sel_d),
            spread(sel_s),
            &mut e,
        );
        let t = play(m, false, feed, &e)?;
        check_trip(tag, &t, 0, 4, 0)?;
        Ok((keep_d ^ picked.0, keep_s ^ picked.1))
    }

    /// `~v + 1` on the device share, then select it when `sel` is set.
    fn abs_share(
        m: &mut Machine,
        tag: &'static str,
        feed: &[[u8; 32]],
        v_d: u32,
        v_s: u32,
        sel_d: u32,
        sel_s: u32,
    ) -> Result<(u32, u32), &'static str> {
        let term_d = !v_d;
        let term_s = v_s;
        let mut acc_d = 0u32;
        let mut acc_s = 0u32;
        let mut cin_d = 1u32;
        let mut cin_s = 0u32;
        for i in 0..32 {
            let mut e = ex_new();
            ripple_bit(
                term_d, term_s, 0, 0, i, &mut cin_d, &mut cin_s, &mut acc_d, &mut acc_s, false,
                &mut e,
            );
            let t = play(m, false, feed, &e)?;
            check_trip(tag, &t, 0, 4, 0)?;
        }
        mux_share(m, tag, feed, v_d, v_s, acc_d, acc_s, sel_d, sel_s)
    }

    fn is_zero_share(
        m: &mut Machine,
        tag: &'static str,
        feed: &[[u8; 32]],
        v_d: u32,
        v_s: u32,
    ) -> Result<(u32, u32), &'static str> {
        let mut acc_d = bit(v_d, 0);
        let mut acc_s = bit(v_s, 0);
        for i in 1..32 {
            let mut e = ex_new();
            let anded = beaver(acc_d, acc_s, bit(v_d, i), bit(v_s, i), &mut e);
            let t = play(m, false, feed, &e)?;
            check_trip(tag, &t, 0, 4, 0)?;
            acc_d = (acc_d ^ bit(v_d, i) ^ anded.0) & 1;
            acc_s = (acc_s ^ bit(v_s, i) ^ anded.1) & 1;
        }
        Ok(((acc_d ^ 1) & 1, acc_s))
    }

    fn divu_shares(
        m: &mut Machine,
        tag: &'static str,
        feed: &[[u8; 32]],
        n_d: u32,
        n_s: u32,
        d_d: u32,
        d_s: u32,
    ) -> Result<(u32, u32, u32, u32), &'static str> {
        let mut rem_d = 0u32;
        let mut rem_s = 0u32;
        let mut q_d = 0u32;
        let mut q_s = 0u32;
        for step in (0..32).rev() {
            let hi_d = bit(rem_d, 31);
            let hi_s = bit(rem_s, 31);
            let lo_d = (rem_d << 1) | bit(n_d, step);
            let lo_s = (rem_s << 1) | bit(n_s, step);
            let mut diff_d = 0u32;
            let mut diff_s = 0u32;
            let mut cin_d = 1u32;
            let mut cin_s = 0u32;
            for bit_i in 0..32 {
                let mut e = ex_new();
                ripple_bit(
                    lo_d,
                    lo_s,
                    d_d,
                    d_s,
                    bit_i,
                    &mut cin_d,
                    &mut cin_s,
                    &mut diff_d,
                    &mut diff_s,
                    true,
                    &mut e,
                );
                let t = play(m, false, feed, &e)?;
                check_trip(tag, &t, 0, 4, 0)?;
            }
            let mut e = ex_new();
            let both = beaver(hi_d, hi_s, cin_d, cin_s, &mut e);
            let ge_d = (hi_d ^ cin_d ^ (both.0 & 1)) & 1;
            let ge_s = (hi_s ^ cin_s ^ (both.1 & 1)) & 1;
            let t = play(m, false, feed, &e)?;
            check_trip(tag, &t, 0, 4, 0)?;
            let mut e = ex_new();
            let picked = beaver(
                lo_d ^ diff_d,
                lo_s ^ diff_s,
                spread(ge_d),
                spread(ge_s),
                &mut e,
            );
            rem_d = lo_d ^ picked.0;
            rem_s = lo_s ^ picked.1;
            q_d |= ge_d << step;
            q_s |= ge_s << step;
            let t = play(m, false, feed, &e)?;
            check_trip(tag, &t, 0, 4, 0)?;
        }
        Ok((q_d, q_s, rem_d, rem_s))
    }

    fn run_divs(
        m: &mut Machine,
        tag: &'static str,
        n_d: u32,
        n_s: u32,
        d_d: u32,
        d_s: u32,
        rem: bool,
        expect: u32,
    ) -> Result<(), &'static str> {
        let insn = enc_r(1, 2, 1, if rem { 6 } else { 4 }, 1, 0x33);
        let start = begin_words(0, insn, n_d, d_d);
        let t = play(m, true, &start, &ex_new())?;
        check_trip(tag, &t, 0, 4, 0)?;
        let feed = feed_words();
        let (ax_d, ax_s) = abs_share(m, tag, &feed, n_d, n_s, bit(n_d, 31), bit(n_s, 31))?;
        let (ay_d, ay_s) = abs_share(m, tag, &feed, d_d, d_s, bit(d_d, 31), bit(d_s, 31))?;
        let (z_d, z_s) = is_zero_share(m, tag, &feed, ay_d, ay_s)?;
        let (mut q_d, mut q_s, mut r_d, mut r_s) =
            divu_shares(m, tag, &feed, ax_d, ax_s, ay_d, ay_s)?;
        let sq_d = bit(n_d, 31) ^ bit(d_d, 31);
        let sq_s = bit(n_s, 31) ^ bit(d_s, 31);
        (q_d, q_s) = abs_share(m, tag, &feed, q_d, q_s, sq_d, sq_s)?;
        (r_d, r_s) = abs_share(m, tag, &feed, r_d, r_s, bit(n_d, 31), bit(n_s, 31))?;
        (q_d, q_s) = mux_share(m, tag, &feed, q_d, q_s, 0xffff_ffff, 0, z_d, z_s)?;
        let mut e = ex_new();
        let picked = beaver(r_d ^ n_d, r_s ^ n_s, spread(z_d), spread(z_s), &mut e);
        r_d ^= picked.0;
        r_s ^= picked.1;
        let rd = if rem { r_d } else { q_d };
        let t = play(m, false, &feed, &e)?;
        check_trip(tag, &t, rd, 4, 1)?;
        let (got_d, got_s) = if rem { (r_d, r_s) } else { (q_d, q_s) };
        if got_d ^ got_s != expect {
            let _ = hprintln!("{} open {:x} want {:x}", tag, got_d ^ got_s, expect);
            return Err(tag);
        }
        Ok(())
    }

    #[inline(never)]
    fn rv_suite(m: &mut Machine) -> Result<(), &'static str> {
        step("rv-xor");
        local(
            m,
            "rv-xor",
            0,
            enc_r(0, 2, 1, 4, 1, 0x33),
            0x0f,
            0xf0,
            0xff,
            4,
        )?;
        step("rv-x0");
        local(m, "rv-x0", 0, enc_r(0, 2, 1, 4, 0, 0x33), 0x0f, 0xf0, 0, 4)?;
        step("rv-xori");
        local(
            m,
            "rv-xori",
            0,
            enc_i(0xf0, 1, 4, 1, 0x13),
            0x0f,
            0,
            0xff,
            4,
        )?;
        step("rv-ori");
        local(m, "rv-ori", 0, enc_i(0xf0, 1, 6, 1, 0x13), 0x0f, 0, 0xff, 4)?;
        step("rv-andi");
        local(
            m,
            "rv-andi",
            0,
            enc_i(0x0f, 1, 7, 1, 0x13),
            0xff,
            0,
            0x0f,
            4,
        )?;
        step("rv-slli");
        local(m, "rv-slli", 0, enc_i(4, 1, 1, 1, 0x13), 1, 0, 16, 4)?;
        step("rv-srli");
        local(m, "rv-srli", 0, enc_i(4, 1, 5, 1, 0x13), 0xf0, 0, 0x0f, 4)?;
        step("rv-srai");
        local(
            m,
            "rv-srai",
            0,
            enc_i(0x404, 1, 5, 1, 0x13),
            0x8000_000f,
            0,
            0xf800_0000,
            4,
        )?;
        step("rv-lui");
        local(
            m,
            "rv-lui",
            0,
            enc_u(0x12345, 1, 0x37),
            0,
            0,
            0x1234_5000,
            4,
        )?;
        step("rv-auipc");
        local(
            m,
            "rv-auipc",
            0x100,
            enc_u(0x10, 1, 0x17),
            0,
            0,
            0x1_0100,
            0x104,
        )?;

        step("rv-jal");
        let jal = enc_j(8, 1);
        let words = begin_words(16, jal, 0, 0);
        let mut e = ex_new();
        ex_push(&mut e, 24, 0);
        let t = play(m, true, &words, &e)?;
        check_trip("rv-jal", &t, 20, 24, 1)?;

        step("rv-jalr");
        let jalr = enc_i(5, 1, 0, 1, 0x67);
        let words = begin_words(0x100, jalr, 0x211, 0);
        let mut e = ex_new();
        ex_push(&mut e, 0x211, 0x11);
        ex_push(&mut e, 0x204, 0);
        let t = play(m, true, &words, &e)?;
        check_trip("rv-jalr", &t, 0x104, 0x204, 1)?;

        step("rv-beq");
        let beq = enc_b(8, 2, 1, 0);
        let words = begin_words(0x40, beq, 0x10, 0x11);
        let mut e = ex_new();
        ex_push(&mut e, 0x01, 0x01);
        ex_push(&mut e, 0x48, 0);
        let t = play(m, true, &words, &e)?;
        check_trip("rv-beq", &t, 0, 0x48, 1)?;

        step("rv-bne");
        let bne = enc_b(8, 2, 1, 1);
        let words = begin_words(0x40, bne, 1, 2);
        let mut e = ex_new();
        ex_push(&mut e, 3, 0);
        ex_push(&mut e, 0x48, 0);
        let t = play(m, true, &words, &e)?;
        check_trip("rv-bne", &t, 0, 0x48, 1)?;

        step("rv-bad");
        let o = rv_drive(m, RV_BEGIN, &begin_words(0, 0, 0, 0));
        expect_status("rv-bad", &o, Status::Revert)?;

        step("rv-sw");
        let sw = enc_s(0, 2, 1, 2);
        let mut e = ex_new();
        ex_push(&mut e, 3, 0);
        let t = play(m, true, &begin_words(0, sw, 3, 0x135), &e)?;
        check_trip("rv-sw", &t, 0, 4, 1)?;
        step("rv-lw");
        let lw = enc_i(0, 1, 2, 3, 0x03);
        let mut e = ex_new();
        ex_push(&mut e, 3, 0);
        let t = play(m, true, &begin_words(0, lw, 3, 0), &e)?;
        check_trip("rv-lw", &t, 0x135, 4, 1)?;
        step("rv-secret-addr");
        link().clear();
        if link().server_send(7, &word_u(1).0) != evm_pipe::OK {
            return Err("rv-secret-addr");
        }
        let o = rv_drive(m, RV_BEGIN, &begin_words(0, lw, 2, 0));
        expect_status("rv-secret-addr", &o, Status::Revert)?;

        step("rv-and");
        let insn = enc_r(0, 2, 1, 7, 1, 0x33);
        let start = begin_words(0, insn, 0xfc, 0x0a);
        let t = play(m, true, &start, &ex_new())?;
        check_trip("rv-and", &t, 0, 4, 0)?;
        let mut e = ex_new();
        let both = beaver(0xfc, 0x03, 0x0a, 0x05, &mut e);
        let t = play(m, false, &feed_words(), &e)?;
        check_trip("rv-and", &t, both.0, 4, 1)?;
        if both.0 ^ both.1 != 0x0f {
            return Err("rv-and");
        }

        step("rv-or");
        let insn = enc_r(0, 2, 1, 6, 1, 0x33);
        let start = begin_words(0, insn, 0x0f ^ 0x03, 0xf0 ^ 0x05);
        let t = play(m, true, &start, &ex_new())?;
        check_trip("rv-or", &t, 0, 4, 0)?;
        let mut e = ex_new();
        let both = beaver(0x0f ^ 0x03, 0x03, 0xf0 ^ 0x05, 0x05, &mut e);
        let rd = (0x0f ^ 0x03) ^ (0xf0 ^ 0x05) ^ both.0;
        let t = play(m, false, &feed_words(), &e)?;
        check_trip("rv-or", &t, rd, 4, 1)?;
        if rd ^ (0x03 ^ 0x05 ^ both.1) != 0xff {
            return Err("rv-or");
        }

        step("rv-add");
        run_ripple(
            m,
            "rv-add",
            0,
            enc_r(0, 2, 1, 0, 1, 0x33),
            5 ^ 0x11,
            0x11,
            7 ^ 0x22,
            0x22,
            1,
            0,
            12,
        )?;
        step("rv-addi");
        run_ripple(
            m,
            "rv-addi",
            0,
            enc_i(-1, 1, 0, 1, 0x13),
            5 ^ 0x11,
            0x11,
            0xffff_ffff,
            0,
            1,
            0,
            4,
        )?;
        step("rv-sub");
        run_ripple(
            m,
            "rv-sub",
            0,
            enc_r(0x20, 2, 1, 0, 1, 0x33),
            5 ^ 0x11,
            0x11,
            7 ^ 0x22,
            0x22,
            2,
            0,
            0xffff_fffe,
        )?;
        step("rv-slt");
        run_ripple(
            m,
            "rv-slt",
            0,
            enc_r(0, 2, 1, 3, 1, 0x33),
            5 ^ 0x11,
            0x11,
            7 ^ 0x22,
            0x22,
            3,
            0,
            1,
        )?;
        step("rv-slts");
        run_ripple(
            m,
            "rv-slts",
            0,
            enc_r(0, 2, 1, 2, 1, 0x33),
            0xffff_ffff ^ 0x11,
            0x11,
            1 ^ 0x22,
            0x22,
            4,
            0,
            1,
        )?;
        step("rv-blt");
        run_ripple(
            m,
            "rv-blt",
            0x80,
            enc_b(16, 2, 1, 4),
            5 ^ 0x11,
            0x11,
            7 ^ 0x22,
            0x22,
            10,
            4,
            0,
        )?;

        step("rv-mul");
        run_mul(m, "rv-mul", 6 ^ 0x03, 0x03, 7 ^ 0x05, 0x05, 42)?;
        step("rv-divu");
        run_div(m, "rv-divu", 20 ^ 0x09, 0x09, 3 ^ 0x06, 0x06, false, 6)?;
        step("rv-remu");
        run_div(m, "rv-remu", 20 ^ 0x09, 0x09, 3 ^ 0x06, 0x06, true, 2)?;
        step("rv-divs");
        run_divs(m, "rv-divs", 20 ^ 0x09, 0x09, 3 ^ 0x06, 0x06, false, 6)?;
        step("rv-divs-neg");
        run_divs(m, "rv-divs-neg", 0xffff_fffa, 0, 3, 0, false, 0xffff_fffe)?;
        step("rv-rems-zero");
        run_divs(m, "rv-rems-zero", 5, 0, 0, 0, true, 5)?;
        Ok(())
    }

    /// Protocol plus the RV32 interpreter: pin, Beaver AND, field, scan, DPF,
    /// then secret add, multiply, divide, jumps, and immediates.
    #[inline(never)]
    fn mpc_driver(m: &mut Machine) -> Result<(), &'static str> {
        upsert(PIPE_ADDR, PIPE_CODE.as_ptr(), PIPE_CODE.len(), &[]);
        upsert(PROTO_ADDR, PROTO_CODE.as_ptr(), PROTO_CODE.len(), &[]);
        upsert(RV_ADDR, RV_CODE.as_ptr(), RV_CODE.len(), &[]);
        m.clear_code_cache();

        step("mpc-pin");
        expect_word("mpc-pin", &drive(m, "pinned()", &[]), &word_u(11))?;
        step("mpc-slot");
        expect_word("mpc-slot", &drive(m, "tripleBase()", &[]), &word_u(1))?;

        step("mpc-and");
        link().clear();
        if link().server_send(7, &word_u(0xa8).0) != evm_pipe::OK {
            return Err("mpc preload");
        }
        if link().server_send(7, &word_u(0x5d).0) != evm_pipe::OK {
            return Err("mpc preload");
        }
        let and = [
            word::address_word(&PIPE_ADDR).0,
            word_u(7).0,
            word_u(0xa5).0,
            word_u(0xa5).0,
            word_u(0x03).0,
            word_u(0x0c).0,
            word_u(0x10).0,
        ];
        expect_word(
            "mpc-and",
            &drive(
                m,
                "beaverAnd(address,uint256,uint256,uint256,uint256,uint256,uint256)",
                &and,
            ),
            &word_u(0x18),
        )?;
        pop_frame(7, &word_u(0xa6).0)?;
        pop_frame(7, &word_u(0xa9).0)?;
        let mut session = 0u32;
        let mut buf = [0u8; 32];
        let mut len = 0u32;
        if link().server_recv(&mut session, &mut buf, &mut len) != evm_pipe::PENDING {
            return Err("mpc pipe idle");
        }

        step("mpc-field");
        let prod = [word_u(0x13).0, word_u(0x2a).0];
        expect_word(
            "mpc-field",
            &drive(m, "fieldMul(uint256,uint256)", &prod),
            &word_u(0x2de),
        )?;
        let mut hi = [0u8; 32];
        hi[0] = 0x80;
        let reduced = [hi, word_u(2).0];
        expect_word(
            "mpc-reduce",
            &drive(m, "fieldMul(uint256,uint256)", &reduced),
            &word_u(0x425),
        )?;

        step("mpc-scan");
        let rows = [
            word_u(1).0,
            word_u(2).0,
            word_u(3).0,
            word_u(4).0,
            word_u(2).0,
            word_u(0x10).0,
        ];
        let o = drive(
            m,
            "scan(uint256,uint256,uint256,uint256,uint256,uint256)",
            &rows,
        );
        expect_pair("mpc-scan", &o, &word_u(0x13).0, &word_u(4).0)?;

        let key = [
            word_u128(0x1111_1111_1111_1111_1111_1111_1111_1111),
            word_u128(0x5100_0000_0000_0fde_746e_3fae_7c49_b3f6),
            word_u128(0x31b2_1b1b_96f3_ccbe_236d_a7c1_121c_d8c9),
            word_u128(0x18f5_4528_805c_5423_f11c_9d58_514c_b0fd),
            word_u128(0x38b7_de5e_6564_ad41_6755_934d_62dd_46c3),
            word_u(0x148).0,
            [
                0xc3, 0x6a, 0x66, 0x99, 0xf4, 0xb5, 0x6d, 0x3b, 0x46, 0x84, 0x61, 0x14, 0x01, 0x62,
                0x2d, 0x4a, 0xf6, 0xe6, 0x50, 0x59, 0x6b, 0x15, 0x3a, 0x12, 0x2a, 0x3e, 0x02, 0xfd,
                0x4c, 0xe9, 0xc3, 0x22,
            ],
        ];
        const EVAL: [u8; 32] = [
            0xbf, 0x3a, 0xd9, 0x85, 0x13, 0x61, 0x3b, 0xd4, 0x01, 0xa6, 0xfe, 0x1a, 0x94, 0x2d,
            0xbd, 0xab, 0x0d, 0xb8, 0xf4, 0xbe, 0xdc, 0x9b, 0x14, 0xa9, 0x04, 0x2b, 0x80, 0x93,
            0xd2, 0xe0, 0xff, 0xf0,
        ];
        const SCAN: [u8; 32] = [
            0x86, 0xf3, 0x29, 0xc6, 0xac, 0x51, 0x5f, 0x07, 0x82, 0xe9, 0xe7, 0x7a, 0xe7, 0x80,
            0x47, 0xc0, 0xbe, 0x9b, 0x7b, 0xa6, 0xbf, 0xf7, 0xa4, 0x03, 0x2e, 0x06, 0xc5, 0x83,
            0xb4, 0x75, 0xed, 0x58,
        ];
        let mut at = [[0u8; 32]; 8];
        at[..7].copy_from_slice(&key);
        at[7] = word_u(0x0a).0;
        step("mpc-eval");
        expect_word(
            "mpc-eval",
            &drive(
                m,
                "evalAt(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)",
                &at,
            ),
            &Word(EVAL),
        )?;
        step("mpc-dpf");
        let o = drive(
            m,
            "dpfScan(uint256,uint256,uint256,uint256,uint256,uint256,uint256)",
            &key,
        );
        expect_pair("mpc-dpf", &o, &SCAN, &word_u(4).0)?;
        rv_suite(m)?;
        Ok(())
    }

    fn expect_pair(
        tag: &'static str,
        o: &Outcome,
        first: &[u8; 32],
        second: &[u8; 32],
    ) -> Result<(), &'static str> {
        if o.status != Status::Success
            || o.output_len != 64
            || o.bytes()[..32] != *first
            || o.bytes()[32..64] != *second
        {
            return fail(tag, o);
        }
        Ok(())
    }

    fn wipe_codes() {
        let w = world();
        for ent in w.codes.iter_mut() {
            *ent = CodeEnt::EMPTY;
        }
    }

    fn wipe_store() {
        let w = world();
        for ent in w.store.iter_mut() {
            *ent = StoreEnt::EMPTY;
        }
    }

    fn install_tag(tag: u8) -> Result<(), &'static str> {
        let addr = tagged(tag);
        let (ptr, len) = {
            let all = fixtures::all();
            let fix = all.iter().find(|f| f.address == addr).ok_or("spec code")?;
            (fix.code.as_ptr(), fix.code.len())
        };
        let proof = fixtures::fixture_proof(&addr).ok_or("proof")?;
        let mut buf = [0u8; MAX_PROOF];
        let n = proof.encode(&mut buf).ok_or("encode")?;
        upsert(addr, ptr, len, &buf[..n]);
        Ok(())
    }

    fn install_tags(tags: &[u8]) -> Result<(), &'static str> {
        wipe_codes();
        for tag in tags {
            install_tag(*tag)?;
        }
        Ok(())
    }

    fn install_prog(tag: u8, name: &str) -> Result<(), &'static str> {
        let addr = raw_addr(tag);
        if name == "high" {
            let code = evm_rt::page::high_mem();
            unsafe {
                let raw = &mut *core::ptr::addr_of_mut!(RAW);
                raw[..code.len()].copy_from_slice(&code);
                upsert(addr, raw.as_ptr(), code.len(), &[]);
            }
            return Ok(());
        }
        if name == "far" {
            unsafe {
                let far = &mut *core::ptr::addr_of_mut!(FAR);
                let n = evm_rt::page::far_jump(far);
                if n == 0 || n <= 4096 {
                    return Err("far");
                }
                upsert(addr, far.as_ptr(), n, &[]);
            }
            return Ok(());
        }
        Err("prog")
    }

    #[inline(never)]
    fn run_specs(m: &mut Machine) -> Result<(), &'static str> {
        const SPECS: &[&str] = &[
            include_str!("../../../tests/specs/counter.spec"),
            include_str!("../../../tests/specs/echo.spec"),
            include_str!("../../../tests/specs/highmem.spec"),
            include_str!("../../../tests/specs/far.spec"),
        ];
        for text in SPECS {
            run_spec(m, text)?;
        }
        reject_oversize(m)?;
        m.set_mode(VerifyMode::Merkle, None);
        m.clear_code_cache();
        Ok(())
    }

    fn run_spec(m: &mut Machine, text: &str) -> Result<(), &'static str> {
        let spec = evm_rt::spec::parse(text).map_err(|_| "spec")?;
        let _ = hprintln!(".. {}", spec.name);
        unsafe { STEP = "spec" };
        wipe_codes();
        wipe_store();
        #[cfg(feature = "prod")]
        unsafe {
            FILE_USED = 0;
        }
        m.clear_code_cache();
        m.clear_slot_cache();
        let mut prog = [false; 32];
        let mut custom = false;
        for load in spec.loads() {
            match load {
                Load::File { tag, name } => {
                    #[cfg(feature = "prod")]
                    install_host_file(tag, name)?;
                    #[cfg(not(feature = "prod"))]
                    {
                        let _ = name;
                        install_tag(tag)?;
                    }
                }
                Load::Prog { tag, name } => {
                    custom = true;
                    if (tag as usize) < prog.len() {
                        prog[tag as usize] = true;
                    }
                    install_prog(tag, name)?;
                }
            }
        }
        if custom {
            m.set_mode(VerifyMode::Custom, Some(accept_all));
        } else {
            m.set_mode(VerifyMode::Merkle, None);
        }
        m.clear_code_cache();
        let who = alice();
        let mut last: Option<Outcome> = None;
        for step_i in spec.steps() {
            match step_i {
                Step::Call {
                    tag,
                    sig,
                    words,
                    nwords,
                } => {
                    let addr = if prog[tag as usize] {
                        raw_addr(tag)
                    } else {
                        tagged(tag)
                    };
                    let mut ws = [[0u8; 32]; 4];
                    for i in 0..nwords as usize {
                        ws[i] = word_u(words[i]).0;
                    }
                    let cd = calldata(sig, &ws[..nwords as usize]);
                    last = Some(m.transact(&who, &addr, Word::ZERO, cd.as_slice(), false));
                }
                Step::Ok => {
                    let o = last.as_ref().ok_or("spec")?;
                    expect_status("spec", o, Status::Success)?;
                }
                Step::Word(n) => {
                    let o = last.as_ref().ok_or("spec")?;
                    expect_word("spec", o, &word_u(n))?;
                }
                Step::Bad => {
                    let o = last.as_ref().ok_or("spec")?;
                    if o.status != Status::BadCode {
                        return fail("spec", o);
                    }
                }
            }
        }
        if spec.name == "highmem" {
            let key = evm_rt::storage::mem_key(&raw_addr(6), 8192 / 32);
            let sealed = world()
                .store
                .iter()
                .any(|e| e.used && e.key == key && e.data[0] == 0x01);
            if !sealed {
                return Err("highmem seal");
            }
        }
        if spec.name == "far" {
            let key = evm_rt::storage::code_key(&raw_addr(7), 4096 / 32);
            let sealed = world()
                .store
                .iter()
                .any(|e| e.used && e.key == key && e.data[0] == 0x01);
            if !sealed {
                return Err("far seal");
            }
        }
        Ok(())
    }

    fn reject_oversize(m: &mut Machine) -> Result<(), &'static str> {
        step("oversize");
        wipe_codes();
        m.set_mode(VerifyMode::Custom, Some(accept_all));
        m.clear_code_cache();
        upsert(raw_addr(9), core::ptr::null(), MAX_CODE + 1, &[]);
        let o = m.transact(&alice(), &raw_addr(9), Word::ZERO, &[], false);
        expect_status("oversize", &o, Status::BadCode)?;
        m.set_mode(VerifyMode::Merkle, None);
        Ok(())
    }

    #[inline(never)]
    fn solidity(m: &mut Machine) -> Result<(), &'static str> {
        m.set_key(Some([0x42; 32]));
        m.set_mode(VerifyMode::Merkle, None);
        m.clear_code_cache();
        m.clear_slot_cache();
        run_specs(m)?;
        let who = alice();
        sol_counter(m, &who)?;
        sol_msg(m, &who)?;
        sol_delegate(m, &who)?;
        sol_guard(m, &who)?;
        sol_tip(m, &who)?;
        sol_math(m, &who)?;
        sol_sentinel(m, &who)?;
        sol_policy(m, &who)?;
        Ok(())
    }

    #[inline(never)]
    fn sol_counter(m: &mut Machine, who: &[u8; 20]) -> Result<(), &'static str> {
        step("counter");
        wipe_store();
        install_tags(&[1])?;
        m.clear_code_cache();
        m.clear_slot_cache();
        let inc = calldata("inc()", &[]);
        let o = m.transact(who, &tagged(1), Word::ZERO, inc.as_slice(), false);
        expect_status("counter.inc", &o, Status::Success)?;
        let n = calldata("n()", &[]);
        let o = m.transact(who, &tagged(1), Word::ZERO, n.as_slice(), false);
        expect_word("counter.n", &o, &word_u(1))?;
        let add = calldata("add(uint256)", &[word_u(4).0]);
        let o = m.transact(who, &tagged(1), Word::ZERO, add.as_slice(), false);
        expect_status("counter.add", &o, Status::Success)?;
        let o = m.transact(who, &tagged(1), Word::ZERO, n.as_slice(), false);
        expect_word("counter.n2", &o, &word_u(5))?;
        let sealed = world()
            .store
            .iter()
            .any(|e| e.used && e.data[0] == 0x01 && e.len == 61);
        if !sealed {
            return Err("sealed record");
        }
        m.clear_slot_cache();
        let o = m.transact(who, &tagged(1), Word::ZERO, n.as_slice(), false);
        expect_word("counter.cached", &o, &word_u(5))?;
        Ok(())
    }

    #[inline(never)]
    fn sol_msg(m: &mut Machine, who: &[u8; 20]) -> Result<(), &'static str> {
        step("echo");
        install_tags(&[2, 3])?;
        m.clear_code_cache();
        let who_cd = calldata("who()", &[]);
        let o = m.transact(who, &tagged(2), Word::ZERO, who_cd.as_slice(), false);
        expect_word("echo.who", &o, &word::address_word(who))?;
        step("forward");
        m.clear_code_cache();
        let fwd = calldata("forwardWho(address)", &[word::address_word(&tagged(2)).0]);
        let o = m.transact(who, &tagged(3), Word::ZERO, fwd.as_slice(), false);
        expect_word("forward.who", &o, &word::address_word(&tagged(3)))?;
        Ok(())
    }

    #[inline(never)]
    fn sol_delegate(m: &mut Machine, who: &[u8; 20]) -> Result<(), &'static str> {
        step("delegate");
        install_tags(&[4, 5])?;
        m.clear_code_cache();
        let set = calldata(
            "setVia(address,uint256)",
            &[word::address_word(&tagged(4)).0, word_u(7).0],
        );
        let o = m.transact(who, &tagged(5), Word::ZERO, set.as_slice(), false);
        expect_status("delegate.set", &o, Status::Success)?;
        let x = calldata("x()", &[]);
        let o = m.transact(who, &tagged(5), Word::ZERO, x.as_slice(), false);
        expect_word("delegator.x", &o, &word_u(7))?;
        let o = m.transact(who, &tagged(4), Word::ZERO, x.as_slice(), false);
        expect_word("vault.x", &o, &word_u(0))?;
        Ok(())
    }

    #[inline(never)]
    fn sol_guard(m: &mut Machine, who: &[u8; 20]) -> Result<(), &'static str> {
        step("static");
        install_tags(&[6, 7])?;
        m.clear_code_cache();
        let bump = calldata("tryBump(address)", &[word::address_word(&tagged(6)).0]);
        let o = m.transact(who, &tagged(7), Word::ZERO, bump.as_slice(), false);
        expect_word("probe", &o, &word_u(0))?;
        let x = calldata("x()", &[]);
        let o = m.transact(who, &tagged(6), Word::ZERO, x.as_slice(), false);
        expect_word("guard.x", &o, &word_u(0))?;
        Ok(())
    }

    #[inline(never)]
    fn sol_tip(m: &mut Machine, who: &[u8; 20]) -> Result<(), &'static str> {
        step("tip");
        install_tags(&[8])?;
        m.clear_code_cache();
        let before = m.balance_of(who);
        let pay = calldata("pay()", &[]);
        let o = m.transact(who, &tagged(8), word_u(5), pay.as_slice(), false);
        expect_status("tip.pay", &o, Status::Success)?;
        let total = calldata("total()", &[]);
        let o = m.transact(who, &tagged(8), Word::ZERO, total.as_slice(), false);
        expect_word("tip.total", &o, &word_u(5))?;
        let (left, _) = word::sub(&before, &word_u(5));
        if m.balance_of(who) != left || m.balance_of(&tagged(8)) != word_u(5) {
            return Err("tip balance");
        }
        let too_much = {
            let (v, _) = word::add(&m.balance_of(who), &word_u(1));
            v
        };
        let o = m.transact(who, &tagged(8), too_much, pay.as_slice(), false);
        expect_status("tip.poor", &o, Status::InsufficientBalance)?;
        Ok(())
    }

    #[inline(never)]
    fn sol_math(m: &mut Machine, who: &[u8; 20]) -> Result<(), &'static str> {
        step("math");
        install_tags(&[9])?;
        m.clear_code_cache();
        let add = calldata("add(uint256,uint256)", &[word_u(2).0, word_u(3).0]);
        let o = m.transact(who, &tagged(9), Word::ZERO, add.as_slice(), false);
        expect_word("math.add", &o, &word_u(5))?;
        let add = calldata("add(uint256,uint256)", &[Word::MAX.0, word_u(1).0]);
        let o = m.transact(who, &tagged(9), Word::ZERO, add.as_slice(), false);
        expect_status("math.overflow", &o, Status::Revert)?;
        Ok(())
    }

    #[inline(never)]
    fn sol_sentinel(m: &mut Machine, who: &[u8; 20]) -> Result<(), &'static str> {
        step("sentinel");
        install_tags(&[10])?;
        m.clear_code_cache();
        let mut input = [0u8; 64];
        input[31] = 2;
        input[63] = 3;
        let o = m.transact(who, &tagged(10), Word::ZERO, &input, false);
        expect_word("sentinel", &o, &word_u(5))?;
        Ok(())
    }

    #[inline(never)]
    fn sol_policy(m: &mut Machine, who: &[u8; 20]) -> Result<(), &'static str> {
        step("bad-proof");
        install_tags(&[1, 2])?;
        m.clear_code_cache();
        let n = calldata("n()", &[]);
        world().bad_proof = true;
        let o = m.transact(who, &tagged(1), Word::ZERO, n.as_slice(), false);
        world().bad_proof = false;
        expect_status("bad-proof", &o, Status::BadCode)?;
        if m.fault != Fault::BadProof {
            return Err("bad-proof fault");
        }
        step("custom");
        let mut b = Bc::new();
        b.push1(7).ret_top();
        unsafe {
            let raw = &mut *core::ptr::addr_of_mut!(RAW);
            let len = b.len;
            raw[..len].copy_from_slice(b.as_slice());
            let ptr = raw.as_ptr();
            upsert(CUSTOM_ADDR, ptr, len, &[]);
        }
        m.set_mode(VerifyMode::Custom, Some(accept_all));
        m.clear_code_cache();
        let o = m.transact(who, &CUSTOM_ADDR, Word::ZERO, &[], false);
        expect_word("custom", &o, &word_u(7))?;
        m.set_mode(VerifyMode::Merkle, None);
        m.clear_code_cache();
        let o = m.transact(who, &CUSTOM_ADDR, Word::ZERO, &[], false);
        expect_status("custom-rejected", &o, Status::BadCode)?;
        step("both");
        let who_cd = calldata("who()", &[]);
        m.set_mode(VerifyMode::Both, Some(accept_all));
        m.clear_code_cache();
        let o = m.transact(who, &tagged(2), Word::ZERO, who_cd.as_slice(), false);
        expect_word("both", &o, &word::address_word(who))?;
        m.set_mode(VerifyMode::Both, Some(reject_all));
        m.clear_code_cache();
        let o = m.transact(who, &tagged(2), Word::ZERO, who_cd.as_slice(), false);
        expect_status("both-reject", &o, Status::BadCode)?;
        step("bad-sentinel");
        let blob = [0xFEu8, b'S', b'N', b'T', 0, 0, 0, 9];
        unsafe {
            let raw = &mut *core::ptr::addr_of_mut!(RAW);
            raw[..blob.len()].copy_from_slice(&blob);
            let ptr = raw.as_ptr();
            upsert(CUSTOM_ADDR, ptr, blob.len(), &[]);
        }
        m.set_mode(VerifyMode::Custom, Some(accept_all));
        m.clear_code_cache();
        let o = m.transact(who, &CUSTOM_ADDR, Word::ZERO, &[], false);
        expect_status("bad-sentinel", &o, Status::BadCode)?;
        if m.fault != Fault::BadSentinel {
            return Err("bad-sentinel fault");
        }
        Ok(())
    }

    fn fill_from_store(_user: *mut c_void, io: &evm_rt::machine::PendingIo) {
        let key = evm_rt::storage::map_key(&io.addr, &io.slot);
        let w = world();
        w.reads = w.reads.wrapping_add(1);
        let mut plain = [0u8; 32];
        for ent in &w.store {
            if ent.used && ent.key == key {
                if let Ok(p) = evm_rt::storage::open(
                    None,
                    &key,
                    &io.addr,
                    &io.slot,
                    &ent.data[..ent.len as usize],
                ) {
                    plain = p;
                }
                break;
            }
        }
        unsafe { core::ptr::copy_nonoverlapping(plain.as_ptr(), io.out, 32) };
    }

    fn accept_all(_: &[u8; 20], _: &[u8], _: &[u8]) -> bool {
        true
    }

    fn reject_all(_: &[u8; 20], _: &[u8], _: &[u8]) -> bool {
        false
    }

    fn boot() -> Result<(), &'static str> {
        check_abi()?;
        check_add_primitive()?;
        check_pipe()?;
        #[cfg(feature = "lwe-m4")]
        lwe_m4::self_test()?;
        #[cfg(feature = "lwe-device")]
        lwe_device::init()?;
        step("machine");
        if fixtures::fixture_root() != CODE_ROOT {
            return Err("root mismatch");
        }
        set_aot_lookup(lookup);
        unsafe {
            let pool = (*core::ptr::addr_of_mut!(POOL)).as_mut_ptr();
            let codes = (*core::ptr::addr_of_mut!(CODES)).as_mut_ptr();
            core::ptr::write_bytes(pool, 0, 1);
            core::ptr::write_bytes(codes, 0, 1);
            let mut mach = Machine::new(
                pool,
                codes,
                fetch,
                sread,
                swrite,
                core::ptr::addr_of_mut!(WORLD) as *mut c_void,
                CODE_ROOT,
            );
            if !mach.register_native(1, native_add) {
                return Err("native");
            }
            if !mach.register_native(2, native_pipe) {
                return Err("pipe native");
            }
            #[cfg(all(feature = "lwe-device", not(feature = "lwe-m4")))]
            if !mach.register_native(3, lwe_device::native_lwe) {
                return Err("lwe native");
            }
            #[cfg(feature = "lwe-m4")]
            if !mach.register_native(3, lwe_m4::native_lwe) {
                return Err("m4 native");
            }
            (*core::ptr::addr_of_mut!(MACH)).write(mach);
        }
        let m = unsafe { (*core::ptr::addr_of_mut!(MACH)).assume_init_mut() };
        #[cfg(feature = "lwe-device")]
        lwe_device::self_test()?;
        #[cfg(all(feature = "lwe-device", feature = "lwe-m4"))]
        lwe_device::deinit();
        op_suite(m)?;
        #[cfg(all(feature = "lwe-device", not(feature = "lwe-m4")))]
        lwe_device::sentinel_test(m)?;
        #[cfg(feature = "lwe-m4")]
        lwe_m4::init()?;
        #[cfg(feature = "lwe-m4")]
        lwe_m4::sentinel_test(m)?;
        solidity(m)?;
        unsafe extern "C" {
            static evm_threads: u32;
        }
        if unsafe { evm_threads } == 0 {
            return Err("thread");
        }
        Ok(())
    }

    include!(concat!(env!("OUT_DIR"), "/aot_table.rs"));

    #[cfg(feature = "prod")]
    fn install_host_file(tag: u8, name: &str) -> Result<(), &'static str> {
        let mut path = [0u8; 80];
        let prefix = b"/tmp/evm-job/";
        let nb = name.as_bytes();
        if prefix.len() + nb.len() >= path.len() {
            return Err("path");
        }
        path[..prefix.len()].copy_from_slice(prefix);
        path[prefix.len()..prefix.len() + nb.len()].copy_from_slice(nb);
        let path_len = prefix.len() + nb.len();
        let flen = host_flen(&path[..path_len]).map_err(|_| "open")?;
        if flen > MAX_CODE {
            upsert(tagged(tag), core::ptr::null(), flen, &[]);
            return Ok(());
        }
        unsafe {
            let used = FILE_USED;
            if used + flen > FILE_MEM.len() {
                return Err("file mem");
            }
            host_read_into(&path[..path_len], &mut FILE_MEM[used..used + flen])
                .map_err(|_| "read")?;
            let ptr = FILE_MEM.as_ptr().add(used);
            FILE_USED = used + flen;
            let mut proof = [0u8; MAX_PROOF];
            let mut proof_len = 0usize;
            let mut ppath = [0u8; 96];
            let suffix = b".proof";
            if path_len + suffix.len() <= ppath.len() {
                ppath[..path_len].copy_from_slice(&path[..path_len]);
                ppath[path_len..path_len + suffix.len()].copy_from_slice(suffix);
                if let Ok(n) = host_flen(&ppath[..path_len + suffix.len()]) {
                    if n <= MAX_PROOF
                        && host_read_into(&ppath[..path_len + suffix.len()], &mut proof[..n])
                            .is_ok()
                    {
                        proof_len = n;
                    }
                }
            }
            upsert(tagged(tag), ptr, flen, &proof[..proof_len]);
        }
        Ok(())
    }

    #[cfg(feature = "prod")]
    fn host_flen(path: &[u8]) -> Result<usize, ()> {
        let handle = host_open(path)?;
        let n = host_syscall(cortex_m_semihosting::nr::FLEN, handle);
        host_close(handle);
        if n == usize::MAX {
            Err(())
        } else {
            Ok(n)
        }
    }

    #[cfg(feature = "prod")]
    fn host_read_into(path: &[u8], dst: &mut [u8]) -> Result<(), ()> {
        let handle = host_open(path)?;
        let unread = host_syscall3(
            cortex_m_semihosting::nr::READ,
            handle,
            dst.as_mut_ptr() as usize,
            dst.len(),
        );
        host_close(handle);
        if unread == 0 {
            Ok(())
        } else {
            Err(())
        }
    }

    #[cfg(feature = "prod")]
    fn host_read(path: &str, dst: &mut [u8]) -> Result<usize, ()> {
        let flen = host_flen(path.as_bytes())?;
        if flen > dst.len() {
            return Err(());
        }
        host_read_into(path.as_bytes(), &mut dst[..flen])?;
        Ok(flen)
    }

    #[cfg(feature = "prod")]
    fn host_open(path: &[u8]) -> Result<usize, ()> {
        let mut buf = [0u8; 96];
        if path.len() + 1 > buf.len() {
            return Err(());
        }
        buf[..path.len()].copy_from_slice(path);
        let handle = host_syscall3(
            cortex_m_semihosting::nr::OPEN,
            buf.as_ptr() as usize,
            cortex_m_semihosting::nr::open::R_BINARY,
            path.len(),
        );
        if handle == usize::MAX || (handle as isize) < 0 {
            Err(())
        } else {
            Ok(handle)
        }
    }

    #[cfg(feature = "prod")]
    fn host_close(handle: usize) {
        let _ = host_syscall(cortex_m_semihosting::nr::CLOSE, handle);
    }

    #[cfg(feature = "prod")]
    fn host_syscall(nr: usize, arg: usize) -> usize {
        unsafe { cortex_m_semihosting::syscall(nr, &[arg]) }
    }

    #[cfg(feature = "prod")]
    fn host_syscall3(nr: usize, a: usize, b: usize, c: usize) -> usize {
        unsafe { cortex_m_semihosting::syscall(nr, &[a, b, c]) }
    }

    #[cfg(feature = "prod")]
    fn prod_boot() -> Result<(), &'static str> {
        #[cfg(feature = "lwe-device")]
        lwe_device::init()?;
        #[cfg(feature = "lwe-m4")]
        lwe_m4::init()?;
        #[cfg(all(feature = "lwe-device", feature = "lwe-m4"))]
        lwe_device::deinit();
        set_aot_lookup(lookup);
        unsafe {
            let pool = (*core::ptr::addr_of_mut!(POOL)).as_mut_ptr();
            let codes = (*core::ptr::addr_of_mut!(CODES)).as_mut_ptr();
            core::ptr::write_bytes(pool, 0, 1);
            core::ptr::write_bytes(codes, 0, 1);
            let mut mach = Machine::new(
                pool,
                codes,
                fetch,
                sread,
                swrite,
                core::ptr::addr_of_mut!(WORLD) as *mut c_void,
                CODE_ROOT,
            );
            let _ = mach.register_native(1, native_add);
            let _ = mach.register_native(2, native_pipe);
            #[cfg(all(feature = "lwe-device", not(feature = "lwe-m4")))]
            if !mach.register_native(3, lwe_device::native_lwe) {
                return Err("lwe native");
            }
            #[cfg(feature = "lwe-m4")]
            if !mach.register_native(3, lwe_m4::native_lwe) {
                return Err("m4 native");
            }
            (*core::ptr::addr_of_mut!(MACH)).write(mach);
        }
        let m = unsafe { (*core::ptr::addr_of_mut!(MACH)).assume_init_mut() };
        m.set_key(Some([0x42; 32]));
        let mut buf = [0u8; 1024];
        let n = host_read("/tmp/evm-job/spec.txt", &mut buf).map_err(|_| "spec file")?;
        let text = core::str::from_utf8(&buf[..n]).map_err(|_| "spec utf8")?;
        run_spec(m, text)?;
        Ok(())
    }

    #[entry]
    fn main() -> ! {
        unsafe {
            let mem = core::ptr::addr_of_mut!(HEAP_MEM);
            HEAP.init((*mem).as_mut_ptr() as usize, 64 * 1024);
        }
        let _ = hprintln!("evm firmware");
        #[cfg(feature = "prod")]
        let result = prod_boot();
        #[cfg(not(feature = "prod"))]
        let result = boot();
        match result {
            Ok(()) => {
                let _ = hprintln!("ok");
                debug::exit(EXIT_SUCCESS);
            }
            Err(tag) => {
                let _ = hprintln!("failed at {}", tag);
                debug::exit(EXIT_FAILURE);
            }
        }
        loop {}
    }

    #[panic_handler]
    fn panic(info: &core::panic::PanicInfo) -> ! {
        let name = unsafe { STEP };
        if let Some(loc) = info.location() {
            let _ = hprintln!("panic {} {}:{}", name, loc.file(), loc.line());
        } else {
            let _ = hprintln!("panic {}", name);
        }
        debug::exit(EXIT_FAILURE);
        loop {}
    }

    #[cortex_m_rt::exception]
    unsafe fn HardFault(_frame: &cortex_m_rt::ExceptionFrame) -> ! {
        unsafe {
            let name = STEP;
            let _ = hprintln!("HardFault {}", name);
            debug::exit(EXIT_FAILURE);
        }
        loop {}
    }

    #[cortex_m_rt::exception]
    unsafe fn DefaultHandler(irq: i16) -> ! {
        unsafe {
            let name = STEP;
            let _ = hprintln!("irq {} {}", irq, name);
            debug::exit(EXIT_FAILURE);
        }
        loop {}
    }
}

#[cfg(not(target_arch = "arm"))]
fn main() {
    println!("evm-fw is the thumbv6m image; run scripts/qemu.sh");
}
