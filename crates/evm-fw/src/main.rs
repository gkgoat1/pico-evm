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
    use evm_rt::limits::{MAX_PROOF, ST_BAD_JUMP, ST_STATIC};
    use evm_rt::machine::{
        CodeArena, ExecPool, Fault, Machine, NativeCtx, Outcome, Status, VerifyMode,
    };
    use evm_rt::word::{self, Word};

    const CODE_ROOT: [u8; 32] = *include_bytes!("../../../fixtures/ROOT.bin");
    const RAW_ADDR: [u8; 20] = raw_addr(1);
    const CUSTOM_ADDR: [u8; 20] = raw_addr(2);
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
        const EMPTY: Self = Self { used: false, key: [0; 32], data: [0; 64], len: 0 };
    }

    struct World {
        codes: [CodeEnt; 14],
        store: [StoreEnt; 40],
        reads: u32,
        bad_proof: bool,
    }

    impl World {
        const EMPTY: Self = Self {
            codes: [CodeEnt::EMPTY; 14],
            store: [StoreEnt::EMPTY; 40],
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
            hex[i * 2] = DIG[(o.output[i] >> 4) as usize];
            hex[i * 2 + 1] = DIG[(o.output[i] & 0xf) as usize];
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
            if ent.len > code_cap || ent.proof_len > proof_cap {
                return -1;
            }
            unsafe {
                core::ptr::copy_nonoverlapping(ent.ptr, code, ent.len as usize);
                core::ptr::copy_nonoverlapping(ent.proof.as_ptr(), proof, ent.proof_len as usize);
                if w.bad_proof && ent.proof_len > 6 {
                    *proof.add(6) ^= 0xff;
                }
                *code_len = ent.len;
                *proof_len = ent.proof_len;
            }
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
        b.push1(3).push1(0).push1(3).push1(32).push1(4).push1(0).op(0xfa);
        b.op(0x50).push1(0).op(0x51).ret_top();
        let o = run_bc(m, &b, b"abc", Word::ZERO);
        if o.status != Status::Success || o.output_len != 32 || &o.output[..3] != b"abc" {
            return fail("staticcall", &o);
        }

        step("staticcall-wide");
        b.len = 0;
        let mut wide = [0u8; 32];
        wide[12] = 0x11;
        wide[31] = 0x22;
        b.push1(0x20).push1(0x80).push1(4).push1(0x80);
        b.push_word(&wide).op(0x5a).op(0xfa).ret_top();
        expect_word("staticcall-wide", &run_bc(m, &b, &[], Word::ZERO), &word_u(1))?;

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

        step("calldata");
        b.len = 0;
        b.push1(0).op(0x35).ret_top();
        let mut input = [0u8; 32];
        input[31] = 0x11;
        expect_word("calldata", &run_bc(m, &b, &input, Word::ZERO), &word_u(0x11))?;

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
        b.push1(7).push1(0).op(0x55).push1(0).op(0x54).push1(0).op(0x54).ret_top();
        expect_word("store", &run_bc(m, &b, &[], Word::ZERO), &word_u(7))?;
        if world().reads != 1 {
            let _ = hprintln!("reads {}", world().reads);
            return Err("store cache");
        }
        let plain = word_u(7);
        let saw_plain = world().store.iter().any(|e| {
            e.used && e.len == 33 && e.data[0] == 0x00 && e.data[1..33] == plain.0
        });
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
        expect_status("store-revert", &run_bc(m, &b, &[], Word::ZERO), Status::Revert)?;
        b.len = 0;
        b.push1(1).op(0x54).ret_top();
        expect_word("store-revert-load", &run_bc(m, &b, &[], Word::ZERO), &word_u(0))?;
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
            callee.push1(9).push1(0).op(0x55).push1(0).op(0x54).ret_top();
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
            expect_word("sload-pending-call", &run_bc(m, &b, &[], Word::ZERO), &word_u(9))?;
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
        b.push1(3).push1(0).push1(3).push1(32).push1(0).push1(4).push1(0).op(0xf1);
        b.op(0x50).push1(0).op(0x51).ret_top();
        let o = run_bc(m, &b, b"abc", Word::ZERO);
        if o.status != Status::Success || o.output_len != 32 || &o.output[..3] != b"abc" {
            return fail("call-identity", &o);
        }

        step("call-sha256");
        b.len = 0;
        b.push1(32).push1(0).push1(0).push1(0).push1(0).push1(2).push1(0).op(0xf1);
        b.op(0x50).push1(0).op(0x51).ret_top();
        expect_word("call-sha256", &run_bc(m, &b, &[], Word::ZERO), &Word(SHA256_EMPTY))?;

        step("identity");
        let o = m.transact(&alice(), &precompile(4), Word::ZERO, b"abc", false);
        expect_bytes("identity", &o, b"abc")?;

        step("sha256");
        let o = m.transact(&alice(), &precompile(2), Word::ZERO, &[], false);
        expect_word("sha256", &o, &Word(SHA256_EMPTY))?;

        step("kzg");
        let o = m.transact(&alice(), &precompile(10), Word::ZERO, &[], false);
        expect_status("kzg", &o, Status::Revert)?;

        Ok(())
    }

    #[inline(never)]
    fn install_fixtures() {
        for fix in fixtures::all() {
            let proof = fixtures::fixture_proof(&fix.address).expect("proof");
            let mut buf = [0u8; MAX_PROOF];
            let n = proof.encode(&mut buf).expect("encode");
            upsert(fix.address, fix.code.as_ptr(), fix.code.len(), &buf[..n]);
        }
    }

    #[inline(never)]
    fn solidity(m: &mut Machine) -> Result<(), &'static str> {
        m.set_key(Some([0x42; 32]));
        m.set_mode(VerifyMode::Merkle, None);
        m.clear_code_cache();
        m.clear_slot_cache();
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
        m.clear_code_cache();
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
        let sealed = world().store.iter().any(|e| e.used && e.data[0] == 0x01 && e.len == 61);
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
        let blob = [0xFEu8, b'S', b'N', b'T', 0, 0, 0, 2];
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
        step("machine");
        if fixtures::fixture_root() != CODE_ROOT {
            return Err("root mismatch");
        }
        install_fixtures();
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
            (*core::ptr::addr_of_mut!(MACH)).write(mach);
        }
        let m = unsafe { (*core::ptr::addr_of_mut!(MACH)).assume_init_mut() };
        op_suite(m)?;
        solidity(m)?;
        Ok(())
    }

    #[entry]
    fn main() -> ! {
        unsafe {
            let mem = core::ptr::addr_of_mut!(HEAP_MEM);
            HEAP.init((*mem).as_mut_ptr() as usize, 64 * 1024);
        }
        let _ = hprintln!("evm firmware");
        match boot() {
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
        let name = STEP;
        let _ = hprintln!("HardFault {}", name);
        debug::exit(EXIT_FAILURE);
        loop {}
    }

    #[cortex_m_rt::exception]
    unsafe fn DefaultHandler(irq: i16) -> ! {
        let name = STEP;
        let _ = hprintln!("irq {} {}", irq, name);
        debug::exit(EXIT_FAILURE);
        loop {}
    }
}

#[cfg(not(target_arch = "arm"))]
fn main() {
    println!("evm-fw is the thumbv6m image; run scripts/qemu.sh");
}
