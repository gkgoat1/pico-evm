use std::path::PathBuf;

fn main() {
    let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    println!("cargo:rustc-link-search={manifest}");
    println!("cargo:rerun-if-changed=memory.x");

    let target = std::env::var("TARGET").unwrap();
    if !target.starts_with("thumb") {
        return;
    }

    let out = std::env::var("OUT_DIR").unwrap();
    if std::env::var_os("CARGO_FEATURE_LWE_M4").is_some() {
        let image = lwe_jit::generate(&lwe_core::mldsa44::PARAMS).expect("generate LWE PIC");
        let bytes = image.encode();
        let pin = evm_rt::keccak::keccak(&bytes);
        std::fs::write(out.clone() + "/lwe_m4.bin", &bytes).unwrap();
        let ntt = image
            .entries
            .iter()
            .find(|entry| entry.op == lwe_core::Op::Ntt.id())
            .expect("NTT entry");
        let intt = image
            .entries
            .iter()
            .find(|entry| entry.op == lwe_core::Op::Intt.id())
            .expect("INTT entry");
        let mut meta = format!(
            "pub const LWE_M4_IMAGE: &[u8] = include_bytes!(\"lwe_m4.bin\");\n\
             pub const LWE_M4_PIN: [u8; 32] = {:?};\n\
             pub const LWE_M4_NTT_OFF: usize = {};\n\
             pub const LWE_M4_NTT_LEN: usize = {};\n\
             pub const LWE_M4_INTT_OFF: usize = {};\n\
             pub const LWE_M4_INTT_LEN: usize = {};\n",
            pin,
            ntt.off,
            ntt.flags as usize * 2,
            intt.off,
            intt.flags as usize * 2
        );
        meta.push_str(&format!(
            "pub const LWE_M4_IMAGE_LEN: usize = {};\n",
            bytes.len()
        ));
        std::fs::write(out.clone() + "/lwe_m4.rs", meta).unwrap();
        println!("cargo:rerun-if-changed=../lwe-jit/asm/ntt.S");
        println!("cargo:rerun-if-changed=../lwe-jit/asm/intt.S");
        println!("cargo:rerun-if-changed=../lwe-jit/asm/mont.S");
        println!("cargo:rerun-if-changed=../lwe-jit/asm/pointwise.S");
        println!("cargo:rerun-if-changed=../lwe-jit/asm/pointwise_acc.S");
        println!("cargo:rerun-if-changed=../lwe-jit/asm/matvec.S");
        println!("cargo:rerun-if-changed=../lwe-jit/asm/power2round.S");
        println!("cargo:rerun-if-changed=../lwe-jit/asm/decompose.S");
        println!("cargo:rerun-if-changed=../lwe-jit/asm/highbits.S");
        println!("cargo:rerun-if-changed=../lwe-jit/asm/lowbits.S");
        println!("cargo:rerun-if-changed=../lwe-jit/asm/makehint.S");
        println!("cargo:rerun-if-changed=../lwe-jit/asm/usehint.S");
        println!("cargo:rerun-if-changed=../lwe-jit/asm/lincomb.S");
        println!("cargo:rerun-if-changed=../lwe-jit/asm/reduce.S");
        println!("cargo:rerun-if-changed=../lwe-jit/asm/pack.S");
        println!("cargo:rerun-if-changed=../lwe-jit/src/lib.rs");
    }
    let evm = std::fs::read_to_string("asm/evm.S").expect("evm.S");
    let ops = opcode_names(&evm);
    let (aot_asm, rust) = aot_images(&ops);
    let combined = format!(
        "{evm}\n.section .rodata\n{thr}\n{aot}\n",
        thr = thr_table(&ops),
        aot = aot_asm
    );
    let src_path = out.clone() + "/evm_all.S";
    std::fs::write(&src_path, combined).unwrap();
    std::fs::write(out.clone() + "/aot_table.rs", rust).unwrap();
    println!("cargo:rerun-if-changed=asm/evm.S");

    for src in ["asm/arith.S", src_path.as_str()] {
        let name = PathBuf::from(src)
            .file_name()
            .unwrap()
            .to_string_lossy()
            .replace('/', "_");
        let obj = format!("{out}/{name}.o");
        let status = std::process::Command::new("arm-none-eabi-gcc")
            .args(["-mcpu=cortex-m0plus", "-mthumb", "-c", src, "-o", &obj])
            .status()
            .expect("arm-none-eabi-gcc");
        if !status.success() {
            panic!("failed to assemble {src}");
        }
        println!("cargo:rustc-link-arg={obj}");
        if src.starts_with("asm/") {
            println!("cargo:rerun-if-changed={src}");
        }
    }
}

fn opcode_names(src: &str) -> Vec<String> {
    let start = src.find("evm_op_table:").expect("opcode table");
    let mut names = Vec::new();
    for line in src[start..].lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix(".word ") {
            let name = rest.trim().trim_end_matches("+1").trim();
            names.push(name.to_string());
            if names.len() == 256 {
                break;
            }
        }
    }
    assert_eq!(names.len(), 256, "opcode table is not 256 entries");
    names
}

fn thr_name(name: &str) -> String {
    match name {
        "op_push" | "op_dup" | "op_swap" | "op_log" | "op_pc" => format!("{name}_t"),
        other => other.to_string(),
    }
}

fn thr_table(ops: &[String]) -> String {
    let mut out = String::from(
        ".syntax unified\n.cpu cortex-m0plus\n.thumb\n.align 2\n.global evm_thr_table\nevm_thr_table:\n",
    );
    for name in ops {
        out.push_str(&format!("    .word {}+1\n", thr_name(name)));
    }
    out
}

fn aot_images(ops: &[String]) -> (String, String) {
    let root = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    let repo = root.join("../..");
    let mut blobs: Vec<(String, Vec<u8>)> = Vec::new();
    let fix = repo.join("fixtures");
    println!("cargo:rerun-if-changed={}", fix.display());
    if let Ok(dir) = std::fs::read_dir(&fix) {
        let mut paths: Vec<_> = dir.flatten().map(|e| e.path()).collect();
        paths.sort();
        for path in paths {
            if path.extension().and_then(|e| e.to_str()) != Some("bin") {
                continue;
            }
            let name = path.file_name().unwrap().to_string_lossy().to_string();
            if name == "ROOT.bin" {
                continue;
            }
            let bytes = std::fs::read(&path).unwrap();
            if evm_rt::thread::is_sentinel(&bytes) || bytes.is_empty() {
                continue;
            }
            blobs.push((name, bytes));
        }
    }
    let mut asm = String::from(".syntax unified\n.cpu cortex-m0plus\n.thumb\n.section .rodata\n");
    let mut rust = String::from("extern \"C\" {\n");
    let mut arms = String::new();
    for (i, (name, code)) in blobs.iter().enumerate() {
        let mut insns = vec![evm_rt::thread::Insn { pc: 0, op: 0 }; code.len()];
        let n = evm_rt::thread::walk(code, &mut insns);
        if n == 0 {
            continue;
        }
        let hash = evm_rt::keccak::keccak(code);
        asm.push_str(&format!(
            ".align 2\n.global aot_stream_{i}\naot_stream_{i}:\n"
        ));
        for insn in insns.iter().take(n) {
            let handler = thr_name(&ops[insn.op as usize]);
            asm.push_str(&format!("    .word {handler}+1\n"));
        }
        asm.push_str(&format!(".align 2\n.global aot_map_{i}\naot_map_{i}:\n"));
        let mut at = 0usize;
        for (idx, insn) in insns.iter().take(n).enumerate() {
            let pc = insn.pc as usize;
            while at < pc {
                asm.push_str("    .word 0\n");
                at += 1;
            }
            asm.push_str(&format!("    .word aot_stream_{i} + {}\n", idx * 4));
            at += 1;
        }
        while at < code.len() {
            asm.push_str("    .word 0\n");
            at += 1;
        }
        asm.push_str(&format!(
            ".align 2\n.global aot_hash_{i}\naot_hash_{i}:\n    .byte "
        ));
        for (b, byte) in hash.iter().enumerate() {
            if b > 0 {
                asm.push_str(", ");
            }
            asm.push_str(&format!("0x{byte:02x}"));
        }
        asm.push('\n');
        rust.push_str(&format!(
            "    static aot_stream_{i}: u32;\n    static aot_map_{i}: u32;\n    static aot_hash_{i}: [u8; 32];\n"
        ));
        arms.push_str(&format!(
            "        if hash == unsafe {{ &*core::ptr::addr_of!(aot_hash_{i}) }} {{\n            return Some((core::ptr::addr_of!(aot_stream_{i}), core::ptr::addr_of!(aot_map_{i})));\n        }}\n"
        ));
        println!("cargo:rerun-if-changed=../../fixtures/{name}");
        let _ = name;
    }
    rust.push_str("}\n");
    rust.push_str("pub fn lookup(hash: &[u8; 32]) -> Option<(*const u32, *const u32)> {\n");
    rust.push_str("    unsafe {\n");
    rust.push_str(&arms);
    rust.push_str("        None\n    }\n}\n");
    let _ = blobs.len();
    (asm, rust)
}
