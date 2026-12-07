fn main() {
    let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    println!("cargo:rustc-link-search={manifest}");
    println!("cargo:rerun-if-changed=memory.x");

    let target = std::env::var("TARGET").unwrap();
    if !target.starts_with("thumb") {
        return;
    }

    let out = std::env::var("OUT_DIR").unwrap();
    for src in ["asm/arith.S", "asm/evm.S"] {
        let obj = format!("{out}/{}.o", src.replace('/', "_"));
        let status = std::process::Command::new("arm-none-eabi-gcc")
            .args(["-mcpu=cortex-m0plus", "-mthumb", "-c", src, "-o", &obj])
            .status()
            .expect("arm-none-eabi-gcc");
        if !status.success() {
            panic!("failed to assemble {src}");
        }
        println!("cargo:rustc-link-arg={obj}");
        println!("cargo:rerun-if-changed={src}");
    }
}
