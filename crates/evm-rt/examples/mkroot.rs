fn main() {
    let root = evm_rt::fixtures::fixture_root();
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../fixtures/ROOT.bin");
    std::fs::write(path, root).unwrap();
    println!("wrote {path}");
}
