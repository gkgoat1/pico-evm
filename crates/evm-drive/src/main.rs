//! Host side of the production harness.
//!
//! Each spec is one firmware boot. This process writes that spec and the
//! fixture bytes it names into `/tmp/evm-job`, then runs the thin image. The
//! image installs only those bytes, through the fetch callback. Merkle proofs
//! are written beside the blobs so the image can check them against `ROOT.bin`
//! without carrying the suite.

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use evm_rt::fixtures::{self, tagged};
use evm_rt::spec::{self, Load};

fn main() {
    let mut args = env::args().skip(1);
    let spec_path = args.next().unwrap_or_else(|| "tests/specs/counter.spec".to_string());
    let kernel = args.next().unwrap_or_else(|| {
        "target/thumbv6m-none-eabi/release/evm-fw".to_string()
    });
    if let Err(err) = drive(&spec_path, &kernel) {
        eprintln!("drive: {err}");
        std::process::exit(1);
    }
}

fn drive(spec_path: &str, kernel: &str) -> Result<(), String> {
    let text = fs::read_to_string(spec_path).map_err(|e| format!("read spec: {e}"))?;
    let spec = spec::parse(&text).map_err(|_| "parse spec".to_string())?;
    let job = PathBuf::from("/tmp/evm-job");
    fs::create_dir_all(&job).map_err(|e| format!("job dir: {e}"))?;
    for entry in fs::read_dir(&job).map_err(|e| format!("job list: {e}"))? {
        let entry = entry.map_err(|e| format!("job entry: {e}"))?;
        fs::remove_file(entry.path()).ok();
    }
    fs::write(job.join("spec.txt"), &text).map_err(|e| format!("spec.txt: {e}"))?;
    for load in spec.loads() {
        if let Load::File { tag, name } = load {
            let bin = fs::read(format!("fixtures/{name}")).map_err(|e| format!("{name}: {e}"))?;
            fs::write(job.join(name), &bin).map_err(|e| format!("write {name}: {e}"))?;
            let addr = tagged(tag);
            let proof = fixtures::fixture_proof(&addr).ok_or_else(|| format!("proof {name}"))?;
            let mut buf = [0u8; 1024];
            let n = proof.encode(&mut buf).ok_or_else(|| format!("encode {name}"))?;
            fs::write(job.join(format!("{name}.proof")), &buf[..n])
                .map_err(|e| format!("proof write: {e}"))?;
        }
    }
    if !PathBuf::from(kernel).is_file() {
        return Err(format!("kernel missing: {kernel}"));
    }
    let out = Command::new("timeout")
        .args([
            "60",
            "qemu-system-arm",
            "-cpu",
            "cortex-m3",
            "-machine",
            "mps2-an385",
            "-nographic",
            "-semihosting-config",
            "enable=on,target=native",
            "-kernel",
            kernel,
        ])
        .output()
        .map_err(|e| format!("qemu: {e}"))?;
    let text = String::from_utf8_lossy(&out.stdout);
    let err = String::from_utf8_lossy(&out.stderr);
    if !text.lines().any(|l| l.trim() == "ok") && !err.lines().any(|l| l.trim() == "ok") {
        return Err(format!(
            "spec {} status {:?}\n{text}{err}",
            spec.name,
            out.status.code()
        ));
    }
    println!("ok {}", spec.name);
    Ok(())
}
