//! Compiled Solidity fixtures and the sentinel native, as the external code oracle.
//!
//! The machine is given only [`CODE_ROOT`] once `fixtures/ROOT.bin` exists.
//! [`fixture_root`] recomputes that root from these bytes so a test can prove
//! the constant was not edited to match a different tree.

use crate::merkle::{self, Proof};

pub struct Fix {
    pub name: &'static str,
    pub address: [u8; 20],
    pub code: &'static [u8],
}

pub fn tagged(tag: u8) -> [u8; 20] {
    let mut a = [0u8; 20];
    a[0] = 0xE1;
    a[1] = 0x7C;
    a[19] = tag;
    a
}

/// Native id 1: add the two 32-byte words in calldata.
pub const SENTINEL_ADD: [u8; 8] = [0xFE, b'S', b'N', b'T', 0x00, 0x00, 0x00, 0x01];

pub fn all() -> [Fix; 10] {
    [
        Fix { name: "Counter", address: tagged(1), code: include_bytes!("../../../fixtures/Counter.bin") },
        Fix { name: "Echo", address: tagged(2), code: include_bytes!("../../../fixtures/Echo.bin") },
        Fix { name: "Forwarder", address: tagged(3), code: include_bytes!("../../../fixtures/Forwarder.bin") },
        Fix { name: "Vault", address: tagged(4), code: include_bytes!("../../../fixtures/Vault.bin") },
        Fix { name: "Delegator", address: tagged(5), code: include_bytes!("../../../fixtures/Delegator.bin") },
        Fix { name: "Guard", address: tagged(6), code: include_bytes!("../../../fixtures/Guard.bin") },
        Fix { name: "Probe", address: tagged(7), code: include_bytes!("../../../fixtures/Probe.bin") },
        Fix { name: "Tip", address: tagged(8), code: include_bytes!("../../../fixtures/Tip.bin") },
        Fix { name: "Math", address: tagged(9), code: include_bytes!("../../../fixtures/Math.bin") },
        Fix { name: "Sentinel", address: tagged(10), code: &SENTINEL_ADD },
    ]
}

fn items() -> [([u8; 20], &'static [u8]); 10] {
    let f = all();
    [
        (f[0].address, f[0].code),
        (f[1].address, f[1].code),
        (f[2].address, f[2].code),
        (f[3].address, f[3].code),
        (f[4].address, f[4].code),
        (f[5].address, f[5].code),
        (f[6].address, f[6].code),
        (f[7].address, f[7].code),
        (f[8].address, f[8].code),
        (f[9].address, f[9].code),
    ]
}

pub fn fixture_root() -> [u8; 32] {
    merkle::build(&items()).0
}

pub fn fixture_proof(addr: &[u8; 20]) -> Option<Proof> {
    let owned = items();
    let (_root, proofs) = merkle::build(&owned);
    for i in 0..owned.len() {
        if owned[i].0 == *addr {
            return Some(proofs[i]);
        }
    }
    None
}
