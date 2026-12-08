//! Binary Merkle tree over contract bytecode.
//!
//! Leaf:  keccak(0x01 || address || code_len_be || keccak(code))
//! Node:  keccak(0x02 || left || right)
//! An odd node is paired with itself. The proof encodes the leaf index and
//! the sibling hashes from the leaf up to the root.

use crate::keccak::keccak;
use crate::limits::{MAX_LEAVES, MAX_SIB};

#[derive(Clone, Copy)]
pub struct Proof {
    pub index: u32,
    pub siblings: [[u8; 32]; MAX_SIB],
    pub n: usize,
}

impl Proof {
    pub fn encode(&self, out: &mut [u8]) -> Option<usize> {
        let need = 6 + self.n * 32;
        if out.len() < need || self.n > MAX_SIB {
            return None;
        }
        out[0..4].copy_from_slice(&self.index.to_be_bytes());
        out[4..6].copy_from_slice(&(self.n as u16).to_be_bytes());
        for i in 0..self.n {
            let at = 6 + i * 32;
            out[at..at + 32].copy_from_slice(&self.siblings[i]);
        }
        Some(need)
    }
}

pub fn leaf_hash(address: &[u8; 20], code: &[u8]) -> [u8; 32] {
    let mut pre = [0u8; 57];
    pre[0] = 0x01;
    pre[1..21].copy_from_slice(address);
    pre[21..25].copy_from_slice(&(code.len() as u32).to_be_bytes());
    pre[25..57].copy_from_slice(&keccak(code));
    keccak(&pre)
}

fn node_hash(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut pre = [0u8; 65];
    pre[0] = 0x02;
    pre[1..33].copy_from_slice(left);
    pre[33..65].copy_from_slice(right);
    keccak(&pre)
}

pub fn empty_root() -> [u8; 32] {
    keccak(&[0x00])
}

const PROOF_ZERO: Proof = Proof {
    index: 0,
    siblings: [[0; 32]; MAX_SIB],
    n: 0,
};

struct TreeWork {
    order: [usize; MAX_LEAVES],
    levels: [[[u8; 32]; MAX_LEAVES]; 5],
    widths: [usize; 5],
    proofs: [Proof; MAX_LEAVES],
}

impl TreeWork {
    const EMPTY: Self = Self {
        order: [0; MAX_LEAVES],
        levels: [[[0; 32]; MAX_LEAVES]; 5],
        widths: [0; 5],
        proofs: [PROOF_ZERO; MAX_LEAVES],
    };
}

/// Build a tree from `(address, code)` pairs. Items are sorted by address.
/// `proofs[i]` corresponds to `order[i]` in the sorted list, not the input order.
/// Returns `(root, proofs_in_input_order)`.
///
/// On the device the workspace is static. The level table and the proof array
/// together are larger than the stack that is left under the spec runner.
pub fn build(items: &[([u8; 20], &[u8])]) -> ([u8; 32], [Proof; MAX_LEAVES]) {
    let mut work = TreeWork::EMPTY;
    let root = fill(&mut work, items);
    (root, work.proofs)
}

/// Root only. On the device the workspace is static, so a caller deep in the
/// spec runner does not also reserve the level table.
pub fn root_of(items: &[([u8; 20], &[u8])]) -> [u8; 32] {
    with_work(|work| fill(work, items))
}

/// One leaf's proof. Same static workspace as [`root_of`] on the device.
pub fn proof_of(items: &[([u8; 20], &[u8])], addr: &[u8; 20]) -> Option<Proof> {
    with_work(|work| {
        let _ = fill(work, items);
        let n = core::cmp::min(items.len(), MAX_LEAVES);
        for i in 0..n {
            if items[i].0 == *addr {
                return Some(work.proofs[i]);
            }
        }
        None
    })
}

fn with_work<R>(f: impl FnOnce(&mut TreeWork) -> R) -> R {
    #[cfg(target_arch = "arm")]
    unsafe {
        static mut WORK: TreeWork = TreeWork::EMPTY;
        f(&mut *core::ptr::addr_of_mut!(WORK))
    }
    #[cfg(not(target_arch = "arm"))]
    {
        let mut work = TreeWork::EMPTY;
        f(&mut work)
    }
}

fn fill(work: &mut TreeWork, items: &[([u8; 20], &[u8])]) -> [u8; 32] {
    let n = core::cmp::min(items.len(), MAX_LEAVES);
    for i in 0..n {
        work.order[i] = i;
    }
    work.order[..n].sort_by(|&a, &b| items[a].0.cmp(&items[b].0));
    for level in work.levels.iter_mut() {
        for row in level.iter_mut() {
            *row = [0; 32];
        }
    }
    work.widths = [0; 5];
    for proof in work.proofs.iter_mut() {
        *proof = PROOF_ZERO;
    }
    work.widths[0] = n;
    for i in 0..n {
        let (addr, code) = items[work.order[i]];
        work.levels[0][i] = leaf_hash(&addr, code);
    }
    if n == 0 {
        return empty_root();
    }

    let mut depth = 0;
    while work.widths[depth] > 1 {
        let w = work.widths[depth];
        let mut nw = 0;
        let mut i = 0;
        while i < w {
            let left = work.levels[depth][i];
            let right = if i + 1 < w { work.levels[depth][i + 1] } else { left };
            work.levels[depth + 1][nw] = node_hash(&left, &right);
            nw += 1;
            i += 2;
        }
        depth += 1;
        work.widths[depth] = nw;
    }
    let root = work.levels[depth][0];

    for leaf_i in 0..n {
        let mut idx = leaf_i;
        let mut sib_n = 0;
        for d in 0..depth {
            let w = work.widths[d];
            let sib = if idx % 2 == 0 {
                if idx + 1 < w {
                    work.levels[d][idx + 1]
                } else {
                    work.levels[d][idx]
                }
            } else {
                work.levels[d][idx - 1]
            };
            let at = work.order[leaf_i];
            work.proofs[at].siblings[sib_n] = sib;
            sib_n += 1;
            idx /= 2;
        }
        let at = work.order[leaf_i];
        work.proofs[at].index = leaf_i as u32;
        work.proofs[at].n = sib_n;
    }
    root
}

pub fn verify(root: &[u8; 32], address: &[u8; 20], code: &[u8], proof: &[u8]) -> bool {
    if proof.len() < 6 {
        return false;
    }
    let index = u32::from_be_bytes(proof[0..4].try_into().unwrap());
    let n = u16::from_be_bytes(proof[4..6].try_into().unwrap()) as usize;
    if n > MAX_SIB || proof.len() < 6 + n * 32 {
        return false;
    }
    let mut h = leaf_hash(address, code);
    let mut idx = index;
    for i in 0..n {
        let at = 6 + i * 32;
        let mut sib = [0u8; 32];
        sib.copy_from_slice(&proof[at..at + 32]);
        h = if idx & 1 == 0 {
            node_hash(&h, &sib)
        } else {
            node_hash(&sib, &h)
        };
        idx >>= 1;
    }
    idx == 0 && h == *root
}
