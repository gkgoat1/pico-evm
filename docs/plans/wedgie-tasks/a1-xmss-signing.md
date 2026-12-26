# A1 — App signing: XMSS over WOTS+C

## Where this sits

Phase 4 (host-side development can start with P0). No elliptic-curve release keys. Two independent hash-based schemes: a **system** key signs the release list that names the system code root; an **apps** key signs the app list that names the app bundle root. Verification is a system contract (`xmss`) so it runs in the EVM under the system root and uses the SHA-256 precompile. The Merkle tree already in `crates/evm-rt/src/merkle.rs` is reused, with new leaf prefixes.

## Read first

- `crates/evm-rt/src/merkle.rs` — leaf `keccak(0x01 ‖ addr(20) ‖ len_be_u32 ‖ keccak(code))`, node `keccak(0x02 ‖ left ‖ right)`, odd node self-paired, proof `index_be_u32 ‖ n_be_u16 ‖ siblings`, `MAX_LEAVES 16`, `MAX_SIB 16`, `build`/`root_of`/`proof_of`/`verify`.
- **Address scheme (plan §2.2, decided):** a contract's address is its CREATE2 content address from the zero address with the zero salt: `keccak(0xff ‖ zero20 ‖ salt(32) ‖ keccak(init_code))[12..32]`; salt increments only for duplicate init code. `addr` in every leaf below, and the address the resolver keys by, is that value; `keccak(code)` in the leaf is the same hash the address is derived from (for a contract with a constructor the pinned hash is the runtime's and the address is the init code's).
- `crates/evm-rt/src/machine.rs` — `verify()` mode switch, `resolve()`, `Machine::new(..., root)`, the single `root: [u8; 32]` field; `crates/evm-fw/src/main.rs` — `CODE_ROOT` compiled in, checked at boot against `fixture_root()` (that check goes with the fixtures).
- RFC 8391 (XMSS): §3.1 WOTS+, §4.1 XMSS (L-tree, tree, auth path), §5.1 SHA-256 `F`/`PRF`/`H` with ADRS; NIST SP 800-208 for the parameter-set framing.
- **WOTS+C**: Hülsing, Kudinov, Ronen, Yogev, "SPHINCS+C", ePrint 2022/778, §WOTS+C: the constant-sum encoding replaces the checksum; the signer grinds a counter until the hash of `(s ‖ message)` maps to `len1` base-`w` digits summing to the fixed constant `S`. SHRINCS (ePrint 2024/1586) is a worked construction with the same block (a 2-byte counter, `S = 240` for 32 nibbles with `w=16`, i.e. "all mid-points") — check its arithmetic against ours.
- The threat model in the plan §6 and the invariants §3 (4: check ends before the yes is live; 5: `@serial` only goes up).

## Parameters (fix them in one module both sides share)

| Parameter | Value |
| --- | --- |
| hash | SHA-256; `F`, `PRF`, `H` per RFC 8391 §5.1 with ADRS (domain-separated by the 32-byte ADRS word) |
| `n` | 32 bytes |
| `w` | 16 → `len1 = 8n / log2(w) = 64` chains; **no `len2`** |
| `S` | 480 (`len1·(w−1)/2`); 2-byte counter ground into the hash |
| signature | `64 × 32` chain values + 2-byte counter (+ leaf index + auth path in the XMSS layer) |
| height `h` | 16 (65,536 leaves per key; auth path 16 × 32 = 512 B) |
| L-tree | public key of the WOTS+C leaf compressed to one 32-byte leaf (63 hashes) |

Verification cost is fixed: `64·15 − 480 = 480` chain steps (each a `F` call) plus the L-tree and the auth path, about 1,000 SHA-256 calls for every message. Write it down; a subplan may add a `sha256_batch` primitive later, but the contract calls precompile `0x02` per hash first.

## What to build

1. **Hash-based signature library** (a new workspace member, e.g. `crates/wedgie-xmss`, host + `no_std`): `wotsc_grind(digest, counter) -> digits[64]` (constant-sum check), `wotsc_sign`, `wotsc_verify`, `ltree`, `xmss_sign(root_key, leaf_index, msg)`, `xmss_verify(root_public_key, msg, sig) -> leaf_index`, and the ADRS/`F`/`PRF` construction. Host-tested against RFC 8391's SHA-256 parameter set (replacing only the WOTS+ leaf by WOTS+C).
2. **Host keygen** (E1): a height-16 tree is ~71 M hashes; minutes on a host, never on the device. `keygen -> (sk_seed, pub_seed, root_public_key)`; a signer state file with the next leaf index (never reuse; refuse to sign if the index was already used). "No key file exists" is the wedgie's P-256 rule — XMSS needs a generated key and a state file; document the ceremony: generate offline, keep the seed + index in an offline medium (two copies, one YubiKey-held passphrase), publish only the 32-byte public key into the firmware and the host tool.
3. **Two keys.** Two independent `(sk_seed, pub_seed, root)` triples: `SYSTEM_KEY` and `APPS_KEY`. The firmware compiles in both public keys; no path mixes them.
4. **The `xmss` system contract** (Solidity, checked, no `assembly`): `verify_system(list_bytes, sig)`, `verify_apps(list_bytes, sig)`, both returning the parsed root and serial (or reverting). It parses the signed text itself (two list formats, section 2.3 of the plan) and computes `sha256(list_bytes)` as the message digest. Also a pure `verify(key_id, digest, sig)` for the host check.
5. **Release lists v2** (`wedgie-release 2` for the system, `wedgie-apps 1` for apps) as in the plan §2.3; the signature is a separate binary field (not hex on one line — the JSON line carry limit is 6 KB; both lists are well under it, but the signature is 2.5 KB binary and should travel as its own framed field with the list text hashed on the host).
6. **Two roots, one tree each.**
   - system code root: the Merkle tree over system contracts (leaf `0x01` as today), embedded in the image and the `@root` of the system list;
   - app code root: the same leaf shape over the installed app contracts, stored in the superblock and named (indirectly) by the app list's `@root`;
   - app bundle root: outer leaf `keccak(0x03 ‖ app_addr(20) ‖ meta_hash ‖ file_root)`, inner file leaf `keccak(0x04 ‖ len_be ‖ keccak(name) ‖ keccak(bytes))`, node `0x02`.
   `Machine`'s single `root` becomes two (system and app), and `resolve()` picks by address (system content address → system root; anything else → app root; a dev install → the dev root). Add `set_root`/`set_roots`. The system set's content addresses are what the compile-time caller table (D1) is built from.
7. **Rollback.** `@serial` stored in the superblock (B6); with a Trust M present, also anchored in a counter (`COUNTERS[0]`) so a reflashed Pico does not reset it. Refuse before the question is drawn.
8. **Developer-mode installs.** No release list: the host sends the contracts, assets and the app's **manifest** (the one place grants live: contract content addresses + hashes, grants, any `dev` controls; the installer recomputes each address from the bytes and refuses a mismatch); a **dev tree/root** is built from them and stored; the installer shows the red developer screen (C1's `ask`, `scary`, green held 3 s) listing the manifest's grants (and any `dev` controls) read from the manifest; the registry records the app's manifest hash and grants and marks the set unsigned so the overlay (C1) draws the red border until a signed app set replaces it. A developer-mode app may ask for any grant, and its `dev` controls (root overwrite, style set, store access, settings) are consented to the same way; replacing the roots is permitted. Signing can be dropped later without changing this path (plan §2.2.1).

## Checks

- Host tests: `wotsc` constant-sum vs a reference vector; `xmss_verify(xmss_sign(msg))` for several leaves; a forged signature fails; a reused-index signer refuses; the list parsers; `@serial` equal/lower/higher; a tampered root; the two-key separation (a system signature never verifies as an apps signature).
- QEMU/board: the `xmss` contract verifies a host-produced system list and an apps list; a tampered list reverts; the check runs while the question is up and the yes is not live until it ends.
- Timing measured on hardware: SHA-256 precompile cost, XMSS verify wall time (report the number; if it is over ~2 s, consider a `sha256` batch primitive in D1).

## Risks and notes

- **XMSS is stateful.** The device cannot enforce the signer's leaf counting; the signer's state file and backups are part of the release process, and the plan's threat model says so. `@serial` is the device's own anti-replay.
- **WOTS+C grinding** is expected ~92 hashes for a 2-byte counter at `S = 480` (probability that a random 64-nibble vector sums to 480 is about C(64·15)/… — compute it; a 2-byte counter gives plenty of tries). Put the failure path in the signer (re-grind with a new `s`); the verifier does not grind.
- The SHA-256 precompile `0x02` is the existing Rust implementation (`crates/evm-rt/src/precompiles.rs`). Each hash is a separate native call from the contract; measure before optimising.
- Keep the two list formats and the two roots in one place (the `xmss` contract + the host builder share constants).
