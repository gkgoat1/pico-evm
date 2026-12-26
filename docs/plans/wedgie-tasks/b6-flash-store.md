# B6 — Flash store

## Where this sits

Phase 2. Everything persistent on the Pico's QSPI flash: system/root records, app blobs and code, the KV for contract storage and saves. Rust provides the block primitives and the layout; the roots and serials it stores are written by the EVM's installer/registry (A1/A2). This replaces the in-RAM `World` (`crates/evm-fw/src/main.rs`: 16 code entries, 80 storage entries) the QEMU suite uses today.

## Read first

- `docs/sketches/hardware-coroutines.md` — the flash store after a link-time end symbol; `Flash::read` via the XIP DMA; async `erase`/`write` call `blocking_erase`/`blocking_write` from RAM and stall XIP for the whole operation.
- `crates/evm-rt/src/storage.rs` — the record format the EVM expects: `keccak("evm.slot.v1" ‖ addr ‖ slot)`; record `0x00 ‖ plaintext` (33 B) or `0x01 ‖ nonce ‖ ciphertext ‖ tag` (61 B, ChaCha20-Poly1305, nonce = first 12 bytes of the map key, AAD = addr+slot); `RECORD_PLAIN`, `RECORD_SEALED`.
- `crates/evm-rt/src/machine.rs` — `FetchFn` (0 = ok, 1 = empty, else fail), `StorageReadFn` (0 = ok, 1 = missing, else fail), `StorageWriteFn`, `seal_code_tail` (`evm.code.v1`), memory spill (`evm.mem.v1`, `page.rs`).
- wedgie `firmware/save.py` (atomic temp+rename, 32 KB floor, name rules), `firmware/job.py` (chunks hashed as they arrive, renamed on commit), `firmware/wedgie.py` (`free()`, `ls`, `sums`).
- `docs/plans/wedgie-firmware.md` §2.3 (roots, serials), §2.7 (headroom), A1 (roots), A2 (commit), D1 (yield).

## What to build

1. **Region.** A flash region starting at B1's link-time end symbol, 4-byte aligned, to the end of flash minus a small header. First two 4 KiB sectors: a superblock written alternately (layout version, generation, **system root + serial**, **app root + serial**, **dev root + developer-mode flag**, active app address, active style, free-space counters), so a torn write always leaves one good copy.
2. **Blob slots.** `[len u32][region u32][crc32 u32][name_len u8][name][bytes]` + tail magic; read checks CRC; write to a free slot then flip the superblock generation. Regions: `system` (unused if system contracts are embedded), `app:<mod>`, `asset:<mod>` (data/art blobs), `drive`. Delete marks dead; reclaim on pressure.
3. **KV (record log).** For EVM storage: key 32 bytes, `[key 32][len u8][value]` append-only with an in-RAM index (fixed array of `(key, offset)`; rebuild at boot by scanning). A write appends; a tombstone removes; compact at ~70% dead. The sealed record bytes are the EVM's `storage.rs` format, unchanged.
4. **Code store.** App contract bytes stored as blobs named by their CREATE2 content address (`code:<hex>`); the `FetchFn` reads the blob, hands the pointer/length to `set_code_source`, and passes the Merkle proof stored beside it (A1). A contract longer than `CODE_WINDOW` (4096) keeps its tail on flash (`seal_code_tail`) or the backing pointer is the XIP address directly — pick the one that does not copy twice, and say which.
5. **Atomic commit** used by A2: write tmp blobs → write proofs → write the new manifest/registry blob → write the new roots/serial → flip the superblock. A reset at any step leaves the previous set intact. The *policy* (who may commit, what the roots must be) is the EVM's; the *primitive* is here (`begin_txn`, `write_blob`, `commit`, `abort`).
6. **Primitives**: `flash_read(offset, len, ptr)`, `flash_write(offset, bytes)`, `flash_erase(sector)`, or a small block API the EVM cannot misuse. Erase/program run from RAM (ROM functions / `embassy-rp` blocking calls); reads use the XIP DMA path so a read can yield. First build: bounded synchronous writes (a few ms), documented, async-shaped API anyway.
7. **Wear + floor**: erase counts per sector in the superblock; never erase the only copy of the active roots; refuse a write leaving < 32 KB free (the wedgie's rule); `free()` for `hello`.
8. **Saves region**: the KV holds `keccak("wedgie.save.v1" ‖ mod ‖ name)` (A2's `saves` service) and the app-address storage records; `/saves` listings read the KV.

## Checks

- Host test with a RAM-backed flash simulator: write/read/delete/compact; a torn-write simulation at every commit step; a full-disk path; the boot index rebuild.
- QEMU: the interpreter suite uses the store instead of the in-image `World` and prints `ok`.
- On hardware (B1): install two blobs, reset, read back; a commit interrupted by pulling power leaves the prior set; the 32 KB floor triggers.

## Risks and notes

- An erase stalls XIP for tens of ms; it must not happen mid-frame — the store's write path is called from a task (D1's yield), never from a host callback inside `evm_exec`.
- The superblock is the trust anchor for what is installed; a corrupted superblock fails closed (boot to the no-software home), never boots an arbitrary blob.
- Keep the store `no_std` and separate (`crates/wedgie-store`), so `evm-rt` stays the EVM host it is.
- The roots/serials in the superblock are fixed-size arrays; the EVM reads and writes them through the store primitives, not by memory-mapping the flash.
