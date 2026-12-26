# A2 — Install protocol, jobs, registry, saves

## Where this sits

Phase 5. A1 gives the signed lists, the two roots and the verify contract; B6 gives the store with an atomic commit. This brief is the **protocol**: the new `wedgie-usb 2` job conversation, the `installer` and `registry` system contracts, the developer-mode path, and the `saves` service. It is a new protocol, not the MicroPython core's `job.py` (no Python, no files on a filesystem in the old shape) — keep the wedgie's *rules* and answer shapes where they still mean something.

## Read first

- wedgie `firmware/job.py` (the rules: one signed list per job, a job does one thing, the write list cannot omit required files, core files and saves protected, name validation, the question drawn over the app, a no restarts), `firmware/slot.py::_handle` (the sealed matrix: a question is up → `busy`; locked → only `/saves` and the log; `_saving` sizes), `firmware/save.py` (temp+rename, 32 KB floor, name rules), `docs/APPS.md` (app list, version = commit).
- `docs/plans/wedgie-firmware.md` §2.2 (registry, installer), §2.3 (lists), §2.8 (apps have no files-as-data except blobs/art), §3 invariants 4, 5, 7.
- A1's `xmss` contract and root functions; B6's region/commit API; B5's line framing; C1's `ui.ask`.
- The new protocol sketch in §2.6 of the plan: `hello`, `ping`, `chip`, `ls`, `get`, `rm`, `shot`, `press`, `reboot`, `install`, `install-dev`, `uninstall`, `sums` — `open`, `run`, `net`, `tcp` are gone or deferred.

## What to build

1. **`wedgie-usb 2` request set** (the transport is B5; parsing the request object and the protocol state are EVM — this brief writes the `installer` system contract's state machine; if a request needs bytes the EVM cannot hold, the primitive moves them and the contract decides).
2. **`installer` contract**: `begin(app_list_bytes, sig)` → verify (A1) → **open each app's manifest** (the manifest is in the app's bundle tree; parse contract hashes + grants + any `dev` controls) → show the question naming those grants (`ui.ask` with the `sig` callback so the check mark shows and the yes is not live until it ends; the grants come from the manifest, never from the host's label) → `chunk(app_addr, data)` (the contracts/assets/manifest, in framed pieces; `app_addr` is the app's CREATE2 content address) → `commit()`. Commit: write the files/blobs to B6's tmp slots, check the bundle proofs, the manifest hash, the code-root proof, that **every code address is the CREATE2 content address of its bytes** and its hash matches the manifest, update the `registry` (manifest hash, contract hashes, grants, app root, serial), flip the superblock. On any failure, revert the registry and leave the store at the old set. One job at a time; another while a question is up answers `busy`.
3. **`registry` contract**: names → content addresses (system contracts, app contracts); per app — the manifest hash, `mod`, contract addresses + hashes (from the manifest, addresses recomputed from bytes), entry selector, name, style request, grants (the manifest's list: `chipuse`, `usb`, `net:*`, `style.set`, the capability mask), any `dev` controls, unsigned flag, version; global — `app_root`, `serial`, active style, settings. Only the installer (a system address) writes it. The app-facing lookups (`grants_of(addr)`, `code_of(addr)`) are read-only. The device **opens the manifest and parses the grants**; the registry is a cache so a question does not re-read it every call — the manifest is the source.
4. **Developer mode**: `begin_dev(contracts, assets, manifest)` → parse the manifest's grants and `dev` controls → show the red developer screen listing them (green held 3 s) → build and store the app's dev tree/root → registry records the manifest hash, grants, `dev` controls and unsigned flag → the red border is on until a signed app set replaces it. A developer-mode app may ask for **any** grant and for the `dev` controls (replacing the app root, setting the style, reading the store, settings) — the same manifest-and-question path as a release app, and consent is the whole gate. A computer cannot clear the marker; a developer-mode app can technically overwrite the roots, per the plan §2.2.1.
5. **Uninstall/replace**: one app off, saves kept; replace = new files + new manifest + new roots in one commit.
6. **`saves` service**: the app's named saves map to `keccak("wedgie.save.v1" ‖ mod ‖ name)` in the store's KV; `save.names()` a small index record; `ls /saves` for the host; `get`/`rm` while locked only under `/saves` plus the log; deleting asks on the screen; the 32 KB free floor returns an error the app can render, never truncates. Contract storage at the app's own address is also allowed (the EVM's own `SSTORE`) — the `saves` service is the stable named layer on top.
7. **The sealed matrix** (with B5): while locked, `shot`/`press` error ("locked: needs a yes on its screen"), `get`/`rm` only inside `/saves` and the log; `sums` hashes only top-level software, never a save, unless open (open = the app's own temporary question only, there is no REPL now — decide whether anything is "open" beyond a question; propose: nothing).
8. **Host-facing answers**: keep `hello` useful (`fw`, `uid`, `board`, `chip`, `running`, `ram`, `free`, `slot: 1`, `jobs: 3`, `bin: 4096`), drop `sealed`/`open` if nothing is open, add `roots` summary if the host should see it (do not leak proofs).

## Checks

- Host test with the store simulator: a full signed install of two apps; a replace; an uninstall; every error path (bad signature, bad proof, omitted required file, wrong serial, idle timeout, a second job while a question is up); a torn commit leaves the old set.
- QEMU with B5/E1: `wedgie.py install` (the new CLI) installs a signed app; `install-dev` shows the red developer screen with the manifest's grants; the border shows; a signed install clears it; `ls /saves`, `get`, `rm` respect the sealed matrix.
- The question's check mark / warning sign behaves as in C1's tests; yes not live until the check ends.

## Risks and notes

- The old protocol's app-list-in-pieces (`@apps`) is not needed: the app list v1 is ~1 KB, well inside the 6 KB line; the signature is 2.5 KB and travels as its own framed field. State this in the protocol doc.
- The manifest is the single source of grants for both paths; release and developer mode differ only in whether XMSS covers it, and that difference is why signing can be dropped later without a redesign.
- No `net`/`tcp` here (deferred decision, plan §7 #10).
- Saves are not secrets (unchanged rule).
- The app's own code storage is the app root's tree; the installer must refuse a file or a blob whose name collides with a firmware blob name, and names follow the wedgie's `_plain` rule.
