# Conventions for agents working in this repository

## Contracts are content-addressed

A contract's address is derived from its code, not from a name or a nonce. The scheme is a `CREATE2` from the zero address with the zero salt:

```text
addr = keccak(0xff ‖ 0x00…00 (20 bytes) ‖ salt (32 bytes) ‖ keccak(init_code))[12..32]
```

- The default salt is all zeros. A second deploy of the same init code takes the next salt (`1`, `2`, …) — the salt exists for duplicates, never to reuse an address for different code.
- The same scheme applies to every contract this repository deploys or verifies: system contracts, apps, helpers, styles, precompiles do not need it. A Merkle leaf's `addr` field and any registry key are the content address.
- `keccak(code)` in a Merkle leaf is the hash the address is derived from. For a contract with a constructor the pinned hash is the runtime's and the address is the init code's — one implementation of the derivation (`create2_addr(init_code, salt)`) is shared by the builder, the installer, the registry and the tests.
- A device that receives contract bytes recomputes the address and refuses a mismatch with the manifest or the proof.

## Cargo `patch` entries

Always check the parent directories for `.cargo/config.toml`. Never override a patch in a repo if there already is a parent config (and migrate patches to parent configs if you find one in-repo), and NEVER check Git checkouts for a repo `patch`ed in — ALWAYS check sibling directories for pre-publish state that may be relied upon.

## SWC identifier hygiene

Never flatten an swc `Id`/`Ident` (`(Atom, SyntaxContext)`) to a `String` for map keys, set membership, or equality comparisons: the `SyntaxContext` is what distinguishes distinct bindings that share text, and flattening it can silently conflate them. Key compile-time bookkeeping by `Ident` and compare with `Ident` equality. `String` is correct only for genuinely textual domains that have no hygiene — JS property names, export names, module paths, and similar.

## Linux coverage on this macOS host

When this macOS computer needs Linux coverage, use the Homebrew `qemu` package. Treat a missing Homebrew QEMU binary, guest image, or required emulated-kernel feature as a fail-closed test-environment prerequisite; report it rather than substituting host behavior or claiming Linux coverage.

Use QEMU only with explicit, generated arguments, ephemeral per-test disk/runtime paths, loopback or user-mode networking as needed for the test, and a bounded test timeout. Preserve guest logs/artifacts needed to diagnose failures without collecting credentials.

## Lima VMs vs Colima on this macOS host

The internal disk is nearly full. Prefer **Colima containers and sandboxes** (Colima's `default` VM) for Linux work. Create a new Lima VM only when a task needs a full VM that Colima cannot host (e.g. an x86_64 guest, nested virtualization, or a custom kernel), and reuse the existing Limas — `default`, plus `arci-arm64` and `arci-x64`, whose disk images live on the external `/Volumes/Large Files/lima` volume. Colima `default` runs 16 cores / 48 GiB.

This is about Lima VM *count* only: it says nothing about how many containers or sandboxes you run inside Colima's `default`.

## Disk

Don't search `/`, search, at most, subdirectories of ~ (~/Code, ~/Code-local, ~/gx). This prevents hangs that may occur in VFSs in macOS and prevents permission prompts for unnecessary permissions (TCC).

## Commit style

Use `[AI]`-prefixed commit messages by default, unless the repo's own conventions clearly override this.

## Plan artifacts

The wedgie plan lives in `docs/plans/wedgie-firmware.md` with per-task briefs in `docs/plans/wedgie-tasks/`. Its base is `main` at `a387708` (not the Lean proof branch). Where the plan disagrees with `docs/plans/state-machine-and-mpc.md`, that plan still wins for the EVM and MPC engine.
