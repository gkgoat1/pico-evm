# Pinned EvmSpec patches

The `evm-ref` Lake package pins `evmts/guillotine-mini` at
`c2fed4b3061f6626e73ac26eeedcaf2fba8b286f`. Apply these patches after Lake has
fetched that dependency:

```sh
sh scripts/apply-evm-ref-patches.sh
```

Run the command from the repository root. The script is idempotent and refuses
to overwrite conflicting local edits.

1. `guillotine-mini-4.38.patch` supplies the Lean 4.38 axiom-expectation
   compatibility update.
2. `guillotine-mini-f1600.patch` adds the draft-EIP-8563 model fork, the pure
   Keccak-f[1600] permutation, opcode semantics, and executable vectors.

`HEGOTA` is only a model fork for the draft EIP-8563 gate; it is not a claim
that the fork or opcode has activated on Ethereum. The firmware remains
native and unconditional as decided in `docs/plans/lwe-jit-signing.md`.
