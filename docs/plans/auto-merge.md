# Proof-only optimization auto-merge (pico-evm wiring)

The gate itself lives centrally in
`lean-models/scripts/auto-merge/` (`pr-gate.sh`, `auto-merge.sh`,
`self-test.sh`, README) so every repo in the org uses one implementation.

This repo supplies the two repo-specific pieces:

- `.auto-merge.conf` — the globs (`PROOF_GLOB`, `TARGET_GLOB`) and the metric
  command.
- `scripts/auto-merge-metric.sh` — the pico-evm metric: firmware text+data
  bytes of `evm-fw`, printed as one integer.

Run it:

```sh
# dry run against a candidate PR branch
sh ../lean-models/scripts/auto-merge/auto-merge.sh

# single check of a local branch
sh ../lean-models/scripts/auto-merge/pr-gate.sh --explain origin/feat/lean-proofs HEAD
```

The gate accepts a PR only if every changed file is a proof (`*.lean` under
`EvmRef/Verification` or `MpcRef/Verification`) or an optimization target
(`crates/evm-fw/asm/*.S`, `crates/evm-ref/src/lib.rs`), no `theorem`/`lemma`
statement disappears or changes, and `scripts/auto-merge-metric.sh` reports a
smaller number than at the merge base. Other metrics (gas, cycles) use the same mechanism with a different
`METRIC_CMD`.

Metrics are proven in `lean-models` (`LeanModels/Automation/Metrics.lean`):
`size` is a byte-length comparison, `gas`/`cycles` are execution-trace costs,
and *dependent* metrics are certified functions of other metrics
(`METRIC_DEPS` + `METRIC_WEIGHTS`). A metric may also be a *function of data*
(`METRIC_MODE="data"`, see `.auto-merge.conf.example` in `lean-models`): the
gate then requires every output to be the same or lower and at least
`METRIC_THRESHOLD` distinct inputs to be strictly lower — a natural fit for a
per-opcode gas table or a per-input code-size report.
