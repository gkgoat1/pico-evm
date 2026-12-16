#!/bin/sh
# Check the comparison bridge against the model emitted by export-sail-rv32.sh.
set -eu
if [ "$#" -ne 1 ] || [ ! -f "$1/LeanRV32D.lean" ]; then
    echo "usage: $0 GENERATED_Lean_RV32D_DIRECTORY" >&2
    exit 2
fi
model=$(cd "$1" && pwd -P)
cd "$(dirname "$0")/../crates/mpc-ref/proofs/lean/mpc-ref"
toolchain=$(head -n 1 lean-toolchain)
(
    cd "$model"
    # Keep the project toolchain, rather than the generator's default.
    elan run "$toolchain" lake --keep-toolchain update Sail
    elan run "$toolchain" lake build LeanRV32D.Prelude
)
model_path=$(cd "$model" && elan run "$toolchain" lake env printenv LEAN_PATH)
lake build MpcRef.Verification.Rv32Compare
LEAN_PATH="$model_path" lake env lean MpcRef/Verification/SailCompare.lean
