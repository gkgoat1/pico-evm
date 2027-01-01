#!/bin/sh
# Generate the pinned upstream RV32 Lean definitions in a fresh checkout.
set -eu
if [ "$#" -ne 1 ] || [ -e "$1" ]; then
    echo "usage: $0 NEW_CHECKOUT_DIRECTORY" >&2
    exit 2
fi
# Released Sail 0.20.3 cannot export the upstream Sdtrig tuple register.
compiler=37178decc4faaeff29caa886785746e5dadb8fe7
version=$(sail --version 2>/dev/null || true)
case "$version" in
    *"$compiler"*) ;;
    *) printf 'Build Sail commit %s and put its sail binary on PATH.\n' "$compiler" >&2; exit 1 ;;
esac
rev=06ee55efcf91e21cd74b0ee48f22d85bb35f037b
git clone --depth 1 --branch 2026-12-07-06ee55e https://github.com/riscv/sail-riscv.git "$1"
test "$(git -C "$1" rev-parse HEAD)" = "$rev"
cmake -S "$1" -B "$1/build" -DCMAKE_BUILD_TYPE=Release -DDOWNLOAD_CPP_DEPENDENCIES=OFF
root=$(cd "$1" && pwd -P)
# Use the upstream RV32 platform parameters, but only the instruction modules
# in M_insts's dependency closure (including base I). Keep the Lean flags
# aligned with the pinned upstream generated_lean_rv32d target.
(
    cd "$root/model"
    sail --strict-var --strict-bitvector --strict-exponentials --require-version 0.20.3 \
        --config "$root/build/config/rv32d_v256_e32.json" \
        --lean --memo-z3 --memo-z3-path "$root/build/model/sail_smt_cache" \
        --lean-output-dir "$root/build/model" --lean-force-output \
        --lean-non-beq-type instruction --lean-non-beq-type instr_info \
        --lean-non-beq-type HartState --lean-non-beq-type ExecutionResult --lean-non-beq-type Step \
        --lean-noncomputable \
        --lean-noncomputable-function encdec_forwards \
        --lean-noncomputable-function encdec_backwards \
        --lean-noncomputable-function encdec_forwards_matches \
        --lean-noncomputable-function encdec_backwards_matches \
        --lean-noncomputable-function encdec_compressed_forwards \
        --lean-noncomputable-function encdec_compressed_backwards \
        --lean-noncomputable-function encdec_compressed_forwards_matches \
        --lean-noncomputable-function encdec_compressed_backwards_matches \
        --lean-import-file ../handwritten_support/RiscvExtras.lean \
        -o Lean_RV32IM M_insts riscv.sail_project
)
printf '%s\n' "$root/build/model/Lean_RV32IM"
