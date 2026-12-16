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
cmake --build "$1/build" --target generated_lean_rv32d
printf '%s\n' "$1/build/model/Lean_RV32D"
