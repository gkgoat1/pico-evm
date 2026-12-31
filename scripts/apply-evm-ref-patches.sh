#!/bin/sh
# Apply the pinned EvmSpec compatibility and F1600 model patches idempotently.
set -eu

root=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd)
pkg="$root/crates/evm-ref/proofs/lean/evm-ref/.lake/packages/evm-lean-spec"

if [ ! -d "$pkg/.git" ]; then
    echo "EvmSpec dependency is missing; fetch it with lake before applying patches" >&2
    exit 1
fi

apply() {
    patch=$1
    if git -C "$pkg" apply --check "$patch" 2>/dev/null; then
        git -C "$pkg" apply "$patch"
        echo "applied $(basename "$patch")"
    elif git -C "$pkg" apply --reverse --check "$patch" 2>/dev/null; then
        echo "already applied $(basename "$patch")"
    else
        echo "$patch does not apply cleanly; preserving local EvmSpec edits" >&2
        exit 1
    fi
}

apply "$root/crates/evm-ref/patches/guillotine-mini-4.38.patch"
apply "$root/crates/evm-ref/patches/guillotine-mini-f1600.patch"
