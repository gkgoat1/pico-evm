#!/bin/sh
# Firmware code size (text+data bytes) of evm-fw, the optimization metric for
# the pico-evm auto-merge gate. Prints one integer on the last line.
set -eu
cd "$(dirname "$0")/.."
cargo build --release -p evm-fw --target thumbv6m-none-eabi >/dev/null 2>&1
arm-none-eabi-size target/thumbv6m-none-eabi/release/evm-fw | awk 'NR==2 {print $1+$2}'
