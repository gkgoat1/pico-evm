#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
exec cargo run --release -p evm-fw --target thumbv6m-none-eabi
