#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
port=${1:?usage: scripts/flash.sh SERIAL_PORT}
prog=../../external/iCE40HX1K-EVB/programmer/iceprogduino/iceprogduino
bin=build/counter_board.bin
[ -x "$prog" ] || { echo "iceprogduino is missing: run make in external/iCE40HX1K-EVB/programmer/iceprogduino"; exit 1; }

run() { "$prog" -I "$port" "$@" 2>&1 | tr '\r' '\n' | grep -v -e '^$' -e '^prog 0x' -e '^Serial:'; }

run -t | tee build/flash-id.log
if grep -qE "Manufacturer ID: 0x(00|FF)" build/flash-id.log || ! grep -q "Manufacturer ID" build/flash-id.log; then
  echo "FAIL: no flash answers. Check the FPGA board power and the PGM1 cable."; exit 1
fi
shasum -a 256 "$bin"
run "$bin"
run -c "$bin" | tee build/flash-check.log
grep -q "VERIFY OK" build/flash-check.log || { echo "FAIL: flash verification"; exit 1; }
echo "flash written and verified"
