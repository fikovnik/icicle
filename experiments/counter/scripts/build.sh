#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build

echo "== Lean proofs and generator"
lake build
lake env lean PocCounter/Audit.lean > build/axioms.txt
expected=$(grep -c "^#print axioms" PocCounter/Audit.lean)
reported=$(grep -cE "depends on axioms|does not depend on any axioms" build/axioms.txt)
[ "$expected" = "$reported" ] || { echo "FAIL: $reported of $expected axiom reports"; exit 1; }
bad=$(grep -o "\[.*\]" build/axioms.txt | tr -d '[] ' | tr ',' '\n' |
  grep -vxE "propext|Classical.choice|Quot.sound" || true)
[ -z "$bad" ] || { echo "FAIL: axioms outside the policy:" $bad; exit 1; }
echo "axiom audit: $reported theorems, only propext, Classical.choice, and Quot.sound"
lake exe counter-gen build

echo "== Simulation"
cd build
sim() {
  iverilog -g2012 -Wall -I . -s "$3" -o "$1.vvp" "../sim/$3.v" "$2"
  vvp -n "$1.vvp" | grep -E "^(PASS|FAIL|mismatch)" | sed "s/^/$1: /" | tee "$1.log"
}
sim core counter_core.v core_tb
grep -q "^core: PASS" core.log
sim mutant counter_core_mutant.v core_tb
grep -q "^mutant: FAIL" mutant.log || { echo "FAIL: the mutant passed"; exit 1; }
sim board counter_board_sim.v board_tb
grep -q "^board: PASS" board.log

echo "== Synthesis, placement, and routing"
yosys -q -l yosys.log -p "synth_ice40 -top counter_board -json counter_board.json" counter_board.v
nextpnr-ice40 -q --hx1k --package vq100 --json counter_board.json --pcf counter_board.pcf \
  --asc counter_board.asc --log nextpnr.log
grep -E "ICESTORM_LC:|SB_IO:" nextpnr.log | head -2
grep -E "Max frequency for clock" nextpnr.log | tail -1
icepack counter_board.asc counter_board.bin
shasum -a 256 counter_board.bin | tee counter_board.bin.sha256
