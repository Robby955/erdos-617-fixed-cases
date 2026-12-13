#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p pair
cp comparator.json pair/
out="$PWD/pair"
targets=(Quot Quot.mk Quot.lift Quot.ind Check617.uniform Check617.cutoff propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
for mod in Challenge Solution; do
  lake env leanexport "$mod" -- "${targets[@]}" >"$out/$mod.ndjson"
  (cd "$out"; shasum -a 256 "$mod.ndjson")
done
