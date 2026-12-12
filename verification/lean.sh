#!/usr/bin/env bash
# Run from the repository root after fetching the pinned dependencies.
set -euo pipefail
cd "$(dirname "$0")/../lean"
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
# Lake supplies the dependency search path. Our new objects come first.
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
lean --version | tee "$out/version.txt"
grep -Fq 'version 4.33.1,' "$out/version.txt"
rev=$(git -C .lake/packages/mathlib rev-parse HEAD)
echo "mathlib $rev"
test "$rev" = 0df444a360eaa60ab8c11dca51a86af692955474
for m in Foundation Modes Selector Challenge Injury Names Separation Productive MatchingReader ProductiveEquivalence; do
  if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|partial_fixpoint)\b' "$m.lean"; then
    echo "Disallowed placeholder or declaration in $m" >&2; exit 1
  fi
  echo "Checking $m"
  lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean" | tee "$out/$m.txt"
  if grep -F 'depends on axioms:' "$out/$m.txt" | grep -vF '[propext, Classical.choice, Quot.sound]'; then exit 1; fi
done
test "$(grep -hF 'depends on axioms:' "$out"/*.txt | wc -l)" = 25
grep -Fq "'D25131.strict' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/Separation.txt"
for th in productive_blind productive_equivalence; do
  grep -Fq "'D25131.$th' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/ProductiveEquivalence.txt"
done
echo "PASS: ten modules; twenty-five axiom reports; fresh local objects."
