#!/usr/bin/env bash
# Fails unless every checked theorem depends only on (a subset of) Lean's three
# standard axioms: propext, Classical.choice, Quot.sound. Any other axiom
# (sorryAx, a user `axiom`, ...) fails the check, and so does a missing report.
# Lean wraps long `#print axioms` reports over several lines, so join lines first.
set -euo pipefail
out=$(lake env lean scripts/Axioms.lean 2>&1)
echo "$out"
flat=$(tr '\n' ' ' <<<"$out" | tr -s ' ')
reports=$(grep -oE "depends on axioms: \[[^]]*\]|does not depend on any axioms" <<<"$flat" || true)
n=$(grep -c . <<<"$reports" || true)
bad=$(grep -oE "\[[^]]*\]" <<<"$reports" | tr -d '[]' | tr ',' '\n' | tr -d ' ' \
  | grep -v -x -E "propext|Classical\.choice|Quot\.sound|" || true)
want=$(grep -c "^#print axioms" scripts/Axioms.lean)
if [ "$n" -ne "$want" ] || [ -n "$bad" ]; then
  echo "Axiom check FAILED ($n reports for $want theorems; non-standard axioms: ${bad:-none})." >&2
  exit 1
fi
echo "Axiom check passed: all $want theorems use only standard axioms (subsets of propext, Classical.choice, Quot.sound)."
