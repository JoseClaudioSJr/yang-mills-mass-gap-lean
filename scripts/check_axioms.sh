#!/usr/bin/env bash
# Fails unless every checked theorem depends only on (a subset of) Lean's three
# standard axioms: propext, Classical.choice, Quot.sound. Any other axiom
# (sorryAx, a user `axiom`, ...) fails the check, and so does a missing report.
# Lean wraps long `#print axioms` reports over several lines, so join lines first.
set -euo pipefail

# Axiom reports in a (flattened) `#print axioms` output, one per line.
reports() {
  { grep -oE "depends on axioms: \[[^]]*\]|does not depend on any axioms" <<<"$1" || true; }
}

# Axioms outside the standard three, one per line.
nonstandard() {
  { grep -oE "\[[^]]*\]" <<<"$1" || true; } | tr -d '[]' | tr ',' '\n' \
    | awk '{ gsub(/ /, "") }
           $0 != "" && $0 != "propext" && $0 != "Classical.choice" && $0 != "Quot.sound" { print }'
}

# Self-test of the parser, so that a tool difference cannot silently pass `sorryAx`.
sample="'a' depends on axioms: [propext, Classical.choice, Quot.sound] 'b' depends on axioms: [propext, Quot.sound] 'c' does not depend on any axioms 'd' depends on axioms: [propext, sorryAx]"
st_reports=$(reports "$sample")
if [ "$(grep -c . <<<"$st_reports")" -ne 4 ] || [ "$(nonstandard "$st_reports")" != "sorryAx" ]; then
  echo "Axiom check self-test FAILED." >&2
  exit 1
fi

out=$(lake env lean scripts/Axioms.lean 2>&1)
echo "$out"
flat=$(tr '\n' ' ' <<<"$out" | tr -s ' ')
rep=$(reports "$flat")
n=$(grep -c . <<<"$rep" || true)
bad=$(nonstandard "$rep")
want=$(grep -c "^#print axioms" scripts/Axioms.lean)
if [ "$n" -ne "$want" ] || [ -n "$bad" ]; then
  echo "Axiom check FAILED ($n reports for $want theorems; non-standard axioms: ${bad:-none})." >&2
  exit 1
fi
echo "Axiom check passed: all $want theorems use only standard axioms (subsets of propext, Classical.choice, Quot.sound)."
