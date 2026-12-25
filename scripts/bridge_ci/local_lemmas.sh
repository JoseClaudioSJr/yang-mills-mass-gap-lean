#!/usr/bin/env bash
# Usage: local_lemmas.sh DEPS OUT. Compiles bridge/LocalLemmas against the modules in DEPS, then
# checks forbidden words, axioms and leanchecker. Fails if any of these fails.
set -uo pipefail
deps=$1; out=$2; mkdir -p "$out"
cd "$(dirname "$0")/../../bridge"
export LEAN_PATH="$out:$deps:$(lake env printenv LEAN_PATH)"
bad=0
for m in BStarEquiv NA03; do
  echo "== $m"
  log=$(lean --root=LocalLemmas -DautoImplicit=false -o "$out/$m.olean" "LocalLemmas/$m.lean" 2>&1) || bad=1
  echo "$log"
  if grep -q "declaration uses.*sorry" <<<"$log"; then bad=1; fi
done
[ $bad = 0 ] || { echo "LOCAL LEMMAS FAILED (compile)"; exit 1; }
python3 - <<'P' || bad=1
import sys
sys.path.insert(0, "../scripts/bridge_ci")
from check import WORDS, STANDARD, strip_comments, reports, selftest
import re, subprocess
selftest()
bad = 0
for m in ("BStarEquiv", "NA03"):
    for n, l in enumerate(strip_comments(open(f"LocalLemmas/{m}.lean", encoding="utf-8").read()).split("\n"), 1):
        if WORDS.search(l):
            bad = 1; print(f"forbidden word {m}:{n}: {l}")
f = "scripts/LocalLemmasAxioms.lean"
p = subprocess.run(["lean", f], capture_output=True, text=True)
print(p.stdout, p.stderr)
asked = re.findall(r"^#print axioms (\S+)", open(f, encoding="utf-8").read(), re.M)
got = reports(p.stdout)
ok = [t for t in asked if t in got and not got[t] - STANDARD]
print(f"axioms: {len(ok)} of {len(asked)} theorems use only standard axioms")
sys.exit(bad or p.returncode or len(ok) != len(asked))
P
for m in BStarEquiv NA03; do leanchecker "$m" && echo "leanchecker $m ok" || bad=1; done
[ $bad = 0 ] && echo "LOCAL LEMMAS PASSED" || { echo "LOCAL LEMMAS FAILED"; exit 1; }
