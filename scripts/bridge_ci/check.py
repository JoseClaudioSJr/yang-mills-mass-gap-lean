#!/usr/bin/env python3
"""After build.py finished: axioms, forbidden words and leanchecker on every bridge module."""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(__file__))
from build import BRIDGE, bridge_modules

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
WORDS = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|extern)\b")


def strip_comments(s):
    """Remove nested block comments, then line comments."""
    res, depth, i = [], 0, 0
    while i < len(s):
        two = s[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
        elif two == "-/" and depth:
            depth, i = depth - 1, i + 2
        else:
            if depth == 0:
                res.append(s[i])
            elif s[i] == "\n":
                res.append("\n")
            i += 1
    return re.sub(r"--.*", "", "".join(res))


def reports(text):
    """theorem -> set of axioms; Lean wraps long reports, so line breaks are ignored."""
    flat = " ".join(text.split())
    r = {m[1]: {x.strip() for x in m[2].split(",")}
         for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", flat)}
    r.update({m[1]: set() for m in re.finditer(r"'([^']+)' does not depend on any axioms", flat)})
    return r


def selftest():
    r = reports("'a' depends on axioms: [propext,\n Quot.sound]\n'b' depends on axioms: [sorryAx]\n"
                "'c' does not depend on any axioms")
    assert r == {"a": {"propext", "Quot.sound"}, "b": {"sorryAx"}, "c": set()}
    assert WORDS.search(strip_comments("theorem x := by sorry"))
    assert not WORDS.search(strip_comments("/- sorry /- axiom -/ admit -/ theorem x := y -- sorry"))


def main():
    selftest()
    out, jobs, bad = os.path.abspath(sys.argv[1]), int(sys.argv[2]), []
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=BRIDGE, text=True)
    env = dict(os.environ, LEAN_PATH=out + ":" + path.strip())
    mods = bridge_modules()

    for m, (root, _) in mods.items():
        if not os.path.exists(os.path.join(out, m.replace(".", "/") + ".olean")):
            bad.append(f"{m} was not compiled")
        with open(os.path.join(root, m.replace(".", "/") + ".lean"), encoding="utf-8") as f:
            for n, line in enumerate(strip_comments(f.read()).split("\n"), 1):
                if WORDS.search(line):
                    bad.append(f"{m}:{n}: {line.strip()}")

    files = [os.path.join("scripts", f) for f in sorted(os.listdir(os.path.join(BRIDGE, "scripts")))
             if f.endswith(".lean")] + ["SeedBridge/HB114Audit.lean"]
    for f in files:
        p = subprocess.run(["lean", f], cwd=BRIDGE, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
        print(f"## {f}\n{p.stdout}", flush=True)
        with open(os.path.join(BRIDGE, f), encoding="utf-8") as src:
            asked = re.findall(r"^#print axioms (\S+)", src.read(), re.M)
        got = reports(p.stdout)
        if p.returncode or not asked:
            bad.append(f"{f}: exit {p.returncode}, {len(asked)} theorems")
        for t in asked:
            if t not in got:
                bad.append(f"{f}: no axiom report for {t}")
            elif got[t] - STANDARD:
                bad.append(f"{t}: non-standard axioms {sorted(got[t] - STANDARD)}")

    def checker(m):
        t = time.time()
        p = subprocess.run(["leanchecker", m], env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
        return m, p.returncode, p.stdout, time.time() - t

    good = 0
    with ThreadPoolExecutor(jobs) as ex:
        for m, rc, text, secs in ex.map(checker, mods):
            print(f"leanchecker {m} exit {rc} {secs:.0f}s", flush=True)
            good += rc == 0
            if rc:
                bad.append(f"leanchecker {m}: exit {rc}: {text[:1000]}")
    print(f"leanchecker accepted {good} of {len(mods)} bridge modules")
    for b in bad:
        print(f"::error::{b}")
    print("BRIDGE CHECK FAILED" if bad else "BRIDGE CHECK PASSED")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
