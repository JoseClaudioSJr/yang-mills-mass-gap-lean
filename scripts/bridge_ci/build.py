#!/usr/bin/env python3
"""Compile bridge/ and the upstream modules it imports, within a time budget.

Run scripts/bridge_ci/setup.sh first. Finished modules are kept in --out, so a later run continues
where this one stopped. Exit status: 0 if everything so far compiled (finished or out of time),
1 if a module failed. `lean` is called directly, with the options of the two lakefiles, because
`lake build` would also write about 30 GB of C files that this check does not need.
"""
import argparse, hashlib, heapq, json, os, re, shutil, subprocess, sys, time, tomllib
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
BRIDGE = os.path.join(ROOT, "bridge")
UPSTREAM = os.path.join(BRIDGE, ".lake/packages/yang_mills/lean")
IMPORT = re.compile(r"^import\s+(\S+)", re.M)


def toml(path):
    with open(path, "rb") as f:
        return tomllib.load(f)


def flags(options):
    return [f"-D{k}={str(v).lower() if isinstance(v, bool) else v}" for k, v in options.items()]


def bridge_modules():
    """module -> (source root, options), from bridge/lakefile.toml plus files it does not list."""
    mods = {}
    for lib in toml(os.path.join(BRIDGE, "lakefile.toml"))["lean_lib"]:
        src = os.path.normpath(os.path.join(BRIDGE, lib.get("srcDir", ".")))
        for m in lib["roots"]:
            mods[m] = (src, flags(lib.get("leanOptions", {})))
    mods["HB114Audit"] = (os.path.join(BRIDGE, "SeedBridge"), [])
    listed = {os.path.join(r, m.replace(".", "/") + ".lean") for m, (r, _) in mods.items()}
    for d in ("MassGapBridge", "Corridor", "SeedBridge", "EX02", "Purity", "Dob"):
        for base, _, files in os.walk(os.path.join(BRIDGE, d)):
            for f in files:
                if f.endswith(".lean") and os.path.join(base, f) not in listed:
                    sys.exit(f"not listed in bridge/lakefile.toml: {os.path.join(base, f)}")
    return mods


def collect():
    mods, deps = dict(bridge_modules()), {}
    up = flags(toml(os.path.join(UPSTREAM, "lakefile.toml")).get("leanOptions", {}))
    todo = list(mods)
    while todo:
        m = todo.pop()
        if m in deps:
            continue
        with open(os.path.join(mods[m][0], m.replace(".", "/") + ".lean"), encoding="utf-8") as f:
            found = IMPORT.findall(f.read())
        for i in found:
            if i not in mods and os.path.exists(os.path.join(UPSTREAM, i.replace(".", "/") + ".lean")):
                mods[i] = (UPSTREAM, up)
        deps[m] = [i for i in found if i in mods]
        todo += deps[m]
    return mods, deps


def heights(deps):
    """Longest chain of modules waiting on each module; the longest chains are compiled first."""
    users, left = {m: [] for m in deps}, {m: 0 for m in deps}
    for m, ds in deps.items():
        for d in set(ds):
            users[d].append(m)
            left[d] += 1
    h, ready = {m: 1 for m in deps}, [m for m in deps if left[m] == 0]
    seen = 0
    while ready:
        m = ready.pop()
        seen += 1
        for d in set(deps[m]):
            h[d] = max(h[d], h[m] + 1)
            left[d] -= 1
            if left[d] == 0:
                ready.append(d)
    if seen != len(deps):
        sys.exit("import cycle")
    return h, users


def fingerprint(mods):
    """Identifies sources, options and compiler, so that old results are never reused by mistake."""
    s = hashlib.sha256(subprocess.check_output(["lean", "--version"]))
    with open(os.path.join(BRIDGE, "lake-manifest.json"), "rb") as f:
        s.update(f.read())
    for m in sorted(mods):
        r, o = mods[m]
        with open(os.path.join(r, m.replace(".", "/") + ".lean"), "rb") as f:
            s.update(f"{m} {o} {hashlib.sha256(f.read()).hexdigest()}\n".encode())
    return s.hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--budget", type=float, default=float("inf"), help="seconds")
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--only", nargs="*", help="compile only these modules and what they import")
    a = ap.parse_args()
    start, out = time.time(), os.path.abspath(a.out)
    mods, deps = collect()
    if a.only:
        keep, todo = set(), list(a.only)
        while todo:
            m = todo.pop()
            if m not in keep:
                keep.add(m)
                todo += deps[m]
        mods, deps = {m: mods[m] for m in keep}, {m: deps[m] for m in keep}
    os.makedirs(out, exist_ok=True)
    key, stamp = fingerprint(mods), os.path.join(out, "FINGERPRINT")
    if os.path.exists(stamp):
        with open(stamp) as f:
            if f.read() != key:
                sys.exit("--out holds modules compiled from other sources; delete it first")
    elif os.listdir(out):
        sys.exit("--out is not empty and has no FINGERPRINT")
    with open(stamp, "w") as f:
        f.write(key)

    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=BRIDGE, text=True)
    env = dict(os.environ, LEAN_PATH=out + ":" + path.strip())
    olean = lambda m: os.path.join(out, m.replace(".", "/") + ".olean")
    height, users = heights(deps)
    done = {m for m in mods if os.path.exists(olean(m))}
    left = {m: sum(d not in done for d in set(deps[m])) for m in mods}
    ready = [(-height[m], m) for m in mods if m not in done and left[m] == 0]
    heapq.heapify(ready)
    failed, retry = {}, []
    print(f"{len(mods)} modules, {len(done)} already compiled, {a.jobs} at a time", flush=True)

    def run(m):
        root, opts = mods[m]
        os.makedirs(os.path.dirname(olean(m)), exist_ok=True)
        tmp, t = olean(m) + ".tmp", time.time()
        p = subprocess.run(["lean", f"--root={root}", *opts, "-o", tmp,
                            os.path.join(root, m.replace(".", "/") + ".lean")],
                           env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        rc = p.returncode
        if rc == 0 and "declaration uses" in p.stdout and "sorry" in p.stdout:
            rc = 1
        if rc == 0:
            os.replace(tmp, olean(m))
        elif os.path.exists(tmp):
            os.remove(tmp)
        return m, rc, p.stdout, time.time() - t

    def finished(m):
        done.add(m)
        for u in users[m]:
            left[u] -= 1
            if left[u] == 0:
                heapq.heappush(ready, (-height[u], u))

    last = start
    with ThreadPoolExecutor(a.jobs) as ex:
        running = set()
        while True:
            late = time.time() - start > a.budget
            while ready and len(running) < a.jobs and not late and not failed:
                running.add(ex.submit(run, heapq.heappop(ready)[1]))
            if not running:
                if retry and not late and not failed:  # killed, probably memory: once more, alone
                    m, rc, text, _ = run(retry.pop())
                    if rc == 0:
                        finished(m)
                    else:
                        failed[m] = (rc, text)
                    continue
                break
            complete, running = wait(running, return_when=FIRST_COMPLETED)
            for f in complete:
                m, rc, text, secs = f.result()
                if rc == 0:
                    finished(m)
                    if mods[m][0] != UPSTREAM or secs > 300:
                        print(f"ok {m} {secs:.0f}s", flush=True)
                elif rc < 0:
                    print(f"killed {m} (signal {-rc}); will retry alone", flush=True)
                    retry.append(m)
                else:
                    failed[m] = (rc, text)
            if time.time() - last > 300:
                last = time.time()
                print(f"{len(done)}/{len(mods)} after {(last - start) / 60:.0f} min", flush=True)

    for m, (rc, text) in failed.items():
        print(f"::error::{m} failed (exit {rc})\n{text[:6000]}", flush=True)
    complete = len(done) == len(mods)
    print(f"{len(done)}/{len(mods)} compiled, {len(failed)} failed, complete: {complete}, "
          f"{(time.time() - start) / 60:.0f} min, free disk {shutil.disk_usage(out).free >> 30} GB")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            f.write(f"complete={str(complete).lower()}\n")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
