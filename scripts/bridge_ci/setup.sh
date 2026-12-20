#!/usr/bin/env bash
# Fetch the pinned dependencies of bridge/ and check that they are the pinned ones.
# Nothing of the upstream construction is downloaded precompiled: only Mathlib has a cache.
set -euo pipefail
cd "$(dirname "$0")/../../bridge"

# Lean maps many compiled modules at once (see NOTES.md of the upstream repository).
if [ "${CI:-}" = "true" ]; then sudo sysctl -w vm.max_map_count=1048576; fi

lake exe cache get
git diff --exit-code -- lake-manifest.json lean-toolchain lakefile.toml

up=.lake/packages/yang_mills
want=$(python3 -c "import tomllib; print(next(r['rev'] for r in tomllib.load(open('lakefile.toml','rb'))['require'] if r['name']=='yang_mills'))")
got=$(git -C "$up" rev-parse HEAD)
[ "$want" = "$got" ] || { echo "upstream is at $got, expected $want" >&2; exit 1; }
(cd "$up" && sha256sum --check --quiet SOURCES.sha256)
echo "Upstream sources match SOURCES.sha256 at $got."
