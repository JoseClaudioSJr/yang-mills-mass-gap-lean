# Verification record for `bridge/`

## What was checked (2026-12-16)

1. **Source fidelity.** Every module is a byte-identical copy of the working file listed in
   `provenance.json`. The 13 HB-114 files and 21 HB-108 files were compared by SHA-256 against
   the frozen hash manifests of those rounds. All matched.
2. **No placeholders.** A text scan of all 151 files finds no `sorry`, `admit`, `axiom`
   declarations, `native_decide`, `implemented_by` or `@[extern]`. The only match is the word
   `sorry` inside a comment of `Corridor/YangMillsMassGap/Gap.lean`.
3. **Fresh compilation of these exact files.**
   - All 151 modules (`MassGapBridge` 45, `Corridor` 48, `SeedBridge` 58) were compiled from
     the copies in this folder, in dependency order.
   - Toolchain: Lean `v4.32.0`. The compile ran against prebuilt oleans of the pinned upstream
     `yang_mills` (commit `c1bb5a5`) and Mathlib (`81a5d25`).
   - No previously compiled olean of any module in this folder was reused.
   - `autoImplicit = false` was used for `MassGapBridge` and `Corridor`, as in `lakefile.toml`.
   - Result: 151/151 succeeded, 0 failures. Machine: macOS (Apple Silicon).
4. **Axioms.** `lean scripts/CheckAxioms.lean` against that fresh build printed:

```
'HB114.bridge_of_realizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'HB114.bridge_of_SeedG' depends on axioms: [propext, Classical.choice, Quot.sound]
'HB114.bridge_HB114' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pure1.rect_seed_to_4L' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pure1.rect_seed_S1_S2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pure3.wilson_S1_S2_sectors' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## `EX02` modules (added 2026-12-20)

The four `EX02` modules were added after the check above and are not part of its 151 files.
- The exact files in this folder were compiled on Linux (arm64), in dependency order, against a
  complete build of the pinned upstream (`c1bb5a5`): 4/4 succeeded, 0 errors. An earlier macOS
  compilation also succeeded.
- They contain no `sorry`, `admit`, `axiom` declarations or `native_decide`.
- `scripts/CheckAxiomsEX02.lean` reports only `propext`, `Classical.choice` and `Quot.sound` for
  all six listed theorems.
- The working files listed in `provenance.json` were recovered from session records after a local
  data loss, without an earlier hash to compare against. The check above was made on the
  recovered files.

## Single-phase modules and the `HB114Final` split (added 2026-12-20)

Six modules were added (`SinglePhase`, `SPVac`, `SPLat`, `SPPhase`, `SPPoints`, `SPBridge`), and
three existing files changed after the 2026-12-16 check:
- `HB114Final.lean` was split. Its auxiliary lemmas moved, unchanged, to the new `HB114Aux.lean`.
  In the proof of `feed_HB114`, the seed estimate is now applied at each volume instead of through
  one large `filter_upwards` term. No theorem statement changed. The old proof ran out of memory
  on our 12 GB Linux machine; the new file needs less than 1.2 GB.
- `HB114Faithful.lean` imports `HB114Aux` instead of `HB114Final`. Nothing else changed there.
- `HB114Audit.lean` and `scripts/CheckAxioms.lean` now also import `HB114Final`.

Checks, on Linux (arm64), Lean `v4.32.0`, against the pinned upstream (`c1bb5a5`) and oleans of
the other bridge modules built from this folder:
- The nine modules (the six new ones, `HB114Aux`, `HB114Final`, `HB114Faithful`) compiled with
  0 errors, and `leanchecker` accepted all nine.
- They contain no `sorry`, `admit`, `axiom` declarations or `native_decide`.
- `HB114Audit.lean`, `scripts/CheckAxioms.lean` and `scripts/CheckAxiomsSinglePhase.lean` report
  only `propext`, `Classical.choice` and `Quot.sound`.

The single-phase proof was written with Claude (Anthropic). On 2026-12-20 three external AI
reviewers read it. All three approved it with reservations and found no fatal error or circularity,
but none of them compiled it, and their coverage differed: only one compared the `HB114Final` split
with the earlier version, and one did not check the delicate steps in detail.

`MultiCluster.lean` was added after those reviews, following a remark in two of them. It was
compiled in the same Linux setup with 0 errors, `leanchecker` accepted it, and its theorems use only
the three standard axioms. It has not been reviewed.

## Complete local rebuild (2026-12-20)

On the author's Linux container (arm64, Lean `v4.32.0`), against upstream modules already compiled
from `c1bb5a5`:
- All 162 bridge modules of commit `5f6953b` were compiled starting from an empty directory:
  162/162, 0 failures. `leanchecker` accepted 162/162.
- `scripts/bridge_ci/check.py` was then run on the current 163 modules (with `MultiCluster`):
  it passed. All listed theorems
  use only the three standard axioms, no forbidden word was found, and `leanchecker` accepted 163/163.
- The dependencies in `lakefile.toml` were resolved with Lake for the first time. The resulting
  `lake-manifest.json` agrees with the upstream manifest on every shared package, and the fetched
  upstream sources match its `SOURCES.sha256`.

This is still the author's machine, so it is not an independent check.

## Clean build on GitHub's machines (2026-12-20)

The manual workflow `.github/workflows/bridge.yml` ran once, on commit `6543ad7`:
[run 50633384800](https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean/actions/runs/50633384800).
It used GitHub-hosted runners (`ubuntu-24.04`, x86_64, Lean `v4.32.0`). Nothing was reused from
the author's machine.
- The build ran from 13:48 to 22:12 UTC, in two stages. All 10,160 modules compiled, with 0 failures:
  the bridge modules and the upstream modules they import, built from the pinned sources.
  The later stages found nothing left to build.
- The final job passed (`BRIDGE CHECK PASSED`). Every theorem listed in `scripts/CheckAxioms*.lean`
  depends only on `propext`, `Classical.choice` and `Quot.sound`. No forbidden word was found.
  `leanchecker` accepted 163/163 bridge modules.

This build is independent of the author's machine, on a different architecture. It is not an
independent reading of the proofs: the workflow and its scripts were written in this repository.

## `Purity` modules: SYLforge's purity theorem (added 2026-12-21)

Twelve modules in `Purity/` prove SYLforge's "purity" theorem (one-box draft, commit `6235f22`),
rows `L ≥ 256` (`a_L ≤ 0.058`) and `L ≥ 64` (`a_L ≤ 0.055`), for the Wilson free energy of every gauge
group, and compose it with the bridge (`SylWilson.bridge_of_relaxed_proved`,
`SylWilson.bridge_of_relaxed64_proved`). `E7SYL.lean` is the earlier composition file, unchanged; it
used the purity theorem as an explicit hypothesis.
- Compiled on the author's machine (Docker, Lean `v4.32.0`, Mathlib `81a5d25`) against the bridge
  oleans of the files in this folder. 12/12 compiled; no forbidden word.
- `scripts/CheckAxiomsPurity.lean`: every listed theorem depends only on `propext`,
  `Classical.choice` and `Quot.sound`.
- `leanchecker` accepted all 12 modules.
- Run on GitHub's machines: see the next section.

## Second clean build on GitHub's machines, with `Purity` (2026-12-21)

The same workflow ran again on the merge commit `1398586`, which adds the `Purity` modules:
[run 50726392771](https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean/actions/runs/50726392771). Same runners and versions as the first run; nothing was reused from the author's
machine or from the first run.
- The build ran from 04:12 to 09:51 UTC, in two stages. All 10,172 modules compiled (the 10,160
  of the first run plus the 12 `Purity` modules), with 0 failures. The later stages found nothing
  left to build.
- The final job ended at 10:08 UTC and passed (`BRIDGE CHECK PASSED`). Every theorem listed in
  `scripts/CheckAxioms*.lean`, now including `CheckAxiomsPurity.lean`, depends only on `propext`,
  `Classical.choice` and `Quot.sound`. No forbidden word was found. `leanchecker` accepted 175/175
  bridge modules.

As with the first run, this is an independent build, not an independent reading of the proofs.

## `Dob` modules: the seed at very strong coupling (added 2026-12-22)

Ten modules in `Dob/` prove the seed at very strong coupling by a Dobrushin comparison in total
variation, without the seed hypothesis: `Dob.Seed.seed0_strong` (`|D_ret(512)| ≤ 0.008` for
`0 ≤ β ≤ 1/100`, every gauge group), `Dob.Final.strong_rect` and `Dob.Final.strong_S1_S2` (composition
with `Pure3`), plus `Dob.Phi` (general class-function action) and `Dob.Rob` (comparison step under
local perturbations).
- Compiled on the author's machine (Docker, Lean `v4.32.0`, Mathlib `81a5d25`) against the bridge
  oleans. 10/10 compiled; no forbidden word.
- `scripts/CheckAxiomsDob.lean`: all 27 listed theorems depend only on `propext`,
  `Classical.choice` and `Quot.sound`.
- `leanchecker` accepted all 10 modules.
- The files are the working versions of 2026-12-14 with their `#print axioms` lines moved to
  `scripts/CheckAxiomsDob.lean`. An earlier extension to `β ≤ 1/20` (`L ≥ 2048`) was lost with the
  author's working folder and is not included.
- Run on GitHub's machines: see the next section.

## Third clean build on GitHub's machines, with `Dob` (2026-12-22)

The same workflow ran again on the merge commit `39ebcfe`, which adds the `Dob` modules:
[run 50961715334](https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean/actions/runs/50961715334).
Same runners and versions as the earlier runs; nothing was reused from the author's machine or from
those runs.
- The build ran from 03:17 to 09:39 UTC, in two stages. All 10,182 modules compiled (the 10,172
  of the second run plus the 10 `Dob` modules), with 0 failures. The later stages found nothing
  left to build.
- The final job ended at 09:50 UTC and passed (`BRIDGE CHECK PASSED`). Every theorem listed in
  `scripts/CheckAxioms*.lean`, now including `CheckAxiomsDob.lean`, depends only on `propext`,
  `Classical.choice` and `Quot.sound`. No forbidden word was found. `leanchecker` accepted 185/185
  bridge modules.

As with the earlier runs, this is an independent build, not an independent reading of the proofs.

## What was NOT checked yet

- An independent reading of the `Dob` modules (nobody else has read them).
- An independent reading of the `Purity` modules (nobody else has read them).
- An independent reading of the proofs, in particular of the imported modules the single-phase
  theorems rely on (`HB114SeedX`, `HB106`, `HB097`, `EX02`, `SeedPublic`).
- `leanchecker` on the upstream modules. The workflow compiles them, but does not run
  `leanchecker` on them.
- A complete `lake build` of this package. Lake has resolved the dependencies, but the modules were
  always compiled by calling `lean` directly.
- The automatic CI (`ci.yml`) builds only the root package. It does **not** build `bridge/`.
- No comparator run covers the bridge modules in this folder. The official Linux comparator was
  run on 2026-12-20 for the upstream existence theorem only; see `docs/STATUS.md`.
- **Statement fidelity.** "Compiles with standard axioms" does not mean the formal statements
  are the physically correct ones. See the caveats in `README.md` and `docs/STATUS.md`.

Independent rebuilds and reports are welcome.
