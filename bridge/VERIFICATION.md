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
with `Pure3`), plus `Dob.Phi` (any continuous plaquette action `β Σ_p φ(U_p)` with `0 ≤ φ ≤ B`; `φ` need not be a
class function) and `Dob.Rob` (comparison step under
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

## Second reading of `Dob` and `Purity` (2026-12-27, not independent)

On 2026-12-27 the 22 modules of `Dob/` and `Purity/` at commit `39ebcfe` were read again, in full
and adversarially, by Claude (Anthropic). The modules were written with Claude, so this is a second
reading by the same AI system on the author's machine. It is **not** an independent reading, and the
status of both libraries stays 🔶.

What was done:
- Both proofs were rewritten as ordinary mathematics and checked step by step, including the
  "loss" lemma (our own proof) and the comparison with SYLforge's paper at revision `6235f22`.
- The 22 modules were recompiled from a clean clone into an empty output folder, against the
  dependency oleans already on the machine: 22/22 compiled and `leanchecker` accepted 22/22.
- The axioms of every declaration of the 22 modules were collected, not only of the listed
  theorems: 357 declarations in `Dob`, 331 in `Purity`, all depending only on `propext`,
  `Classical.choice` and `Quot.sound`.
- The constants were recomputed with exact rationals and outward-rounded interval arithmetic
  (both base inequalities and both barrier inequalities of `Purity`; the final constant of `Dob`
  is exactly 3·2⁻⁴⁶⁴). Numerical counterexample searches found no violation of any intermediate
  inequality.

Result: no mathematical error, no circularity and no misplaced quantifier were found. The
findings were all minor and concern wording:
- `docs/SEED_CHALLENGE.md` asked for an even `L` and quoted the scale factors 553 and 185; the Lean
  statements have no parity condition and use 560 and 190. Corrected.
- `Dob.Phi` was described as covering class-function actions; the hypothesis is only continuity
  and `0 ≤ φ ≤ B`, and its defect is not connected to the bridge. Corrected here and in
  `README.md`.
- `Dob.Phi.phi_seed_strong` carried a hypothesis `β ≤ 1` that its proof did not use. Removed
  (see the next section).
- `Dob.Seed.seed0_strong` controls the first of the four rectangular defects. The full predicate
  `SeedAt` used by the bridge follows by the axis symmetry; it is now stated as
  `Dob.Trajectory.dob_seedAt` (next section).
- Some internal lemmas of `Purity` have unused hypotheses.

The reading also showed, from the upstream definitions (`WilsonTrajectory.bare` and
`WilsonData.positive`), that on every realized construction the couplings `β_{N,p}` tend to
infinity uniformly in `p`. Hence the `Dob` result (`β ≤ 1/100`) cannot supply the seed required by
the bridge. This agrees with what this file and `docs/STATUS.md` already said. It is now a Lean
theorem, `Dob.Trajectory.beta_unbounded` (next section).

Not covered by this reading: Mathlib, the upstream and the other 163 bridge modules were not
recompiled; `Pure3`, `R5.eigen_family` and the HB-114 chain were used as they are.

## Lean changes after the third run (2026-12-27)

Three Lean changes were made after the GitHub run recorded above. That run does **not** cover them;
the fourth run, recorded in the next section, does.
- `Dob/DobPhi.lean`: the unused hypothesis `β ≤ 1` of `Dob.Phi.phi_seed_strong` was removed. The
  proof is unchanged.
- `Dob/DobTrajectory.lean` (new, the 11th `Dob` module): `Dob.Trajectory.dob_seedAt`,
  `beta_unbounded`, `dob_window_finite` and `no_dob_seedData`. It imports `DobSeed` and `SylWilson`.
- `Purity/SEM13BPressure.lean` (new, the 13th `Purity` module): `SEM13B.fixed_iff_relaxed`,
  `pressure_iff_relaxed` and `bridge_of_pressure`. It imports `SylWilson` only. It restates the
  relaxed seed of row `L ≥ 256` at one lattice length `L = K·d_N` and as a bound on a pressure
  difference. It proves no instance of the seed.

Checks, on the author's machine only (Docker, Lean `v4.32.0`, against the oleans of the other
modules recompiled from `39ebcfe` on the same day):
- Both files compiled with 0 errors.
- `scripts/CheckAxiomsDob.lean`, now with 31 theorems, reports only `propext`, `Classical.choice`
  and `Quot.sound` for all of them.
- `leanchecker` accepted both modules.

Checks of `SEM13BPressure`, on the author's machine only (same setup; the 12 other `Purity` modules
were recompiled from `b773da2` into an empty output folder first; Mathlib, the upstream and the rest
of the bridge were not recompiled):
- The file compiled with 0 errors and 0 warnings.
- All 50 declarations of the module depend only on `propext`, `Classical.choice` and `Quot.sound`.
  `scripts/CheckAxiomsPurity.lean`, now with 9 theorems, reports the same for the listed ones.
- `leanchecker` accepted the module.
- The definition `SEM13B.PressureG` was compared with an independent transcription of the target
  (threshold `N₀` existential for each period, form `L⁴(P_R − P_C) ≤ 0.003625`, pressures written
  with `log Z`): the two are proved equivalent in a test file kept outside this repository. The
  check was done by the AI system that co-wrote the bridge, so it is not an independent reading.

The bridge now has 187 modules.

## Fourth clean build on GitHub's machines, with the changes of 2026-12-27

The same workflow ran again on the merge commit `0fe53de`, which contains the three changes above:
[run 52103961790](https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean/actions/runs/52103961790).
Same runners and versions as the earlier runs; nothing was reused from the author's machine or from
those runs. (An earlier run of the same day on `b773da2`, 52096266907, was cancelled in its first
stage because it did not include `SEM13BPressure`.)
- The build ran from 11:50 to 20:37 UTC, in two stages. All 10,184 modules compiled (the 10,182
  of the third run plus `DobTrajectory` and `SEM13BPressure`), with 0 failures. The later stages
  found nothing left to build.
- The final job ended at 20:55 UTC and passed (`BRIDGE CHECK PASSED`). The 60 theorems listed in
  `scripts/CheckAxioms*.lean` and the 11 of `SeedBridge/HB114Audit.lean` depend only on `propext`,
  `Classical.choice` and `Quot.sound`. No forbidden word was found. `leanchecker` accepted 187/187
  bridge modules.

As with the earlier runs, this is an independent build, not an independent reading of the proofs.

## Lean changes after the fourth run (2026-12-27)

Two modules were added after the fourth run. That run does **not** cover them; the fifth run,
recorded in the next section, does.
- `Purity/SEM13BTarget.lean` (new, the 14th `Purity` module): checks on the pressure form of
  `SEM13BPressure` (`SEM13B.paper_iff`, `drop256`, `pressure_iff_seedAt_gen`, `pressure_decay`,
  `pressure_dob`, `pressure_of_limsup`) and bounds for the couplings of a realized construction
  (`SEM13B.beta_le_log`, `beta_ge_log`, `beta_window`). It imports `SEM13BPressure` and
  `DobTrajectory`.
- `EX02/SU2Running.lean` (new, the 5th `EX02` module): `YangMills.EX02.Running.su2_wilsonOneLoop`
  (`wilsonOneLoop B = 11/(6π²)` for `su2Gauge` and every reference `B`), `su2_running_bounds` and
  `su2_beta_wedge`. It imports `EX02.SU2` and `SEM13BTarget`.

Both files come from the test files written during the check of `SEM13BPressure` recorded above.
They prove no instance of the seed.

Checks, on the author's machine only (Docker, Lean `v4.32.0`, against the oleans of the other
modules; Mathlib, the upstream and the rest of the bridge were not recompiled):
- Both files compiled with 0 errors and 0 warnings.
- All declarations of the two modules (24 and 17) depend only on `propext`, `Classical.choice` and
  `Quot.sound`. `scripts/CheckAxiomsPurity.lean` (now 18 theorems) and
  `scripts/CheckAxiomsEX02.lean` (now 10 theorems) report the same for the listed ones.
- `leanchecker` accepted both modules.
- The checks were done by the AI system that co-wrote the bridge, which also wrote these two
  modules. Nobody else has read them.

A third module was added later the same day. The fourth run does **not** cover it either; the
fifth run does.
- `Purity/PuritySharp.lean` (new, the 15th `Purity` module): `PuritySharp.all_larger204`,
  `all_larger68`, `seedData204`, `seedData68`, `seedG204`, `seedG68`, `bridge204`, `bridge68`. From
  the relaxed seed at scale `L` it gives the original seed at every scale `S ≥ 204·L` (row
  `L ≥ 64`: `S ≥ 68·L`), where `E7SYL` has `560·L` and `190·L`. It imports `SylWilson64` only and
  changes no existing module. It proves no instance of the seed.

Origin: the file was received as a draft script (`PuritySharp_204_68.zip`, sha256 `c7f46ff9…d9c8`)
written by another AI system, which had not compiled it. In the repository the header comment was
rewritten, the `#print axioms` lines moved to `scripts/CheckAxiomsPurity.lean`, and
`seedData204_ell`, `seedData68_ell`, `bridge204` and `bridge68` were added by the AI system that
co-wrote the bridge.

Checks of `PuritySharp`, on the author's machine only (same setup; the 12 `Purity` modules it
depends on were recompiled into an empty output folder first):
- The draft compiled unchanged against `dcd77c6`, with 0 errors, and its four listed theorems
  depend only on `propext`, `Classical.choice` and `Quot.sound`.
- The module as committed compiled with 0 errors and 0 warnings. `scripts/CheckAxiomsPurity.lean`
  (now 24 theorems) reports only the three standard axioms for all of them.
- `leanchecker` accepted the module.
- The arithmetic was checked independently with exact rational numbers: `0.01·204 + 3.4835` and
  `0.03·68 + 3.479` are at least `5.519`, and `φ(exp(−5.519)) ≤ 0.008`. With 203 and 67 the bound
  of the invariant is above 0.008 for every admissible `L`. This last statement is not formalized.

The bridge now has 190 modules.

## Fifth clean build on GitHub's machines, with the three modules added after the fourth run (2026-12-28)

The same workflow ran again on the merge commit `2c29c74`, which contains the three modules above
(`SEM13BTarget`, `EX02.SU2Running`, `PuritySharp`):
[run 52204696796](https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean/actions/runs/52204696796).
Same runners and versions as the earlier runs; nothing was reused from the author's machine or from
those runs. (An earlier run on `dcd77c6`, 52178562267, was cancelled in its first stage because it
did not include `PuritySharp`.)
- The build ran from 01:54 to 09:05 UTC, in two stages. All 10,187 modules compiled (the 10,184
  of the fourth run plus the three new ones), with 0 failures. The later stages found nothing left
  to build.
- The final job ended at 09:25 UTC and passed (`BRIDGE CHECK PASSED`). The 79 theorems listed in
  `scripts/CheckAxioms*.lean` and the 11 of `SeedBridge/HB114Audit.lean` depend only on `propext`,
  `Classical.choice` and `Quot.sound`. No forbidden word was found. `leanchecker` accepted 190/190
  bridge modules.

As with the earlier runs, this is an independent build, not an independent reading of the proofs.

## Credit lines in four `Purity` headers (2026-12-28)

The header comments of `Purity/SylInf.lean`, `Purity/SEM13BPressure.lean`,
`Purity/SEM13BTarget.lean` and `Purity/PuritySharp.lean` gained one sentence crediting SYLforge.
These four modules use SYLforge's purity theorem or its Lemma "time", and their headers did not
say so.
- Only the header comments changed. Outside them the four files are identical, byte for byte, to
  the previous commit (`b58dde2`): no import, declaration or tactic line was touched.
- The four modules were not recompiled on the author's machine after this change. Each edited
  comment was checked to parse with Lean `v4.32.0` in a file without imports. The sixth run, below,
  compiled them on GitHub's machines.
- Runs of the `Bridge` workflow on earlier commits, including the fifth run above (`2c29c74`),
  compiled the earlier text of these comments. The sixth run, below, compiled the new text.

## Sixth clean build on GitHub's machines, on the sources with the credit lines (2026-12-28)

The same workflow ran again on the merge commit `74ff5cf`, the first run on sources that contain
the credit lines above:
[run 52286205353](https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean/actions/runs/52286205353).
Same runners and versions as the earlier runs; nothing was reused from the author's machine or from
those runs. The set of modules is the same as in the fifth run.
- The build ran from 11:33 to 18:34 UTC, in two stages. All 10,187 modules compiled, with 0
  failures. The later stages found nothing left to build.
- The final job ended at 18:54 UTC and passed (`BRIDGE CHECK PASSED`). The 79 theorems listed in
  `scripts/CheckAxioms*.lean` and the 11 of `SeedBridge/HB114Audit.lean` depend only on `propext`,
  `Classical.choice` and `Quot.sound`. No forbidden word was found. `leanchecker` accepted 190/190
  bridge modules.
- This record was written on 2027-01-01 from the logs of the run. Between `74ff5cf` and the commit
  of this record's base (`a554c4d`), no Lean file and no build file changed on `main`: the only
  changes are in `docs/RELATED_WORK.md`, `.zenodo.json` and `CITATION.cff`.

As with the earlier runs, this is an independent build, not an independent reading of the proofs.

## Lean change after the sixth run (2027-01-02): `MirrorDoubling`

One module was added after the sixth run. **No run of the `Bridge` workflow covers it.**
- `Purity/MirrorDoubling.lean` (new, the 16th `Purity` module): `MirrorDoubling.MirrorLawAt`,
  `MirrorLaw` (definitions of the hypothesis), `iterate`, `pregain`, `seedData_of_mirror`,
  `seedData_of_mirror_ell`, `seedG_of_mirror`, `bridge_of_mirror`. Under the hypothesis `MirrorLaw`,
  a seed `≤ 3/20` at scale `b ≥ 1` gives the original seed (`0.008`) at scale `128·b`, and the
  bridge applies at `gapTarget (128·ℓ)`. It imports `E7SYL` only and changes no existing module.
  It proves no instance of the seed and no instance of the law.

`MirrorLaw` is an explicit `Prop`. It is not an axiom and it is not proved in this package. Its
source is the theorem `wilson_box_under_the_mirrors` of E. Boston III (next section). The header of
the module lists the three facts used to pass from the source statement to `MirrorLaw`; they were
checked on paper only.

Checks, on the author's machine only (Docker without network, Lean `v4.32.0`, against the oleans of
the other modules; Mathlib, the upstream and the rest of the bridge were not recompiled):
- `E7SYL` and `MirrorDoubling` were compiled into an empty output folder, both with exit status 0.
  The compiled source of `MirrorDoubling` has sha256 `54b38362…9dc9`, which is the committed file.
- `iterate`, `pregain`, `seedData_of_mirror`, `seedG_of_mirror` and `bridge_of_mirror` depend only on
  `propext`, `Classical.choice` and `Quot.sound`. `scripts/CheckAxiomsPurity.lean` now lists 28
  theorems (four of them from this module); the script itself was not rerun as a whole.
- `leanchecker` accepted the module.
- The module was compiled against `a554c4d`. The commits added to `main` since then changed no
  Lean file and no build file.
- The arithmetic was checked independently: `3/20 = (5/32)·(24/25)` and
  `(5/32)·(24/25)^128 ≈ 0.00084 ≤ 0.008`.
- The module was written and checked by the AI system that co-wrote the bridge. Nobody else has
  read it.

The bridge now has 191 modules.

## Local build of the source of the mirror law (2027-01-02)

The source of `MirrorLaw` is a separate Lean development:
`edwinboston1-svg/Clay-Complete-Yang-Mills-III`, commit
`38022b0cbc0512a31159b898cacdfb0f23f3ad51a53c369e66a3f443544522c1`, module
`Aperanton.MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D`. Its README says that a fresh build
is still required to reproduce its own verification records. We built that one module with its
imports. This is a check of an external statement; it is not part of the bridge and the `Bridge`
workflow does not repeat it.
- Setup: the author's machine (macOS, arm64), the repository's own pins (Lean `v4.35.0`, its
  Mathlib manifest), Mathlib from `lake exe cache get`, then
  `lake build Aperanton.MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D`.
- The module and its imports inside the repository are 1,132 modules. A text search of these
  sources found no `sorry`, `axiom` or `native_decide`.
- The build stopped twice (the second time because the machine restarted) and was resumed with
  the same command; Lake reuses the files already built. It ended on 2027-01-02 at 12:53 (UTC−3) with
  `Build completed successfully (10178 jobs)` and exit status 0.
- `#print axioms`, run with `lake env lean` in a file importing the module, reports only `propext`,
  `Classical.choice` and `Quot.sound` for `wilson_box_under_the_mirrors`, `defect_double_mirrors`
  and `cold_of_box_under_the_mirrors`.
- The printed statement of `wilson_box_under_the_mirrors`: for a compact Hausdorff second-countable
  topological group `G`, a continuous unitary representation `R`, `0 ≤ β` and `0 < N`, if
  `swapDefect4D G (charPlaq G R) β N < 31/200` then
  `swapDefect4D … (2N) ≤ 32/5 · (swapDefect4D … N)²`, and some `M > 0` has defect `≤ 1/80`.

Not done for this source: `leanchecker`; a build on another machine; a build of the rest of that
repository (3,602 modules); any reading of the proofs; a formal proof that `swapDefect4D` is the
defect `seed0 … seed3` of this package. The last point is the paper step described in the header of
`MirrorDoubling`.

## What was NOT checked yet

- A run of the `Bridge` workflow on sources that contain `MirrorDoubling`, and any reading of that
  module by someone else.
- A formal link between `MirrorDoubling.MirrorLaw` and its external source (different Lean version
  and different lattice model; see the two sections above).
- Any reading, by someone else, of the three modules added after the fourth run (`SEM13BTarget`,
  `EX02.SU2Running`, `PuritySharp`).
- An independent reading of the `Dob` modules. The only second reading so far is the one above, by
  the AI system that co-wrote them.
- An independent reading of the `Purity` modules. Same remark.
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
