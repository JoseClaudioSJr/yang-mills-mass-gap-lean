# `bridge/`: the conditional "seed ⇒ mass gap" bridge (Lean 4)

This folder is a self-contained Lake package with the formal sources behind the ✅ rows of
[`docs/STATUS.md`](../docs/STATUS.md). **It does not prove the mass gap.** Its main theorems are
*conditional*: they assume the seed inequality, which is open (see
[`docs/SEED_CHALLENGE.md`](../docs/SEED_CHALLENGE.md)).

The work was produced with heavy assistance from AI tools (Claude and GPT), under human direction
and independent auditing. Everything here is meant to be re-checked by machine.

## Contents

| Library | What it contains |
|---|---|
| `MassGapBridge` (45 modules) | Downstream interface to the upstream construction: transfer kernel, gauge projection, OS/thermal/replica machinery. |
| `Corridor` (48 modules, namespace `YangMillsMassGap`) | Lattice corridor: SU(2) Wilson setup, reflection positivity, spectral lemmas, the E8 amplification machine. |
| `SeedBridge` (66 modules) | The HB-095…HB-114 chain ending in the bridge theorems, PURE-1/2/3 (seed ⇒ electric/neutral targets via physical sectors), and the single-phase theorem (`SinglePhase`, `SPVac`, `SPLat`, `SPPhase`, `SPPoints`, `SPBridge`, `MultiCluster`). |
| `Purity` (16 modules) | SYLforge's "purity" theorem (rows `L ≥ 256` and `L ≥ 64`) for the Wilson free energy, and its composition with the bridge: the seed threshold relaxes from 0.008 to 0.058 (or 0.055). `SEM13BPressure` restates the relaxed seed at one fixed physical box, as a bound on a pressure difference; `SEM13BTarget` holds consistency checks on that form. `PuritySharp` lowers the scale factors of the composition from 560 and 190 to 204 and 68. `MirrorDoubling` takes an external doubling law (E. Boston III) as an explicit hypothesis and derives the original seed from a seed `≤ 3/20` at any scale. |
| `Dob` (11 modules) | The seed at very strong coupling, by Dobrushin comparison in total variation: `D_ret(512) ≤ 0.008` for `0 ≤ β ≤ 1/100`, every gauge group. Independent of the seed hypothesis. `DobTrajectory` shows that this range is left on every realized construction. |
| `EX02` (5 modules) | Two facts about the upstream existence theorem, independent of the seed: SU(2) satisfies its hypotheses, and every limit it produces has an excited state. `EX02.SU2Running` computes the one-loop coefficient of SU(2) and bounds the couplings of a realized construction. |

## Main statements

- `HB114.bridge_of_realizes`: for a run realizing the upstream contract and given seed data, there
  are a refinement and a continuum limit with `HasEnergyGapAt` and `HasMassGapAt` at `gapTarget ℓ`.
- `HB114.bridge_of_SeedG`: the same statement starting from the seed hypothesis `SeedG g`.
- `SPhase.singlePhase_of_realizes`, `SPhase.singlePhase_of_SeedG`: under the same seed hypotheses,
  there is a refinement whose limit has the two gaps and also a single phase: the unselected Wilson
  correlations cluster, `Character` is a subsingleton, the phase measure is the Dirac mass at the
  selected phase, and the vacuum is the only state below the gap. The mechanism (the connected
  correlation of the unselected state dominates the variance between phases) is due to
  Bhattacharjee et al. (4Y-M, version of 13 Nov 2026, Section 7); see
  [`docs/RELATED_WORK.md`](../docs/RELATED_WORK.md).
- `SPhase.multiClusters_of_seedData`: under the seed, along volumes taken from the seed, the
  unselected correlations of any finite family of words (possibly different, each taken directly or
  as its adjoint) factorize when the words are moved apart in time by integer steps. The `Clusters`
  statement above is the special case of one word against its own adjoint.
- `SylWilson.sylPurity`, `SylWilson.sylPurity64`: SYLforge's purity theorem, rows `L ≥ 256` and
  `L ≥ 64`, proved for every gauge group and every `β > 0`. If the four rectangular defects at scale
  `L ≥ 256` are at most 0.058, then at every scale `S ≥ L` they are at most `2·exp(−S/(100L))`
  (row `L ≥ 64`: 0.055 and `2·exp(−3S/(100L))`). Credit: SYLforge (one-box draft, commit `6235f22`).
  Our proof of its "loss" lemma differs from the draft (Hölder between moments instead of a mass
  rearrangement); the barrier is used without `φ⁻¹`.
- `SylWilson.bridge_of_relaxed_proved`, `SylWilson.bridge_of_relaxed64_proved`: the bridge from the
  relaxed seed (`δ ≤ 0.058` with `b₀ ≥ 256`, or `δ ≤ 0.055` with `b₀ ≥ 64`) instead of `δ ≤ 0.008`.
  The relaxed seed is still open.
- `PuritySharp.all_larger204`, `PuritySharp.all_larger68`: if the four defects at scale `L ≥ 256`
  are at most 0.058, they are at most 0.008 at every scale `S ≥ 204·L` (row `L ≥ 64`: 0.055 and
  `S ≥ 68·L`). The first composition (`E7SYL.pregain`, `pregain64`) needs `560·L` and `190·L`,
  because it uses only the decay rate; this one keeps the constant in the bound of the purity
  proof. `PuritySharp.bridge204`, `PuritySharp.bridge68`: for a realized construction with relaxed
  seed data at physical length `ℓ`, the gaps hold at `gapTarget (204·ℓ)` (resp. `gapTarget (68·ℓ)`).
  This improves a constant. It proves no instance of the seed.
- `MirrorDoubling.MirrorLaw` is a hypothesis, not a theorem: for every `β > 0`, if the four
  rectangular defects at scale `L` are at most `δ < 31/200`, then at scale `2L` they are at most
  `(32/5)·δ²`. Its source is E. Boston III's theorem `wilson_box_under_the_mirrors`
  (`edwinboston1-svg/Clay-Complete-Yang-Mills-III`, commit `38022b0`), which is stated over another
  Lean version and another definition of the lattice model; the passage to this form is checked on
  paper only (see the header of the module). `MirrorDoubling.pregain`: under the law, a seed
  `≤ 3/20` at scale `b ≥ 1` gives a seed `≤ 0.008` at scale `128·b`.
  `MirrorDoubling.bridge_of_mirror`: under the law, for a realized construction with seed data
  `δ ≤ 3/20`, `b₀ ≥ 1` at physical length `ℓ`, the gaps hold at `gapTarget (128·ℓ)`. The purity
  theorem is not used on this route. The route was pointed out by A. Rivero. It proves no instance
  of the seed and no instance of the law.
- `SEM13B.pressure_iff_relaxed`: the relaxed seed of row `L ≥ 256` is equivalent to a bound at one
  lattice length `L = K·d_N`, with a single integer `K ≥ 1` and `d_N` the denominator of the mesh
  (so the box has fixed physical side `K`): `P_R − P_C ≤ 0.003625/L⁴`, where `P_R` and `P_C` are the
  per-site pressures `log Z / volume` of the tori `L×(2L)³` and `(2L)⁴`, and `0.003625 = 0.058/16`.
  `SEM13B.bridge_of_pressure` composes this form with the bridge. It is a restatement of the open
  hypothesis, not progress on it.
- `SEM13B.paper_iff`, `SEM13B.drop256`, `SEM13B.pressure_decay` (module `SEM13BTarget`): checks on
  that pressure form. An independent transcription of the target is equivalent to it; its clause
  `256 ≤ K·d_N` is redundant; and if the bound holds at `(β, L)` with `L ≥ 256`, then
  `S⁴(P_R − P_C)(S) ≤ exp(−S/(100L))/8` for every `S ≥ L`, so the threshold `0.003625` is not sharp.
  `SEM13B.beta_le_log`, `SEM13B.beta_ge_log`: on a realized construction,
  `(2c₁ − ε)·log d_N ≤ β_{N,p} ≤ (2c₁ + ε)·log(K·d_N)` for all large `N`, uniformly in the period,
  with `c₁` the upstream one-loop coefficient. None of this proves the seed.
- `YangMills.EX02.Running.su2_wilsonOneLoop`: for SU(2) and every reference, the upstream
  normalization forces `c₁ = 11/(6π²)`, so `β_{N,p}/log d_N → 11/(3π²)`.
  `YangMills.EX02.Running.su2_beta_wedge`: on a realized SU(2) construction,
  `0.36·log d_N ≤ β_{N,p} ≤ 0.4·log(K·d_N)` for all large `N`. Only the ratio is controlled; the
  next term of `β_{N,p}` has no bound in the public contract.
- `Dob.Seed.seed0_strong`, `Dob.Final.strong_rect`: for every gauge group and `0 ≤ β ≤ 1/100`, the
  rectangular defect at `L = 512` is at most 0.008, so the seed holds there unconditionally.
  `Dob.Final.strong_S1_S2` feeds this into `Pure3` (electric and neutral targets at scale `4·512`).
  `Dob.Phi.phi_seed_strong` proves the analogous bound for any continuous plaquette action
  `β Σ_p φ(U_p)` with `0 ≤ φ ≤ B` and `β·B ≤ 1/50`. The estimate does not need `φ` to be a class
  function. The defect there is that of the action's own partition function; for general `φ` it is
  not connected to the bridge. `Dob.Rob` contains the comparison step for local perturbations of the Wilson action
  (not connected to an RG trajectory). This is fixed strong coupling at fixed lattice spacing; it says
  nothing about the continuum trajectory, and it is much weaker than the paper result for
  `β ≤ 0.6246`.
- `Dob.Trajectory.dob_seedAt`: the full predicate `SeedAt` of the bridge (all four rectangular
  defects) at `L = 512`, `δ = 0.008`, for `0 ≤ β ≤ 1/100`.
  `Dob.Trajectory.beta_unbounded`: on every realized construction the couplings `β_{N,p}` tend to
  infinity, uniformly in `p` (from the upstream definitions). Hence
  `Dob.Trajectory.no_dob_seedData`: no `SeedData` of a realized construction has all its couplings
  in the range `β ≤ 1/100`. The strong-coupling result cannot supply the seed of the bridge.
- `Pure1.rect_seed_to_4L`, `Pure3.wilson_S1_S2_sectors`: `D_ret(L) ≤ 0.008` implies the
  electric and neutral targets at scale `4L`.
- `YangMills.EX02.su2Gauge_isSimple`: SU(2) is a `GaugeGroup` with `IsSimple`, so the upstream
  existence theorem is not vacuous. `su2_det_one_iff` identifies the group with the unitary 2×2
  matrices of determinant 1.
- `YangMills.EX02.su2_existence_excited`: for SU(2), the upstream construction exists, and every
  continuum limit it produces has a nonzero state orthogonal to the vacuum whose spectral measure
  charges `forwardCone \ {0}`. No seed and no mass gap is assumed.

Known caveats:
- `bridge_of_realizes` and `bridge_of_SeedG` speak only about the selected phase. The single-phase
  theorems remove that restriction, but only for the refinement they construct (volumes chosen by
  `lemma_P`), not for every refinement. Three external AI reviews found no fatal error, but none of
  them compiled the files. The files have since compiled on GitHub's machines (see
  `VERIFICATION.md`), but nobody independent has read the proofs, so we still treat the audit as
  pending.
- "A single phase" means that all phases of the constructed hierarchy coincide. Uniqueness of the
  invariant vacuum *inside* the selected theory is not new: it is already part of the upstream
  axioms (`W0.uniqueVacuum`). Nothing is proved about other constructions, sequences of
  volumes not covered by the seed, or other boundary conditions.
- The clustering statements cover separations by integer time steps only and give no decay rate.
- The seed may turn out to be unsatisfiable. We have no proof that `SeedData` holds for any
  realized construction; if it never does, the conditional theorems are vacuous.
- Nobody independent has read the `Purity` modules yet (a second reading by the AI system that
  co-wrote them is recorded in `VERIFICATION.md`). They have been compiled and checked on the
  author's machine and on GitHub's machines (runs 50726392771; with `SEM13BPressure`, 52103961790;
  with `SEM13BTarget` and `PuritySharp`, 52204696796; with the credit lines of 2026-12-28,
  52286205353).
- `MirrorDoubling` (added 2027-01-02) has been compiled and checked on the author's machine only.
  No run of the `Bridge` workflow covers it yet, and nobody else has read it. Its theorems are
  conditional on `MirrorLaw`, which this package does not prove.
- Nobody independent has read the `Dob` modules yet (same remark). They have been compiled and checked on the
  author's machine and on GitHub's machines (runs 50961715334 and, with `DobTrajectory`, 52103961790).
- `EX02` rules out a vacuum-only limit. It gives no mass gap, and it does not show that the limit
  is interacting (non-Gaussian). S. Ohta ([arXiv:2612.40437](https://arxiv.org/abs/2612.40437),
  24 Dec 2026) proved the same conclusion independently for the submission of 27 October, whose
  specification lacks the `linearInsertion` clause that our proof uses. See
  [`docs/RELATED_WORK.md`](../docs/RELATED_WORK.md).
- All statements here are over the submission of 4 November 2026. The Yang–Mills group's
  assessment of 10 November 2026 covers the earlier submission of 27 October
  (`OpenAI-YM-20261028`). See [`docs/STATUS.md`](../docs/STATUS.md), limitation 6.

## Dependencies (pinned)

- Lean `v4.32.0` (`lean-toolchain`).
- Upstream construction (submission of 4 November 2026): `yang-mills-group/OpenAI-YM-20261104` at commit
  `c1bb5a5566b2bad9d593980d470439f815895317`, subdirectory `lean/` (Apache-2.0). It is **not
  copied** here and no upstream file is modified.
- Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.

## Building

```sh
cd bridge
lake exe cache get      # Mathlib cache
lake build              # also builds the upstream construction (several hours)
lake env lean scripts/CheckAxioms.lean
lake env lean scripts/CheckAxiomsEX02.lean
lake env lean scripts/CheckAxiomsSinglePhase.lean
lake env lean scripts/CheckAxiomsPurity.lean
lake env lean scripts/CheckAxiomsDob.lean
```

Expected axioms for every listed theorem: `propext`, `Classical.choice`, `Quot.sound`.

`lake-manifest.json` pins the indirect dependencies to the revisions used by the upstream project.

### Check on GitHub's machines

`.github/workflows/bridge.yml` ("Bridge") is a manual workflow that rebuilds this folder from
source, with the roughly 10,000 upstream modules it imports. It then checks the axioms and runs
`leanchecker` on every module of this folder. It is split into stages because it does not fit in one
6-hour job. It calls `lean` directly, with the options from the lakefiles, not `lake build`. The same
scripts run on any Linux machine with Lean and Python 3.11 or newer:

```sh
bash scripts/bridge_ci/setup.sh                        # from the repository root
python3 scripts/bridge_ci/build.py --out /path/oleans  # can be stopped and resumed
python3 scripts/bridge_ci/check.py /path/oleans 4
```

Modules of the upstream project are compiled, but `leanchecker` is not run on them.

It passed on 2026-12-20 on commit `6543ad7` (run 50633384800): 10,160/10,160 modules compiled,
standard axioms only, `leanchecker` 163/163. It passed again on 2026-12-21 on commit `1398586`
(run 50726392771), with the 12 `Purity` modules: 10,172/10,172 modules compiled, standard axioms
only, `leanchecker` 175/175. It passed a third time on 2026-12-22 on commit `39ebcfe`
(run 50961715334), with the 10 `Dob` modules: 10,182/10,182 modules compiled, standard axioms
only, `leanchecker` 185/185. It passed a fourth time on 2026-12-27 on commit `0fe53de`
(run 52103961790), with the three Lean changes of that day (`DobPhi` edited, `DobTrajectory` and
`SEM13BPressure` added): 10,184/10,184 modules compiled, standard axioms only, `leanchecker`
187/187. It passed a fifth time on 2026-12-28 on commit `2c29c74` (run 52204696796), with the three
modules added after the fourth run (`SEM13BTarget`, `EX02.SU2Running`, `PuritySharp`):
10,187/10,187 modules compiled, standard axioms only, `leanchecker` 190/190. Details are in
`VERIFICATION.md`. After that run, the header comments of four `Purity` modules gained a credit
line (a comment-only change). It passed a sixth time on 2026-12-28 on commit `74ff5cf`
(run 52286205353), the first run on the sources with those lines: 10,187/10,187 modules compiled,
standard axioms only, `leanchecker` 190/190. The module `MirrorDoubling`, added on 2027-01-02, is
not covered by any of these runs.

## Verification record

See [`VERIFICATION.md`](VERIFICATION.md). It records how these exact files were compiled and
what remains unchecked (for instance, a from-scratch `lake build` of this package on a clean machine).

## Provenance

`provenance.json` maps every module to the working file it was copied from. Module contents are
byte-identical copies of the audited working versions, except for the `HB114Aux` / `HB114Final`
split and the single-phase modules described in `VERIFICATION.md`. The `Purity` modules come from
the author's working folder for this formalization, except `MirrorDoubling`, which was written in
this repository.
