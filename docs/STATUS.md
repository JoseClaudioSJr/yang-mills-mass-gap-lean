# Project status

*Last updated: 2027-01-02. This file is updated as results are audited. Labels are strict: nothing moves to ✅ without an independent audit.*

**What this project is NOT.** It is not a solution of the Yang–Mills mass gap problem. It is a reduction of that problem to an explicit finite-volume condition, the "seed", together with formal (Lean 4) verification of the reduction. The seed is open, and we believe it contains the core difficulty of the problem. The seed is one inequality on a ratio of partition functions, but the formal hypothesis asks for it on a family of lattices (every short axis, every sufficiently fine lattice, infinitely many periods): see [SEED_CHALLENGE.md](SEED_CHALLENGE.md), §2.

*Formal sources for the bridge, the E8 machine and PURE-1/2/3 are in [`bridge/`](../bridge/README.md), with a verification record in [`bridge/VERIFICATION.md`](../bridge/VERIFICATION.md).*

## Legend
- ✅ **Proved and audited.** Independent audit done, and machine-checked where stated.
- 🔶 **Proved, audit pending.** A proof exists, on paper or in Lean, but it is not yet independently audited.
- ⏳ **In verification.**
- 🧱 **Open.**

## Components

| Component | Status | Notes |
|---|---|---|
| Bridge: seed ⇒ mass gap (conditional theorem) | ✅ Lean 4, standard axioms only (propext, Classical.choice, Quot.sound); sources in `bridge/` | The theorem is conditional on the seed and speaks about the selected phase. The next row covers the other phases. |
| Seed ⇒ a single phase (conditional theorem) | 🔶 Lean 4, standard axioms only; compiled from scratch on GitHub's machines on 2026-12-20 (10,160/10,160 modules, `leanchecker` 163/163); **independent reading of the proofs pending** (three external AI reviews found no fatal error, but none compiled the files) | Under the seed, there is a choice of growing volumes whose limit has the gaps, clustering correlations (integer time separations, no rate) and exactly one phase. Not proved for every choice of volumes. The mechanism is due to Bhattacharjee et al. (4Y-M), see [RELATED_WORK.md](RELATED_WORK.md). |
| Physical sectors and amplification (E8 machine, PURE-1/2/3) | ✅ Lean 4 | Seed D_ret(L) ≤ 0.008 ⇒ electric and neutral targets at scale 4L. |
| Seed holds at strong coupling (Wilson SU(2), β ≤ 0.6246, large L) | ✅ paper, audited | Strong coupling only. It says nothing about the continuum trajectory. |
| Seed holds at very strong coupling, in Lean (every gauge group, β ≤ 1/100, L = 512) | 🔶 Lean 4, standard axioms only (`bridge/Dob`, 2026-12-22); compiled from scratch on GitHub's machines on 2026-12-22 (10,182/10,182 modules, `leanchecker` 185/185, run 50961715334); **independent reading pending** (a second reading on 2026-12-27 by the AI system that co-wrote the modules found no error; it does not count as independent, see `bridge/VERIFICATION.md`); two Lean changes of 2026-12-27 (`DobPhi` edited, `DobTrajectory` added) were compiled from scratch on GitHub's machines the same day (10,184/10,184 modules, `leanchecker` 187/187, run 52103961790) | Dobrushin comparison in total variation, no seed hypothesis. Much weaker than the paper result above (β ≤ 1/100 against 0.6246). Fixed lattice spacing; says nothing about the continuum trajectory: on every realized construction the couplings tend to infinity (`Dob.Trajectory.beta_unbounded`), so this range is left. |
| Relaxed seed threshold: D_ret ≤ 0.058 at some L ≥ 256 (or ≤ 0.055 at some L ≥ 64) suffices (SYLforge "purity" theorem + composition with `SeedData`) | 🔶 Lean 4, standard axioms only (`bridge/Purity`, 2026-12-21); compiled from scratch on GitHub's machines on 2026-12-21 (10,172/10,172 modules, `leanchecker` 175/175, run 50726392771); **independent reading pending** (same second reading, same remark); **external result, credited to SYLforge** | The theorem and its composition with the bridge are formalized (`SylWilson.bridge_of_relaxed_proved`). Our proof of its "loss" lemma differs from SYLforge's. The relaxed seed itself is open. See SEED_CHALLENGE.md §2. An equivalent form at one fixed physical box, as a bound on a pressure difference, was added on 2026-12-27 (`SEM13B.pressure_iff_relaxed`; compiled on GitHub's machines in run 52103961790); it restates the open hypothesis. A sharper composition (`PuritySharp`, 2026-12-27) lowers the scale at which the relaxed seed gives the original one from 560L and 190L to 204L and 68L; it was compiled from scratch on GitHub's machines on 2026-12-28 (10,187/10,187 modules, `leanchecker` 190/190, run 52204696796). The sources with the credit lines added that day were compiled again the same way (run 52286205353, same counts). |
| Existence of the continuum object used by the bridge (**upstream result, not ours**) | ✅ Lean 4; official comparator accepts it on Linux (arm64) | We re-checked the upstream theorem `YangMills.jointExistence` (commit `c1bb5a5`). On 2026-12-20 the comparator, run with the upstream `Existence` selector, ended with `Lean default kernel accepts the solution`, `Your solution is okay!` and exit status 0. The theorem depends only on propext, Classical.choice and Quot.sound. An earlier macOS rebuild also succeeded. See [Existence check](#existence-check) for how our run differed from the upstream instructions. The upstream theorem alone gives vacuum uniqueness only per phase. |
| Strong-coupling polymer endpoint (SC-R) | 🔶 | |
| Weak-coupling one-loop block computations (BAR chain) | ✅ numerics reproduced; one auxiliary coercivity lemma proved | Auxiliary tools only, not a step toward the seed by themselves. |
| **The seed on the continuum trajectory** | 🧱 **OPEN** | See SEED_CHALLENGE.md. |

## Known limitations (read before citing)
1. The seed at the coupling relevant for the continuum construction is open. All strong-coupling results are at fixed lattice spacing.
2. What is known about non-triviality of the continuum limit is limited. The upstream statement includes short-distance conditions on the trace field (`TraceTest`). From them we derived in Lean that every limit it produces has a state orthogonal to the vacuum with nonzero energy-momentum. This rules out a theory containing only the vacuum. It does not give a mass gap, and we have not proved separately that the limit is interacting (non-Gaussian). The Lean files are in [`bridge/EX02/`](../bridge/EX02) and do not use the seed. (An earlier version of this page said that non-triviality depends on the seed. That was wrong.) S. Ohta ([arXiv:2612.40437](https://arxiv.org/abs/2612.40437), 24 Dec 2026) proves the same conclusion, which he calls finite mass, for the submission of 27 October, where it is harder: see limitation 6 and [RELATED_WORK.md](RELATED_WORK.md).
3. "Compiles in Lean" means the formal statements are proved. It does not by itself mean the formal statements match the physical problem; see the notes on statement fidelity.
4. Monte Carlo data, where mentioned, is never used as proof.
5. The finite-volume seed strategy predates this project (OpenAI families 215 and 268; Grover; rStation; Ursachi; Bhattacharjee et al., 4Y-M; Rajabu; SYLforge). Both the higher-dimensional recursion and the rectangular ratio D_ret appeared elsewhere first. See [RELATED_WORK.md](RELATED_WORK.md). No priority is claimed.
6. The formal sources in `bridge/` (the bridge, the single-phase theorem, the purity composition, `EX02`) are stated over the upstream submission of 4 November 2026 (`OpenAI-YM-20261104`, commit `c1bb5a5`). The Yang–Mills group's assessment of 10 November 2026 covers the earlier submission of 27 October; for the November submission the group's index lists a separate summary dated 25 November 2026. The two public specifications are not identical. For example, the November `TraceTest` (`lean/YangMills/CorrelationHierarchy.lean`) has a clause `linearInsertion`, which makes the correlations linear in a grade-four insertion. The October `TraceTest` (`ChallengeSpec.lean`, archive `OpenAI-YM-20261028` at commit `3456e5e`) has no such clause. Our `EX02` proof uses it. We have not restated the bridge over the October submission.

## Existence check
Run of 2026-12-20, following the upstream `NOTES.md`, with the pinned tool versions (Lean 4.32.0, comparator `07bc4ea`, lean4export `4e79152`, landrun `5ed4a3d`). Before the run, all 37,673 entries of the upstream `SOURCES.sha256` matched.

Differences from the upstream instructions:
- The tools were native arm64 builds, so their hashes are not the x86-64 hashes published upstream.
- The comparator ran in a Docker container (no network, no capabilities, unprivileged user, socket creation denied) instead of under `systemd-run`. The write-protection tests required by `NOTES.md` passed.
- The project had already been compiled in the same volume. It was not a fresh extraction.

Not covered: the upstream `Matching` selector was not run. The comparator checks the proof against the formal statement. It does not judge whether that statement matches the physical problem. It also says nothing about our bridge or the seed.

## How to contribute
Work on the seed (SEED_CHALLENGE.md) is the most valuable contribution. Reports of errors in any ✅ item are equally welcome.
