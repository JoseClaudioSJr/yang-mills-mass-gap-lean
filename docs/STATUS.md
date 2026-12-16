# Project status

*Last updated: 2026-12-16. This file is updated as results are audited. Labels are strict: nothing moves to ✅ without an independent audit.*

**What this project is NOT.** It is not a solution of the Yang–Mills mass gap problem. It is a reduction of that problem to one explicit finite-volume inequality, the "seed", together with formal (Lean 4) verification of the reduction. The seed is open, and we believe it contains the core difficulty of the problem.

*Formal sources for the bridge, the E8 machine and PURE-1/2/3 are in [`bridge/`](../bridge/README.md), with a verification record in [`bridge/VERIFICATION.md`](../bridge/VERIFICATION.md).*

## Legend
- ✅ **Proved and audited.** Independent audit done, and machine-checked where stated.
- 🔶 **Proved, audit pending.** Paper proof exists but is not yet independently audited.
- ⏳ **In verification.**
- 🧱 **Open.**

## Components

| Component | Status | Notes |
|---|---|---|
| Bridge: seed ⇒ mass gap (conditional theorem) | ✅ Lean 4, standard axioms only (propext, Classical.choice, Quot.sound); sources in `bridge/` | The theorem is conditional on the seed. Vacuum uniqueness is per phase, not globally. |
| Physical sectors and amplification (E8 machine, PURE-1/2/3) | ✅ Lean 4 | Seed D_ret(L) ≤ 0.008 ⇒ electric and neutral targets at scale 4L. |
| Seed holds at strong coupling (Wilson SU(2), β ≤ 0.6246, large L) | ✅ paper, audited | Strong coupling only. It says nothing about the continuum trajectory. |
| Relaxed seed threshold: D_ret ≤ 0.058 at some L ≥ 256 suffices (SYLforge "purity" theorem + composition with `SeedData`) | ✅ paper, internally checked; **external result, credited to SYLforge** | Not formalized. Our check has not been reviewed by anyone else. The original 0.008 remains the formal hypothesis of the bridge. See SEED_CHALLENGE.md §2. |
| Existence of the continuum object used by the bridge | ⏳ compiles; axioms checked | An independent macOS rebuild of the upstream existence theorem `YangMills.jointExistence` succeeded (rc=0, 18654 jobs). It depends only on propext, Classical.choice and Quot.sound. This is not the official Linux comparator run. Open caveats: non-triviality of the limit, and vacuum uniqueness per phase. |
| Strong-coupling polymer endpoint (SC-R) | 🔶 | |
| Weak-coupling one-loop block computations (BAR chain) | ✅ numerics reproduced; one auxiliary coercivity lemma proved | Auxiliary tools only, not a step toward the seed by themselves. |
| **The seed on the continuum trajectory** | 🧱 **OPEN** | See SEED_CHALLENGE.md. |

## Known limitations (read before citing)
1. The seed at the coupling relevant for the continuum construction is open. All strong-coupling results are at fixed lattice spacing.
2. Non-triviality of the continuum limit is not proved inside the existence component. It is delegated to a contract that ultimately depends on the seed.
3. "Compiles in Lean" means the formal statements are proved. It does not by itself mean the formal statements match the physical problem; see the notes on statement fidelity.
4. Monte Carlo data, where mentioned, is never used as proof.
5. The finite-volume seed strategy predates this project (OpenAI family 268; Grover; rStation; Ursachi; Bhattacharjee et al., 4Y-M; Rajabu; SYLforge). Both the higher-dimensional recursion and the rectangular ratio D_ret appeared elsewhere first. See [RELATED_WORK.md](RELATED_WORK.md). No priority is claimed.

## How to contribute
Work on the seed (SEED_CHALLENGE.md) is the most valuable contribution. Reports of errors in any ✅ item are equally welcome.
