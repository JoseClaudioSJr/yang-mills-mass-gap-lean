# The Seed Challenge

*A self-contained finite-volume inequality for 4D SU(2) lattice gauge theory. If it is proved on the relevant coupling trajectory, the formally verified machinery of this project upgrades it to a mass gap statement. It is open.*

*Updated 2026-12-21: the target is now **D_ret ≤ 0.058** (for some L ≥ 256). The earlier threshold 0.008 is no longer needed, because SYLforge's purity theorem, now formalized in Lean, bridges the gap (§2).*

*Updated 2027-01-02: under an external doubling law of E. Boston III, **D_ret ≤ 0.15** at some L ≥ 1 would suffice (§2). In this repository that law is an explicit hypothesis, so the target stated below is unchanged.*

## 1. Setting
- Wilson lattice gauge theory with gauge group SU(2) on a 4D periodic box Λ = L × (2L)³ (time × space).
- Action β Σ_p (1 − ½ Re Tr U_p), with Haar measure on the links.
- T is the transfer matrix on the gauge-invariant Hilbert space of the spatial torus (2L)³.
- Z(t) = Tr T^t is the partition function of the box t × (2L)³.

## 2. The defect

  D_ret(L) = 2 log Z(L) − log Z(2L) = −log Tr(ρ_L²),  where ρ_L = T^L / Tr T^L.

D_ret(L) ≥ 0 is minus the log-purity of the "thermal state" at inverse temperature L.

**Seed (current target):** on the relevant trajectory, at a scale bounded in physical units, there exists an L ≥ 256 with

  **D_ret(L) ≤ 0.058**

(or, alternatively, some L ≥ 64 with D_ret(L) ≤ 0.055).

As a formal hypothesis this is a family of inequalities, not a single one: the inequality is required for each of the four choices of the short axis, for every sufficiently fine lattice and for infinitely many periods, and the coupling changes with the lattice. The second item below gives the exact form.

**Why 0.058 suffices.** The bridge was first proved from the stronger condition D_ret ≤ 0.008. A theorem of SYLforge ([one-box draft](https://github.com/SYLforge/yang-mills-spectral-tests/blob/main/papers/one-box.tex), "purity" theorem, rows L ≥ 256 and L ≥ 64) gives exponential decay of the excited weight on all larger tori. Hence D_ret ≤ 0.058 at L implies D_ret ≤ 0.008 at scale 204L (68L for the second row), which is still bounded in physical units. The bridge then applies unchanged. These factors come from the Lean module `PuritySharp` (2026-12-27), which keeps the constant in the bound of the purity proof. By exact rational arithmetic (not formalized), 203 and 67 are not enough for that bound. The first composition, which is still the one behind `bridge_of_relaxed_proved`, uses the decay rate alone and has the factors 560 and 190. The gap guaranteed by the bridge is smaller by the same factor, because it is inversely proportional to the physical scale of the seed.
- This is SYLforge's result, not ours.
- Both rows and their composition with the bridge are formalized in Lean (`bridge/Purity`, 2026-12-21): `SylWilson.bridge_of_relaxed_proved` has the relaxed seed `E7SYL.RelaxedSeedG` as its only hypothesis about the theory, and `bridge_of_relaxed64_proved` the second row. The relaxed seed is more than the inequality at one L: for one realized construction it asks for a single δ ≤ 0.058, a single physical length ℓ and an infinite set of periods such that, for each of these periods and every sufficiently fine lattice, D_ret ≤ δ holds at some scale b₀ ≥ 256 with a·b₀ ≤ ℓ. No parity condition on L is needed. In SYLforge's paper evenness belongs to the information test (their Theorem 1), not to the purity theorem. Standard axioms only. Our proof of the "loss" lemma differs from SYLforge's. `PuritySharp.bridge204` and `PuritySharp.bridge68` give the conclusion with the scale explicit: for relaxed seed data at physical length ℓ, the gaps hold at `gapTarget(204·ℓ)` (second row: `gapTarget(68·ℓ)`).
- The `Purity` modules compiled from scratch on GitHub's machines (run 50726392771, `leanchecker` 175/175). Nobody else has read the proofs yet. `PuritySharp` was compiled the same way on 2026-12-28 (run 52204696796, `leanchecker` 190/190). The current text of the sources, with the credit lines added that day, was compiled again in run 52286205353 (`leanchecker` 190/190).

The original threshold **0.008** remains a valid, stronger target, and proving it for some L ≥ 2, under the same conditions on the trajectory and the scale, also suffices.

**A larger threshold through an external doubling law (added 2027-01-02).** The Lean development of E. Boston III ([Clay-Complete-Yang-Mills-III](https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III), commit `38022b0`, module `Aperanton.MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D`, theorem `wilson_box_under_the_mirrors`) states, for every compact group, every representation and every β ≥ 0: if D_ret(L) < 31/200, then D_ret(2L) ≤ (32/5)·D_ret(L)². A. Rivero pointed this route out to us (issue 1 of SYLforge's repository, 1 Jan 2027). Since 0.15 = (5/32)·(24/25), seven doublings give D_ret(128L) ≤ (5/32)·(24/25)¹²⁸ ≈ 0.00084 ≤ 0.008. So D_ret ≤ 0.15 at some L, with no lower bound on L, would give the original seed at scale 128L, and the bridge would apply unchanged.
- This is Boston's result, not ours. His repository states that the continuum existence and mass-gap endpoint remains open.
- In this repository the law is the explicit hypothesis `MirrorDoubling.MirrorLaw` (`bridge/Purity/MirrorDoubling.lean`). It is not proved here and it is not an axiom. Under it, `MirrorDoubling.pregain` gives the step from 3/20 to 0.008 at 128 times the scale, and `MirrorDoubling.bridge_of_mirror` gives the gaps at `gapTarget(128·ℓ)` for a realized construction with seed data δ ≤ 3/20 at scales b₀ ≥ 1. Standard axioms only. The purity theorem is not used on this route.
- We compiled the source module on the author's machine on 2027-01-02 (Lean `v4.35.0`, exit status 0). Its theorems `wilson_box_under_the_mirrors`, `defect_double_mirrors` and `cold_of_box_under_the_mirrors` depend only on `propext`, `Classical.choice` and `Quot.sound`. We did not run `leanchecker` on it and did not read its proofs. See `bridge/VERIFICATION.md`.
- The two developments cannot be linked as they are: the source uses another Lean version (the bridge uses `v4.32.0`) and its own definition of the lattice model. The passage from its statement to our hypothesis rests on three facts that we checked on paper only: the defect is nonnegative; the four defects, one for each short axis, are equal by the symmetry of the torus; the two normalizations of the Wilson weight give the same defect after a rescaling of β. Until this passage is formalized, the threshold 0.15 is conditional in this repository.
- A note by Rivero ([arivero/ym-gap](https://github.com/arivero/ym-gap), `notes/box-purity.md`, Section 2A, marked there as a working derivation) states a similar doubling from D_ret ≤ 4/25. It is on paper. We have not formalized it.

**How far can the threshold be relaxed?** These are our own observations (2026-12-21); nobody else has reviewed them.
- *The purity argument is already at its optimum.* In each step of the induction the three spatial sides grow and the excited weight grows with them, while the time step shrinks it. The barrier condition (`HypC` in `bridge/Purity/SylSpec.lean`) is exactly the infinitesimal balance condition, so it has no slack. The best threshold this argument can give is about **0.0594**, reached as L → ∞, from the fixed point log(1/r) = 3·C(r) with r ≈ 0.03064. The current value 0.058 is within 2.4% of it.
- *Within the same family of arguments* (growth of the excited weight with the spatial volume, and powers in time), even a cost exactly linear in the volume would give only φ(e⁻³) ≈ **0.0947**. The 3 is the number of spatial directions. That would require new versions of the "cross" and "loss" lemmas.
- *Absolute ceiling.* No criterion of the form "D_ret(L) ≤ c ⇒ decay", valid for every family with the symmetry and spectral properties used here, can have c ≥ **log 2 ≈ 0.693**. The family Z ≡ 2 (two degenerate vacua) has D_ret = log 2 at every scale and no decay. Between 0.0594 and log 2 the optimal threshold is unknown.
- *Beyond the purity argument.* The doubling law of the previous paragraph is a different argument. It uses the reflections and quarter turns of the spatial sides, and its threshold is 31/200 = 0.155. This does not contradict the first item, which concerns the purity induction only.
- *What it is worth.* By a rough numerical estimate (not a proof), 0.058 corresponds to a box of about 1.75 fm, 0.15 to about 1.6 fm and log 2 to about 1.3 fm. Even a threshold near log 2 would leave the seed at weak coupling.

## 3. What it means (exact reformulation)
Write the spectrum relative to the vacuum. The vacuum is simple by Perron–Frobenius. Set r_n = e^{−LΔ_n} and R = Σ_{n≥1} r_n. Then exactly

  D_ret = log[(1+R)² / (1 + Σ r_n²)],

and therefore

  log[(1+R)²/(1+R²)] ≤ D_ret ≤ 2 log(1+R).

So the seed D_ret ≤ 0.058 holds essentially iff R ≤ 0.0296. The necessary and sufficient thresholds, 0.029884 and 0.029425, differ by 1.5%.

**In words:** at temperature T = 1/L, in a spatial box of side 2/T, at most about 2.9% of the thermal weight may sit in excited states. A necessary consequence is L·Δ₁ ≥ 3.510.

| Target | R: sufficient / necessary | Excited weight | Necessary L·Δ₁ |
|---|---|---|---|
| D_ret ≤ 0.058 (L ≥ 256) | 0.029425 / 0.029884 | ≤ 2.9% | ≥ 3.510 |
| D_ret ≤ 0.055 (L ≥ 64) | 0.027882 / 0.028293 | ≤ 2.75% | ≥ 3.565 |
| D_ret ≤ 0.008 (original) | 0.0040080 / 0.0040161 | ≤ 0.4% | ≥ 5.517 |
| D_ret ≤ 0.15 (any L; conditional on the doubling law of §2) | 0.077884 / 0.081454 | ≤ 8% | ≥ 2.507 |

**Electric-flux sectors (SU(2)).** The centre ℤ₂ splits the physical space on the spatial torus into 8 sectors e ∈ (ℤ₂)³. Let Z_e(t) = Tr(P_e T^t), p_el = 1 − Z_0(L)/Z(L), and let D_0 be the defect of the neutral sector alone. Then exactly

  e^{−D_ret} = Σ_e q_e² e^{−D_e},  q_e = Z_e(L)/Z(L),

so D_ret ≤ D_0 − 2 log(1 − p_el). Since the vacuum is neutral, D_0 ≤ D_ret whenever D_ret < log 2. The sector traces sum to the public partition function; this is formalized in Lean in our internal files. Thresholds:

| Target | Sufficient (example split) | Necessary |
|---|---|---|
| D_ret ≤ 0.058 (current) | D_0 ≤ 0.030 and p_el ≤ 1.39% | D_0 ≤ 0.058 and p_el ≤ 2.91% |
| D_ret ≤ 0.008 (original) | D_0 ≤ 0.0059 and p_el ≤ 0.001 | D_0 ≤ 0.008 and p_el ≤ 0.00401 |

The necessary bound on p_el follows from e^{−D_ret} ≤ (1−p_el)² + p_el².

The split does not make the problem easier. The neutral condition is the seed again, up to constants. The electric condition amounts to confinement of electric flux: for every nontrivial temporal twist m, the twisted partition function must satisfy Z_twist(m)/Z ≥ 1 − ε, with ε ≤ 0.0158 for the split above. This is the centre-vortex route (Tomboulis; see the criticism by Ito–Seiler).

## 4. Controls (why this is hard)

| Model | D_ret as L → ∞ |
|---|---|
| Free lattice photon (U(1), 2 polarizations, k ≠ 0) | ≈ 1.946 (scale invariant) |
| Free SU(2) (3 colours, same approximation) | ≈ 5.84 |
| Target | 0.058 at some L ≥ 256 (original: 0.008) |

- A massless theory has a scale-invariant D_ret of order 1. The seed can therefore only hold at a scale where the theory has developed a gap: a box several correlation lengths wide.
- No argument that controls only scales where the running coupling is small can certify the seed. (This is a heuristic, conditional on small-volume perturbation theory.)
- Any argument must fail for 4D U(1) in its Coulomb phase.

## 5. What is known
- **Strong coupling.** D_ret < 0.008, hence also the current target, holds for Wilson SU(2) with β ≤ 0.6246, for large L. Audited internally, on paper.
- **Strong coupling, other work.** H. T. Rajabu (12 Dec 2026) proves log R_t = D_ret(t) < 0.022 for β ≤ 0.45 and t ≥ 460 on periodic tori. That meets the current target in that range.
- **Weak coupling.** Rigorous multiscale RG (Bałaban's programme) controls the flow only while the effective coupling is small.
- **The gap.** Between the end of perturbative RG control (effective coupling of order 1) and the entry of strong-coupling polymer expansions there is an intermediate-coupling regime with no known rigorous method.

## 6. Approaches we examined and set aside as shortcuts
These are reasons for setting them aside, not impossibility proofs.
- **Extending strong-coupling expansions:** limited radius of convergence.
- **Computer-assisted finite-volume bounds at the crossover:** of order 10⁶ dimensions, infeasible.
- **Pointwise Bakry–Émery curvature:** refuted for β ≳ 1/3.
- **Centre-vortex free energy:** equivalent to confinement, and covers only the electric part.
- **Loop equations:** rigorous only at strong coupling or large N.
- **Improving the amplification recurrence D(2L) ≤ 78 D(L)²:** cannot bring the free theory into the basin.
- **Migdal–Kadanoff bond moving:** the standard argument also "confines" U(1) (Ito–Seiler).

## 7. The concrete open step
Find a block-spin transformation Φ and a norm on the full effective action such that:
- for SU(2) effective actions at intermediate coupling, one step of Φ is a strict contraction toward strong coupling, with all generated interactions controlled;
- the same estimate provably fails for U(1) in the Coulomb phase.

## 8. What a proof would buy
The formally verified bridge (Lean 4, standard axioms), together with the formalized purity theorem, turns the seed D_ret ≤ 0.058 into a mass gap for the object produced by the existence component. Caveats apply; see STATUS.md.

## Related work
The seed belongs to a family of finite-size criteria built from purities of finite-volume partition functions. The mechanism and its gauge-theory analogue appeared before this project. See [RELATED_WORK.md](RELATED_WORK.md). In particular, the 4Y-M programme (Bhattacharjee et al.) reduces the 4D SU(2) gap to a finite-volume pressure bound that, by an unreviewed paper argument, appears to imply the seed stated here. H. T. Rajabu (12 Dec 2026) bounds the same rectangular ratio on periodic tori, with log R_t = D_ret(t), and proves the seed at strong coupling (β ≤ 0.45). That is fixed coupling, not the weak-coupling trajectory.

## References
- K. Osterwalder and E. Seiler, Ann. Phys. 110 (1978) 440.
- M. Lüscher, Nucl. Phys. B 219 (1983) 233.
- A. H. Guth, Phys. Rev. D 21 (1980) 2291.
- J. Fröhlich and T. Spencer, Commun. Math. Phys. 83 (1982) 411.
- E. T. Tomboulis, *Confinement for all values of the coupling in four-dimensional SU(2) gauge theory*, arXiv:0707.2179.
- K. R. Ito and E. Seiler, *Critical discussion of Tomboulis's approach to the confinement problem*, arXiv:0901.4246 (PoS Confinement8:034, 2008).
- J. Dimock, *Ultraviolet stability for QED in d=3*, arXiv:2009.01156.
