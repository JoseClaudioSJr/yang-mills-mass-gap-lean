# The Seed Challenge

*A self-contained finite-volume inequality for 4D SU(2) lattice gauge theory. If it is proved on the relevant coupling trajectory, the formally verified machinery of this project upgrades it to a mass gap statement. It is open.*

## 1. Setting
- Wilson lattice gauge theory with gauge group SU(2) on a 4D periodic box Λ = L × (2L)³ (time × space).
- Action β Σ_p (1 − ½ Re Tr U_p), with Haar measure on the links.
- T is the transfer matrix on the gauge-invariant Hilbert space of the spatial torus (2L)³.
- Z(t) = Tr T^t is the partition function of the box t × (2L)³.

## 2. The defect

  D_ret(L) = 2 log Z(L) − log Z(2L) = −log Tr(ρ_L²),  where ρ_L = T^L / Tr T^L.

D_ret(L) ≥ 0 is minus the log-purity of the "thermal state" at inverse temperature L.

**Seed:** there exists L ≥ 2 on the relevant trajectory with

  **D_ret(L) ≤ 0.008.**

**Relaxed target (conditional).** By a theorem of SYLforge ([one-box draft](https://github.com/SYLforge/yang-mills-spectral-tests/blob/main/papers/one-box.tex), "purity" theorem, rows L ≥ 256 and L ≥ 64), it suffices to show

  **D_ret(L) ≤ 0.058 for some even L ≥ 256**  (or D_ret(L) ≤ 0.055 for some L ≥ 64),

at a scale that is bounded in physical units. That theorem gives exponential decay of the excited weight on all larger tori. Hence D_ret ≤ 0.008 holds at scale about 553L (185L for the second row). The bridge then applies unchanged.
- This is SYLforge's result, not ours.
- Both rows and their composition with the bridge are now formalized in Lean (`bridge/Purity`, 2026-12-21): `SylWilson.bridge_of_relaxed_proved` takes the relaxed seed (D_ret ≤ 0.058, L ≥ 256) as its only hypothesis, and `bridge_of_relaxed64_proved` the second row. Standard axioms only. Our proof of the "loss" lemma differs from SYLforge's.
- So far this has been compiled only on the author's machine, and nobody else has read the proofs.

In terms of the reformulation below, the relaxed target allows about 3% of the thermal weight in excited states, against 0.4% for the original. It still requires L·Δ₁ ≳ 3.5.

## 3. What it means (exact reformulation)
Write the spectrum relative to the vacuum. The vacuum is simple by Perron–Frobenius. Set r_n = e^{−LΔ_n} and R = Σ_{n≥1} r_n. Then exactly

  D_ret = log[(1+R)² / (1 + Σ r_n²)],

and therefore

  log[(1+R)²/(1+R²)] ≤ D_ret ≤ 2 log(1+R).

So the seed holds essentially iff R ≤ 0.00401. The necessary and sufficient thresholds, 0.0040161 and 0.0040080, differ by 0.2%.

**In words:** at temperature T = 1/L, in a spatial box of side 2/T, at most about 0.4% of the thermal weight may sit in excited states. A necessary consequence is L·Δ₁ ≥ 5.517.

**Electric-flux sectors (SU(2)).** The centre ℤ₂ splits the physical space on the spatial torus into 8 sectors e ∈ (ℤ₂)³. Let Z_e(t) = Tr(P_e T^t), p_el = 1 − Z_0(L)/Z(L), and let D_0 be the defect of the neutral sector alone. Then exactly

  e^{−D_ret} = Σ_e q_e² e^{−D_e},  q_e = Z_e(L)/Z(L),

so D_ret ≤ D_0 − 2 log(1 − p_el). Since the vacuum is neutral, D_0 ≤ D_ret whenever D_ret < log 2. The sector traces sum to the public partition function; this is formalized in Lean in our internal files. Thresholds:

| Target | Sufficient (example split) | Necessary |
|---|---|---|
| D_ret ≤ 0.008 | D_0 ≤ 0.0059 and p_el ≤ 0.001 | D_0 ≤ 0.008 and p_el ≤ 0.00401 |
| D_ret ≤ 0.058 (relaxed) | D_0 ≤ 0.030 and p_el ≤ 1.39% | D_0 ≤ 0.058 and p_el ≤ 2.91% |

The necessary bound on p_el follows from e^{−D_ret} ≤ (1−p_el)² + p_el².

The split does not make the problem easier. The neutral condition is the seed again, up to constants. The electric condition amounts to confinement of electric flux: for every nontrivial temporal twist m, the twisted partition function must satisfy Z_twist(m)/Z ≥ 1 − ε, with ε ≤ 0.0158 for the relaxed split. This is the centre-vortex route (Tomboulis; see the criticism by Ito–Seiler).

## 4. Controls (why this is hard)

| Model | D_ret as L → ∞ |
|---|---|
| Free lattice photon (U(1), 2 polarizations, k ≠ 0) | ≈ 1.946 (scale invariant) |
| Free SU(2) (3 colours, same approximation) | ≈ 5.84 |
| Target | 0.008 (relaxed, conditional: 0.058 at L ≥ 256) |

- A massless theory has a scale-invariant D_ret of order 1. The seed can therefore only hold at a scale where the theory has developed a gap: a box several correlation lengths wide.
- No argument that controls only scales where the running coupling is small can certify the seed. (This is a heuristic, conditional on small-volume perturbation theory.)
- Any argument must fail for 4D U(1) in its Coulomb phase.

## 5. What is known
- **Strong coupling.** The seed holds for Wilson SU(2) with β ≤ 0.6246, for large L. Audited, on paper.
- **Strong coupling, other work.** H. T. Rajabu (12 Dec 2026) proves log R_t = D_ret(t) < 0.022 for β ≤ 0.45 and t ≥ 460 on periodic tori. That meets the relaxed target in that range.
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
The formally verified bridge (Lean 4, standard axioms) turns the seed into a mass gap for the object produced by the existence component. Caveats apply; see STATUS.md.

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
