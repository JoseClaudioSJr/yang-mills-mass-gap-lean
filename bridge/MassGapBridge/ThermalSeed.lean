import MassGapBridge.ReplicaThermal

/-!
# MassGapBridge.ThermalSeed — Phase 2.3a (linking the thermal estimate to the seed)

Resolves obligation **O-2.2b-1**. Phase 2.2b proved, for any eigenbasis with `Spec λ`,
`λ_{j0} = 1` and an explicit bound `λᵢ ≤ r (i ≠ j0)`, the split and the estimate
`C_M(u) ≤ r^d C_M(u₀) + ½ √H √((Z−1)/Z)` (`thermalPackage_of_spec`).

Here `r` is **derived**, in the **same** eigenbasis that Phase 2.1 attaches to the concrete
operator (`KernelPackage`): no second basis witness is introduced and no basis independence is
used.

* `seededThermal_of_package`: from `KernelPackage hT ℓ N p` alone (no further hypothesis),
  in `KernelPackage`'s own basis `b` of `T = transferAt hT N p`:
  * `λᵢ = μᵢ/μ_{j0}` are the eigenvalues of `K = kernelAt hT N p`, `λ_{j0} = 1`;
  * `Spec λ`, where the summability `Σ λᵢᵗ < ∞` for `t ≥ 2` comes from the corridor trace
    identity `R5.hasSum_trace_transferOp_pow`, which holds for **every** Hilbert basis;
  * `λᵢ ≤ r_N := e^{−a_N · gapTarget ℓ}` for `i ≠ j0`, from `KernelPackage`'s contraction of `Ω⊥`;
  * the Phase 2.1 thermal residual: `Z_n = Σ λᵢⁿ = partition / ‖T‖ⁿ` and
    `0 ≤ Z_n − 1 ≤ ε_p := e^{−gapTarget ℓ · P_p}/39` (`n` = slice side = period);
    hence `(Z_n² − 1)/Z_n² ≤ ε_p (2 + ε_p)` (the thermal factor of 2.2b when `M = n`);
  * `ThermalPackage` with this `r_N`, for every bounded `A` and admissible `s, u₀, d, v, w, w'`.
* `seededThermal_of_seed`: under `RectangularSeedAt C ℓ`, along the contract's ordered
  quantifiers `∀ᶠ p, 2ℓ ≤ P_p → ∀ᶠ N`, `KernelPackage ∧ SeededThermal` (via
  `transferKernel_of_seed`), and `r_N < 1`.

The seed enters only through `transferKernel_of_seed` (Phase 2.1). `H` is still not identified
with a physical moment (Phase 2.3c).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace MassGapBridge

open MeasureTheory Filter
open YangMills YangMills.Wilson
open YangMillsMassGap YangMillsMassGap.PublicBridge
open TransferKernel Replica

namespace ThermalSeed

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

/-- `r_N = e^{−a_N · gapTarget ℓ} < 1` for `ℓ > 0`. -/
theorem rate_lt_one (C : WilsonFamily g) {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) :
    Real.exp (-(C.mesh N * gapTarget ℓ)) < 1 := by
  rw [← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]
  have hmesh_pos : 0 < C.mesh N := by
    unfold WilsonFamily.mesh
    have : (0 : ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
    positivity
  exact mul_pos hmesh_pos (gapTarget_pos hℓ)

/-- The thermal factor: if `1 ≤ z ≤ 1 + ε` then `(z² − 1)/z² ≤ ε (2 + ε)`. -/
theorem thermal_factor_le {z ε : ℝ} (hz : 1 ≤ z) (hzε : z - 1 ≤ ε) :
    (z ^ 2 - 1) / z ^ 2 ≤ ε * (2 + ε) := by
  have hz2 : 1 ≤ z ^ 2 := by nlinarith
  have h0 : 0 ≤ z ^ 2 - 1 := by linarith
  calc (z ^ 2 - 1) / z ^ 2 ≤ z ^ 2 - 1 := div_le_self h0 hz2
    _ = (z - 1) * (z + 1) := by ring
    _ ≤ ε * (2 + ε) := by
        have hε : 0 ≤ ε := by linarith
        exact mul_le_mul hzε (by linarith) (by linarith) hε

/-- **Phase 2.3a package at `(N, p)`**, in `KernelPackage`'s own eigenbasis. -/
def SeededThermal (hT : WilsonTrajectory B C) (ℓ : ℝ) (N p : ℕ) : Prop :=
  ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g (SeedPublic.side C N p))) (μ : ι → ℝ)
    (j0 : ι),
    -- the basis is an eigenbasis of the actual `T` (as in `KernelPackage`) ...
    (∀ i, transferAt hT N p (b i) = (μ i : ℂ) • b i) ∧ μ j0 = ‖transferAt hT N p‖ ∧
    -- ... and of `K`, with eigenvalues `λᵢ = μᵢ/μ_{j0}`
    (∀ i, kernelAt hT N p (b i) = ((μ i / μ j0 : ℝ) : ℂ) • b i) ∧
    (fun i => μ i / μ j0) j0 = 1 ∧ Spec (fun i => μ i / μ j0) ∧
    -- the derived spectral bound `λᵢ ≤ r_N`
    (∀ i, i ≠ j0 → μ i / μ j0 ≤ Real.exp (-(C.mesh N * gapTarget ℓ))) ∧
    -- the Phase 2.1 thermal residual, in the same basis
    Zs (fun i => μ i / μ j0) (SeedPublic.side C N p) =
      partition g C.haar (C.beta N p) (cube (cubeSide C N p)) /
        ‖transferAt hT N p‖ ^ SeedPublic.side C N p ∧
    0 ≤ Zs (fun i => μ i / μ j0) (SeedPublic.side C N p) - 1 ∧
    Zs (fun i => μ i / μ j0) (SeedPublic.side C N p) - 1 ≤
      (1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val)) ∧
    (Zs (fun i => μ i / μ j0) (SeedPublic.side C N p) ^ 2 - 1) /
        Zs (fun i => μ i / μ j0) (SeedPublic.side C N p) ^ 2 ≤
      (1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val)) *
        (2 + (1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val))) ∧
    -- the Phase 2.2b package with the derived rate
    ∀ (A : SliceSpace g (SeedPublic.side C N p) →L[ℂ] SliceSpace g (SeedPublic.side C N p))
      (s u0 d v w w' : ℕ), 2 ≤ w → 2 * s + (u0 + d) + v + w + w' = 2 * v →
      ThermalPackage b (fun i => μ i / μ j0) A j0 (Real.exp (-(C.mesh N * gapTarget ℓ)))
        s u0 d v w w'

/-- **From `KernelPackage` to the thermal package** (no further hypothesis; same basis). -/
theorem seededThermal_of_package (hT : WilsonTrajectory B C) {ℓ : ℝ} {N p : ℕ}
    (hK : KernelPackage hT ℓ N p) : SeededThermal hT ℓ N p := by
  set n := SeedPublic.side C N p with hn
  have hβ := (SeedPublic.beta_pos hT N p).le
  obtain ⟨-, -, hnpos, ι, b, μ, j0, hb, hμ, hj0, -, -, -, -, hcontr, -, -, htrK, hres0, hres⟩ :=
    hK
  have hpos : 0 < μ j0 := hj0 ▸ hnpos
  have hnT : ‖transferAt hT N p‖ = μ j0 := hj0.symm
  have hKeq : kernelAt hT N p = normalize (transferAt hT N p) (μ j0) := by
    rw [kernelAt, normalizedTransfer, ← hnT]
    rfl
  have hKb : ∀ i, kernelAt hT N p (b i) = ((μ i / μ j0 : ℝ) : ℂ) • b i := fun i => by
    rw [hKeq]
    exact normalize_apply_eigen b hb (μ j0) i
  have h1 : (fun i => μ i / μ j0) j0 = 1 := div_self hpos.ne'
  -- `Spec` in this basis, from the trace identity valid for every Hilbert basis
  have hsum : ∀ t, 2 ≤ t → Summable fun i => μ i ^ t := by
    intro t ht
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
    have hs : Summable (fun i => inner ℂ (b i) ((transferAt hT N p ^ (m + 2)) (b i))) :=
      (R5.hasSum_trace_transferOp_pow (G := toUGroup g) (S := ![n, n, n]) hβ b m).summable
    have hf : (fun i => inner ℂ (b i) ((transferAt hT N p ^ (m + 2)) (b i))) =
        fun i => ((μ i ^ (m + 2) : ℝ) : ℂ) := by
      funext i
      rw [EigenBasis.pow_apply_eigen _ (hb i), inner_smul_right, inner_self_basis, mul_one]
      push_cast
      rfl
    rw [hf] at hs
    exact Complex.summable_ofReal.1 hs
  have hl : Spec (fun i => μ i / μ j0) :=
    { nonneg := fun i => div_nonneg (hμ i).1 hpos.le
      le_one := fun i => (div_le_one hpos).2 (hμ i).2
      summable := fun t ht => by
        have := (hsum t ht).div_const (μ j0 ^ t)
        simpa only [div_pow] using this }
  -- the derived spectral bound
  set r := Real.exp (-(C.mesh N * gapTarget ℓ)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hrat : ∀ i, i ≠ j0 → μ i / μ j0 ≤ r := by
    intro i hi
    have horth : inner ℂ (b j0) (b i) = 0 := b.orthonormal.2 (Ne.symm hi)
    have h := hcontr (b i) horth
    rw [hKb i, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hl.nonneg i),
      b.orthonormal.1 i, mul_one, mul_one] at h
    exact h
  -- the thermal residual in the same basis
  have hZn : HasSum (fun i => (μ i / μ j0) ^ n)
      (partition g C.haar (C.beta N p) (cube (cubeSide C N p)) / ‖transferAt hT N p‖ ^ n) := by
    have hf : (fun i => inner ℂ (b i) ((kernelAt hT N p ^ n) (b i))) =
        fun i => (((μ i / μ j0) ^ n : ℝ) : ℂ) := by
      funext i
      rw [EigenBasis.pow_apply_eigen _ (hKb i), inner_smul_right, inner_self_basis, mul_one]
      push_cast
      rfl
    have h := htrK
    rw [hf] at h
    exact Complex.hasSum_ofReal.1 h
  have hZeq : Zs (fun i => μ i / μ j0) n =
      partition g C.haar (C.beta N p) (cube (cubeSide C N p)) / ‖transferAt hT N p‖ ^ n :=
    hZn.tsum_eq
  have hZ1 : 1 ≤ Zs (fun i => μ i / μ j0) n := by
    have h := le_hasSum hZn j0 fun j _ => pow_nonneg (hl.nonneg j) n
    rw [show (μ j0 / μ j0) ^ n = 1 by rw [div_self hpos.ne', one_pow], ← hZeq] at h
    exact h
  have hres' : Zs (fun i => μ i / μ j0) n - 1 ≤
      (1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val)) := by
    rw [hZeq]; exact hres
  refine ⟨ι, b, μ, j0, hb, hj0, hKb, h1, hl, hrat, hZeq, by rw [hZeq]; exact hres0, hres',
    thermal_factor_le hZ1 hres', fun A s u0 d v w w' hw hM =>
      thermalPackage_of_spec b A hl h1 hr0 hrat s u0 d hw hM⟩

/-- **Phase 2.3a main theorem.** Under the contract seed, along the contract's ordered
quantifiers, the Phase 2.1 package and the Phase 2.2b thermal package hold for the actual
normalized Wilson transfer operator, in one and the same eigenbasis, with the derived rate
`r_N = e^{−a_N·gapTarget ℓ} < 1`. -/
theorem seededThermal_of_seed (hT : WilsonTrajectory B C) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : RectangularSeedAt C ℓ) :
    ∀ᶠ p in atTop, 2 * ℓ ≤ (C.period p).val → ∀ᶠ N in atTop,
      KernelPackage hT ℓ N p ∧ SeededThermal hT ℓ N p ∧
        Real.exp (-(C.mesh N * gapTarget ℓ)) < 1 :=
  (transferKernel_of_seed hT hℓ h).mono fun _ hp hper =>
    (hp hper).mono fun N hK => ⟨hK, seededThermal_of_package hT hK, rate_lt_one C hℓ N⟩

end ThermalSeed

end MassGapBridge
