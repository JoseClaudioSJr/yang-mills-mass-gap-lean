import MassGapBridge.MixedRate

/-!
# Route (c) is sharp: the gap is equivalent to the rate of the mixed correlations

`MixedRate.lean` showed that the exponential rate of the mixed correlations `G_w(i s)` along
some sequence `s → ∞` gives the contract gaps. This file proves the converse, so the rate
criterion is an exact characterization.

* `projection_zero_invariant`: `P({0}) ψ` is translation invariant (its spectral measure is a
  multiple of `δ₀`), hence a multiple of the vacuum (W0 uniqueness).
* `diagonal_zero_of_orth`: for `ψ ⊥ Ω` the spectral measure has no atom at `p = 0`.
* `diagonal_low_of_gap`: with the contract energy gap at `Δ`, `μ_ψ{p⁰ < Δ} = 0` for `ψ ⊥ Ω`.
* `hasGapsAt_iff_wordExt_rate`: for `Δ > 0`, the contract energy and mass gaps at `Δ` hold
  **iff** for every word `w` and every `Δ' < Δ`, `‖G_w(i s)‖ ≤ C e^{-Δ' s}` along arbitrarily
  large `s`.

This is a characterization, not a proof of either side. Nothing is uniform in `N` or `p`.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Tube

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap

section Atom

variable {H : HilbertSpace} {Labels : FieldLabels} {T : WightmanTheory H Labels}

/-- The spectral measure of `P({0}) ψ` is `μ_ψ({0}) δ₀`. -/
theorem diagonal_projection_zero (ψ : H.carrier) :
    T.energyMomentum.diagonal (T.energyMomentum.projection {0} ψ) =
      (T.energyMomentum.diagonal ψ {0}) • Measure.dirac 0 := by
  ext A hA
  have h := Spectral.diagonal_projection_real T.energyMomentum hA (measurableSet_singleton 0) ψ
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases h0 : (0 : Spacetime) ∈ A
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h0)] at h
    simp only [h0, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [measureReal_def, measureReal_def] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h
  · rw [Set.inter_singleton_eq_empty.2 h0, measureReal_empty] at h
    simp only [h0, not_false_eq_true, Set.indicator_of_notMem, mul_zero]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h

/-- `P({0}) ψ` is translation invariant. -/
theorem projection_zero_invariant (hT : T.W0) (ψ : H.carrier) (x : Spacetime) :
    T.translations.operator x (T.energyMomentum.projection {0} ψ) =
      T.energyMomentum.projection {0} ψ := by
  set χ := T.energyMomentum.projection {0} ψ
  set U := T.translations.operator x
  have hc : inner ℂ χ (U χ) = ((‖χ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hT.spectralRepresentation, diagonal_projection_zero, charFun_apply,
      integral_smul_measure, integral_dirac]
    have hr := Spectral.diagonal_real_eq T.energyMomentum (measurableSet_singleton 0) ψ
    rw [measureReal_def] at hr
    simp [χ, hr]
  have hU : ‖U χ‖ = ‖χ‖ := T.translations.unitary x χ
  have h1 := @norm_sub_sq ℂ _ _ _ _ (U χ) χ
  rw [hU, ← inner_conj_symm, hc] at h1
  simp only [conj_ofReal, RCLike.re_to_complex, Complex.ofReal_re] at h1
  have h2 : ‖U χ - χ‖ ^ 2 = 0 := by rw [h1]; ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))

/-- `P({0}) Ω = Ω`. -/
theorem projection_zero_vacuum (hT : T.Axioms) :
    T.energyMomentum.projection {0} T.fields.vacuum.1 = T.fields.vacuum.1 := by
  set Ω := T.fields.vacuum.1
  set P := T.energyMomentum.projection {0}
  have hΩ : ‖Ω‖ = 1 := hT.w1.domain.normalizedVacuum
  have hP : ‖P Ω‖ ^ 2 = 1 := by
    rw [← Spectral.diagonal_real_eq T.energyMomentum (measurableSet_singleton 0),
      diagonal_vacuum hT, measureReal_def,
      Measure.dirac_apply' _ (measurableSet_singleton 0)]
    simp
  have hi : inner ℂ Ω (P Ω) = ((‖P Ω‖ ^ 2 : ℝ) : ℂ) :=
    Spectral.inner_projection_self T.energyMomentum (measurableSet_singleton 0) Ω
  have h1 := @norm_sub_sq ℂ _ _ _ _ Ω (P Ω)
  rw [hi, hΩ, hP] at h1
  simp only [ofReal_one, RCLike.re_to_complex, Complex.one_re] at h1
  have h2 : ‖Ω - P Ω‖ ^ 2 = 0 := by rw [h1]; ring
  exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))).symm

/-- **No atom at `p = 0` orthogonally to the vacuum.** -/
theorem diagonal_zero_of_orth (hT : T.Axioms) {ψ : H.carrier}
    (h : inner ℂ T.fields.vacuum.1 ψ = 0) : T.energyMomentum.diagonal ψ {0} = 0 := by
  set Ω := T.fields.vacuum.1
  set P := T.energyMomentum.projection {0}
  obtain ⟨a, ha⟩ := hT.w0.uniqueVacuum (P ψ) fun x => projection_zero_invariant hT.w0 ψ x
  have hΩ : ‖Ω‖ = 1 := hT.w1.domain.normalizedVacuum
  have hinner : inner ℂ Ω (P ψ) = 0 := by
    have h3 := ContinuousLinearMap.adjoint_inner_right (T.energyMomentum.projection {0}) Ω ψ
    rw [T.energyMomentum.selfAdjoint (measurableSet_singleton 0),
      projection_zero_vacuum hT] at h3
    exact h3.trans h
  have ha0 : a = 0 := by
    rw [← ha, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ] at hinner
    simpa using hinner
  have hP0 : P ψ = 0 := by rw [← ha, ha0, zero_smul]
  have hr := Spectral.diagonal_real_eq T.energyMomentum (measurableSet_singleton 0) ψ
  rw [hP0, norm_zero] at hr
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (by simpa using hr)

/-- **Gap ⇒ no low spectrum** orthogonally to the vacuum. -/
theorem diagonal_low_of_gap (hT : T.Axioms) {Δ : ℝ} (hgap : HasEnergyGapAt T Δ)
    {ψ : H.carrier} (h : inner ℂ T.fields.vacuum.1 ψ = 0) :
    T.energyMomentum.diagonal ψ {p | time p < Δ} = 0 := by
  set μ := T.energyMomentum.diagonal ψ
  have hmeasL : MeasurableSet (lowEnergyRegion Δ) :=
    (measurableSet_lt measurable_const continuous_time.measurable).inter
      (measurableSet_lt continuous_time.measurable measurable_const)
  have hl : μ (lowEnergyRegion Δ) = 0 :=
    (Spectral.projection_eq_zero_iff _ hmeasL).1 hgap.2 ψ
  have h0 : μ {0} = 0 := diagonal_zero_of_orth hT h
  have hc : μ forwardConeᶜ = 0 :=
    (Spectral.projection_eq_zero_iff _ measurableSet_forwardCone.compl).1
      hT.w0.positiveEnergy ψ
  refine measure_mono_null (t := (lowEnergyRegion Δ ∪ {0}) ∪ forwardConeᶜ) ?_
    (measure_union_null (measure_union_null hl h0) hc)
  intro p hp
  have hp' : time p < Δ := hp
  by_cases hcone : p ∈ forwardCone
  · rcases lt_or_ge 0 (time p) with hpos | hnp
    · exact Or.inl (Or.inl ⟨hpos, hp'⟩)
    · exact Or.inl (Or.inr (RegionGlue.eq_zero_of_cone_time_nonpos hcone hnp))
  · exact Or.inr hcone

/-- No mass below `Δ` gives `heat ψ s ≤ μ_ψ(ℝ⁴) e^{-Δ s}`. -/
theorem heat_le_of_low_null (hT : T.W0) (ψ : H.carrier) {Δ : ℝ}
    (hlow : T.energyMomentum.diagonal ψ {p | time p < Δ} = 0) {s : ℝ} (hs : 0 ≤ s) :
    heat T ψ s ≤ (T.energyMomentum.diagonal ψ).real univ * Real.exp (-(Δ * s)) := by
  set μ := T.energyMomentum.diagonal ψ
  have hae : ∀ᵐ p ∂μ, Δ ≤ time p := by
    have := measure_eq_zero_iff_ae_notMem.1 hlow
    filter_upwards [this] with p hp
    simpa using hp
  calc heat T ψ s = ∫ p, Real.exp (-(s * time p)) ∂μ := rfl
    _ ≤ ∫ _, Real.exp (-(Δ * s)) ∂μ := by
        refine integral_mono_ae (integrable_exp_heat hT ψ hs) (integrable_const _) ?_
        filter_upwards [hae] with p hp
        exact Real.exp_le_exp.2 (by nlinarith)
    _ = μ.real univ * Real.exp (-(Δ * s)) := by
        rw [integral_const, smul_eq_mul]

theorem inner_vacuum_centerL (hT : T.Axioms) (x : H.carrier) :
    inner ℂ T.fields.vacuum.1 (centerL T.fields.vacuum.1 x) = 0 := by
  rw [centerL_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    hT.w1.domain.normalizedVacuum]
  simp

end Atom

section Words

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- **Gap ⇒ uniform decay of the mixed correlations.** -/
theorem wordExt_decay_of_gap {Δ : ℝ} (hgap : HasEnergyGapAt A Δ)
    (w : List (T.labels.carrier × TestFunction)) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ s : ℝ, 0 ≤ s →
      ‖wordExt S w ((s : ℂ) * I)‖ ≤ Cw * Real.exp (-(Δ * s)) := by
  set ψ := centerL A.fields.vacuum.1 (A.fields.vector w).1
  refine ⟨(A.energyMomentum.diagonal ψ).real univ, measureReal_nonneg, fun s hs => ?_⟩
  rw [wordExt_imag_eq_heat S w hs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (heat_nonneg' _ _ _)]
  exact heat_le_of_low_null S.axioms.w0 ψ
    (diagonal_low_of_gap S.axioms hgap (inner_vacuum_centerL S.axioms _)) hs

/-- **Characterization.** For `Δ > 0`, the contract gaps at `Δ` hold iff every mixed
correlation has exponential rate `Δ' ` along arbitrarily large `s`, for every `Δ' < Δ`. -/
theorem hasGapsAt_iff_wordExt_rate {Δ : ℝ} (hΔ : 0 < Δ) :
    (HasEnergyGapAt A Δ ∧ HasMassGapAt A Δ) ↔
      ∀ w : List (T.labels.carrier × TestFunction), ∀ Δ' < Δ, ∃ Cw : ℝ,
        ∃ᶠ s : ℝ in atTop, ‖wordExt S w ((s : ℂ) * I)‖ ≤ Cw * Real.exp (-(Δ' * s)) := by
  constructor
  · rintro ⟨hE, -⟩ w Δ' hΔ'
    obtain ⟨Cw, hC0, hC⟩ := wordExt_decay_of_gap S hE w
    refine ⟨Cw, (eventually_ge_atTop (0 : ℝ)).mono (fun s hs => ?_) |>.frequently⟩
    refine (hC s hs).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
    nlinarith
  · exact hasGapsAt_of_wordExt_rate S hΔ

end Words

end MassGapBridge.Tube
