import YangMillsMassGap.Equivalence

/-!
# Exponential decay on a total family implies the energy gap

`heat T ψ t = ∫ e^{-t p⁰} dμ_ψ(p)` is the spectral form of `⟨ψ, e^{-tH} ψ⟩`
(the public API has no operator `e^{-tH}`, only the joint spectral measure).

Main result, `energyGap_of_decay`: if every vector of a set `S` decays at the
common rate `Δ`, i.e. `heat T φ t ≤ A_φ e^{-Δ t}` for `t ≥ 0` (constants may
depend on `φ`), and the closed span of `S` contains `Ω^⊥`, then `EnergyGap T Δ`.

No parallelogram estimate is needed to pass from `S` to its span: decay of a
single vector already forces `P(E) φ = 0` for `E = {p ≠ 0, p⁰ < Δ}`, and
`{φ | P(E) φ = 0}` is a closed subspace. The vacuum contributes nothing because
its spectral measure is `δ₀` (translation invariance and `‖Ω‖ = 1`).

On the Euclidean side, `S` must be total in `Ω^⊥`: two-point functions of single
local fields are not enough in general; products of local observables
(polynomials, by Reeh–Schlieder/OS reconstruction) are.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap

open YangMills MeasureTheory Measure Set Filter Topology

/-! ## A measure lemma -/

/-- A finite measure on spacetime carried by `p⁰ ≥ 0` whose Laplace transform in
`p⁰` decays like `e^{-Δ t}` gives no mass to `{p⁰ < Δ}`. -/
theorem measure_timeLow_eq_zero {μ : Measure Spacetime} [IsFiniteMeasure μ]
    (hneg : μ {p | time p < 0} = 0) {Δ A : ℝ}
    (hdecay : ∀ t : ℝ, 0 ≤ t → ∫ p, Real.exp (-(t * time p)) ∂μ ≤ A * Real.exp (-(Δ * t))) :
    μ {p | time p < Δ} = 0 := by
  have hint : ∀ t : ℝ, 0 ≤ t →
      Integrable (fun p : Spacetime => Real.exp (-(t * time p))) μ := by
    intro t ht
    have hcont : Continuous fun p : Spacetime => Real.exp (-(t * time p)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_time).neg
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 ?_
    rw [ae_iff]
    refine measure_mono_null ?_ hneg
    intro p hp
    simp only [Set.mem_setOf_eq, not_le] at hp ⊢
    have hp' : 1 < Real.exp (-(t * time p)) := by
      simpa [Real.norm_eq_abs, Real.abs_exp] using hp
    by_contra hcon
    push_neg at hcon
    have h0 : -(t * time p) ≤ 0 := by
      have := mul_nonneg ht hcon
      linarith
    linarith [Real.exp_le_one_iff.2 h0]
  have hE : ∀ n : ℕ, μ {p | time p ≤ Δ - 1 / ((n : ℝ) + 1)} = 0 := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hbound : ∀ t : ℝ, 0 ≤ t → μ.real {p | time p ≤ Δ - 1 / ((n : ℝ) + 1)} ≤
        A * Real.exp (-(1 / ((n : ℝ) + 1) * t)) := by
      intro t ht
      have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (Filter.Eventually.of_forall fun p => (Real.exp_pos (-(t * time p))).le) (hint t ht)
        (Real.exp (-(t * (Δ - 1 / ((n : ℝ) + 1)))))
      have hsub : {p : Spacetime | time p ≤ Δ - 1 / ((n : ℝ) + 1)} ⊆
          {p | Real.exp (-(t * (Δ - 1 / ((n : ℝ) + 1)))) ≤ Real.exp (-(t * time p))} := by
        intro p hp
        simp only [Set.mem_setOf_eq] at hp ⊢
        exact Real.exp_le_exp.2 (by nlinarith)
      have hmono := measureReal_mono (μ := μ) hsub
      have hexp : Real.exp (-(Δ * t)) =
          Real.exp (-(t * (Δ - 1 / ((n : ℝ) + 1)))) * Real.exp (-(1 / ((n : ℝ) + 1) * t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hc := Real.exp_pos (-(t * (Δ - 1 / ((n : ℝ) + 1))))
      have key : Real.exp (-(t * (Δ - 1 / ((n : ℝ) + 1)))) *
            μ.real {p | time p ≤ Δ - 1 / ((n : ℝ) + 1)} ≤
          Real.exp (-(t * (Δ - 1 / ((n : ℝ) + 1)))) *
            (A * Real.exp (-(1 / ((n : ℝ) + 1) * t))) := by
        calc _ ≤ Real.exp (-(t * (Δ - 1 / ((n : ℝ) + 1)))) * μ.real
                {p | Real.exp (-(t * (Δ - 1 / ((n : ℝ) + 1)))) ≤ Real.exp (-(t * time p))} :=
              mul_le_mul_of_nonneg_left hmono hc.le
          _ ≤ ∫ p, Real.exp (-(t * time p)) ∂μ := hm
          _ ≤ A * Real.exp (-(Δ * t)) := hdecay t ht
          _ = _ := by rw [hexp]; ring
      exact le_of_mul_le_mul_left key hc
    have hlim : Tendsto (fun t : ℝ => A * Real.exp (-(1 / ((n : ℝ) + 1) * t))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => 1 / ((n : ℝ) + 1) * t) atTop atTop :=
        tendsto_id.const_mul_atTop hε
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul A
      simpa [Function.comp_def] using h2
    have hle : μ.real {p | time p ≤ Δ - 1 / ((n : ℝ) + 1)} ≤ 0 :=
      ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨0, hbound⟩)
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm hle measureReal_nonneg)
  refine measure_mono_null ?_ (measure_iUnion_null hE)
  intro p hp
  simp only [Set.mem_setOf_eq] at hp
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hp)
  exact Set.mem_iUnion.2 ⟨n, by simp only [Set.mem_setOf_eq]; linarith⟩

/-! ## The heat form and the gap -/

variable {H : HilbertSpace} {Labels : FieldLabels} {T : WightmanTheory H Labels}

/-- `⟨ψ, e^{-tH} ψ⟩`, written through the joint spectral measure. -/
def heat (T : WightmanTheory H Labels) (ψ : H.carrier) (t : ℝ) : ℝ :=
  ∫ p, Real.exp (-(t * time p)) ∂(T.energyMomentum.diagonal ψ)

/-- Decay of `⟨φ, e^{-tH} φ⟩` at rate `Δ` kills `P({p ≠ 0, p⁰ < Δ}) φ`. -/
theorem projection_energyLow_eq_zero_of_decay (hT : T.W0) {Δ : ℝ} {φ : H.carrier}
    (h : ∃ A : ℝ, ∀ t : ℝ, 0 ≤ t → heat T φ t ≤ A * Real.exp (-(Δ * t))) :
    T.energyMomentum.projection (energyLowRegion Δ) φ = 0 := by
  obtain ⟨A, hA⟩ := h
  have hneg : T.energyMomentum.diagonal φ {p | time p < 0} = 0 := by
    have hC := (Spectral.projection_eq_zero_iff _ measurableSet_forwardCone.compl).1
      hT.positiveEnergy φ
    refine measure_mono_null ?_ hC
    intro p hp hc
    have hp' : time p < 0 := hp
    have hc' : ‖spatial p‖ ≤ time p := hc
    have := norm_nonneg (spatial p)
    linarith
  have hlow := measure_timeLow_eq_zero hneg hA
  have hE : T.energyMomentum.diagonal φ (energyLowRegion Δ) = 0 :=
    measure_mono_null (fun p hp => hp.2) hlow
  have h2 := Spectral.diagonal_real_eq T.energyMomentum (measurableSet_energyLowRegion Δ) φ
  rw [measureReal_def, hE, ENNReal.toReal_zero] at h2
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2.symm)

/-- The vacuum's spectral measure is `δ₀`. -/
theorem diagonal_vacuum (hT : T.Axioms) :
    T.energyMomentum.diagonal T.fields.vacuum.1 = Measure.dirac 0 := by
  apply Measure.ext_of_charFun
  funext x
  rw [hT.w0.spectralRepresentation, charFun_dirac]
  have hinv : T.translations.operator x T.fields.vacuum.1 = T.fields.vacuum.1 := by
    rw [← T.translationCompatibility]
    exact hT.w2.vacuumInvariant _
  rw [hinv, inner_self_eq_norm_sq_to_K, hT.w1.domain.normalizedVacuum]
  simp

theorem projection_energyLow_vacuum (hT : T.Axioms) (Δ : ℝ) :
    T.energyMomentum.projection (energyLowRegion Δ) T.fields.vacuum.1 = 0 := by
  have hE : T.energyMomentum.diagonal T.fields.vacuum.1 (energyLowRegion Δ) = 0 := by
    rw [diagonal_vacuum hT, Measure.dirac_apply' _ (measurableSet_energyLowRegion Δ)]
    simp [energyLowRegion, Set.indicator_apply]
  have h := Spectral.diagonal_real_eq T.energyMomentum (measurableSet_energyLowRegion Δ)
    T.fields.vacuum.1
  rw [measureReal_def, hE, ENNReal.toReal_zero] at h
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h.symm)

/-- **Exponential decay on a total family gives the energy gap.** If the closed
span of `S` contains `Ω^⊥` and every `φ ∈ S` satisfies
`⟨φ, e^{-tH} φ⟩ ≤ A_φ e^{-Δ t}` for `t ≥ 0`, then `EnergyGap T Δ`. -/
theorem energyGap_of_decay (hT : T.Axioms) {Δ : ℝ} (hΔ : 0 < Δ) (S : Set H.carrier)
    (hdense : ∀ φ : H.carrier, inner ℂ T.fields.vacuum.1 φ = 0 →
      φ ∈ closure (Submodule.span ℂ S : Set H.carrier))
    (hdecay : ∀ φ ∈ S, ∃ A : ℝ, ∀ t : ℝ, 0 ≤ t → heat T φ t ≤ A * Real.exp (-(Δ * t))) :
    EnergyGap T Δ := by
  have hS : ∀ φ ∈ S, T.energyMomentum.projection (energyLowRegion Δ) φ = 0 :=
    fun φ hφ => projection_energyLow_eq_zero_of_decay hT.w0 (hdecay φ hφ)
  have hspan : (Submodule.span ℂ S : Set H.carrier) ⊆
      {φ | T.energyMomentum.projection (energyLowRegion Δ) φ = 0} := by
    intro φ hφ
    exact (Submodule.span_le (p := LinearMap.ker
      (T.energyMomentum.projection (energyLowRegion Δ) : H.carrier →ₗ[ℂ] H.carrier))).2
      (fun ψ hψ => hS ψ hψ) hφ
  have hclosed : IsClosed
      {φ : H.carrier | T.energyMomentum.projection (energyLowRegion Δ) φ = 0} :=
    isClosed_eq (T.energyMomentum.projection _).continuous continuous_const
  have hperp : ∀ φ, inner ℂ T.fields.vacuum.1 φ = 0 →
      T.energyMomentum.projection (energyLowRegion Δ) φ = 0 :=
    fun φ hφ => closure_minimal hspan hclosed (hdense φ hφ)
  have hvac := projection_energyLow_vacuum hT Δ
  have hΩ : ‖T.fields.vacuum.1‖ = 1 := hT.w1.domain.normalizedVacuum
  refine ⟨hΔ, ContinuousLinearMap.ext fun ψ => ?_⟩
  show T.energyMomentum.projection (energyLowRegion Δ) ψ = 0
  have hφ : inner ℂ T.fields.vacuum.1
      (ψ - inner ℂ T.fields.vacuum.1 ψ • T.fields.vacuum.1) = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  have hsplit : ψ = inner ℂ T.fields.vacuum.1 ψ • T.fields.vacuum.1 +
      (ψ - inner ℂ T.fields.vacuum.1 ψ • T.fields.vacuum.1) := by abel
  rw [hsplit, map_add, map_smul, hvac, hperp _ hφ, smul_zero, add_zero]

end YangMillsMassGap
