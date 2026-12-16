import MassGapBridge.PartialExtension

/-!
# Route (c): the weakest decay input for the mixed correlations (Block 9F interface)

`PartialExtension.lean` reduced the contract gaps to the decay of the mixed correlations
`G_w(i s)`. This file weakens that input as far as the spectral structure allows.

* `wordExt_imag_eq_heat`: `G_w(i s) = ⟨ψ_w, e^{-sH} ψ_w⟩` for `s ≥ 0` (`ψ_w` the centered
  word vector). In particular `G_w(i s)` is real and nonnegative.
* `heat_le_of_frequently`: `heat ψ` is the Laplace transform of a finite positive measure
  on `p⁰ ≥ 0`. If for every `Δ' < Δ` there is a constant `A` with
  `heat ψ s ≤ A e^{-Δ' s}` for **arbitrarily large** `s` (along some sequence, any `A`), then
  the measure has no mass below `Δ`, and `heat ψ s ≤ μ_ψ(ℝ⁴) e^{-Δ s}` for every `s ≥ 0`.
* `hasGapsAt_of_wordExt_rate` (and the selected-phase version): the contract gaps at `Δ`
  follow from the **exponential rate** of `G_w(i s)` along some sequence `s → ∞`, for every
  `Δ' < Δ`, with constants that may depend on `w` and `Δ'`.

This weakens the hypothesis; it does not prove it. The decay of the mixed correlations (9F)
is open, and nothing here is uniform in `N` or `p`.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Tube

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap

/-! ## Spectral criterion -/

section Spectral

variable {H : HilbertSpace} {Labels : FieldLabels} {T : WightmanTheory H Labels}

theorem integrable_exp_heat (hT : T.W0) (ψ : H.carrier) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun p => Real.exp (-(s * time p))) (T.energyMomentum.diagonal ψ) := by
  haveI := T.energyMomentum.finite ψ
  refine Integrable.of_bound (C := 1)
    (Real.continuous_exp.comp (continuous_const.mul continuous_time).neg).aestronglyMeasurable ?_
  filter_upwards [ae_time_nonneg hT ψ] with p hp
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith

/-- Mass below `Δ''` is controlled by `heat` at any `s ≥ 0`. -/
theorem measure_low_le_heat (hT : T.W0) (ψ : H.carrier) (Δ'' : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (T.energyMomentum.diagonal ψ).real {p | time p < Δ''} * Real.exp (-(s * Δ'')) ≤
      heat T ψ s := by
  haveI := T.energyMomentum.finite ψ
  set μ := T.energyMomentum.diagonal ψ
  set S : Set Spacetime := {p | time p < Δ''}
  have hS : MeasurableSet S := measurableSet_lt continuous_time.measurable measurable_const
  have hint := integrable_exp_heat hT ψ hs
  calc μ.real S * Real.exp (-(s * Δ'')) = ∫ _ in S, Real.exp (-(s * Δ'')) ∂μ := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ p in S, Real.exp (-(s * time p)) ∂μ := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn hS ?_
        intro p hp
        exact Real.exp_le_exp.2 (by have : time p < Δ'' := hp; nlinarith)
    _ ≤ ∫ p, Real.exp (-(s * time p)) ∂μ :=
        setIntegral_le_integral hint (Eventually.of_forall fun p => (Real.exp_pos _).le)
    _ = heat T ψ s := rfl

/-- **Rate along a sequence kills the low spectrum.** -/
theorem measure_low_eq_zero (hT : T.W0) (ψ : H.carrier) {Δ'' Δ' : ℝ} (hlt : Δ'' < Δ')
    {A : ℝ} (hfreq : ∃ᶠ s in atTop, heat T ψ s ≤ A * Real.exp (-(Δ' * s))) :
    (T.energyMomentum.diagonal ψ) {p | time p < Δ''} = 0 := by
  haveI := T.energyMomentum.finite ψ
  set μ := T.energyMomentum.diagonal ψ
  set m := μ.real {p | time p < Δ''}
  have hm0 : 0 ≤ m := measureReal_nonneg
  by_contra hne
  have hmpos : 0 < m := by
    refine lt_of_le_of_ne hm0 (Ne.symm ?_)
    rw [Ne, measureReal_eq_zero_iff]
    exact hne
  have hlim : Tendsto (fun s : ℝ => A * Real.exp (-((Δ' - Δ'') * s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (Δ' - Δ'') * s) atTop atTop :=
      tendsto_id.const_mul_atTop (sub_pos.2 hlt)
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    simpa using h2.const_mul A
  have hev : ∀ᶠ s in atTop, A * Real.exp (-((Δ' - Δ'') * s)) < m ∧ 0 ≤ s :=
    (hlim.eventually (gt_mem_nhds hmpos)).and (eventually_ge_atTop 0)
  obtain ⟨s, hs1, hs2, hs0⟩ := (hfreq.and_eventually hev).exists
  have hlow := measure_low_le_heat hT ψ Δ'' hs0
  have hexp : Real.exp (-(Δ' * s)) = Real.exp (-((Δ' - Δ'') * s)) * Real.exp (-(s * Δ'')) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : 0 < Real.exp (-(s * Δ'')) := Real.exp_pos _
  have : m * Real.exp (-(s * Δ'')) ≤ A * Real.exp (-((Δ' - Δ'') * s)) * Real.exp (-(s * Δ'')) := by
    calc m * Real.exp (-(s * Δ'')) ≤ heat T ψ s := hlow
      _ ≤ A * Real.exp (-(Δ' * s)) := hs1
      _ = _ := by rw [hexp]; ring
  have := le_of_mul_le_mul_right this hpos
  linarith

/-- **Spectral criterion.** If for every `Δ' < Δ` the heat function of `ψ` is bounded by
`A e^{-Δ' s}` along arbitrarily large `s`, then `heat ψ s ≤ μ_ψ(ℝ⁴) e^{-Δ s}` for all
`s ≥ 0`. -/
theorem heat_le_of_frequently (hT : T.W0) (ψ : H.carrier) {Δ : ℝ}
    (hrate : ∀ Δ' < Δ, ∃ A : ℝ, ∃ᶠ s in atTop, heat T ψ s ≤ A * Real.exp (-(Δ' * s)))
    {s : ℝ} (hs : 0 ≤ s) :
    heat T ψ s ≤ (T.energyMomentum.diagonal ψ).real univ * Real.exp (-(Δ * s)) := by
  haveI := T.energyMomentum.finite ψ
  set μ := T.energyMomentum.diagonal ψ
  have hzero : ∀ n : ℕ, μ {p | time p < Δ - 1 / ((n : ℝ) + 1)} = 0 := by
    intro n
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨A, hA⟩ := hrate (Δ - 1 / ((n : ℝ) + 1) / 2) (by linarith)
    exact measure_low_eq_zero hT ψ (by linarith) hA
  have hU : {p : Spacetime | time p < Δ} = ⋃ n : ℕ, {p | time p < Δ - 1 / ((n : ℝ) + 1)} := by
    ext p
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hp)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hlow : μ {p | time p < Δ} = 0 := by
    rw [hU]; exact measure_iUnion_null hzero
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

end Spectral

/-! ## The mixed correlations are heat values -/

section Words

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- **`G_w(i s) = ⟨ψ_w, e^{-sH} ψ_w⟩`** for `s ≥ 0`; in particular it is real and `≥ 0`. -/
theorem wordExt_imag_eq_heat (w : List (T.labels.carrier × TestFunction)) {s : ℝ}
    (hs : 0 ≤ s) :
    wordExt S w ((s : ℂ) * I) =
      (heat A (centerL A.fields.vacuum.1 (A.fields.vector w).1) s : ℂ) := by
  obtain ⟨N, hN⟩ := wordExt_bounded S w
  refine (heat_eq_of_extension S.axioms.w0 _ (wordExt_diffContOnCl S w) hN
    (fun t => ?_) hs).symm
  rw [wordExt_real, ← tubeFun_real S.axioms.w0, tubeFun_centered_real A S.axioms]
  rfl

theorem heat_nonneg' {Labels : FieldLabels} (B : WightmanTheory H Labels) (ψ : H.carrier)
    (s : ℝ) : 0 ≤ heat B ψ s :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- **Reduction of the gap to the exponential rate of the mixed correlations.** It suffices
that for every word `w` and every `Δ' < Δ`, `‖G_w(i s)‖ ≤ C e^{-Δ' s}` for arbitrarily
large `s` (constants depending on `w` and `Δ'`). -/
theorem hasGapsAt_of_wordExt_rate {Δ : ℝ} (hΔ : 0 < Δ)
    (hrate : ∀ w : List (T.labels.carrier × TestFunction), ∀ Δ' < Δ, ∃ Cw : ℝ,
      ∃ᶠ s : ℝ in atTop, ‖wordExt S w ((s : ℂ) * I)‖ ≤ Cw * Real.exp (-(Δ' * s))) :
    HasEnergyGapAt A Δ ∧ HasMassGapAt A Δ := by
  refine hasGapsAt_of_wordDecay S.axioms hΔ fun w => ⟨_, fun t ht =>
    heat_le_of_frequently S.axioms.w0 _ (fun Δ' hΔ' => ?_) ht⟩
  obtain ⟨Cw, hC⟩ := hrate w Δ' hΔ'
  refine ⟨Cw, (hC.and_eventually (eventually_ge_atTop 0)).mono fun s ⟨hs, hs0⟩ => ?_⟩
  rw [wordExt_imag_eq_heat S w hs0, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (heat_nonneg' _ _ _)] at hs
  exact hs

end Words

/-- **Selected phase**, rate form. -/
theorem hasGapsAt_selected_of_wordExt_rate {g : GaugeGroup} {C : WilsonFamily g}
    {T : Hierarchy C} (P : Reconstruction.Phases T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hrate : ∀ w : List (T.labels.carrier × TestFunction), ∀ Δ' < Δ, ∃ Cw : ℝ,
      ∃ᶠ s : ℝ in atTop, ‖wordExt (P.source T.selected) w ((s : ℂ) * I)‖ ≤
        Cw * Real.exp (-(Δ' * s))) :
    HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ :=
  gaps_of_sigma_eq P.selectedTheory
    (hasGapsAt_of_wordExt_rate (P.source T.selected) hΔ hrate)

end MassGapBridge.Tube
