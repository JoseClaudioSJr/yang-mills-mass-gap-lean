import MassGapBridge.MultiGap

/-!
# Phase 2.5, step 1: the heat operator `e^{-τH}` as a positive contraction semigroup

Seed-independent. Built on `HeatSemigroup.lean` (`heatOp T τ v = ∫ K_τ(w) U(2πw e₀) v dw`).
Under W0:

* `heatCLM`: `heatOp T τ` is a continuous linear map of norm `≤ 1`.
* `heatCLM_isPositive`: it is symmetric (self-adjoint) and positive.
* `inner_heatCLM_polarization`: off-diagonal matrix elements by polarization of
  `heat(·, τ)`.
* `heatCLM_comp`: semigroup law `e^{-τH} e^{-σH} = e^{-(τ+σ)H}`.
* `tendsto_heatOp_zero`: strong continuity at `τ = 0⁺` (`e^{-τH} v → v`), and
  `continuousOn_heatOp`: strong continuity on `τ > 0`.

No decay statement and nothing about the physical seed.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set Real YangMills YangMillsMassGap
  MassGapBridge.Tube

variable {H : HilbertSpace} {Labels : FieldLabels} {T : WightmanTheory H Labels}

/-! ## Scalar Fubini lemma -/

theorem norm_expAbs_le (a : ℝ) (ha : 0 ≤ a) (x : ℝ) : ‖expAbs a x‖ ≤ 1 := by
  rw [expAbs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_le_one_iff]
  have := abs_nonneg x
  nlinarith

theorem continuous_expAbs_time (a : ℝ) : Continuous fun p : Spacetime => expAbs a (time p) :=
  (continuous_expAbs a).comp continuous_time

/-- `∫ K_τ(w) ∫ e^{2πi w p⁰} g(p) dμ dw = ∫ e^{-τ|p⁰|} g(p) dμ` for continuous `|g| ≤ 1`. -/
theorem integral_cauchyK_spectral {μ : Measure Spacetime} [IsFiniteMeasure μ] {τ : ℝ}
    (hτ : 0 < τ) (g : Spacetime → ℂ) (hg : Continuous g) (hgb : ∀ p, ‖g p‖ ≤ 1) :
    ∫ w, (cauchyK τ w : ℂ) * ∫ p, Complex.exp (↑(2 * π * w * time p) * I) * g p ∂μ =
      ∫ p, expAbs τ (time p) * g p ∂μ := by
  have h1 : ∀ w, (cauchyK τ w : ℂ) * ∫ p, Complex.exp (↑(2 * π * w * time p) * I) * g p ∂μ =
      ∫ p, (cauchyK τ w : ℂ) * (Complex.exp (↑(2 * π * w * time p) * I) * g p) ∂μ := by
    intro w; rw [integral_const_mul]
  simp_rw [h1]
  have hint : Integrable (Function.uncurry fun (w : ℝ) (p : Spacetime) =>
      (cauchyK τ w : ℂ) * (Complex.exp (↑(2 * π * w * time p) * I) * g p)) (volume.prod μ) := by
    have hK : Integrable (fun w => (cauchyK τ w : ℂ)) := (integrable_cauchyK hτ).ofReal
    refine (hK.mul_prod (integrable_const (1 : ℂ) (μ := μ))).norm.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine Continuous.mul (Complex.continuous_ofReal.comp
        ((continuous_cauchyK hτ).comp continuous_fst)) (Continuous.mul ?_ (hg.comp continuous_snd))
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_fst).mul
          (continuous_time.comp continuous_snd))).mul continuous_const)
    · refine Eventually.of_forall fun z => ?_
      simp only [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one]
      exact mul_le_of_le_one_right (norm_nonneg _) (hgb _)
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  have h2 : ∀ w, (cauchyK τ w : ℂ) * (Complex.exp (↑(2 * π * w * time p) * I) * g p) =
      ((cauchyK τ w : ℂ) * Complex.exp (↑(2 * π * w * time p) * I)) * g p := by
    intro w; ring
  simp_rw [h2]
  rw [integral_mul_const, integral_cauchyK_exp hτ]

/-! ## Linearity and continuity -/

/-- `e^{-τH}` as a continuous linear map. -/
def heatCLM (T : WightmanTheory H Labels) {τ : ℝ} (hτ : 0 < τ) : H.carrier →L[ℂ] H.carrier :=
  LinearMap.mkContinuous
    { toFun := heatOp T τ
      map_add' := heatOp_add hτ
      map_smul' := heatOp_smul τ } 1
    (fun v => by simpa using norm_heatOp_le (T := T) hτ v)

theorem heatCLM_apply {τ : ℝ} (hτ : 0 < τ) (v : H.carrier) :
    heatCLM T hτ v = heatOp T τ v := rfl

theorem norm_heatCLM_le {τ : ℝ} (hτ : 0 < τ) : ‖heatCLM T hτ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ## Positivity and self-adjointness -/

theorem inner_heatCLM_self (hT : T.W0) {τ : ℝ} (hτ : 0 < τ) (v : H.carrier) :
    inner ℂ (heatCLM T hτ v) v = (heat T v τ : ℂ) := by
  rw [← inner_conj_symm, heatCLM_apply, inner_heatOp hT hτ, Complex.conj_ofReal]

theorem heatCLM_isSymmetric (hT : T.W0) {τ : ℝ} (hτ : 0 < τ) :
    (heatCLM T hτ : H.carrier →ₗ[ℂ] H.carrier).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_heatCLM_self hT hτ, Complex.conj_ofReal]

theorem heatCLM_isPositive (hT : T.W0) {τ : ℝ} (hτ : 0 < τ) :
    (heatCLM T hτ).IsPositive := by
  refine ⟨heatCLM_isSymmetric hT hτ, fun v => ?_⟩
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply]
  rw [inner_heatCLM_self hT hτ]
  simpa using heat_nonneg' T v τ

/-- **Off-diagonal matrix elements by polarization.** -/
theorem inner_heatCLM_polarization (hT : T.W0) {τ : ℝ} (hτ : 0 < τ) (u v : H.carrier) :
    inner ℂ (heatCLM T hτ u) v =
      ((heat T (u + v) τ : ℂ) - heat T (u - v) τ - I * heat T (u + I • v) τ +
        I * heat T (u - I • v) τ) / 4 := by
  have h := inner_map_polarization' (heatCLM T hτ : H.carrier →ₗ[ℂ] H.carrier) u v
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [h, inner_heatCLM_self hT hτ, inner_heatCLM_self hT hτ, inner_heatCLM_self hT hτ,
    inner_heatCLM_self hT hτ]

/-! ## Semigroup law -/

theorem timeVec_add (s t : ℝ) : timeVec s + timeVec t = timeVec (s + t) := by
  rw [timeVec_eq, timeVec_eq, timeVec_eq, add_smul]

theorem translation_timeVec_comp (s t : ℝ) (v : H.carrier) :
    T.translations.operator (timeVec s) (T.translations.operator (timeVec t) v) =
      T.translations.operator (timeVec (s + t)) v := by
  rw [← timeVec_add, ← T.translations.add]; rfl

theorem integral_time_charFun (hT : T.W0) (v : H.carrier) (s : ℝ) :
    inner ℂ v (T.translations.operator (timeVec s) v) =
      ∫ p, Complex.exp (↑(s * time p) * I) ∂(T.energyMomentum.diagonal v) :=
  inner_translation_timeVec hT v s

/-- `⟨v, U(2π w e₀) e^{-σH} v⟩ = ∫ e^{-σ|p⁰|} e^{2πi w p⁰} dμ_v`. -/
theorem inner_translation_heatOp (hT : T.W0) {σ : ℝ} (hσ : 0 < σ) (v : H.carrier) (w : ℝ) :
    inner ℂ v (T.translations.operator (timeVec (2 * π * w)) (heatOp T σ v)) =
      ∫ p, expAbs σ (time p) * Complex.exp (↑(2 * π * w * time p) * I)
        ∂(T.energyMomentum.diagonal v) := by
  haveI := T.energyMomentum.finite v
  set U := T.translations.operator (timeVec (2 * π * w))
  have hI := integrable_heatIntegrand (T := T) hσ v
  rw [heatOp, ← ContinuousLinearMap.integral_comp_comm U hI,
    ← integral_inner (ContinuousLinearMap.integrable_comp U hI)]
  have hpt : ∀ w', inner ℂ v (U (heatIntegrand T σ v w')) = (cauchyK σ w' : ℂ) *
      ∫ p, Complex.exp (↑(2 * π * w' * time p) * I) *
        Complex.exp (↑(2 * π * w * time p) * I) ∂(T.energyMomentum.diagonal v) := by
    intro w'
    rw [heatIntegrand, map_smul, inner_smul_right, translation_timeVec_comp,
      inner_translation_timeVec hT]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  simp_rw [hpt]
  exact integral_cauchyK_spectral hσ _
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_time)).mul continuous_const))
    (fun p => by rw [Complex.norm_exp_ofReal_mul_I])

/-- Quadratic form of the product: `⟨v, e^{-τH} e^{-σH} v⟩ = ∫ e^{-τ|p⁰|} e^{-σ|p⁰|} dμ_v`. -/
theorem inner_heatOp_heatOp (hT : T.W0) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (v : H.carrier) :
    inner ℂ v (heatOp T τ (heatOp T σ v)) =
      ∫ p, expAbs τ (time p) * expAbs σ (time p) ∂(T.energyMomentum.diagonal v) := by
  haveI := T.energyMomentum.finite v
  show inner ℂ v (∫ w, heatIntegrand T τ (heatOp T σ v) w) = _
  rw [← integral_inner (integrable_heatIntegrand hτ _)]
  have hpt : ∀ w, inner ℂ v (heatIntegrand T τ (heatOp T σ v) w) = (cauchyK τ w : ℂ) *
      ∫ p, Complex.exp (↑(2 * π * w * time p) * I) * expAbs σ (time p)
        ∂(T.energyMomentum.diagonal v) := by
    intro w
    rw [heatIntegrand, inner_smul_right, inner_translation_heatOp hT hσ]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only; ring
  simp_rw [hpt]
  exact integral_cauchyK_spectral hτ _ (continuous_expAbs_time σ)
    (fun p => norm_expAbs_le σ hσ.le _)

theorem expAbs_mul (a b x : ℝ) : expAbs a x * expAbs b x = expAbs (a + b) x := by
  simp only [expAbs, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring

theorem integral_expAbs_eq_heat (hT : T.W0) (v : H.carrier) (a : ℝ) :
    ∫ p, expAbs a (time p) ∂(T.energyMomentum.diagonal v) = (heat T v a : ℂ) := by
  have h : ∀ᵐ p ∂(T.energyMomentum.diagonal v), expAbs a (time p) =
      ((Real.exp (-(a * time p)) : ℝ) : ℂ) := by
    filter_upwards [ae_time_nonneg hT v] with p hp
    rw [expAbs, abs_of_nonneg hp]
  rw [integral_congr_ae h, integral_complex_ofReal, heat]

/-- **Semigroup law.** `e^{-τH} e^{-σH} = e^{-(τ+σ)H}`. -/
theorem heatCLM_comp (hT : T.W0) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    (heatCLM T hτ).comp (heatCLM T hσ) = heatCLM T (add_pos hτ hσ) := by
  apply ContinuousLinearMap.coe_injective
  refine (ext_inner_map _ _).1 fun x => ?_
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, heatCLM_apply]
  rw [← inner_conj_symm, ← inner_conj_symm (heatOp T (τ + σ) x)]
  congr 1
  rw [inner_heatOp_heatOp hT hτ hσ, inner_heatOp hT (add_pos hτ hσ),
    ← integral_expAbs_eq_heat hT]
  simp_rw [expAbs_mul]

theorem heatOp_heatOp (hT : T.W0) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (v : H.carrier) :
    heatOp T τ (heatOp T σ v) = heatOp T (τ + σ) v := by
  have := congrArg (fun L : H.carrier →L[ℂ] H.carrier => L v) (heatCLM_comp hT hτ hσ)
  simpa [heatCLM_apply] using this

/-! ## Strong continuity -/

theorem heat_zero_eq (v : H.carrier) : (heat T v 0 : ℂ) = (‖v‖ ^ 2 : ℝ) := by
  have h := T.energyMomentum.diagonalIdentity MeasurableSet.univ v
  rw [T.energyMomentum.univ, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h
  simp only [heat, zero_mul, neg_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one]
  rw [h]; push_cast; rfl

theorem tendsto_heat_zero (hT : T.W0) (v : H.carrier) :
    Tendsto (heat T v) (𝓝[≥] 0) (𝓝 (heat T v 0)) := by
  haveI := T.energyMomentum.finite v
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const 1) ?_
  · exact Eventually.of_forall fun t => (Real.continuous_exp.comp
      (continuous_const.mul continuous_time).neg).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
    filter_upwards [ae_time_nonneg hT v] with p hp
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith
  · refine Eventually.of_forall fun p => ?_
    have : Continuous fun t : ℝ => Real.exp (-(t * time p)) := by fun_prop
    exact this.continuousWithinAt.tendsto

/-- `‖e^{-τH} v - v‖² = heat(2τ) - 2 heat(τ) + heat(0)`. -/
theorem norm_heatOp_sub_sq (hT : T.W0) {τ : ℝ} (hτ : 0 < τ) (v : H.carrier) :
    ‖heatOp T τ v - v‖ ^ 2 = heat T v (2 * τ) - 2 * heat T v τ + heat T v 0 := by
  have hsym := heatCLM_isSymmetric hT hτ
  have h1 : ‖heatOp T τ v‖ ^ 2 = heat T v (2 * τ) := by
    rw [@norm_sq_eq_re_inner ℂ]
    have : inner ℂ (heatOp T τ v) (heatOp T τ v) = inner ℂ v (heatOp T τ (heatOp T τ v)) := by
      have := hsym v (heatCLM T hτ v)
      simpa [heatCLM_apply] using this
    rw [this, heatOp_heatOp hT hτ hτ, inner_heatOp hT (add_pos hτ hτ), two_mul]
    simp
  have h2 : RCLike.re (inner ℂ (heatOp T τ v) v) = heat T v τ := by
    rw [← inner_conj_symm, inner_heatOp hT hτ, Complex.conj_ofReal]; rfl
  have h3 : ‖v‖ ^ 2 = heat T v 0 := by
    have := heat_zero_eq (T := T) v
    exact_mod_cast this.symm
  rw [@norm_sub_sq ℂ, h1, h2, h3]

/-- **Strong continuity at `0⁺`.** `e^{-τH} v → v`. -/
theorem tendsto_heatOp_zero (hT : T.W0) (v : H.carrier) :
    Tendsto (fun τ => heatOp T τ v) (𝓝[>] 0) (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≥] 0 := nhdsWithin_mono _ Ioi_subset_Ici_self
  have h2 : Tendsto (fun τ : ℝ => 2 * τ) (𝓝[>] 0) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun τ : ℝ => 2 * τ) (𝓝 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      exact (by positivity : (0 : ℝ) ≤ 2 * τ)
  have hsum : Tendsto (fun τ => heat T v (2 * τ) - 2 * heat T v τ + heat T v 0) (𝓝[>] 0)
      (𝓝 (heat T v 0 - 2 * heat T v 0 + heat T v 0)) :=
    (((tendsto_heat_zero hT v).comp h2).sub
      (((tendsto_heat_zero hT v).mono_left hle).const_mul 2)).add tendsto_const_nhds
  have hz : heat T v 0 - 2 * heat T v 0 + heat T v 0 = 0 := by ring
  rw [hz] at hsum
  have hsq : Tendsto (fun τ => Real.sqrt (heat T v (2 * τ) - 2 * heat T v τ + heat T v 0))
      (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsum
    rw [Real.sqrt_zero] at this
    exact this
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  rw [← norm_heatOp_sub_sq hT hτ v, Real.sqrt_sq (norm_nonneg _)]

/-- **Strong continuity on `τ > 0`.** -/
theorem continuousOn_heatOp (hT : T.W0) (v : H.carrier) :
    ContinuousOn (fun τ => heatOp T τ v) (Ioi 0) := by
  intro τ₀ (h₀ : 0 < τ₀)
  have hopen : Ioi (0 : ℝ) ∈ 𝓝 τ₀ := Ioi_mem_nhds h₀
  rw [ContinuousWithinAt, nhdsWithin_eq_nhds.2 hopen, ← nhdsNE_sup_pure,
    ← nhdsLT_sup_nhdsGT]
  refine Tendsto.sup (Tendsto.sup ?_ ?_) (tendsto_pure_nhds _ _)
  · -- from the left: `e^{-τ₀H} v = e^{-τH} e^{-(τ₀-τ)H} v`
    have hδ : Tendsto (fun τ => τ₀ - τ) (𝓝[<] τ₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun τ => τ₀ - τ) (𝓝 τ₀) (𝓝 (τ₀ - τ₀)) :=
          (continuous_const.sub continuous_id).tendsto τ₀
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < τ₀)
        exact sub_pos.2 hτ
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.1 ((tendsto_heatOp_zero hT v).comp hδ))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT h₀] with τ (hτ : τ < τ₀) hτ'
    have hp : 0 < τ := hτ'.1
    have hd : 0 < τ₀ - τ := sub_pos.2 hτ
    have he : heatOp T τ₀ v = heatOp T τ (heatOp T (τ₀ - τ) v) := by
      rw [heatOp_heatOp hT hp hd]; congr 1; ring
    rw [he, norm_norm, ← heatCLM_apply hp, ← heatCLM_apply hp, ← map_sub]
    refine ((heatCLM T hp).le_opNorm _).trans ?_
    calc ‖heatCLM T hp‖ * ‖v - heatOp T (τ₀ - τ) v‖
        ≤ 1 * ‖v - heatOp T (τ₀ - τ) v‖ :=
          mul_le_mul_of_nonneg_right (norm_heatCLM_le hp) (norm_nonneg _)
      _ = _ := by rw [one_mul, norm_sub_rev]; rfl
  · -- from the right: `e^{-τH} v = e^{-τ₀H} e^{-(τ-τ₀)H} v`
    have hδ : Tendsto (fun τ => τ - τ₀) (𝓝[>] τ₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun τ => τ - τ₀) (𝓝 τ₀) (𝓝 (τ₀ - τ₀)) :=
          (continuous_id.sub continuous_const).tendsto τ₀
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ₀ < τ)
        exact sub_pos.2 hτ
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.1 ((tendsto_heatOp_zero hT v).comp hδ))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ₀ < τ)
    have hd : 0 < τ - τ₀ := sub_pos.2 hτ
    have he : heatOp T τ v = heatOp T τ₀ (heatOp T (τ - τ₀) v) := by
      rw [heatOp_heatOp hT h₀ hd]; congr 1; ring
    rw [he, norm_norm, ← heatCLM_apply h₀, ← heatCLM_apply h₀, ← map_sub]
    refine ((heatCLM T h₀).le_opNorm _).trans ?_
    calc ‖heatCLM T h₀‖ * ‖heatOp T (τ - τ₀) v - v‖
        ≤ 1 * ‖heatOp T (τ - τ₀) v - v‖ :=
          mul_le_mul_of_nonneg_right (norm_heatCLM_le h₀) (norm_nonneg _)
      _ = _ := by rw [one_mul]; rfl

end MassGapBridge.Euclid
