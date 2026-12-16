import MassGapBridge.EuclideanTransfer

/-!
# The heat semigroup `e^{-τH}` from the translations (seed-independent infrastructure)

Phase 2.4, route (a), Hilbert side. No new hypothesis on the physical seed is used.

* Scalar part: the Fourier transform of `x ↦ e^{-a|x|}` is the rescaled Cauchy kernel
  `K_a(w) = 2a / (a² + 4π² w²)` (`fourier_expAbs`), and Fourier inversion gives the Cauchy
  characteristic function `∫ K_a(w) e^{2π i w x} dw = e^{-a|x|}` (`integral_cauchyK_exp`);
  `∫ K_a = 1`.
* Operator part: `heatOp T τ v := ∫ K_τ(w) U(2π w e₀) v dw` (Bochner integral of the
  strongly continuous unitary translations). It is additive, `ℂ`-homogeneous, a contraction
  (`norm_heatOp_le`), and under W0 `⟨v, heatOp T τ v⟩ = heat(v, τ) = ∫ e^{-τ p⁰} dμ_v`
  (`inner_heatOp`), using `p⁰ ≥ 0` a.e.
* `wordExt_imag_eq_inner_heatOp`: `G_w(i s) = ⟨ψ_w, e^{-sH} ψ_w⟩` with a concrete bounded
  operator, for `s > 0`.

This does not identify `G_w(i s)` with a Euclidean (Wilson) correlation; that identification
(OS vectors, Euclidean side of obligation 1) remains open. Nothing here is uniform in `N` or
`p`, and nothing here bounds `heat` from above.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set Real
open scoped FourierTransform

/-! ## The scalar Cauchy kernel -/

/-- `x ↦ e^{-a|x|}`, as a complex function. -/
def expAbs (a : ℝ) (x : ℝ) : ℂ := (Real.exp (-(a * |x|)) : ℂ)

/-- The rescaled Cauchy kernel `K_a(w) = 2a / (a² + 4π² w²)`. -/
def cauchyK (a : ℝ) (w : ℝ) : ℝ := 2 * a / (a ^ 2 + 4 * π ^ 2 * w ^ 2)

theorem cauchyK_nonneg {a : ℝ} (ha : 0 < a) (w : ℝ) : 0 ≤ cauchyK a w := by
  unfold cauchyK; positivity

theorem continuous_expAbs (a : ℝ) : Continuous (expAbs a) := by
  unfold expAbs; fun_prop

theorem expAbs_Ioi (a : ℝ) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    expAbs a x = Complex.exp ((-a : ℂ) * x) := by
  rw [expAbs, abs_of_pos (mem_Ioi.1 hx), Complex.ofReal_exp]; push_cast; ring_nf

theorem expAbs_Iic (a : ℝ) {x : ℝ} (hx : x ∈ Iic (0 : ℝ)) :
    expAbs a x = Complex.exp ((a : ℂ) * x) := by
  rw [expAbs, abs_of_nonpos (mem_Iic.1 hx), Complex.ofReal_exp]; push_cast; ring_nf

theorem integrable_expAbs {a : ℝ} (ha : 0 < a) : Integrable (expAbs a) := by
  have h1 : IntegrableOn (expAbs a) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (a := (a : ℂ)) (by simpa using ha) 0).congr_fun
      (fun x hx => (expAbs_Iic a hx).symm) measurableSet_Iic
  have h2 : IntegrableOn (expAbs a) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := (-a : ℂ)) (by simpa using ha) 0).congr_fun
      (fun x hx => (expAbs_Ioi a hx).symm) measurableSet_Ioi
  have := h1.union h2
  rwa [Iic_union_Ioi, integrableOn_univ] at this

theorem fourier_expAbs {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕 (expAbs a) w = (cauchyK a w : ℂ) := by
  rw [Real.fourier_real_eq]
  set F : ℝ → ℂ := fun v => 𝐞 (-(v * w)) • expAbs a v
  have hF : ∀ v, F v = Complex.exp ((-2 * π * w * I : ℂ) * v) * expAbs a v := by
    intro v
    simp only [F, Circle.smul_def, Real.fourierChar_apply]
    congr 2; push_cast; ring
  have hR : ∀ v ∈ Ioi (0 : ℝ), F v = Complex.exp ((-a - 2 * π * w * I : ℂ) * v) := by
    intro v hv; rw [hF, expAbs_Ioi a hv, ← Complex.exp_add]; congr 1; ring
  have hL : ∀ v ∈ Iic (0 : ℝ), F v = Complex.exp ((a - 2 * π * w * I : ℂ) * v) := by
    intro v hv; rw [hF, expAbs_Iic a hv, ← Complex.exp_add]; congr 1; ring
  have reR : (-a - 2 * π * w * I : ℂ).re < 0 := by simpa using ha
  have reL : 0 < (a - 2 * π * w * I : ℂ).re := by simpa using ha
  have iR : IntegrableOn F (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi reR 0).congr_fun (fun v hv => (hR v hv).symm)
      measurableSet_Ioi
  have iL : IntegrableOn F (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic reL 0).congr_fun (fun v hv => (hL v hv).symm)
      measurableSet_Iic
  rw [← intervalIntegral.integral_Iic_add_Ioi iL iR, setIntegral_congr_fun measurableSet_Iic hL,
    setIntegral_congr_fun measurableSet_Ioi hR, integral_exp_mul_complex_Iic reL,
    integral_exp_mul_complex_Ioi reR]
  have h1 : (a - 2 * π * w * I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have h2 : (-a - 2 * π * w * I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((a : ℂ) ^ 2 + 4 * π ^ 2 * w ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (a ^ 2 + 4 * π ^ 2 * w ^ 2 : ℝ) ≠ 0)
  have key : (1 : ℂ) / (a - 2 * π * w * I) + -1 / (-a - 2 * π * w * I) =
      2 * a / (a ^ 2 + 4 * π ^ 2 * w ^ 2) := by
    rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
    linear_combination (-2 * (a : ℂ) * (2 * π * w) ^ 2) * I_sq
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  rw [key, cauchyK]; push_cast; ring

theorem integrable_cauchyK {a : ℝ} (ha : 0 < a) : Integrable (cauchyK a) := by
  have hc : (2 * π / a) ≠ 0 := by positivity
  have := (integrable_inv_one_add_sq.comp_mul_left' hc).const_mul (2 / a)
  refine this.congr (Eventually.of_forall fun w => ?_)
  simp only [cauchyK]
  field_simp
  ring

theorem integrable_fourier_expAbs {a : ℝ} (ha : 0 < a) : Integrable (𝓕 (expAbs a)) := by
  rw [show 𝓕 (expAbs a) = fun w => (cauchyK a w : ℂ) from funext (fourier_expAbs ha)]
  exact (integrable_cauchyK ha).ofReal

/-- **Cauchy characteristic function.** `∫ K_a(w) e^{2π i w x} dw = e^{-a|x|}`. -/
theorem integral_cauchyK_exp {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ w, (cauchyK a w : ℂ) * Complex.exp (↑(2 * π * w * x) * I) = expAbs a x := by
  have h := (continuous_expAbs a).fourierInv_fourier_eq (integrable_expAbs ha)
    (integrable_fourier_expAbs ha)
  have h' := congrFun h x
  rw [fourierInv_eq'] at h'
  rw [← h']
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [fourier_expAbs ha, smul_eq_mul, mul_comm]
  congr 3
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast; ring

/-- Total mass of the kernel. -/
theorem integral_cauchyK {a : ℝ} (ha : 0 < a) : ∫ w, cauchyK a w = 1 := by
  have h := integral_cauchyK_exp ha 0
  simp only [mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, expAbs, abs_zero,
    neg_zero, Real.exp_zero, ofReal_one] at h
  have h2 : ((∫ w, cauchyK a w : ℝ) : ℂ) = 1 := by rw [← integral_complex_ofReal]; exact h
  exact_mod_cast h2

/-! ## The operator `e^{-τH}` as a Cauchy average of time translations -/

section Operator

open YangMills YangMillsMassGap MassGapBridge.Tube

variable {H : HilbertSpace} {Labels : FieldLabels} {T : WightmanTheory H Labels}

/-- The time-axis vector `s e₀`. -/
def timeVec (s : ℝ) : Spacetime := EuclideanSpace.single timeAxis s

theorem timeVec_eq (s : ℝ) : timeVec s = s • EuclideanSpace.single timeAxis (1 : ℝ) := by
  ext j; by_cases hj : j = timeAxis <;> simp [timeVec, hj]

theorem continuous_timeVec : Continuous timeVec := by
  rw [show timeVec = fun s => s • EuclideanSpace.single timeAxis (1 : ℝ) from funext timeVec_eq]
  exact continuous_id.smul continuous_const

theorem inner_timeVec (p : Spacetime) (s : ℝ) : inner ℝ p (timeVec s) = s * time p := by
  simp [timeVec, EuclideanSpace.inner_single_right, time]

/-- The integrand `w ↦ K_τ(w) U(2π w e₀) v`. -/
def heatIntegrand (T : WightmanTheory H Labels) (τ : ℝ) (v : H.carrier) (w : ℝ) : H.carrier :=
  (cauchyK τ w : ℂ) • T.translations.operator (timeVec (2 * π * w)) v

/-- `e^{-τH} v := ∫ K_τ(w) U(2π w e₀) v dw` (Bochner integral). -/
def heatOp (T : WightmanTheory H Labels) (τ : ℝ) (v : H.carrier) : H.carrier :=
  ∫ w, heatIntegrand T τ v w

theorem continuous_cauchyK {τ : ℝ} (hτ : 0 < τ) : Continuous (cauchyK τ) :=
  Continuous.div continuous_const (by fun_prop) fun w => by positivity

theorem continuous_heatIntegrand {τ : ℝ} (hτ : 0 < τ) (v : H.carrier) :
    Continuous (heatIntegrand T τ v) := by
  unfold heatIntegrand
  refine Continuous.smul (Complex.continuous_ofReal.comp (continuous_cauchyK hτ)) ?_
  · exact (T.translations.stronglyContinuous v).comp
      (continuous_timeVec.comp (continuous_const.mul continuous_id))

theorem norm_heatIntegrand {τ : ℝ} (hτ : 0 < τ) (v : H.carrier) (w : ℝ) :
    ‖heatIntegrand T τ v w‖ = cauchyK τ w * ‖v‖ := by
  rw [heatIntegrand, norm_smul, T.translations.unitary, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (cauchyK_nonneg hτ w)]

theorem integrable_heatIntegrand {τ : ℝ} (hτ : 0 < τ) (v : H.carrier) :
    Integrable (heatIntegrand T τ v) :=
  ((integrable_cauchyK hτ).mul_const ‖v‖).mono' (continuous_heatIntegrand hτ v).aestronglyMeasurable
    (Eventually.of_forall fun w => (norm_heatIntegrand hτ v w).le)

/-- `‖e^{-τH} v‖ ≤ ‖v‖`. -/
theorem norm_heatOp_le {τ : ℝ} (hτ : 0 < τ) (v : H.carrier) : ‖heatOp T τ v‖ ≤ ‖v‖ := by
  calc ‖heatOp T τ v‖ ≤ ∫ w, cauchyK τ w * ‖v‖ :=
        norm_integral_le_of_norm_le ((integrable_cauchyK hτ).mul_const ‖v‖)
          (Eventually.of_forall fun w => (norm_heatIntegrand hτ v w).le)
    _ = ‖v‖ := by rw [integral_mul_const, integral_cauchyK hτ, one_mul]

theorem inner_translation_timeVec (hT : T.W0) (v : H.carrier) (s : ℝ) :
    inner ℂ v (T.translations.operator (timeVec s) v) =
      ∫ p, Complex.exp (↑(s * time p) * I) ∂(T.energyMomentum.diagonal v) := by
  rw [← hT.spectralRepresentation, charFun_apply]
  simp only [inner_timeVec]

/-- **Heat identity.** `⟨v, e^{-τH} v⟩ = heat(v, τ) = ∫ e^{-τ p⁰} dμ_v`. -/
theorem inner_heatOp (hT : T.W0) {τ : ℝ} (hτ : 0 < τ) (v : H.carrier) :
    inner ℂ v (heatOp T τ v) = (heat T v τ : ℂ) := by
  haveI := T.energyMomentum.finite v
  set μ := T.energyMomentum.diagonal v
  rw [heatOp, ← integral_inner (integrable_heatIntegrand hτ v)]
  have h1 : ∀ w, inner ℂ v (heatIntegrand T τ v w) =
      ∫ p, (cauchyK τ w : ℂ) * Complex.exp (↑(2 * π * w * time p) * I) ∂μ := by
    intro w
    rw [heatIntegrand, inner_smul_right, inner_translation_timeVec hT, ← integral_const_mul]
  simp_rw [h1]
  have hint : Integrable (Function.uncurry fun (w : ℝ) (p : Spacetime) =>
      (cauchyK τ w : ℂ) * Complex.exp (↑(2 * π * w * time p) * I)) (volume.prod μ) := by
    have hK : Integrable (fun w => (cauchyK τ w : ℂ)) := (integrable_cauchyK hτ).ofReal
    refine (hK.mul_prod (integrable_const (1 : ℂ) (μ := μ))).norm.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      exact Continuous.mul (Complex.continuous_ofReal.comp
        ((continuous_cauchyK hτ).comp continuous_fst)) (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_fst).mul
          (continuous_time.comp continuous_snd))).mul continuous_const))
    · refine Eventually.of_forall fun z => ?_
      simp only [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        le_refl]
  rw [integral_integral_swap hint]
  have h2 : ∀ᵐ p ∂μ, (∫ w, (cauchyK τ w : ℂ) * Complex.exp (↑(2 * π * w * time p) * I)) =
      ((Real.exp (-(τ * time p)) : ℝ) : ℂ) := by
    filter_upwards [ae_time_nonneg hT v] with p hp
    rw [integral_cauchyK_exp hτ, expAbs, abs_of_nonneg hp]
  rw [integral_congr_ae h2, integral_complex_ofReal, heat]

theorem heatOp_add {τ : ℝ} (hτ : 0 < τ) (u v : H.carrier) :
    heatOp T τ (u + v) = heatOp T τ u + heatOp T τ v := by
  rw [heatOp, heatOp, heatOp, ← integral_add (integrable_heatIntegrand hτ u)
    (integrable_heatIntegrand hτ v)]
  congr 1; funext w
  simp only [heatIntegrand, map_add, smul_add]

theorem heatOp_smul (τ : ℝ) (c : ℂ) (v : H.carrier) :
    heatOp T τ (c • v) = c • heatOp T τ v := by
  rw [heatOp, heatOp, ← integral_smul]
  congr 1; funext w
  simp only [heatIntegrand, map_smul, smul_comm (c : ℂ)]

/-- `⟨v, e^{-τH} v⟩` is real and nonnegative. -/
theorem inner_heatOp_re_nonneg (hT : T.W0) {τ : ℝ} (hτ : 0 < τ) (v : H.carrier) :
    0 ≤ (inner ℂ v (heatOp T τ v)).re ∧ (inner ℂ v (heatOp T τ v)).im = 0 := by
  rw [inner_heatOp hT hτ v, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨heat_nonneg' T v τ, rfl⟩

end Operator

/-! ## Mixed correlations as matrix elements of `e^{-sH}` -/

section Words

open YangMills YangMills.Hierarchy YangMillsMassGap MassGapBridge.Tube

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- **Hilbert side of obligation 1.** For `s > 0`, the mixed correlation at imaginary time is
the matrix element of the concrete contraction `heatOp A s` (a Cauchy average of time
translations) on the centered word vector:
`G_w(i s) = ⟨ψ_w, e^{-sH} ψ_w⟩`. -/
theorem wordExt_imag_eq_inner_heatOp (w : List (T.labels.carrier × TestFunction)) {s : ℝ}
    (hs : 0 < s) :
    wordExt S w ((s : ℂ) * I) =
      inner ℂ (centerL A.fields.vacuum.1 (A.fields.vector w).1)
        (heatOp A s (centerL A.fields.vacuum.1 (A.fields.vector w).1)) := by
  rw [wordExt_imag_eq_heat S w hs.le, inner_heatOp S.axioms.w0 hs]

/-- Consequently `‖G_w(i s)‖ ≤ ‖ψ_w‖ ‖e^{-sH} ψ_w‖`. -/
theorem norm_wordExt_imag_le (w : List (T.labels.carrier × TestFunction)) {s : ℝ}
    (hs : 0 < s) :
    ‖wordExt S w ((s : ℂ) * I)‖ ≤
      ‖centerL A.fields.vacuum.1 (A.fields.vector w).1‖ *
        ‖heatOp A s (centerL A.fields.vacuum.1 (A.fields.vector w).1)‖ := by
  rw [wordExt_imag_eq_inner_heatOp S w hs]
  exact norm_inner_le_norm _ _

end Words

end MassGapBridge.Euclid
