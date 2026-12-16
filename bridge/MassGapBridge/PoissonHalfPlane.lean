import MassGapBridge.HeatSemigroup

/-!
# Poisson representation on the upper half-plane (seed-independent infrastructure)

For `F : ℂ → ℂ` complex differentiable on `{0 < Im z}`, continuous on `{0 ≤ Im z}` and
bounded there, and `y > 0`:

`F(x + i y) = ∫ K_y(u) F(x + 2π u) du`,   `K_y(u) = 2y / (y² + 4π² u²)`

(`poisson_halfPlane`; `K` is the kernel `cauchyK` of `HeatSemigroup.lean`, the rescaled
Cauchy/Poisson kernel). Proof: the Cayley map `ξ ↦ i(1+ξ)/(1-ξ)` sends the unit disc to the
half-plane; mean value property (Mathlib) on circles of radius `ρ < 1`; dominated
convergence `ρ → 1`; change of variables `θ = π + 2 arctan t`; affine rescaling.

Application (`wordExt_poisson`): the mixed object `G_w` at every point of the open
half-plane is the Cauchy average of the real-time truncated Wightman data,
`G_w(x + i s) = ∫ K_s(u) truncW w (x + 2π u) du`.

This is analysis infrastructure only. It does not identify `G_w(i s)` with a Euclidean
(Wilson) correlation, gives no decay, and is not uniform in `N` or `p`.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set Real

/-! ## The Cayley map -/

/-- `ξ ↦ i (1 + ξ) / (1 - ξ)`, unit disc → upper half-plane. -/
def cay (ξ : ℂ) : ℂ := I * (1 + ξ) / (1 - ξ)

theorem cay_zero : cay 0 = I := by simp [cay]

theorem cay_im (ξ : ℂ) :
    (cay ξ).im = (1 - ξ.re ^ 2 - ξ.im ^ 2) / normSq (1 - ξ) := by
  simp only [cay, div_im, mul_re, mul_im, I_re, I_im, add_re, add_im, sub_re, sub_im, one_re,
    one_im]
  ring

theorem cay_im_nonneg {ξ : ℂ} (h : ‖ξ‖ ≤ 1) : 0 ≤ (cay ξ).im := by
  rw [cay_im]
  refine div_nonneg ?_ (normSq_nonneg _)
  have : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
  rw [← Complex.normSq_eq_norm_sq, normSq_apply] at this
  nlinarith

theorem cay_im_pos {ξ : ℂ} (h : ‖ξ‖ < 1) : 0 < (cay ξ).im := by
  rw [cay_im]
  have hne : (1 : ℂ) - ξ ≠ 0 := by
    intro h0; rw [sub_eq_zero] at h0; rw [← h0] at h; simp at h
  refine div_pos ?_ (normSq_pos.2 hne)
  have : ‖ξ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ξ]
  rw [← Complex.normSq_eq_norm_sq, normSq_apply] at this
  nlinarith

theorem differentiableAt_cay {ξ : ℂ} (h : ξ ≠ 1) : DifferentiableAt ℂ cay ξ :=
  ((differentiableAt_const _).mul ((differentiableAt_const _).add differentiableAt_id)).div
    ((differentiableAt_const _).sub differentiableAt_id) (sub_ne_zero.2 (Ne.symm h))

theorem ne_one_of_norm_lt {ξ : ℂ} (h : ‖ξ‖ < 1) : ξ ≠ 1 := by
  rintro rfl; simp at h

/-- The boundary parametrization: `cay (e^{i(π + 2 arctan t)}) = t`. -/
theorem cay_circleMap_arctan (t : ℝ) : cay (circleMap 0 1 (π + 2 * Real.arctan t)) = t := by
  set α := Real.arctan t
  have hc : 0 < Real.cos α := Real.cos_arctan_pos t
  have ht : t = Real.sin α / Real.cos α := by rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hsc := Real.sin_sq_add_cos_sq α
  set ξ := circleMap 0 1 (π + 2 * α)
  have hre : ξ.re = 1 - 2 * Real.cos α ^ 2 := by
    simp only [ξ, circleMap, zero_add, ofReal_one, one_mul, exp_ofReal_mul_I_re]
    rw [Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_two_mul]; ring
  have him : ξ.im = -(2 * Real.sin α * Real.cos α) := by
    simp only [ξ, circleMap, zero_add, ofReal_one, one_mul, exp_ofReal_mul_I_im]
    rw [Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_two_mul]; ring
  have hne : (1 : ℂ) - ξ ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [sub_re, one_re, zero_re, hre] at this
    nlinarith
  rw [cay, div_eq_iff hne]
  apply Complex.ext
  · simp only [mul_re, I_re, I_im, add_re, add_im, sub_re, sub_im, one_re, one_im,
      ofReal_re, ofReal_im, hre, him]
    rw [ht]; field_simp; ring
  · simp only [mul_im, I_re, I_im, add_re, add_im, sub_re, sub_im, one_re, one_im,
      ofReal_re, ofReal_im, hre, him]
    rw [ht]; field_simp; nlinarith

theorem circleMap_one_ne_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * π) : circleMap 0 1 θ ≠ 1 := by
  intro h
  simp only [circleMap, zero_add, ofReal_one, one_mul] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have him := congrArg Complex.im hn
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_add,
    intCast_re, intCast_im, re_ofNat, im_ofNat] at him
  have hθ : θ = n * (2 * π) := by
    simp only [mul_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat] at him; linarith
  have hπ := Real.pi_pos
  have h1' : (0 : ℝ) < n := by
    by_contra hneg; push Not at hneg; nlinarith
  have h2' : (n : ℝ) < 1 := by
    by_contra hneg; push Not at hneg; nlinarith
  have a : (0 : ℤ) < n := by exact_mod_cast h1'
  have b : n < (1 : ℤ) := by exact_mod_cast h2'
  omega

/-! ## The unit Poisson formula -/

section Unit

variable {F : ℂ → ℂ}

theorem diffContOnCl_comp_cay (hF : DiffContOnCl ℂ F {z : ℂ | 0 < z.im}) {ρ : ℝ}
    (h0 : 0 < ρ) (h1 : ρ < 1) : DiffContOnCl ℂ (F ∘ cay) (Metric.ball 0 |ρ|) := by
  apply DifferentiableOn.diffContOnCl
  intro ξ hξ
  rw [closure_ball _ (by positivity), abs_of_pos h0, Metric.mem_closedBall, dist_zero_right]
    at hξ
  have hlt : ‖ξ‖ < 1 := hξ.trans_lt h1
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  exact ((hF.differentiableOn.differentiableAt (hopen.mem_nhds (cay_im_pos hlt))).comp ξ
    (differentiableAt_cay (ne_one_of_norm_lt hlt))).differentiableWithinAt

theorem continuousOn_closure (hF : DiffContOnCl ℂ F {z : ℂ | 0 < z.im}) :
    ContinuousOn F {z : ℂ | 0 ≤ z.im} := by
  simpa [Complex.closure_setOf_lt_im] using hF.continuousOn

/-- Interval integral over the circle of radius `ρ`. -/
def circInt (F : ℂ → ℂ) (ρ : ℝ) : ℂ := ∫ θ in (0 : ℝ)..2 * π, F (cay (circleMap 0 ρ θ))

theorem circInt_eq (hF : DiffContOnCl ℂ F {z : ℂ | 0 < z.im}) {ρ : ℝ} (h0 : 0 < ρ)
    (h1 : ρ < 1) : circInt F ρ = (2 * π : ℂ) * F I := by
  have h := (diffContOnCl_comp_cay hF h0 h1).circleAverage
  rw [circleAverage_def] at h
  simp only [Function.comp_apply, cay_zero] at h
  rw [circInt, ← h, Complex.real_smul, ← mul_assoc]
  have : (2 * π : ℂ) * ((2 * π : ℝ)⁻¹ : ℝ) = 1 := by
    push_cast; exact mul_inv_cancel₀ (by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0))
  rw [this, one_mul]

theorem tendsto_circInt (hF : DiffContOnCl ℂ F {z : ℂ | 0 < z.im}) {M : ℝ}
    (hM : ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ M) :
    Tendsto (circInt F) (𝓝[<] 1) (𝓝 (circInt F 1)) := by
  have hev : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hC := continuousOn_closure hF
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hev] with ρ hρ
    refine Continuous.aestronglyMeasurable ?_
    refine hC.comp_continuous ?_ fun θ => ?_
    · refine continuous_iff_continuousAt.2 fun θ => ?_
      refine (differentiableAt_cay (ne_one_of_norm_lt ?_)).continuousAt.comp
        (continuous_circleMap 0 ρ).continuousAt
      rw [norm_circleMap_zero, abs_of_pos hρ.1]; exact hρ.2
    · refine (cay_im_pos ?_).le
      rw [norm_circleMap_zero, abs_of_pos hρ.1]; exact hρ.2
  · filter_upwards [hev] with ρ hρ
    refine Eventually.of_forall fun θ _ => hM _ (cay_im_nonneg ?_)
    rw [norm_circleMap_zero, abs_of_pos hρ.1]; exact hρ.2.le
  · have hne : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ 2 * π := by
      rw [ae_iff]; simp
    filter_upwards [hne] with θ hθ hmem
    rw [uIoc_of_le (by positivity)] at hmem
    have hθ1 : circleMap 0 1 θ ≠ 1 :=
      circleMap_one_ne_one hmem.1 (lt_of_le_of_ne hmem.2 hθ)
    set g : ℝ → ℂ := fun ρ => cay (circleMap 0 ρ θ)
    have hcm : Continuous fun ρ : ℝ => circleMap 0 ρ θ := by
      simp only [circleMap, zero_add]; fun_prop
    have hg : ContinuousAt g 1 :=
      ContinuousAt.comp (f := fun ρ : ℝ => circleMap 0 ρ θ)
        (differentiableAt_cay hθ1).continuousAt hcm.continuousAt
    have hin : g 1 ∈ {z : ℂ | 0 ≤ z.im} := by
      refine cay_im_nonneg ?_
      rw [norm_circleMap_zero, abs_one]
    have hg' : Tendsto g (𝓝[<] 1) (𝓝[{z : ℂ | 0 ≤ z.im}] (g 1)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hg.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hev] with ρ hρ
      refine (cay_im_pos ?_).le
      rw [norm_circleMap_zero, abs_of_pos hρ.1]; exact hρ.2
    exact (hC _ hin).tendsto.comp hg'

theorem circInt_one (hF : DiffContOnCl ℂ F {z : ℂ | 0 < z.im}) {M : ℝ}
    (hM : ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ M) : circInt F 1 = (2 * π : ℂ) * F I := by
  have hev : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  refine tendsto_nhds_unique (tendsto_circInt hF hM) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hev] with ρ hρ
  exact (circInt_eq hF hρ.1 hρ.2).symm

theorem image_arctan_param :
    (fun t : ℝ => π + 2 * Real.arctan t) '' univ = Ioo 0 (2 * π) := by
  ext θ
  simp only [image_univ, mem_range, mem_Ioo]
  constructor
  · rintro ⟨t, rfl⟩
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨Real.tan ((θ - π) / 2), ?_⟩
    rw [Real.arctan_tan (by linarith) (by linarith)]; ring

theorem circInt_one_eq_integral (F : ℂ → ℂ) :
    circInt F 1 = ∫ t : ℝ, ((2 * (1 + t ^ 2)⁻¹ : ℝ) : ℂ) * F t := by
  rw [circInt, intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
    ← image_arctan_param]
  rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (f' := fun t => 2 * (1 / (1 + t ^ 2)))
    (fun t _ => (((Real.hasDerivAt_arctan t).const_mul 2).const_add π).hasDerivWithinAt)
    (fun a _ b _ hab => Real.arctan_injective (by linarith [hab]))]
  rw [Measure.restrict_univ]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [cay_circleMap_arctan, Complex.real_smul, one_div]
  congr 1
  rw [abs_of_pos (by positivity)]

/-- **Unit Poisson formula.** `F(i) = (2π)⁻¹ ∫ 2(1+t²)⁻¹ F(t) dt`. -/
theorem poisson_unit (hF : DiffContOnCl ℂ F {z : ℂ | 0 < z.im}) {M : ℝ}
    (hM : ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ M) :
    F I = (2 * π : ℂ)⁻¹ * ∫ t : ℝ, ((2 * (1 + t ^ 2)⁻¹ : ℝ) : ℂ) * F t := by
  rw [← circInt_one_eq_integral, circInt_one hF hM, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)), one_mul]

end Unit

/-! ## The half-plane Poisson formula -/

/-- **Poisson representation on the upper half-plane.** -/
theorem poisson_halfPlane {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F {z : ℂ | 0 < z.im}) {M : ℝ}
    (hM : ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ M) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    F (x + y * I) = ∫ u : ℝ, (cauchyK y u : ℂ) * F (x + 2 * π * u) := by
  set A : ℂ → ℂ := fun ζ => (x : ℂ) + (y : ℂ) * ζ
  have hA : Differentiable ℂ A := by fun_prop
  have hAim : ∀ ζ : ℂ, (A ζ).im = y * ζ.im := by intro ζ; simp [A]
  have hG : DiffContOnCl ℂ (F ∘ A) {z : ℂ | 0 < z.im} :=
    hF.comp hA.diffContOnCl fun ζ hζ => by
      simp only [mem_setOf_eq, hAim] at hζ ⊢; positivity
  have hGM : ∀ z : ℂ, 0 ≤ z.im → ‖(F ∘ A) z‖ ≤ M := fun z hz =>
    hM _ (by rw [hAim]; positivity)
  have h := poisson_unit hG hGM
  simp only [Function.comp_apply, A] at h
  rw [h]
  -- rescale `t = (2π / y) u`
  set g : ℝ → ℂ := fun t => ((2 * (1 + t ^ 2)⁻¹ : ℝ) : ℂ) * F (x + y * t)
  have hpt : ∀ u : ℝ, (cauchyK y u : ℂ) * F (x + 2 * π * u) =
      (y : ℂ)⁻¹ * g ((2 * π / y) * u) := by
    intro u
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have harg : (x : ℂ) + (y : ℂ) * (((2 * π / y) * u : ℝ) : ℂ) = x + 2 * π * u := by
      push_cast; field_simp
    simp only [g, harg, cauchyK]
    rw [← mul_assoc]
    congr 1
    have hd : (y ^ 2 + 4 * π ^ 2 * u ^ 2 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
    Measure.integral_comp_mul_left g (2 * π / y)]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * π / y)⁻¹), Complex.real_smul, ← mul_assoc]
  congr 1
  push_cast
  field_simp

/-! ## Application: the mixed object `G_w` -/

section Words

open YangMills YangMills.Hierarchy YangMillsMassGap MassGapBridge.Tube

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- **Poisson representation of `G_w`.** For `s > 0`, `G_w(x + i s)` is the Cauchy average
of the real-time truncated Wightman data `truncW w`. -/
theorem wordExt_poisson (w : List (T.labels.carrier × TestFunction)) (x : ℝ) {s : ℝ}
    (hs : 0 < s) :
    wordExt S w (x + s * I) = ∫ u : ℝ, (cauchyK s u : ℂ) * truncW A w (x + 2 * π * u) := by
  obtain ⟨N, hN⟩ := wordExt_bounded S w
  rw [poisson_halfPlane (wordExt_diffContOnCl S w) hN x hs]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [← wordExt_real S w (x + 2 * π * u)]
  push_cast; rfl

/-- In particular `⟨ψ_w, e^{-sH} ψ_w⟩ = G_w(i s) = ∫ K_s(u) truncW w (2π u) du`. -/
theorem wordExt_imag_poisson (w : List (T.labels.carrier × TestFunction)) {s : ℝ}
    (hs : 0 < s) :
    wordExt S w ((s : ℂ) * I) = ∫ u : ℝ, (cauchyK s u : ℂ) * truncW A w (2 * π * u) := by
  have h := wordExt_poisson S w 0 hs
  simpa using h

end Words

end MassGapBridge.Euclid
