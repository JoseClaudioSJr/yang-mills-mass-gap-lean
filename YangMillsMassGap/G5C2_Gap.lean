import YangMillsMassGap.G5C2_Compact

/-!
# G5-C2 (part 5b): the spectral gap of the transfer operator in finite volume

**Theorem** (`transferOp_spectral_gap`). For `β ≥ 0`, let `λ₀ = ‖T‖`. Then `λ₀ > 0`, and there is a
unit vector `e`, real and strictly positive almost everywhere, with `T e = λ₀ e`, and a number
`λ₁ < λ₀` such that `Re ⟪T f, f⟫ ≤ λ₁ ‖f‖²` for every `f ⊥ e`. In particular every eigenvector of
`λ₀` is a multiple of `e` (`transferOp_top_eigen_simple`).

This is the finite-volume gap `λ₀ > λ₁` at fixed `L` and `β`. Proof:

1. **top of the spectrum** (`exists_eigenvector_norm`): for a compact positive operator `S ≠ 0`,
   `‖S‖` is in the spectrum (if not, the Rayleigh quotients would stay below `‖S‖ − ε`, but their
   supremum is `‖S‖`), hence an eigenvalue by the Fredholm alternative (Mathlib);
2. **Jentzsch** (`real_eigen_sign`, `eigen_pos`): `K_β ≥ k_min > 0` (`kmin_le_kernel`). For a real
   eigenvector `u` of `λ₀`, `Q(|u|) − Q(u) ≥ k_min ((∫|u|)² − (∫u)²)` while `Q(|u|) ≤ λ₀‖u‖² = Q(u)`;
   so `|∫ u| = ∫ |u|` and `u` has a constant sign; then `λ₀ u = T u ≥ k_min ∫ u > 0`;
3. **gap** (`transferOp_spectral_gap`): `T' = T − λ₀ ⟪e, ·⟫ e` is compact and positive. If
   `‖T'‖ ≥ λ₀`, step 1 gives an eigenvector `ψ ⊥ e` of `T` for `λ₀`; its real and imaginary parts are
   real eigenvectors orthogonal to `e > 0`, so they vanish by step 2. Hence `λ₁ = ‖T'‖ < λ₀`.

This gap depends on `L` and `β`; nothing here controls it as `L → ∞` or along a continuum limit.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open scoped ComplexConjugate

noncomputable section

namespace YangMillsMassGap.G5C2

/-! ## 1. The top of the spectrum of a compact positive operator -/

/-- For a compact positive operator `S ≠ 0` on a complex Hilbert space, `‖S‖` is an eigenvalue. -/
theorem exists_eigenvector_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] {S : E →L[ℂ] E} (hc : IsCompactOperator S)
    (hp : S.IsPositive) (h0 : S ≠ 0) :
    ∃ v : E, v ≠ 0 ∧ S v = (‖S‖ : ℂ) • v := by
  have hnorm : 0 < ‖S‖ := norm_pos_iff.2 h0
  have hspec : algebraMap ℝ ℂ ‖S‖ ∈ spectrum ℂ S := by
    by_contra hres
    have hres' : algebraMap ℝ ℂ ‖S‖ ∈ resolventSet ℂ S := not_not.mp hres
    obtain ⟨ε, hε, hle⟩ := S.rayleighQuotient_le_of_norm_mem_resolventSet hres'
    have hsup := S.norm_eq_iSup_rayleighQuotient hp.isSymmetric
    have hbd : ⨆ x, |S.rayleighQuotient x| ≤ ‖S‖ - ε := ciSup_le fun x => by
      rw [abs_of_nonneg (div_nonneg (hp.2 x) (sq_nonneg _))]
      exact hle x
    linarith
  have hμ : algebraMap ℝ ℂ ‖S‖ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℝ ℂ).injective).2 hnorm.ne'
  obtain ⟨v, hv⟩ := ((hc.hasEigenvalue_iff_mem_spectrum hμ).2 hspec).exists_hasEigenvector
  refine ⟨v, hv.2, ?_⟩
  have h := hv.apply_eq_smul
  exact h

variable {L : ℕ} [NeZero L]

/-! ## 2. A uniform lower bound for the kernel -/

theorem sAction_le (V : SConfig L) : sAction V ≤ 2 * Fintype.card (SPlaq L) := by
  have h : sAction V ≤ ∑ _q : SPlaq L, (2 : ℝ) :=
    Finset.sum_le_sum fun q _ => by
      have := (re_trace_bounds (sHol V q)).1
      unfold reTr
      linarith
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

/-- `k_min = e^{−2β|P_s|} e^{−2β|E|}`, a lower bound for `K_β`. -/
def kmin (β : ℝ) : ℝ :=
  Real.exp (-(β / 2) * (2 * Fintype.card (SPlaq L))) *
    Real.exp (-(β / 2) * (2 * Fintype.card (SPlaq L))) *
      Real.exp (-(β * (2 * Fintype.card (SLink L))))

theorem kmin_pos (β : ℝ) : 0 < kmin (L := L) β := by
  unfold kmin
  positivity

/-- **`K_β ≥ k_min > 0`.** -/
theorem kmin_le_kernel {β : ℝ} (hβ : 0 ≤ β) (V V' : SConfig L) : kmin β ≤ kernel β V V' := by
  unfold kmin kernel
  have e1 : Real.exp (-(β / 2) * (2 * Fintype.card (SPlaq L))) ≤ Real.exp (-(β / 2) * sAction V) :=
    Real.exp_le_exp.2 (by nlinarith [sAction_le V])
  have e2 : Real.exp (-(β / 2) * (2 * Fintype.card (SPlaq L))) ≤ Real.exp (-(β / 2) * sAction V') :=
    Real.exp_le_exp.2 (by nlinarith [sAction_le V'])
  have e3 := (integral_temporal_bounds hβ V V').1
  have p1 := Real.exp_pos (-(β / 2) * (2 * Fintype.card (SPlaq L)))
  have p3 := Real.exp_pos (-(β * (2 * Fintype.card (SLink L))))
  exact mul_le_mul (mul_le_mul e1 e2 p1.le ((Real.exp_pos _).le)) e3 p3.le
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

/-! ## 3. The quadratic form -/

/-- `Q(u) = ∫∫ u(V) K_β(V, V') u(V') dV dV'`. -/
def quadForm (β : ℝ) (u : SConfig L → ℝ) : ℝ :=
  ∫ p, u p.1 * kernel β p.1 p.2 * u p.2 ∂((sHaar (L := L)).prod sHaar)

/-- `Re ⟪T f, f⟫ = Q(Re f) + Q(Im f)`. -/
theorem re_inner_transferOp_eq {β : ℝ} (hβ : 0 ≤ β) (f : SliceHilbert L) :
    RCLike.re (inner ℂ (transferOp hβ f) f) =
      quadForm β (fun V => (f V).re) + quadForm β (fun V => (f V).im) := by
  have hum : Measurable fun V => (f V).re :=
    Complex.measurable_re.comp (Lp.stronglyMeasurable f).measurable
  have hvm : Measurable fun V => (f V).im :=
    Complex.measurable_im.comp (Lp.stronglyMeasurable f).measurable
  have hui : Integrable (fun V => (f V).re) (sHaar (L := L)) := (integrable_slice f).re
  have hvi : Integrable (fun V => (f V).im) (sHaar (L := L)) := (integrable_slice f).im
  rw [inner_transferOp, ← integral_re (integrable_dbl hβ f f)]
  have hpt : ∀ p : SConfig L × SConfig L,
      RCLike.re ((kernel β p.1 p.2 : ℂ) * (conj (f p.2) * f p.1)) =
        (f p.1).re * kernel β p.1 p.2 * (f p.2).re +
          (f p.1).im * kernel β p.1 p.2 * (f p.2).im := by
    intro p
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (integrable_quad hβ _ hum hui) (integrable_quad hβ _ hvm hvi)]
  rfl

theorem quadForm_congr (β : ℝ) {u v : SConfig L → ℝ} (h : u =ᵐ[sHaar (L := L)] v) :
    quadForm β u = quadForm β v := by
  have h1 : (u ∘ Prod.fst) =ᵐ[(sHaar (L := L)).prod sHaar] (v ∘ Prod.fst) :=
    (measurePreserving_fst (μ := sHaar (L := L)) (ν := sHaar (L := L))).quasiMeasurePreserving.ae_eq h
  have h2 : (u ∘ Prod.snd) =ᵐ[(sHaar (L := L)).prod sHaar] (v ∘ Prod.snd) :=
    (measurePreserving_snd (μ := sHaar (L := L)) (ν := sHaar (L := L))).quasiMeasurePreserving.ae_eq h
  unfold quadForm
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with p e1 e2
  simp only [Function.comp_apply] at e1 e2
  rw [e1, e2]

theorem quadForm_zero (β : ℝ) : quadForm (L := L) β (fun _ => 0) = 0 := by
  simp [quadForm]

/-- `Q(|u|) − Q(u) ≥ k_min ((∫|u|)² − (∫u)²)`. -/
theorem quadForm_abs_sub_ge {β : ℝ} (hβ : 0 ≤ β) (u : SConfig L → ℝ) (hu : Measurable u)
    (hui : Integrable u (sHaar (L := L))) :
    kmin β * ((∫ V, |u V| ∂(sHaar (L := L))) ^ 2 - (∫ V, u V ∂(sHaar (L := L))) ^ 2) ≤
      quadForm β (fun V => |u V|) - quadForm β u := by
  have hau : Measurable fun V => |u V| := continuous_abs.measurable.comp hu
  have hA := integrable_quad hβ (fun V => |u V|) hau hui.abs
  have hB := integrable_quad hβ u hu hui
  have hP : Integrable (fun p : SConfig L × SConfig L => |u p.1| * |u p.2|)
      ((sHaar (L := L)).prod sHaar) := hui.abs.mul_prod hui.abs
  have hP' : Integrable (fun p : SConfig L × SConfig L => u p.1 * u p.2)
      ((sHaar (L := L)).prod sHaar) := hui.mul_prod hui
  unfold quadForm
  rw [← integral_sub hA hB]
  calc kmin β * ((∫ V, |u V| ∂(sHaar (L := L))) ^ 2 - (∫ V, u V ∂(sHaar (L := L))) ^ 2)
      = ∫ p, kmin β * (|u p.1| * |u p.2| - u p.1 * u p.2) ∂((sHaar (L := L)).prod sHaar) := by
        rw [integral_const_mul, integral_sub hP hP',
          integral_prod_mul (fun V => |u V|) (fun V => |u V|), integral_prod_mul u u]
        ring
    _ ≤ ∫ p, (|u p.1| * kernel β p.1 p.2 * |u p.2| - u p.1 * kernel β p.1 p.2 * u p.2)
          ∂((sHaar (L := L)).prod sHaar) := by
        refine integral_mono ((hP.sub hP').const_mul _) (hA.sub hB) fun p => ?_
        have hxy : u p.1 * u p.2 ≤ |u p.1| * |u p.2| := by
          rw [← abs_mul]
          exact le_abs_self _
        have hk := mul_le_mul_of_nonneg_right (kmin_le_kernel hβ p.1 p.2) (sub_nonneg.2 hxy)
        have he : |u p.1| * kernel β p.1 p.2 * |u p.2| - u p.1 * kernel β p.1 p.2 * u p.2 =
            kernel β p.1 p.2 * (|u p.1| * |u p.2| - u p.1 * u p.2) := by ring
        show kmin β * (|u p.1| * |u p.2| - u p.1 * u p.2) ≤
          |u p.1| * kernel β p.1 p.2 * |u p.2| - u p.1 * kernel β p.1 p.2 * u p.2
        rw [he]
        exact hk

/-- If `(∫|u|)² ≤ (∫u)²`, then `u` has a constant sign. -/
theorem ae_sign_of_sq_le {u : SConfig L → ℝ} (hui : Integrable u (sHaar (L := L)))
    (h : (∫ V, |u V| ∂(sHaar (L := L))) ^ 2 ≤ (∫ V, u V ∂(sHaar (L := L))) ^ 2) :
    (∀ᵐ V ∂(sHaar (L := L)), 0 ≤ u V) ∨ (∀ᵐ V ∂(sHaar (L := L)), u V ≤ 0) := by
  have h0 : 0 ≤ ∫ V, |u V| ∂(sHaar (L := L)) := integral_nonneg fun V => abs_nonneg _
  have hle : ∫ V, |u V| ∂(sHaar (L := L)) ≤ |∫ V, u V ∂(sHaar (L := L))| := by
    rw [← sq_abs (∫ V, u V ∂(sHaar (L := L)))] at h
    exact (sq_le_sq₀ h0 (abs_nonneg _)).1 h
  have hge : |∫ V, u V ∂(sHaar (L := L))| ≤ ∫ V, |u V| ∂(sHaar (L := L)) :=
    abs_integral_le_integral_abs
  by_cases hs : 0 ≤ ∫ V, u V ∂(sHaar (L := L))
  · left
    rw [abs_of_nonneg hs] at hle hge
    have hz : ∫ V, (|u V| - u V) ∂(sHaar (L := L)) = 0 := by
      rw [integral_sub hui.abs hui]
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun V => sub_nonneg.2 (le_abs_self (u V))) (hui.abs.sub hui)).1 hz
    filter_upwards [hae] with V hV
    have hV' : |u V| - u V = 0 := hV
    have : |u V| = u V := by linarith
    exact abs_eq_self.1 this
  · right
    push Not at hs
    rw [abs_of_neg hs] at hle hge
    have hz : ∫ V, (|u V| + u V) ∂(sHaar (L := L)) = 0 := by
      rw [integral_add hui.abs hui]
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun V => by
        show 0 ≤ |u V| + u V
        linarith [neg_abs_le (u V)]) (hui.abs.add hui)).1 hz
    filter_upwards [hae] with V hV
    have hV' : |u V| + u V = 0 := hV
    have : |u V| = -u V := by linarith
    exact abs_eq_neg_self.1 this

/-! ## 4. Real eigenvectors of the top eigenvalue (Jentzsch) -/

/-- The norm of an `L²` function depends only on the pointwise norms. -/
theorem norm_slice_eq_of_ae {f g : SliceHilbert L} (h : ∀ᵐ V ∂(sHaar (L := L)), ‖f V‖ = ‖g V‖) :
    ‖f‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae h]

/-- **A real eigenvector of `λ₀ = ‖T‖` has a constant sign.** -/
theorem real_eigen_sign {β : ℝ} (hβ : 0 ≤ β) {g : SliceHilbert L}
    (hgim : ∀ᵐ V ∂(sHaar (L := L)), (g V).im = 0)
    (hg : transferOp hβ g = (‖transferOp (L := L) hβ‖ : ℂ) • g) :
    (∀ᵐ V ∂(sHaar (L := L)), 0 ≤ (g V).re) ∨ (∀ᵐ V ∂(sHaar (L := L)), (g V).re ≤ 0) := by
  have hum : Measurable fun V => (g V).re :=
    Complex.measurable_re.comp (Lp.stronglyMeasurable g).measurable
  have hui : Integrable (fun V => (g V).re) (sHaar (L := L)) := (integrable_slice g).re
  -- `Q(u) = λ₀ ‖g‖²`
  have hQu : quadForm β (fun V => (g V).re) = ‖transferOp (L := L) hβ‖ * ‖g‖ ^ 2 := by
    have h1 := re_inner_transferOp_eq hβ g
    rw [quadForm_congr β hgim, quadForm_zero, add_zero] at h1
    rw [← h1, hg, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
      Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  -- `Q(|u|) ≤ λ₀ ‖g‖²`
  have hmem : MemLp (fun V => (|(g V).re| : ℂ)) 2 (sHaar (L := L)) :=
    MemLp.of_le (Lp.memLp g)
      ((Complex.continuous_ofReal.comp continuous_abs).comp_aestronglyMeasurable
        hum.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun V => by
        show ‖((|(g V).re| : ℝ) : ℂ)‖ ≤ ‖g V‖
        rw [Complex.norm_real, Real.norm_eq_abs, abs_abs]
        exact Complex.abs_re_le_norm _)
  have hcoe : ⇑(hmem.toLp _) =ᵐ[sHaar (L := L)] fun V => (|(g V).re| : ℂ) := hmem.coeFn_toLp
  have hnorm : ‖hmem.toLp _‖ = ‖g‖ := by
    refine norm_slice_eq_of_ae ?_
    filter_upwards [hcoe, hgim] with V e1 e2
    have hgV : g V = ((g V).re : ℂ) := Complex.ext rfl (by simp [e2])
    rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_abs]
    conv_rhs => rw [hgV]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hQabs : quadForm β (fun V => |(g V).re|) ≤ ‖transferOp (L := L) hβ‖ * ‖g‖ ^ 2 := by
    have h1 := re_inner_transferOp_eq hβ (hmem.toLp _)
    have hre : (fun V => ((hmem.toLp _ : SliceHilbert L) V).re) =ᵐ[sHaar (L := L)]
        fun V => |(g V).re| :=
      hcoe.mono fun V e => by simp only [e, Complex.ofReal_re]
    have him : (fun V => ((hmem.toLp _ : SliceHilbert L) V).im) =ᵐ[sHaar (L := L)]
        fun _ => (0 : ℝ) :=
      hcoe.mono fun V e => by simp only [e, Complex.ofReal_im]
    rw [quadForm_congr β hre, quadForm_congr β him, quadForm_zero, add_zero] at h1
    rw [← h1, ← hnorm]
    calc RCLike.re (inner ℂ (transferOp hβ (hmem.toLp _)) (hmem.toLp _))
        ≤ ‖transferOp hβ (hmem.toLp _)‖ * ‖(hmem.toLp _ : SliceHilbert L)‖ :=
          re_inner_le_norm _ _
      _ ≤ ‖transferOp (L := L) hβ‖ * ‖(hmem.toLp _ : SliceHilbert L)‖ *
            ‖(hmem.toLp _ : SliceHilbert L)‖ :=
          mul_le_mul_of_nonneg_right ((transferOp hβ).le_opNorm _) (norm_nonneg _)
      _ = ‖transferOp (L := L) hβ‖ * ‖(hmem.toLp _ : SliceHilbert L)‖ ^ 2 := by ring
  have hgap := quadForm_abs_sub_ge hβ (fun V => (g V).re) hum hui
  have hk := kmin_pos (L := L) β
  have hsq : (∫ V, |(g V).re| ∂(sHaar (L := L))) ^ 2 ≤ (∫ V, (g V).re ∂(sHaar (L := L))) ^ 2 := by
    by_contra hc
    push Not at hc
    have : 0 < kmin β * ((∫ V, |(g V).re| ∂(sHaar (L := L))) ^ 2 -
        (∫ V, (g V).re ∂(sHaar (L := L))) ^ 2) :=
      mul_pos hk (by linarith)
    linarith
  exact ae_sign_of_sq_le hui hsq

/-- An `L²` function that is real and zero almost everywhere is `0`. -/
theorem eq_zero_of_re_im {g : SliceHilbert L} (hre : ∀ᵐ V ∂(sHaar (L := L)), (g V).re = 0)
    (him : ∀ᵐ V ∂(sHaar (L := L)), (g V).im = 0) : g = 0 := by
  refine Lp.ext ?_
  filter_upwards [hre, him, Lp.coeFn_zero ℂ 2 (sHaar (L := L))] with V e1 e2 e3
  rw [e3, Pi.zero_apply]
  exact Complex.ext e1 e2

/-- `re (T f)(V) = ∫ K_β(V, V') re f(V') dV'`. -/
theorem re_applyFun {β : ℝ} (hβ : 0 ≤ β) (f : SliceHilbert L) (V : SConfig L) :
    (applyFun β f V).re = ∫ V', kernel β V V' * (f V').re ∂(sHaar (L := L)) := by
  show (∫ V', (kernel β V V' : ℂ) * f V' ∂(sHaar (L := L))).re = _
  rw [← RCLike.re_to_complex, ← integral_re (integrable_kernel_mul hβ V f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

theorem im_applyFun {β : ℝ} (hβ : 0 ≤ β) (f : SliceHilbert L) (V : SConfig L) :
    (applyFun β f V).im = ∫ V', kernel β V V' * (f V').im ∂(sHaar (L := L)) := by
  show (∫ V', (kernel β V V' : ℂ) * f V' ∂(sHaar (L := L))).im = _
  rw [← RCLike.im_to_complex, ← integral_im (integrable_kernel_mul hβ V f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
  simp only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero]

/-- `k_min ∫ u ≤ re (T g)(V)` for a nonnegative real `g`. -/
theorem kmin_integral_le {β : ℝ} (hβ : 0 ≤ β) {g : SliceHilbert L}
    (hpos : ∀ᵐ V ∂(sHaar (L := L)), 0 ≤ (g V).re) (V : SConfig L) :
    kmin β * ∫ V', (g V').re ∂(sHaar (L := L)) ≤ (applyFun β g V).re := by
  rw [re_applyFun hβ g V, ← integral_const_mul]
  refine integral_mono_ae ((integrable_slice g).re.const_mul _)
    ((integrable_kernel_mul hβ V g).re) ?_
  filter_upwards [hpos] with V' hV'
  show kmin β * (g V').re ≤ RCLike.re ((kernel β V V' : ℂ) * g V')
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_right (kmin_le_kernel hβ V V') hV'

/-- **A nonnegative real eigenvector of `λ₀` is strictly positive.** -/
theorem eigen_pos {β : ℝ} (hβ : 0 ≤ β) {g : SliceHilbert L} (hg0 : g ≠ 0)
    (hgim : ∀ᵐ V ∂(sHaar (L := L)), (g V).im = 0)
    (hg : transferOp hβ g = (‖transferOp (L := L) hβ‖ : ℂ) • g)
    (hpos : ∀ᵐ V ∂(sHaar (L := L)), 0 ≤ (g V).re) :
    ∀ᵐ V ∂(sHaar (L := L)), 0 < (g V).re := by
  have hui : Integrable (fun V => (g V).re) (sHaar (L := L)) := (integrable_slice g).re
  have hint : 0 < ∫ V, (g V).re ∂(sHaar (L := L)) := by
    rcases (integral_nonneg_of_ae hpos).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz := (integral_eq_zero_iff_of_nonneg_ae hpos hui).1 h.symm
      exact hg0 (eq_zero_of_re_im hz hgim)
  have hposint : 0 < kmin β * ∫ V', (g V').re ∂(sHaar (L := L)) := mul_pos (kmin_pos β) hint
  have hλ : 0 < ‖transferOp (L := L) hβ‖ := by
    refine norm_pos_iff.2 fun hT0 => ?_
    have hz : ⇑(transferOp hβ g) =ᵐ[sHaar (L := L)] (0 : SConfig L → ℂ) := by
      rw [hT0]
      exact Lp.coeFn_zero ℂ 2 _
    have hzero : ∀ᵐ V ∂(sHaar (L := L)), applyFun β g V = 0 := by
      filter_upwards [coeFn_transferOp hβ g, hz] with V e1 e2
      rw [← e1, e2, Pi.zero_apply]
    obtain ⟨V, hV⟩ := hzero.exists
    have := kmin_integral_le hβ hpos V
    rw [hV, Complex.zero_re] at this
    linarith
  filter_upwards [coeFn_transferOp hβ g, Lp.coeFn_smul (‖transferOp (L := L) hβ‖ : ℂ) g]
    with V e1 e2
  have hval : (applyFun β g V).re = ‖transferOp (L := L) hβ‖ * (g V).re := by
    rw [← e1, hg, e2, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
  have hge := kmin_integral_le hβ hpos V
  rw [hval] at hge
  exact pos_of_mul_pos_right (hposint.trans_le hge) hλ.le

end YangMillsMassGap.G5C2
