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

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "toL2" => YangMillsMassGap.G5C2.toL2G G

local notation "SConfig" => YangMillsMassGap.G5C2.SConfigG G

local notation "reTr" => YangMillsMassGap.G5C2.reTrG G

local notation "sHaar" => YangMillsMassGap.G5C2.sHaarG G

local notation "applyFun" => YangMillsMassGap.G5C2.applyFunG G

local notation "transferOp" => YangMillsMassGap.G5C2.transferOpG G

local notation "SliceHilbert" => YangMillsMassGap.G5C2.SliceHilbertG G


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
      have := (abs_le.1 (abs_re_trace_div_le (sHol V q))).1
      unfold reTrG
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
theorem kmin_le_kernel {β : ℝ} (hβ : 0 ≤ β) (V V' : SConfig L) : kmin (L := L) β ≤ kernel β V V' := by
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

variable (G) in
/-- `Q(u) = ∫∫ u(V) K_β(V, V') u(V') dV dV'`. -/
def quadFormG (β : ℝ) (u : SConfig L → ℝ) : ℝ :=
  ∫ p, u p.1 * kernel β p.1 p.2 * u p.2 ∂(((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod sHaar)

local notation "quadForm" => quadFormG G

/-- `Re ⟪T f, f⟫ = Q(Re f) + Q(Im f)`. -/
theorem re_inner_transferOp_eq {β : ℝ} (hβ : 0 ≤ β) (f : SliceHilbert L) :
    RCLike.re (inner ℂ (transferOp hβ f) f) =
      quadForm β (fun V => (f V).re) + quadForm β (fun V => (f V).im) := by
  have hum : Measurable fun V => (f V).re :=
    Complex.measurable_re.comp (Lp.stronglyMeasurable f).measurable
  have hvm : Measurable fun V => (f V).im :=
    Complex.measurable_im.comp (Lp.stronglyMeasurable f).measurable
  have hui : Integrable (fun V => (f V).re) ((YangMillsMassGap.G5C2.sHaarG G (L := L))) := (integrable_slice f).re
  have hvi : Integrable (fun V => (f V).im) ((YangMillsMassGap.G5C2.sHaarG G (L := L))) := (integrable_slice f).im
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

theorem quadForm_congr (β : ℝ) {u v : SConfig L → ℝ} (h : u =ᵐ[(YangMillsMassGap.G5C2.sHaarG G (L := L))] v) :
    quadForm β u = quadForm β v := by
  have h1 : (u ∘ Prod.fst) =ᵐ[((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod sHaar] (v ∘ Prod.fst) :=
    (measurePreserving_fst (μ := (YangMillsMassGap.G5C2.sHaarG G (L := L))) (ν := (YangMillsMassGap.G5C2.sHaarG G (L := L)))).quasiMeasurePreserving.ae_eq h
  have h2 : (u ∘ Prod.snd) =ᵐ[((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod sHaar] (v ∘ Prod.snd) :=
    (measurePreserving_snd (μ := (YangMillsMassGap.G5C2.sHaarG G (L := L))) (ν := (YangMillsMassGap.G5C2.sHaarG G (L := L)))).quasiMeasurePreserving.ae_eq h
  unfold quadFormG
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with p e1 e2
  simp only [Function.comp_apply] at e1 e2
  rw [e1, e2]

theorem quadForm_zero (β : ℝ) : (quadFormG G (L := L)) β (fun _ => 0) = 0 := by
  simp [quadFormG]

/-- `Q(|u|) − Q(u) ≥ k_min ((∫|u|)² − (∫u)²)`. -/
theorem quadForm_abs_sub_ge {β : ℝ} (hβ : 0 ≤ β) (u : SConfig L → ℝ) (hu : Measurable u)
    (hui : Integrable u ((YangMillsMassGap.G5C2.sHaarG G (L := L)))) :
    kmin (L := L) β * ((∫ V, |u V| ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))) ^ 2 - (∫ V, u V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))) ^ 2) ≤
      quadForm β (fun V => |u V|) - quadForm β u := by
  have hau : Measurable fun V => |u V| := continuous_abs.measurable.comp hu
  have hA := integrable_quad hβ (fun V => |u V|) hau hui.abs
  have hB := integrable_quad hβ u hu hui
  have hP : Integrable (fun p : SConfig L × SConfig L => |u p.1| * |u p.2|)
      (((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod sHaar) := hui.abs.mul_prod hui.abs
  have hP' : Integrable (fun p : SConfig L × SConfig L => u p.1 * u p.2)
      (((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod sHaar) := hui.mul_prod hui
  unfold quadFormG
  rw [← integral_sub hA hB]
  calc kmin (L := L) β * ((∫ V, |u V| ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))) ^ 2 - (∫ V, u V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))) ^ 2)
      = ∫ p, kmin (L := L) β * (|u p.1| * |u p.2| - u p.1 * u p.2) ∂(((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod sHaar) := by
        rw [integral_const_mul, integral_sub hP hP',
          integral_prod_mul (fun V => |u V|) (fun V => |u V|), integral_prod_mul u u]
        ring
    _ ≤ ∫ p, (|u p.1| * kernel β p.1 p.2 * |u p.2| - u p.1 * kernel β p.1 p.2 * u p.2)
          ∂(((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod sHaar) := by
        refine integral_mono ((hP.sub hP').const_mul _) (hA.sub hB) fun p => ?_
        have hxy : u p.1 * u p.2 ≤ |u p.1| * |u p.2| := by
          rw [← abs_mul]
          exact le_abs_self _
        have hk := mul_le_mul_of_nonneg_right (kmin_le_kernel hβ p.1 p.2) (sub_nonneg.2 hxy)
        have he : |u p.1| * kernel β p.1 p.2 * |u p.2| - u p.1 * kernel β p.1 p.2 * u p.2 =
            kernel β p.1 p.2 * (|u p.1| * |u p.2| - u p.1 * u p.2) := by ring
        show kmin (L := L) β * (|u p.1| * |u p.2| - u p.1 * u p.2) ≤
          |u p.1| * kernel β p.1 p.2 * |u p.2| - u p.1 * kernel β p.1 p.2 * u p.2
        rw [he]
        exact hk

/-- If `(∫|u|)² ≤ (∫u)²`, then `u` has a constant sign. -/
theorem ae_sign_of_sq_le {u : SConfig L → ℝ} (hui : Integrable u ((YangMillsMassGap.G5C2.sHaarG G (L := L))))
    (h : (∫ V, |u V| ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))) ^ 2 ≤ (∫ V, u V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))) ^ 2) :
    (∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), 0 ≤ u V) ∨ (∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), u V ≤ 0) := by
  have h0 : 0 ≤ ∫ V, |u V| ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) := integral_nonneg fun V => abs_nonneg _
  have hle : ∫ V, |u V| ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) ≤ |∫ V, u V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))| := by
    rw [← sq_abs (∫ V, u V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))))] at h
    exact (sq_le_sq₀ h0 (abs_nonneg _)).1 h
  have hge : |∫ V, u V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))| ≤ ∫ V, |u V| ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) :=
    abs_integral_le_integral_abs
  by_cases hs : 0 ≤ ∫ V, u V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))
  · left
    rw [abs_of_nonneg hs] at hle hge
    have hz : ∫ V, (|u V| - u V) ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) = 0 := by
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
    have hz : ∫ V, (|u V| + u V) ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) = 0 := by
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
theorem norm_slice_eq_of_ae {f g : SliceHilbert L} (h : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), ‖f V‖ = ‖g V‖) :
    ‖f‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae h]

/-- **A real eigenvector of `λ₀ = ‖T‖` has a constant sign.** -/
theorem real_eigen_sign {β : ℝ} (hβ : 0 ≤ β) {g : SliceHilbert L}
    (hgim : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (g V).im = 0)
    (hg : transferOp hβ g = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • g) :
    (∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), 0 ≤ (g V).re) ∨ (∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (g V).re ≤ 0) := by
  have hum : Measurable fun V => (g V).re :=
    Complex.measurable_re.comp (Lp.stronglyMeasurable g).measurable
  have hui : Integrable (fun V => (g V).re) ((YangMillsMassGap.G5C2.sHaarG G (L := L))) := (integrable_slice g).re
  -- `Q(u) = λ₀ ‖g‖²`
  have hQu : quadForm β (fun V => (g V).re) = ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ * ‖g‖ ^ 2 := by
    have h1 := re_inner_transferOp_eq hβ g
    rw [quadForm_congr β hgim, quadForm_zero, add_zero] at h1
    rw [← h1, hg, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
      Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  -- `Q(|u|) ≤ λ₀ ‖g‖²`
  have hmem : MemLp (fun V => ((|(g V).re| : ℝ) : ℂ)) 2 ((YangMillsMassGap.G5C2.sHaarG G (L := L))) :=
    MemLp.of_le (Lp.memLp g)
      ((Complex.continuous_ofReal.comp continuous_abs).comp_aestronglyMeasurable
        hum.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun V => by
        show ‖((|(g V).re| : ℝ) : ℂ)‖ ≤ ‖g V‖
        rw [Complex.norm_real, Real.norm_eq_abs, abs_abs]
        exact Complex.abs_re_le_norm _)
  have hcoe : ⇑(hmem.toLp _) =ᵐ[(YangMillsMassGap.G5C2.sHaarG G (L := L))] fun V => ((|(g V).re| : ℝ) : ℂ) :=
    hmem.coeFn_toLp
  have hnorm : ‖hmem.toLp _‖ = ‖g‖ := by
    refine norm_slice_eq_of_ae ?_
    filter_upwards [hcoe, hgim] with V e1 e2
    have hgV : g V = ((g V).re : ℂ) := Complex.ext rfl (by simp [e2])
    rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_abs]
    conv_rhs => rw [hgV]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hQabs : quadForm β (fun V => |(g V).re|) ≤ ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ * ‖g‖ ^ 2 := by
    have h1 := re_inner_transferOp_eq hβ (hmem.toLp _)
    have hre : (fun V => ((hmem.toLp _ : SliceHilbert L) V).re) =ᵐ[(YangMillsMassGap.G5C2.sHaarG G (L := L))]
        fun V => |(g V).re| :=
      hcoe.mono fun V e => by simp only [e, Complex.ofReal_re]
    have him : (fun V => ((hmem.toLp _ : SliceHilbert L) V).im) =ᵐ[(YangMillsMassGap.G5C2.sHaarG G (L := L))]
        fun _ => (0 : ℝ) :=
      hcoe.mono fun V e => by simp only [e, Complex.ofReal_im]
    rw [quadForm_congr β hre, quadForm_congr β him, quadForm_zero, add_zero] at h1
    rw [← h1, ← hnorm]
    calc RCLike.re (inner ℂ (transferOp hβ (hmem.toLp _)) (hmem.toLp _))
        ≤ ‖transferOp hβ (hmem.toLp _)‖ * ‖(hmem.toLp _ : SliceHilbert L)‖ :=
          re_inner_le_norm _ _
      _ ≤ ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ * ‖(hmem.toLp _ : SliceHilbert L)‖ *
            ‖(hmem.toLp _ : SliceHilbert L)‖ :=
          mul_le_mul_of_nonneg_right ((transferOp hβ).le_opNorm _) (norm_nonneg _)
      _ = ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ * ‖(hmem.toLp _ : SliceHilbert L)‖ ^ 2 := by ring
  have hgap := quadForm_abs_sub_ge hβ (fun V => (g V).re) hum hui
  have hk := kmin_pos (L := L) β
  have hsq : (∫ V, |(g V).re| ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))) ^ 2 ≤ (∫ V, (g V).re ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))) ^ 2 := by
    by_contra hc
    push Not at hc
    have : 0 < kmin (L := L) β * ((∫ V, |(g V).re| ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))) ^ 2 -
        (∫ V, (g V).re ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))) ^ 2) :=
      mul_pos hk (by linarith)
    linarith
  exact ae_sign_of_sq_le hui hsq

/-- An `L²` function that is real and zero almost everywhere is `0`. -/
theorem eq_zero_of_re_im {g : SliceHilbert L} (hre : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (g V).re = 0)
    (him : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (g V).im = 0) : g = 0 := by
  refine Lp.ext ?_
  filter_upwards [hre, him, Lp.coeFn_zero ℂ 2 ((YangMillsMassGap.G5C2.sHaarG G (L := L)))] with V e1 e2 e3
  rw [e3, Pi.zero_apply]
  exact Complex.ext e1 e2

/-- `re (T f)(V) = ∫ K_β(V, V') re f(V') dV'`. -/
theorem re_applyFun {β : ℝ} (hβ : 0 ≤ β) (f : SliceHilbert L) (V : SConfig L) :
    (applyFun β f V).re = ∫ V', kernel β V V' * (f V').re ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) := by
  show (∫ V', (kernel β V V' : ℂ) * f V' ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))).re = _
  rw [← RCLike.re_to_complex, ← integral_re (integrable_kernel_mul hβ V f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

theorem im_applyFun {β : ℝ} (hβ : 0 ≤ β) (f : SliceHilbert L) (V : SConfig L) :
    (applyFun β f V).im = ∫ V', kernel β V V' * (f V').im ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) := by
  show (∫ V', (kernel β V V' : ℂ) * f V' ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))).im = _
  rw [← RCLike.im_to_complex, ← integral_im (integrable_kernel_mul hβ V f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
  simp only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero]

/-- `k_min ∫ u ≤ re (T g)(V)` for a nonnegative real `g`. -/
theorem kmin_integral_le {β : ℝ} (hβ : 0 ≤ β) {g : SliceHilbert L}
    (hpos : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), 0 ≤ (g V).re) (V : SConfig L) :
    kmin (L := L) β * ∫ V', (g V').re ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) ≤ (applyFun β g V).re := by
  rw [re_applyFun hβ g V, ← integral_const_mul]
  have hi : Integrable (fun V' => kernel β V V' * (g V').re) ((YangMillsMassGap.G5C2.sHaarG G (L := L))) :=
    (integrable_kernel_mul hβ V g).re.congr (Filter.Eventually.of_forall fun V' => by
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero])
  refine integral_mono_ae ((integrable_slice g).re.const_mul _) hi ?_
  filter_upwards [hpos] with V' hV'
  show kmin (L := L) β * (g V').re ≤ kernel β V V' * (g V').re
  exact mul_le_mul_of_nonneg_right (kmin_le_kernel hβ V V') hV'

/-- **`T ≠ 0`**: `re (T 1)(V) ≥ k_min > 0`. -/
theorem transferOp_ne_zero {β : ℝ} (hβ : 0 ≤ β) : (YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ ≠ 0 := by
  intro hT0
  have hg : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (YangMillsMassGap.G5C2.toL2G G (L := L)) 1 V = 1 :=
    (coeFn_toL2 (L := L) 1).mono fun V h => by rw [h]; simp
  have hpos : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), 0 ≤ ((YangMillsMassGap.G5C2.toL2G G (L := L)) 1 V).re :=
    hg.mono fun V h => by rw [h, Complex.one_re]; exact zero_le_one
  have hint : ∫ V, ((YangMillsMassGap.G5C2.toL2G G (L := L)) 1 V).re ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) = 1 := by
    have h : (fun V => ((YangMillsMassGap.G5C2.toL2G G (L := L)) 1 V).re) =ᵐ[(YangMillsMassGap.G5C2.sHaarG G (L := L))] fun _ => (1 : ℝ) :=
      hg.mono fun V h => by simp only [h, Complex.one_re]
    rw [integral_congr_ae h]
    simp
  have hz : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), applyFun β ((YangMillsMassGap.G5C2.toL2G G (L := L)) 1) V = 0 := by
    filter_upwards [coeFn_transferOp hβ ((YangMillsMassGap.G5C2.toL2G G (L := L)) 1), Lp.coeFn_zero ℂ 2 ((YangMillsMassGap.G5C2.sHaarG G (L := L)))]
      with V e1 e2
    rw [← e1, hT0]
    exact e2
  obtain ⟨V, hV⟩ := hz.exists
  have h := kmin_integral_le hβ hpos V
  rw [hint, mul_one, hV, Complex.zero_re] at h
  linarith [kmin_pos (L := L) β]

instance slice_nontrivial : Nontrivial (SliceHilbert L) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact transferOp_ne_zero (G := G) (L := L) (le_refl (0 : ℝ))
    (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)

/-- **A nonnegative real eigenvector of `λ₀` is strictly positive.** -/
theorem eigen_pos {β : ℝ} (hβ : 0 ≤ β) {g : SliceHilbert L} (hg0 : g ≠ 0)
    (hgim : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (g V).im = 0)
    (hg : transferOp hβ g = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • g)
    (hpos : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), 0 ≤ (g V).re) :
    ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), 0 < (g V).re := by
  have hui : Integrable (fun V => (g V).re) ((YangMillsMassGap.G5C2.sHaarG G (L := L))) := (integrable_slice g).re
  have hint : 0 < ∫ V, (g V).re ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) := by
    rcases (integral_nonneg_of_ae hpos).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz := (integral_eq_zero_iff_of_nonneg_ae hpos hui).1 h.symm
      exact hg0 (eq_zero_of_re_im hz hgim)
  have hposint : 0 < kmin (L := L) β * ∫ V', (g V').re ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) := mul_pos (kmin_pos (L := L) β) hint
  have hlam : 0 < ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ := norm_pos_iff.2 (transferOp_ne_zero hβ)
  filter_upwards [coeFn_transferOp hβ g, Lp.coeFn_smul (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) g]
    with V e1 e2
  have hval : (applyFun β g V).re = ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ * (g V).re := by
    rw [← e1, hg, e2, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
  have hge := kmin_integral_le hβ hpos V
  rw [hval] at hge
  exact pos_of_mul_pos_right (hposint.trans_le hge) hlam.le

/-! ## 5. Real and imaginary parts of an eigenvector -/

theorem memLp_re (f : SliceHilbert L) : MemLp (fun V => ((f V).re : ℂ)) 2 ((YangMillsMassGap.G5C2.sHaarG G (L := L))) :=
  MemLp.of_le (Lp.memLp f)
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Complex.measurable_re.comp (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun V => by
      show ‖((f V).re : ℂ)‖ ≤ ‖f V‖
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _)

theorem memLp_im (f : SliceHilbert L) : MemLp (fun V => ((f V).im : ℂ)) 2 ((YangMillsMassGap.G5C2.sHaarG G (L := L))) :=
  MemLp.of_le (Lp.memLp f)
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Complex.measurable_im.comp (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun V => by
      show ‖((f V).im : ℂ)‖ ≤ ‖f V‖
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm _)

/-- The real part `V ↦ re f(V)` as an element of `L²`. -/
def reL2 (f : SliceHilbert L) : SliceHilbert L := (memLp_re f).toLp _

/-- The imaginary part `V ↦ im f(V)` as an element of `L²`. -/
def imL2 (f : SliceHilbert L) : SliceHilbert L := (memLp_im f).toLp _

theorem coeFn_reL2 (f : SliceHilbert L) :
    ⇑(reL2 f) =ᵐ[(YangMillsMassGap.G5C2.sHaarG G (L := L))] fun V => ((f V).re : ℂ) :=
  MemLp.coeFn_toLp _

theorem coeFn_imL2 (f : SliceHilbert L) :
    ⇑(imL2 f) =ᵐ[(YangMillsMassGap.G5C2.sHaarG G (L := L))] fun V => ((f V).im : ℂ) :=
  MemLp.coeFn_toLp _

theorem im_reL2 (f : SliceHilbert L) : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (reL2 f V).im = 0 :=
  (coeFn_reL2 f).mono fun V h => by rw [h, Complex.ofReal_im]

theorem im_imL2 (f : SliceHilbert L) : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (imL2 f V).im = 0 :=
  (coeFn_imL2 f).mono fun V h => by rw [h, Complex.ofReal_im]

theorem eq_zero_of_reL2_imL2 {f : SliceHilbert L} (h1 : reL2 f = 0) (h2 : imL2 f = 0) :
    f = 0 := by
  refine eq_zero_of_re_im ?_ ?_
  · filter_upwards [coeFn_reL2 f, Lp.coeFn_zero ℂ 2 ((YangMillsMassGap.G5C2.sHaarG G (L := L)))] with V e1 e2
    rw [h1, e2, Pi.zero_apply] at e1
    exact_mod_cast e1.symm
  · filter_upwards [coeFn_imL2 f, Lp.coeFn_zero ℂ 2 ((YangMillsMassGap.G5C2.sHaarG G (L := L)))] with V e1 e2
    rw [h2, e2, Pi.zero_apply] at e1
    exact_mod_cast e1.symm

/-- `T` commutes with taking real parts (the kernel is real). -/
theorem applyFun_reL2 {β : ℝ} (hβ : 0 ≤ β) (f : SliceHilbert L) (V : SConfig L) :
    applyFun β (reL2 f) V = ((applyFun β f V).re : ℂ) := by
  rw [re_applyFun hβ f V, ← integral_complex_ofReal]
  show ∫ V', (kernel β V V' : ℂ) * (reL2 f) V' ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) = _
  refine integral_congr_ae ?_
  filter_upwards [coeFn_reL2 f] with V' e
  show (kernel β V V' : ℂ) * (reL2 f) V' = ((kernel β V V' * (f V').re : ℝ) : ℂ)
  rw [e, Complex.ofReal_mul]

theorem applyFun_imL2 {β : ℝ} (hβ : 0 ≤ β) (f : SliceHilbert L) (V : SConfig L) :
    applyFun β (imL2 f) V = ((applyFun β f V).im : ℂ) := by
  rw [im_applyFun hβ f V, ← integral_complex_ofReal]
  show ∫ V', (kernel β V V' : ℂ) * (imL2 f) V' ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) = _
  refine integral_congr_ae ?_
  filter_upwards [coeFn_imL2 f] with V' e
  show (kernel β V V' : ℂ) * (imL2 f) V' = ((kernel β V V' * (f V').im : ℝ) : ℂ)
  rw [e, Complex.ofReal_mul]

theorem applyFun_eigen_ae {β : ℝ} (hβ : 0 ≤ β) {f : SliceHilbert L} {c : ℝ}
    (hf : transferOp hβ f = (c : ℂ) • f) :
    ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), applyFun β f V = (c : ℂ) * f V := by
  filter_upwards [coeFn_transferOp hβ f, Lp.coeFn_smul (c : ℂ) f] with V e1 e2
  rw [← e1, hf, e2, Pi.smul_apply, smul_eq_mul]

/-- The real part of an eigenvector for a real eigenvalue is an eigenvector. -/
theorem reL2_eigen {β : ℝ} (hβ : 0 ≤ β) {f : SliceHilbert L} {c : ℝ}
    (hf : transferOp hβ f = (c : ℂ) • f) : transferOp hβ (reL2 f) = (c : ℂ) • reL2 f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_transferOp hβ (reL2 f), Lp.coeFn_smul (c : ℂ) (reL2 f), coeFn_reL2 f,
    applyFun_eigen_ae hβ hf] with V e1 e2 e3 e4
  rw [e1, e2, Pi.smul_apply, smul_eq_mul, e3, applyFun_reL2 hβ f V, e4, Complex.re_ofReal_mul,
    Complex.ofReal_mul]

theorem imL2_eigen {β : ℝ} (hβ : 0 ≤ β) {f : SliceHilbert L} {c : ℝ}
    (hf : transferOp hβ f = (c : ℂ) • f) : transferOp hβ (imL2 f) = (c : ℂ) • imL2 f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_transferOp hβ (imL2 f), Lp.coeFn_smul (c : ℂ) (imL2 f), coeFn_imL2 f,
    applyFun_eigen_ae hβ hf] with V e1 e2 e3 e4
  rw [e1, e2, Pi.smul_apply, smul_eq_mul, e3, applyFun_imL2 hβ f V, e4, Complex.im_ofReal_mul,
    Complex.ofReal_mul]

/-- For a real `e`, `⟪e(V), f(V)⟫ = e(V) f(V)`. -/
theorem inner_real_left_ae {e f : SliceHilbert L} (he : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (e V).im = 0) :
    (fun V => inner ℂ (e V) (f V)) =ᵐ[(YangMillsMassGap.G5C2.sHaarG G (L := L))] fun V => ((e V).re : ℂ) * f V := by
  filter_upwards [he] with V hV
  rw [RCLike.inner_apply']
  congr 1
  exact Complex.ext (by simp) (by simp [hV])

/-- For a real `e`, `⟪e, re f⟫ = re ⟪e, f⟫`. -/
theorem inner_reL2_eq {e f : SliceHilbert L} (he : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (e V).im = 0) :
    inner ℂ e (reL2 f) = ((RCLike.re (inner ℂ e f) : ℝ) : ℂ) := by
  have hi := (L2.integrable_inner e f).congr (inner_real_left_ae (f := f) he)
  rw [MeasureTheory.L2.inner_def e (reL2 f),
    integral_congr_ae (inner_real_left_ae (f := reL2 f) he), MeasureTheory.L2.inner_def e f,
    integral_congr_ae (inner_real_left_ae (f := f) he), ← integral_re hi,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_reL2 f] with V hV
  show ((e V).re : ℂ) * (reL2 f) V = ((RCLike.re (((e V).re : ℂ) * f V) : ℝ) : ℂ)
  rw [hV, RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.ofReal_mul]

/-- For a real `e`, `⟪e, im f⟫ = im ⟪e, f⟫`. -/
theorem inner_imL2_eq {e f : SliceHilbert L} (he : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (e V).im = 0) :
    inner ℂ e (imL2 f) = ((RCLike.im (inner ℂ e f) : ℝ) : ℂ) := by
  have hi := (L2.integrable_inner e f).congr (inner_real_left_ae (f := f) he)
  rw [MeasureTheory.L2.inner_def e (imL2 f),
    integral_congr_ae (inner_real_left_ae (f := imL2 f) he), MeasureTheory.L2.inner_def e f,
    integral_congr_ae (inner_real_left_ae (f := f) he), ← integral_im hi,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_imL2 f] with V hV
  show ((e V).re : ℂ) * (imL2 f) V = ((RCLike.im (((e V).re : ℂ) * f V) : ℝ) : ℂ)
  rw [hV, RCLike.im_to_complex, Complex.im_ofReal_mul, Complex.ofReal_mul]

/-! ## 6. The Perron–Frobenius eigenvector -/

/-- **Existence of the ground state**: a unit eigenvector of `λ₀ = ‖T‖`, real and `> 0` a.e. -/
theorem exists_pos_eigen {β : ℝ} (hβ : 0 ≤ β) :
    ∃ e : SliceHilbert L, ‖e‖ = 1 ∧ transferOp hβ e = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • e ∧
      ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), 0 < (e V).re ∧ (e V).im = 0 := by
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector_norm (transferOp_isCompactOperator hβ)
    (transferOp_isPositive (L := L) hβ) (transferOp_ne_zero (L := L) hβ)
  obtain ⟨g, hg0, hgim, hg⟩ : ∃ g : SliceHilbert L, g ≠ 0 ∧
      (∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (g V).im = 0) ∧
        transferOp hβ g = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • g := by
    by_cases hr : reL2 v = 0
    · exact ⟨imL2 v, fun hi => hv0 (eq_zero_of_reL2_imL2 hr hi), im_imL2 v, imL2_eigen hβ hv⟩
    · exact ⟨reL2 v, hr, im_reL2 v, reL2_eigen hβ hv⟩
  obtain ⟨h, hh0, hhim, hh, hhpos⟩ : ∃ h : SliceHilbert L, h ≠ 0 ∧
      (∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (h V).im = 0) ∧
        transferOp hβ h = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • h ∧
          ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), 0 ≤ (h V).re := by
    rcases real_eigen_sign hβ hgim hg with hp | hn
    · exact ⟨g, hg0, hgim, hg, hp⟩
    · refine ⟨-g, neg_ne_zero.2 hg0, ?_, by rw [map_neg, hg, smul_neg], ?_⟩
      · filter_upwards [Lp.coeFn_neg g, hgim] with V e1 e2
        rw [e1, Pi.neg_apply, Complex.neg_im, e2, neg_zero]
      · filter_upwards [Lp.coeFn_neg g, hn] with V e1 e2
        rw [e1, Pi.neg_apply, Complex.neg_re]
        linarith
  have hhp := eigen_pos hβ hh0 hhim hh hhpos
  have hr : 0 < ‖h‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hh0)
  refine ⟨((‖h‖⁻¹ : ℝ) : ℂ) • h, ?_, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hh0)]
  · rw [map_smul, hh, smul_comm]
  · filter_upwards [Lp.coeFn_smul ((‖h‖⁻¹ : ℝ) : ℂ) h, hhp, hhim] with V e1 e2 e3
    rw [e1, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, e3,
      mul_zero]
    exact ⟨mul_pos hr e2, rfl⟩

/-- **A real eigenvector of `λ₀` orthogonal to the positive ground state vanishes.** -/
theorem eigen_orth_eq_zero {β : ℝ} (hβ : 0 ≤ β) {e g : SliceHilbert L}
    (he : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), 0 < (e V).re ∧ (e V).im = 0)
    (hgim : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (g V).im = 0)
    (hg : transferOp hβ g = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • g) (horth : inner ℂ e g = 0) :
    g = 0 := by
  have hpt : (fun V => RCLike.re (inner ℂ (e V) (g V))) =ᵐ[(YangMillsMassGap.G5C2.sHaarG G (L := L))]
      fun V => (e V).re * (g V).re := by
    filter_upwards [he] with V hV
    rw [RCLike.inner_apply', RCLike.re_to_complex, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, hV.2]
    ring
  have hint : Integrable (fun V => (e V).re * (g V).re) ((YangMillsMassGap.G5C2.sHaarG G (L := L))) :=
    (L2.integrable_inner e g).re.congr hpt
  have hzero : ∫ V, (e V).re * (g V).re ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) = 0 := by
    rw [← integral_congr_ae hpt, integral_re (L2.integrable_inner e g),
      ← MeasureTheory.L2.inner_def, horth, map_zero]
  have hre : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (g V).re = 0 := by
    rcases real_eigen_sign hβ hgim hg with hp | hn
    · have hnn : 0 ≤ᵐ[(YangMillsMassGap.G5C2.sHaarG G (L := L))] fun V => (e V).re * (g V).re := by
        filter_upwards [he, hp] with V h1 h2
        show 0 ≤ (e V).re * (g V).re
        exact mul_nonneg h1.1.le h2
      have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hzero
      filter_upwards [h0, he] with V h1 h2
      have h1' : (e V).re * (g V).re = 0 := h1
      exact (mul_eq_zero.1 h1').resolve_left h2.1.ne'
    · have hnn : 0 ≤ᵐ[(YangMillsMassGap.G5C2.sHaarG G (L := L))] fun V => -((e V).re * (g V).re) := by
        filter_upwards [he, hn] with V h1 h2
        show 0 ≤ -((e V).re * (g V).re)
        nlinarith [h1.1]
      have hz' : ∫ V, -((e V).re * (g V).re) ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) = 0 := by
        rw [integral_neg, hzero, neg_zero]
      have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint.neg).1 hz'
      filter_upwards [h0, he] with V h1 h2
      have h1' : -((e V).re * (g V).re) = 0 := h1
      exact (mul_eq_zero.1 (neg_eq_zero.1 h1')).resolve_left h2.1.ne'
  exact eq_zero_of_re_im hre hgim

/-! ## 7. The deflated operator and the gap -/

/-- `T' = T − λ₀ ⟪e, ·⟫ e`. -/
def deflate {β : ℝ} (hβ : 0 ≤ β) (e : SliceHilbert L) :
    SliceHilbert L →L[ℂ] SliceHilbert L :=
  transferOp hβ - ((‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℝ) : ℂ) • (innerSL ℂ e).smulRight e

theorem deflate_apply {β : ℝ} (hβ : 0 ≤ β) (e f : SliceHilbert L) :
    deflate hβ e f =
      transferOp hβ f - ((‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) * inner ℂ e f) • e := by
  change transferOp hβ f - (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • ((innerSL ℂ e).smulRight e f) = _
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

theorem inner_self_one {e : SliceHilbert L} (he1 : ‖e‖ = 1) : inner ℂ e e = 1 := by
  rw [inner_self_eq_norm_sq_to_K, he1]
  simp

theorem deflate_self {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • e) : deflate hβ e e = 0 := by
  rw [deflate_apply, he, inner_self_one he1, mul_one, sub_self]

/-- `T' f = T (f − ⟪e, f⟫ e)`. -/
theorem deflate_eq {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L}
    (he : transferOp hβ e = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • e) (f : SliceHilbert L) :
    deflate hβ e f = transferOp hβ (f - inner ℂ e f • e) := by
  rw [deflate_apply, map_sub, map_smul, he, smul_smul, mul_comm (inner ℂ e f)]

theorem inner_proj_self {e : SliceHilbert L} (he1 : ‖e‖ = 1) (f : SliceHilbert L) :
    inner ℂ (f - inner ℂ e f • e) e = 0 := by
  rw [inner_sub_left, inner_smul_left, inner_self_one he1, mul_one, inner_conj_symm, sub_self]

theorem deflate_isSymmetric {β : ℝ} (hβ : 0 ≤ β) (e : SliceHilbert L) :
    (deflate hβ e).IsSymmetric := by
  intro f g
  show inner ℂ (deflate hβ e f) g = inner ℂ f (deflate hβ e g)
  have hs : inner ℂ (transferOp hβ f) g = inner ℂ f (transferOp hβ g) :=
    transferOp_isSymmetric hβ f g
  rw [deflate_apply, deflate_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, hs, map_mul, Complex.conj_ofReal, inner_conj_symm]
  ring

theorem deflate_isPositive {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • e) : (deflate hβ e).IsPositive := by
  refine ⟨deflate_isSymmetric hβ e, fun f => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  obtain ⟨g, hg⟩ : ∃ g : SliceHilbert L, g = f - inner ℂ e f • e := ⟨_, rfl⟩
  have hTg : deflate hβ e f = transferOp hβ g := by
    rw [hg]
    exact deflate_eq hβ he f
  have hge : inner ℂ g e = 0 := by
    rw [hg]
    exact inner_proj_self he1 f
  have hTge : inner ℂ (transferOp hβ g) e = 0 := by
    have hs : inner ℂ (transferOp hβ g) e = inner ℂ g (transferOp hβ e) :=
      transferOp_isSymmetric hβ g e
    rw [hs, he, inner_smul_right, hge, mul_zero]
  have hgf : inner ℂ (transferOp hβ g) g = inner ℂ (transferOp hβ g) f := by
    calc inner ℂ (transferOp hβ g) g
        = inner ℂ (transferOp hβ g) (f - inner ℂ e f • e) := by rw [← hg]
      _ = inner ℂ (transferOp hβ g) f := by
        rw [inner_sub_right, inner_smul_right, hTge, mul_zero, sub_zero]
  rw [hTg, ← hgf]
  exact re_inner_transferOp_nonneg hβ g

theorem deflate_isCompactOperator {β : ℝ} (hβ : 0 ≤ β) (e : SliceHilbert L) :
    IsCompactOperator (deflate hβ e) := by
  have hφ := isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ e)
  have hc : Continuous fun c : ℂ => c • e := continuous_id.smul continuous_const
  have hP : IsCompactOperator ((innerSL ℂ e).smulRight e) := hφ.continuous_comp hc
  have h := (transferOp_isCompactOperator hβ).sub
    (hP.smul ((‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℝ) : ℂ))
  unfold deflate
  rw [FunLike.coe_sub, FunLike.coe_smul]
  exact h

/-- **`‖T'‖ < λ₀`.** -/
theorem deflate_norm_lt {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • e)
    (hepos : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), 0 < (e V).re ∧ (e V).im = 0) :
    ‖deflate hβ e‖ < ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ := by
  by_contra hge
  push Not at hge
  have hlam : 0 < ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ := norm_pos_iff.2 (transferOp_ne_zero hβ)
  have hμ : 0 < ‖deflate hβ e‖ := hlam.trans_le hge
  obtain ⟨ψ, hψ0, hψ⟩ := exists_eigenvector_norm (deflate_isCompactOperator hβ e)
    (deflate_isPositive hβ he1 he) (norm_pos_iff.1 hμ)
  have horth : inner ℂ e ψ = 0 := by
    have h1 : inner ℂ e (deflate hβ e ψ) = inner ℂ (deflate hβ e e) ψ :=
      (deflate_isSymmetric hβ e e ψ).symm
    rw [deflate_self hβ he1 he, inner_zero_left, hψ, inner_smul_right] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 hμ.ne')
  have hTψ : transferOp hβ ψ = (‖deflate hβ e‖ : ℂ) • ψ := by
    have h := deflate_apply hβ e ψ
    rw [horth, mul_zero, zero_smul, sub_zero, hψ] at h
    exact h.symm
  have hle : ‖deflate hβ e‖ ≤ ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ := by
    have h1 : ‖transferOp hβ ψ‖ ≤ ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ * ‖ψ‖ := (transferOp hβ).le_opNorm ψ
    rw [hTψ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ] at h1
    nlinarith [norm_pos_iff.2 hψ0]
  have heq : ‖deflate hβ e‖ = ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ := le_antisymm hle hge
  rw [heq] at hTψ
  have heim : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), (e V).im = 0 := hepos.mono fun V h => h.2
  have hr : reL2 ψ = 0 := eigen_orth_eq_zero hβ hepos (im_reL2 ψ) (reL2_eigen hβ hTψ)
    (by rw [inner_reL2_eq heim, horth, map_zero, Complex.ofReal_zero])
  have hi : imL2 ψ = 0 := eigen_orth_eq_zero hβ hepos (im_imL2 ψ) (imL2_eigen hβ hTψ)
    (by rw [inner_imL2_eq heim, horth, map_zero, Complex.ofReal_zero])
  exact hψ0 (eq_zero_of_reL2_imL2 hr hi)

/-- **The finite-volume spectral gap of the transfer operator (G5-C2 part 5b).** For `β ≥ 0`,
`λ₀ = ‖T‖ > 0` is an eigenvalue with a unit eigenvector `e` that is real and strictly positive
a.e., and there is `λ₁ ∈ [0, λ₀)` with `Re ⟪T f, f⟫ ≤ λ₁ ‖f‖²` for every `f ⊥ e`. -/
theorem transferOp_spectral_gap {β : ℝ} (hβ : 0 ≤ β) :
    0 < ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ ∧
      ∃ e : SliceHilbert L, ‖e‖ = 1 ∧
        transferOp hβ e = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • e ∧
        (∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), 0 < (e V).re ∧ (e V).im = 0) ∧
        ∃ lam1 : ℝ, 0 ≤ lam1 ∧ lam1 < ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ ∧
          ∀ f : SliceHilbert L, inner ℂ e f = 0 →
            RCLike.re (inner ℂ (transferOp hβ f) f) ≤ lam1 * ‖f‖ ^ 2 := by
  have hlam : 0 < ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ := norm_pos_iff.2 (transferOp_ne_zero hβ)
  obtain ⟨e, he1, he, hepos⟩ := exists_pos_eigen (L := L) hβ
  refine ⟨hlam, e, he1, he, hepos, ‖deflate hβ e‖, norm_nonneg _,
    deflate_norm_lt hβ he1 he hepos, fun f hf => ?_⟩
  have h1 : deflate hβ e f = transferOp hβ f := by
    rw [deflate_apply, hf, mul_zero, zero_smul, sub_zero]
  rw [← h1]
  calc RCLike.re (inner ℂ (deflate hβ e f) f) ≤ ‖deflate hβ e f‖ * ‖f‖ := re_inner_le_norm _ _
    _ ≤ ‖deflate hβ e‖ * ‖f‖ * ‖f‖ :=
        mul_le_mul_of_nonneg_right ((deflate hβ e).le_opNorm f) (norm_nonneg _)
    _ = ‖deflate hβ e‖ * ‖f‖ ^ 2 := by ring

/-- **The top eigenvalue is simple**: every eigenvector of `λ₀` is a multiple of `e`. -/
theorem transferOp_top_eigen_simple {β : ℝ} (hβ : 0 ≤ β) :
    ∃ e : SliceHilbert L, ‖e‖ = 1 ∧ (∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), 0 < (e V).re ∧ (e V).im = 0) ∧
      ∀ f : SliceHilbert L, transferOp hβ f = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • f →
        f = inner ℂ e f • e := by
  obtain ⟨-, e, he1, he, hepos, lam1, -, hlt, hbd⟩ := transferOp_spectral_gap (L := L) hβ
  refine ⟨e, he1, hepos, fun f hf => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : SliceHilbert L, g = f - inner ℂ e f • e := ⟨_, rfl⟩
  have hTg : transferOp hβ g = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • g := by
    rw [hg, map_sub, map_smul, hf, he, smul_sub, smul_comm (inner ℂ e f)]
  have heg : inner ℂ e g = 0 := by
    rw [hg, inner_sub_right, inner_smul_right, inner_self_one he1, mul_one, sub_self]
  have h1 := hbd g heg
  rw [hTg, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq] at h1
  have hg0 : ‖g‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖g‖]) (sq_nonneg _)
  have hgz : g = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hg0)
  rw [hg, sub_eq_zero] at hgz
  exact hgz

end YangMillsMassGap.G5C2
