import YangMillsMassGap.G5C4_CylTrace

/-!
# G5-C4 (part 4): the limit of infinite time extent

Fix the spatial size `L` and `β ≥ 0`; let `e` be a unit eigenvector of `T = T_L` for `λ₀ = ‖T‖`,
`λ₁ = ‖T − λ₀ ⟪e, ·⟫ e‖` and `ρ = λ₁ / λ₀`. For bounded measurable real slice observables `F`, `G`
put `F` on slice `0` and `G` on slice `p + 1` of the torus `(ℤ/L)^3 × (ℤ/(p + r + 2))`.

**Theorem** (`cyl_two_point_tendsto`). If `λ₁ < λ₀`, then as `r → ∞`

  `E_{L, p+r+2}[F(V₀) G(V_{p+1})] → Re ⟪M_F e, T^{p+1} M_G e⟫ / λ₀^{p+1}`,

with the explicit rate `|E − limit| ≤ K ρ^r` (`cyl_two_point_bound`).

**Connected version** (`cyl_connected_tendsto`, in `G5C4_Bridge.lean`). The connected correlation
`E[F(V₀) G(V_{p+1})] − E[F(V₀)] E[G(V_{p+1})]` tends to `Re ⟪v_F, T^{p+1} v_G⟫ / λ₀^{p+1}` with
`v_F = M_F e − ⟨F⟩ e`, `⟨F⟩ = ⟪e, M_F e⟫ = ∫ F |e|²`: the correlation of the infinite time cylinder.

Proof: the numerator is `∫ F(a) ⟪T^p k_a, M_G T^r k_a⟫ da` with `T^r k_a = ⟪e, k_a⟫ λ₀^r e + O(λ₁^r)`,
`⟪e, k_a⟫ = λ₀ ē(a)` a.e. and `⟪T^p k_a, h⟫ = (T^{p+1} h)(a)` a.e., so it equals
`λ₀^{r+1} Re ⟪M_F e, T^{p+1} M_G e⟫ + O(λ₁^r)`; and `λ₀^{p+r+2} ≤ Z ≤ λ₀^{p+r+2} + λ₁^{p+r}`.
Nothing here is uniform in `L`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
  YangMillsMassGap.G5C2 YangMillsMassGap.G5C3
open scoped ComplexConjugate

noncomputable section

namespace YangMillsMassGap.G5C4

variable {L : ℕ} [NeZero L]

/-- `⟪K^{(p)}(·, a), f⟫ = (T_{K^{(p)}} f)(a)`. -/
theorem inner_kcol_eq_applyK {β : ℝ} (hβ : 0 ≤ β) (p : ℕ) (f : SliceHilbert L) (a : SConfig L) :
    inner ℂ (kcol hβ p a) f = applyK (kpow β p) f a := by
  rw [MeasureTheory.L2.inner_def]
  show ∫ y, inner ℂ ((kcol hβ p a) y) (f y) ∂(sHaar (L := L)) =
    ∫ V', (kpow β p (a, V') : ℂ) * f V' ∂(sHaar (L := L))
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kcol hβ p a] with y hy
  rw [hy, RCLike.inner_apply', Complex.conj_ofReal, kpow_symm hβ p y a]

/-- `‖M_G x‖ ≤ C ‖x‖`. -/
theorem norm_mulOp_apply_le {G : SConfig L → ℝ} (hG : Measurable G) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ V, |G V| ≤ C) (x : SliceHilbert L) : ‖mulOp hG hC x‖ ≤ C * ‖x‖ :=
  (mulOp hG hC).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ hC0 _) x

/-! ## The numerator -/

/-- **Pointwise**: `F(a) ∫ K^{(p)}(a,c) G(c) K^{(r)}(c,a) dc = λ₀^{r+1} Re ⟪(M_F e)(a), h(a)⟫ + O(λ₁^r)`,
`h = T^{p+1} M_G e`. -/
theorem numerator_ae {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) {F G : SConfig L → ℝ}
    (hF : Measurable F) (hG : Measurable G) {CF CG : ℝ} (hCF0 : 0 ≤ CF) (hCG0 : 0 ≤ CG)
    (hCF : ∀ V, |F V| ≤ CF) (hCG : ∀ V, |G V| ≤ CG) (p r : ℕ) :
    ∀ᵐ a ∂(sHaar (L := L)),
      |F a * (∫ c, kpow β p (a, c) * G c * kpow β r (c, a) ∂(sHaar (L := L))) -
          ‖transferOp (L := L) hβ‖ ^ (r + 1) *
            RCLike.re (inner ℂ ((mulOp hF hCF e) a)
              ((((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e)) a))| ≤
        CF * CG * ‖deflate hβ e‖ ^ r := by
  filter_upwards [applyFun_eigen_ae hβ he, coeFn_transferOp_pow hβ p (mulOp hG hCG e),
    coeFn_mulOp hF hCF e] with a h1 h2 h3
  -- the inner integral as an inner product
  have hI : ((∫ c, kpow β p (a, c) * G c * kpow β r (c, a) ∂(sHaar (L := L)) : ℝ) : ℂ) =
      (inner ℂ e (kcol hβ 0 a) * (‖transferOp (L := L) hβ‖ : ℂ) ^ r) * inner ℂ (kcol hβ p a) (mulOp hG hCG e) +
        inner ℂ (kcol hβ p a) (mulOp hG hCG (((transferOp hβ) ^ r) (perp e (kcol hβ 0 a)))) := by
    rw [← inner_kcol_mul_kcol hβ hG hCG p r a, kcol_eq_pow hβ a r, pow_apply_decomp hβ he _ r,
      map_add, map_smul, inner_add_right, inner_smul_right]
  -- the main term
  have hc : inner ℂ e (kcol hβ 0 a) = conj ((‖transferOp (L := L) hβ‖ : ℂ) * e a) := by
    rw [← inner_conj_symm, inner_kcol_zero, h1]
  have hX : inner ℂ (kcol hβ p a) (mulOp hG hCG e) =
      (((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e)) a := by
    rw [inner_kcol_eq_applyK, h2]
  have hin : inner ℂ ((mulOp hF hCF e) a) ((((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e)) a) =
      (F a : ℂ) * conj (e a) * (((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e)) a := by
    rw [h3, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  have hmain : (F a : ℂ) * ((inner ℂ e (kcol hβ 0 a) * (‖transferOp (L := L) hβ‖ : ℂ) ^ r) *
      inner ℂ (kcol hβ p a) (mulOp hG hCG e)) =
        ((‖transferOp (L := L) hβ‖ ^ (r + 1) : ℝ) : ℂ) *
          inner ℂ ((mulOp hF hCF e) a) ((((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e)) a) := by
    rw [hc, hX, hin, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  -- the remainder
  obtain ⟨R, hR⟩ : ∃ R : ℂ, R = inner ℂ (kcol hβ p a)
      (mulOp hG hCG (((transferOp hβ) ^ r) (perp e (kcol hβ 0 a)))) := ⟨_, rfl⟩
  have hRb : ‖R‖ ≤ CG * ‖deflate hβ e‖ ^ r := by
    rw [hR]
    calc ‖inner ℂ (kcol hβ p a) (mulOp hG hCG (((transferOp hβ) ^ r) (perp e (kcol hβ 0 a))))‖
        ≤ ‖kcol hβ p a‖ *
            ‖mulOp hG hCG (((transferOp hβ) ^ r) (perp e (kcol hβ 0 a)))‖ :=
          norm_inner_le_norm _ _
      _ ≤ 1 * (CG * (‖deflate hβ e‖ ^ r * ‖kcol hβ 0 a‖)) :=
          mul_le_mul (norm_kcol_le hβ p a)
            ((norm_mulOp_apply_le hG hCG0 hCG _).trans
              (mul_le_mul_of_nonneg_left (pow_perp_bound hβ he1 he _ r).2 hCG0))
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (CG * (‖deflate hβ e‖ ^ r * 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (norm_kcol_le hβ 0 a) (pow_nonneg (norm_nonneg _) r)) hCG0) zero_le_one
      _ = CG * ‖deflate hβ e‖ ^ r := by ring
  -- assembling
  have hFI : F a * (∫ c, kpow β p (a, c) * G c * kpow β r (c, a) ∂(sHaar (L := L))) =
      ‖transferOp (L := L) hβ‖ ^ (r + 1) * RCLike.re (inner ℂ ((mulOp hF hCF e) a)
        ((((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e)) a)) + F a * RCLike.re R := by
    have h : ((F a * (∫ c, kpow β p (a, c) * G c * kpow β r (c, a) ∂(sHaar (L := L))) : ℝ) : ℂ) =
        ((‖transferOp (L := L) hβ‖ ^ (r + 1) : ℝ) : ℂ) * inner ℂ ((mulOp hF hCF e) a)
          ((((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e)) a) + (F a : ℂ) * R := by
      rw [Complex.ofReal_mul, hI, mul_add, hmain, ← hR]
    have h' := congrArg Complex.re h
    rw [Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h'
    rw [RCLike.re_to_complex, RCLike.re_to_complex]
    exact h'
  rw [hFI, add_sub_cancel_left, abs_mul]
  calc |F a| * |RCLike.re R| ≤ CF * (CG * ‖deflate hβ e‖ ^ r) :=
        mul_le_mul (hCF a) ((RCLike.abs_re_le_norm R).trans hRb) (abs_nonneg _) hCF0
    _ = CF * CG * ‖deflate hβ e‖ ^ r := by ring

/-- **The numerator**: `|N − λ₀^{r+1} Re ⟪M_F e, T^{p+1} M_G e⟫| ≤ C_F C_G λ₁^r`. -/
theorem numerator_bound {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) {F G : SConfig L → ℝ}
    (hF : Measurable F) (hG : Measurable G) {CF CG : ℝ} (hCF0 : 0 ≤ CF) (hCG0 : 0 ≤ CG)
    (hCF : ∀ V, |F V| ≤ CF) (hCG : ∀ V, |G V| ≤ CG) (p r : ℕ) :
    |(∫ a, F a * ∫ c, kpow β p (a, c) * G c * kpow β r (c, a) ∂(sHaar (L := L))
        ∂(sHaar (L := L))) -
      ‖transferOp (L := L) hβ‖ ^ (r + 1) *
        RCLike.re (inner ℂ (mulOp hF hCF e) (((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e)))| ≤
      CF * CG * ‖deflate hβ e‖ ^ r := by
  have hint1 : Integrable (fun a => F a * ∫ c, kpow β p (a, c) * G c * kpow β r (c, a)
      ∂(sHaar (L := L))) (sHaar (L := L)) :=
    Integrable.of_bound (hF.mul (measurable_twoInner β hG p r)).aestronglyMeasurable (CF * CG)
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCF a) (abs_twoInner_le hβ hCG p r a) (abs_nonneg _) hCF0)
  have hint2 := ((L2.integrable_inner (𝕜 := ℂ) (mulOp hF hCF e)
    (((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e))).re).const_mul
      (‖transferOp (L := L) hβ‖ ^ (r + 1))
  rw [MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner _ _), ← integral_const_mul,
    ← integral_sub hint1 hint2]
  calc |∫ a, (F a * ∫ c, kpow β p (a, c) * G c * kpow β r (c, a) ∂(sHaar (L := L))) -
        ‖transferOp (L := L) hβ‖ ^ (r + 1) * RCLike.re (inner ℂ ((mulOp hF hCF e) a)
          ((((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e)) a)) ∂(sHaar (L := L))|
      ≤ ∫ a, |(F a * ∫ c, kpow β p (a, c) * G c * kpow β r (c, a) ∂(sHaar (L := L))) -
          ‖transferOp (L := L) hβ‖ ^ (r + 1) * RCLike.re (inner ℂ ((mulOp hF hCF e) a)
            ((((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e)) a))| ∂(sHaar (L := L)) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _a, CF * CG * ‖deflate hβ e‖ ^ r ∂(sHaar (L := L)) :=
        integral_mono_ae (hint1.sub hint2).abs (integrable_const _)
          (numerator_ae hβ he1 he hF hG hCF0 hCG0 hCF hCG p r)
    _ = CF * CG * ‖deflate hβ e‖ ^ r := by simp

/-! ## The partition function -/

/-- **`λ₀^{n+2} ≤ Z_{L,n+2} ≤ λ₀^{n+2} + λ₁^n`.** -/
theorem cyl_partition_bounds {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) (n : ℕ) :
    ‖transferOp (L := L) hβ‖ ^ (n + 2) ≤ partition (Site := CSite L (n + 1 + 1)) β ∧
      partition (Site := CSite L (n + 1 + 1)) β ≤
        ‖transferOp (L := L) hβ‖ ^ (n + 2) + ‖deflate hβ e‖ ^ n := by
  rw [cyl_partition_eq_trace (L := L) (n := n + 1) hβ]
  have hint : Integrable (fun a => kpow β (n + 1) (a, a)) (sHaar (L := L)) :=
    Integrable.of_bound (measurable_kpow_diag β _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs]; exact abs_kpow_le hβ _ _)
  have hae := kpow_diag_ae hβ he1 he n
  have hi2 := integrable_norm_sq e
  have h1 : ∫ a, ‖transferOp (L := L) hβ‖ ^ (n + 2) * ‖e a‖ ^ 2 ∂(sHaar (L := L)) =
      ‖transferOp (L := L) hβ‖ ^ (n + 2) := by
    rw [integral_const_mul, integral_norm_sq, he1, one_pow, mul_one]
  have h2 : ∫ a, (‖transferOp (L := L) hβ‖ ^ (n + 2) * ‖e a‖ ^ 2 + ‖deflate hβ e‖ ^ n)
      ∂(sHaar (L := L)) = ‖transferOp (L := L) hβ‖ ^ (n + 2) + ‖deflate hβ e‖ ^ n := by
    rw [integral_add (hi2.const_mul _) (integrable_const _), h1]
    simp
  constructor
  · rw [← h1]
    exact integral_mono_ae (hi2.const_mul _) hint (hae.mono fun a ha => ha.1)
  · rw [← h2]
    exact integral_mono_ae hint ((hi2.const_mul _).add (integrable_const _))
      (hae.mono fun a ha => ha.2)

/-! ## The limit -/

/-- **Rate of convergence**: `|E_{L,p+r+2}[F(V₀)G(V_{p+1})] − A/λ₀^{p+1}| ≤ K ρ^r`,
`A = Re ⟪M_F e, T^{p+1} M_G e⟫`, `ρ = λ₁/λ₀`. -/
theorem cyl_two_point_bound {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) {F G : SConfig L → ℝ}
    (hF : Measurable F) (hG : Measurable G) {CF CG : ℝ} (hCF0 : 0 ≤ CF) (hCG0 : 0 ≤ CG)
    (hCF : ∀ V, |F V| ≤ CF) (hCG : ∀ V, |G V| ≤ CG) (p r : ℕ) :
    |(∫ U, F (cSliceV U 0) * G (cSliceV U ((p + 1 : ℕ) : ZMod (p + r + 1 + 1)))
          ∂(ymMeasure (Site := CSite L (p + r + 1 + 1)) β)) -
        RCLike.re (inner ℂ (mulOp hF hCF e) (((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e))) /
          ‖transferOp (L := L) hβ‖ ^ (p + 1)| ≤
      (‖deflate hβ e‖ / ‖transferOp (L := L) hβ‖) ^ r *
        ((CF * CG * ‖transferOp (L := L) hβ‖ ^ (p + 1) +
          |RCLike.re (inner ℂ (mulOp hF hCF e) (((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e)))| *
            (‖deflate hβ e‖ / ‖transferOp (L := L) hβ‖) ^ p * ‖transferOp (L := L) hβ‖ ^ p) /
          (‖transferOp (L := L) hβ‖ ^ (p + 2) * ‖transferOp (L := L) hβ‖ ^ (p + 1))) := by
  rw [cyl_two_point p r hβ hF hG hCF hCG]
  obtain ⟨lam, hlam⟩ : ∃ x, x = ‖transferOp (L := L) hβ‖ := ⟨_, rfl⟩
  obtain ⟨mu, hmu⟩ : ∃ x, x = ‖deflate hβ e‖ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ x, x =
      RCLike.re (inner ℂ (mulOp hF hCF e) (((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e))) :=
    ⟨_, rfl⟩
  obtain ⟨Nm, hNm⟩ : ∃ x, x = ∫ a, F a * ∫ c, kpow β p (a, c) * G c * kpow β r (c, a)
      ∂(sHaar (L := L)) ∂(sHaar (L := L)) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ x, x = partition (Site := CSite L (p + r + 1 + 1)) β := ⟨_, rfl⟩
  have hNb := numerator_bound hβ he1 he hF hG hCF0 hCG0 hCF hCG p r
  have hZb := cyl_partition_bounds hβ he1 he (p + r)
  rw [← hlam, ← hmu, ← hA, ← hNm] at hNb
  rw [← hlam, ← hmu, ← hZ] at hZb
  rw [← hlam, ← hmu, ← hA, ← hNm, ← hZ]
  have hlam0 : 0 < lam := by rw [hlam]; exact norm_pos_iff.2 (transferOp_ne_zero hβ)
  have hmu0 : 0 ≤ mu := by rw [hmu]; exact norm_nonneg _
  obtain ⟨hZlo, hZhi⟩ := hZb
  have hlp : 0 < lam ^ (p + 1) := pow_pos hlam0 _
  have hZpos : 0 < Z := (pow_pos hlam0 _).trans_le hZlo
  have hlam_ne : lam ≠ 0 := hlam0.ne'
  have hZne : Z ≠ 0 := hZpos.ne'
  have hmu_eq : mu = (mu / lam) * lam := by field_simp
  set ρ := mu / lam with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hmu0 hlam0.le
  -- the exact error
  have hdiff : Z⁻¹ * Nm - A / lam ^ (p + 1) =
      (lam ^ (p + 1) * (Nm - lam ^ (r + 1) * A) - A * (Z - lam ^ (p + r + 2))) /
        (Z * lam ^ (p + 1)) := by
    field_simp
    ring
  have hnum : |lam ^ (p + 1) * (Nm - lam ^ (r + 1) * A) - A * (Z - lam ^ (p + r + 2))| ≤
      lam ^ (p + 1) * (CF * CG * mu ^ r) + |A| * mu ^ (p + r) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hlp]
      exact mul_le_mul_of_nonneg_left hNb hlp.le
    · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Z - lam ^ (p + r + 2))]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hden : lam ^ (p + r + 2) * lam ^ (p + 1) ≤ Z * lam ^ (p + 1) :=
    mul_le_mul_of_nonneg_right hZlo hlp.le
  have hden0 : 0 < lam ^ (p + r + 2) * lam ^ (p + 1) := mul_pos (pow_pos hlam0 _) hlp
  rw [hdiff, abs_div, abs_of_pos (mul_pos hZpos hlp)]
  calc |lam ^ (p + 1) * (Nm - lam ^ (r + 1) * A) - A * (Z - lam ^ (p + r + 2))| /
        (Z * lam ^ (p + 1))
      ≤ (lam ^ (p + 1) * (CF * CG * mu ^ r) + |A| * mu ^ (p + r)) /
          (lam ^ (p + r + 2) * lam ^ (p + 1)) :=
        div_le_div₀ (add_nonneg (mul_nonneg hlp.le (mul_nonneg (mul_nonneg hCF0 hCG0)
          (pow_nonneg hmu0 _))) (mul_nonneg (abs_nonneg _) (pow_nonneg hmu0 _))) hnum hden0 hden
    _ = ρ ^ r * ((CF * CG * lam ^ (p + 1) + |A| * ρ ^ p * lam ^ p) /
          (lam ^ (p + 2) * lam ^ (p + 1))) := by
        rw [hmu_eq]
        field_simp
        ring

/-- A geometric bound gives convergence. -/
theorem tendsto_of_geom_bound {x : ℕ → ℝ} {τ ρ K : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ r, |x r - τ| ≤ ρ ^ r * K) : Tendsto x atTop (𝓝 τ) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (a := fun r => ρ ^ r * K) (fun r => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact h r
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const K

/-- **The two-point function converges as the time extent grows** (`L` fixed, `λ₁ < λ₀`). -/
theorem cyl_two_point_tendsto {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e)
    (hgap : ‖deflate hβ e‖ < ‖transferOp (L := L) hβ‖) {F G : SConfig L → ℝ}
    (hF : Measurable F) (hG : Measurable G) {CF CG : ℝ} (hCF : ∀ V, |F V| ≤ CF)
    (hCG : ∀ V, |G V| ≤ CG) (p : ℕ) :
    Tendsto (fun r : ℕ => ∫ U, F (cSliceV U 0) * G (cSliceV U ((p + 1 : ℕ) : ZMod (p + r + 1 + 1)))
        ∂(ymMeasure (Site := CSite L (p + r + 1 + 1)) β)) atTop
      (𝓝 (RCLike.re (inner ℂ (mulOp hF hCF e) (((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e))) /
        ‖transferOp (L := L) hβ‖ ^ (p + 1))) := by
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF (fun _ => 1))
  have hCG0 : 0 ≤ CG := (abs_nonneg _).trans (hCG (fun _ => 1))
  have hlam0 : 0 < ‖transferOp (L := L) hβ‖ := norm_pos_iff.2 (transferOp_ne_zero hβ)
  exact tendsto_of_geom_bound (div_nonneg (norm_nonneg _) hlam0.le) ((div_lt_one hlam0).2 hgap)
    (fun r => cyl_two_point_bound hβ he1 he hF hG hCF0 hCG0 hCF hCG p r)

end YangMillsMassGap.G5C4
