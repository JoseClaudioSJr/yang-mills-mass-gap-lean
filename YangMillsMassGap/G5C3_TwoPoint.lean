import YangMillsMassGap.G5C3_Ground

/-!
# G5-C3 (part 2): decay of the two-point function on the finite torus

On the torus `(ℤ/L)^4` with `L = p + q + 2`, put a bounded measurable observable `F` on the time
slice `0` and `G` on the time slice `p + 1`; the two insertions are `p + 1` and `q + 1` steps apart
around the time circle. Let `e` be the unit ground state of the transfer operator `T`,
`λ₀ = ‖T‖`, `λ₁ = ‖T − λ₀ ⟪e, ·⟫ e‖` and `⟨F⟩ = ∫ F |e|²` the ground-state expectation.

**Theorem** (`two_point_bound`). If `|F| ≤ C_F` and `|G| ≤ C_G`, then

  `|E_β[F(V₀) G(V_{p+1})] − ⟨F⟩⟨G⟩| · λ₀^L ≤ C_F C_G (λ₀^{p+1} λ₁^q + λ₀^{q+1} λ₁^p + 2 λ₁^{p+q})`.

With `ρ = λ₁/λ₀ < 1` (`two_point_decay`: `λ₁ < λ₀`), the right side divided by `λ₀^L` is
`C_F C_G (ρ^q/λ₀ + ρ^p/λ₀ + 2ρ^{p+q}/λ₀²)`: exponential decay in both distances around the time
circle, the second term being the contribution that winds around the torus.

**Proof.** The kernel side: `wk_single` integrates out the slices without insertion,
`E_β[F(V₀) G(V_{p+1})] = Z⁻¹ ∫ F(a) ∫ K^{(p)}(a, c) G(c) K^{(q)}(c, a) dc da`, and
`Z = ∫ K^{(p+q+1)}(a, a) da` (G5-C2 part 6). The operator side: the column `k_a = K(·, a)` is in
`L²` with `‖k_a‖ ≤ 1`, `K^{(n)}(·, a) = T^n k_a` (`kcol_eq_pow`), the kernels are symmetric
(`kpow_symm`), so the inner integral is `⟪T^p k_a, M_G T^q k_a⟫`; `|⟪e, k_a⟫| = λ₀ |e(a)|` a.e.
(`e` is an eigenvector); then part 1 (`inner_pow_mul_pow_sub_le`, `re_inner_pow_bounds`) and
`∫ |e| ≤ ‖e‖ = 1`. In particular `λ₀^L ≤ Z ≤ λ₀^L + λ₁^{p+q}`.

Limitations: everything depends on `L` (the slice Hilbert space, `e`, `λ₀`, `λ₁`); no bound uniform
in `L` is claimed. Observables depend on the spatial links of one slice each; real valued.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
  YangMillsMassGap.G5C2
open scoped ComplexConjugate

noncomputable section

namespace YangMillsMassGap.G5C3

variable {L : ℕ} [NeZero L]

/-! ## Fubini for bounded kernels -/

theorem integral_integral_swap_bdd {f : SConfig L → SConfig L → ℝ}
    (hf : Measurable (Function.uncurry f)) {C : ℝ} (hC : ∀ x y, |f x y| ≤ C) :
    ∫ x, ∫ y, f x y ∂(sHaar (L := L)) ∂(sHaar (L := L)) =
      ∫ y, ∫ x, f x y ∂(sHaar (L := L)) ∂(sHaar (L := L)) :=
  integral_integral_swap (Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]
      exact hC p.1 p.2))

theorem kcomp_assoc {k₁ k₂ k₃ : SConfig L × SConfig L → ℝ} (h₁ : Measurable k₁)
    (h₂ : Measurable k₂) (h₃ : Measurable k₃) {C₁ C₂ C₃ : ℝ} (hC₁ : ∀ p, |k₁ p| ≤ C₁)
    (hC₂ : ∀ p, |k₂ p| ≤ C₂) (hC₃ : ∀ p, |k₃ p| ≤ C₃) (p : SConfig L × SConfig L) :
    kcomp (kcomp k₁ k₂) k₃ p = kcomp k₁ (kcomp k₂ k₃) p := by
  have hm : Measurable (Function.uncurry fun c d : SConfig L =>
      k₁ (p.1, c) * k₂ (c, d) * k₃ (d, p.2)) :=
    ((h₁.comp (measurable_const.prodMk measurable_fst)).mul
      (h₂.comp (measurable_fst.prodMk measurable_snd))).mul
      (h₃.comp (measurable_snd.prodMk measurable_const))
  have hb : ∀ c d : SConfig L, |k₁ (p.1, c) * k₂ (c, d) * k₃ (d, p.2)| ≤ C₁ * C₂ * C₃ :=
    fun c d => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) (const_nonneg_of_bound hC₁))
        (hC₃ _) (abs_nonneg _)
        (mul_nonneg (const_nonneg_of_bound hC₁) (const_nonneg_of_bound hC₂))
  have hsw := integral_integral_swap_bdd hm hb
  show ∫ d, (∫ c, k₁ (p.1, c) * k₂ (c, d) ∂(sHaar (L := L))) * k₃ (d, p.2) ∂(sHaar (L := L)) =
    ∫ c, k₁ (p.1, c) * (∫ d, k₂ (c, d) * k₃ (d, p.2) ∂(sHaar (L := L))) ∂(sHaar (L := L))
  calc ∫ d, (∫ c, k₁ (p.1, c) * k₂ (c, d) ∂(sHaar (L := L))) * k₃ (d, p.2) ∂(sHaar (L := L))
      = ∫ d, ∫ c, k₁ (p.1, c) * k₂ (c, d) * k₃ (d, p.2) ∂(sHaar (L := L)) ∂(sHaar (L := L)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun d => (integral_mul_const _ _).symm)
    _ = ∫ c, ∫ d, k₁ (p.1, c) * k₂ (c, d) * k₃ (d, p.2) ∂(sHaar (L := L)) ∂(sHaar (L := L)) :=
        hsw.symm
    _ = ∫ c, k₁ (p.1, c) * (∫ d, k₂ (c, d) * k₃ (d, p.2) ∂(sHaar (L := L))) ∂(sHaar (L := L)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun c => by
          beta_reduce
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
          show k₁ (p.1, c) * k₂ (c, d) * k₃ (d, p.2) = k₁ (p.1, c) * (k₂ (c, d) * k₃ (d, p.2))
          ring)

/-! ## The iterated kernel is symmetric -/

/-- `K^{(n+1)} = K^{(n)} ⋆ K_β` (composition on the right). -/
theorem kpow_succ_right {β : ℝ} (hβ : 0 ≤ β) : ∀ n : ℕ,
    kpow (L := L) β (n + 1) = kcomp (kpow β n) (fun p => kernel β p.1 p.2)
  | 0 => rfl
  | n + 1 => by
    funext p
    have hK : ∀ q : SConfig L × SConfig L, |kernel β q.1 q.2| ≤ 1 :=
      fun q => abs_kernel_le hβ q.1 q.2
    calc kpow β (n + 1 + 1) p = kcomp (fun p => kernel β p.1 p.2) (kpow β (n + 1)) p := rfl
      _ = kcomp (fun p => kernel β p.1 p.2) (kcomp (kpow β n) (fun p => kernel β p.1 p.2)) p := by
          rw [kpow_succ_right hβ n]
      _ = kcomp (kcomp (fun p => kernel β p.1 p.2) (kpow β n)) (fun p => kernel β p.1 p.2) p :=
          (kcomp_assoc (measurable_kernel β) (measurable_kpow β n) (measurable_kernel β) hK
            (abs_kpow_le hβ n) hK p).symm
      _ = kcomp (kpow β (n + 1)) (fun p => kernel β p.1 p.2) p := rfl

/-- **`K^{(n)}(a, b) = K^{(n)}(b, a)`.** -/
theorem kpow_symm {β : ℝ} (hβ : 0 ≤ β) : ∀ (n : ℕ) (a b : SConfig L),
    kpow β n (a, b) = kpow β n (b, a)
  | 0, a, b => kernel_symm β a b
  | n + 1, a, b => by
    calc kpow β (n + 1) (a, b) = ∫ c, kernel β a c * kpow β n (c, b) ∂(sHaar (L := L)) := rfl
      _ = ∫ c, kpow β n (b, c) * kernel β c a ∂(sHaar (L := L)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun c => by
            show kernel β a c * kpow β n (c, b) = kpow β n (b, c) * kernel β c a
            rw [kernel_symm β a c, kpow_symm hβ n c b, mul_comm])
      _ = kpow β (n + 1) (b, a) := (congrFun (kpow_succ_right hβ n) (b, a)).symm

/-! ## Columns of the iterated kernel -/

theorem measurable_kpowT (β : ℝ) (n : ℕ) :
    Measurable fun p : SConfig L × SConfig L => kpow β n (p.2, p.1) :=
  (measurable_kpow β n).comp measurable_swap

/-- The column `K^{(n)}(·, a)` as an element of `L²`. -/
def kcol {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (a : SConfig L) : SliceHilbert L :=
  krow (measurable_kpowT β n) (fun p => abs_kpow_le hβ n (p.2, p.1)) a

theorem coeFn_kcol {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (a : SConfig L) :
    ⇑(kcol hβ n a) =ᵐ[sHaar (L := L)] fun y => (kpow β n (y, a) : ℂ) :=
  coeFn_krow _ _ a

theorem norm_kcol_le {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (a : SConfig L) : ‖kcol hβ n a‖ ≤ 1 :=
  norm_krow_le _ _ a

/-- `K^{(n+1)}(·, a) = T K^{(n)}(·, a)`. -/
theorem kcol_succ {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (a : SConfig L) :
    kcol hβ (n + 1) a = transferOp hβ (kcol hβ n a) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_kcol hβ (n + 1) a, coeFn_transferOp hβ (kcol hβ n a)] with y h1 h2
  rw [h1, h2]
  show ((kpow β (n + 1) (y, a) : ℝ) : ℂ) =
    ∫ V', (kernel β y V' : ℂ) * (kcol hβ n a) V' ∂(sHaar (L := L))
  rw [show kpow β (n + 1) (y, a) = ∫ c, kernel β y c * kpow β n (c, a) ∂(sHaar (L := L)) from rfl,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kcol hβ n a] with c hc
  rw [hc, Complex.ofReal_mul]

/-- **`K^{(n)}(·, a) = T^n k_a`**, `k_a = K_β(·, a)`. -/
theorem kcol_eq_pow {β : ℝ} (hβ : 0 ≤ β) (a : SConfig L) :
    ∀ n : ℕ, kcol hβ n a = ((transferOp hβ) ^ n) (kcol hβ 0 a)
  | 0 => by simp
  | n + 1 => by rw [kcol_succ, kcol_eq_pow hβ a n, pow_apply_succ hβ n]

/-- `⟪k_a, f⟫ = (T f)(a)` as a function. -/
theorem inner_kcol_zero {β : ℝ} (hβ : 0 ≤ β) (f : SliceHilbert L) (a : SConfig L) :
    inner ℂ (kcol hβ 0 a) f = applyFun β f a := by
  rw [MeasureTheory.L2.inner_def]
  show ∫ y, inner ℂ ((kcol hβ 0 a) y) (f y) ∂(sHaar (L := L)) =
    ∫ V', (kernel β a V' : ℂ) * f V' ∂(sHaar (L := L))
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kcol hβ 0 a] with y hy
  rw [hy, RCLike.inner_apply', Complex.conj_ofReal]
  show ((kernel β y a : ℝ) : ℂ) * f y = (kernel β a y : ℂ) * f y
  rw [kernel_symm β y a]

/-- **`|⟪e, k_a⟫| = λ₀ |e(a)|`** for a.e. `a`, when `T e = λ₀ e`. -/
theorem norm_inner_kcol_zero {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L}
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) :
    ∀ᵐ a ∂(sHaar (L := L)),
      ‖inner ℂ e (kcol hβ 0 a)‖ = ‖transferOp (L := L) hβ‖ * ‖e a‖ := by
  filter_upwards [applyFun_eigen_ae hβ he] with a ha
  rw [← inner_conj_symm, RCLike.norm_conj, inner_kcol_zero, ha, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]

/-- `⟪K^{(p)}(·, a), M_G K^{(q)}(·, a)⟫ = ∫ K^{(p)}(a, c) G(c) K^{(q)}(c, a) dc`. -/
theorem inner_kcol_mul_kcol {β : ℝ} (hβ : 0 ≤ β) {G : SConfig L → ℝ} (hG : Measurable G)
    {C : ℝ} (hC : ∀ V, |G V| ≤ C) (p q : ℕ) (a : SConfig L) :
    inner ℂ (kcol hβ p a) (mulOp hG hC (kcol hβ q a)) =
      ((∫ c, kpow β p (a, c) * G c * kpow β q (c, a) ∂(sHaar (L := L)) : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kcol hβ p a, coeFn_kcol hβ q a, coeFn_mulOp hG hC (kcol hβ q a)]
    with c h1 h2 h3
  show inner ℂ ((kcol hβ p a) c) ((mulOp hG hC (kcol hβ q a)) c) =
    ((kpow β p (a, c) * G c * kpow β q (c, a) : ℝ) : ℂ)
  rw [h3, h1, h2, RCLike.inner_apply', Complex.conj_ofReal, kpow_symm hβ p c a]
  push_cast
  ring

/-- `⟪K^{(p)}(·, a), K^{(q)}(·, a)⟫ = ∫ K^{(p)}(a, c) K^{(q)}(c, a) dc`. -/
theorem inner_kcol_kcol {β : ℝ} (hβ : 0 ≤ β) (p q : ℕ) (a : SConfig L) :
    inner ℂ (kcol hβ p a) (kcol hβ q a) =
      ((∫ c, kpow β p (a, c) * kpow β q (c, a) ∂(sHaar (L := L)) : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kcol hβ p a, coeFn_kcol hβ q a] with c h1 h2
  show inner ℂ ((kcol hβ p a) c) ((kcol hβ q a) c) =
    ((kpow β p (a, c) * kpow β q (c, a) : ℝ) : ℂ)
  rw [h1, h2, RCLike.inner_apply', Complex.conj_ofReal, kpow_symm hβ p c a, Complex.ofReal_mul]

/-! ## Ground-state expectations -/

theorem integrable_norm_sq (f : SliceHilbert L) :
    Integrable (fun a => ‖f a‖ ^ 2) (sHaar (L := L)) := by
  have h := (L2.integrable_inner (𝕜 := ℂ) f f).re
  refine h.congr (Filter.Eventually.of_forall fun a => ?_)
  show RCLike.re (inner ℂ (f a) (f a)) = ‖f a‖ ^ 2
  exact inner_self_eq_norm_sq _

theorem integral_norm_sq (f : SliceHilbert L) : ∫ a, ‖f a‖ ^ 2 ∂(sHaar (L := L)) = ‖f‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f, MeasureTheory.L2.inner_def,
    ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  show ‖f a‖ ^ 2 = RCLike.re (inner ℂ (f a) (f a))
  exact (inner_self_eq_norm_sq _).symm

/-- `⟪f, M_G f⟫ = ∫ G |f|²`. -/
theorem inner_mulOp_self {G : SConfig L → ℝ} (hG : Measurable G) {C : ℝ}
    (hC : ∀ V, |G V| ≤ C) (f : SliceHilbert L) :
    inner ℂ f (mulOp hG hC f) = ((∫ a, G a * ‖f a‖ ^ 2 ∂(sHaar (L := L)) : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOp hG hC f] with a ha
  show inner ℂ (f a) ((mulOp hG hC f) a) = ((G a * ‖f a‖ ^ 2 : ℝ) : ℂ)
  rw [ha, RCLike.inner_apply', Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self]
  ring

theorem integrable_mul_norm_sq {F : SConfig L → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ V, |F V| ≤ C) (f : SliceHilbert L) :
    Integrable (fun a => F a * ‖f a‖ ^ 2) (sHaar (L := L)) := by
  refine Integrable.mono' ((integrable_norm_sq f).const_mul C)
    (hF.aestronglyMeasurable.mul (integrable_norm_sq f).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f a‖)]
  exact mul_le_mul_of_nonneg_right (hC a) (sq_nonneg _)

theorem abs_integral_mul_norm_sq_le {F : SConfig L → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ V, |F V| ≤ C) {f : SliceHilbert L} (hf1 : ‖f‖ = 1) :
    |∫ a, F a * ‖f a‖ ^ 2 ∂(sHaar (L := L))| ≤ C := by
  calc |∫ a, F a * ‖f a‖ ^ 2 ∂(sHaar (L := L))|
      ≤ ∫ a, |F a * ‖f a‖ ^ 2| ∂(sHaar (L := L)) := abs_integral_le_integral_abs
    _ ≤ ∫ a, C * ‖f a‖ ^ 2 ∂(sHaar (L := L)) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun a => abs_nonneg _)
          ((integrable_norm_sq f).const_mul C) (Filter.Eventually.of_forall fun a => by
            show |F a * ‖f a‖ ^ 2| ≤ C * ‖f a‖ ^ 2
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f a‖)]
            exact mul_le_mul_of_nonneg_right (hC a) (sq_nonneg _))
    _ = C := by rw [integral_const_mul, integral_norm_sq, hf1, one_pow, mul_one]

/-! ## Integrating out the slices without insertion -/

/-- Weights `1, …, 1, G, 1, …, 1` with `G` in position `j`. -/
def single1 (G : SConfig L → ℝ) (m j : ℕ) : Fin m → SConfig L → ℝ :=
  fun i => if (i : ℕ) = j then G else fun _ => 1

/-- **`W^{(m)}` with a single insertion `G` at position `j`** is
`∫ K^{(j)}(a, c) G(c) K^{(m−1−j)}(c, b) dc`. -/
theorem wk_single {β : ℝ} (hβ : 0 ≤ β) {G : SConfig L → ℝ} (hG : Measurable G) {C : ℝ}
    (hC : ∀ V, |G V| ≤ C) :
    ∀ (m j : ℕ), j < m → ∀ a b : SConfig L,
      wk β m (single1 G m j) a b =
        ∫ c, kpow β j (a, c) * G c * kpow β (m - 1 - j) (c, b) ∂(sHaar (L := L))
  | 0, j, hj, _, _ => absurd hj (Nat.not_lt_zero j)
  | m + 1, 0, _, a, b => by
    have ht : Fin.tail (single1 G (m + 1) 0) = fun _ _ => (1 : ℝ) := by
      funext i V
      simp [Fin.tail, single1]
    have h0 : single1 G (m + 1) 0 0 = G := by simp [single1]
    show ∫ c, kernel β a c * single1 G (m + 1) 0 0 c *
        wk β m (Fin.tail (single1 G (m + 1) 0)) c b ∂(sHaar (L := L)) =
      ∫ c, kernel β a c * G c * kpow β (m + 1 - 1 - 0) (c, b) ∂(sHaar (L := L))
    rw [ht, h0, show m + 1 - 1 - 0 = m by omega]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    show kernel β a c * G c * wk β m (fun _ _ => 1) c b = kernel β a c * G c * kpow β m (c, b)
    rw [wk_one β m c b]
  | m + 1, j + 1, hj, a, b => by
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ => 1))
    have ht : Fin.tail (single1 G (m + 1) (j + 1)) = single1 G m j := by
      funext i
      simp [Fin.tail, single1]
    have h0 : single1 G (m + 1) (j + 1) 0 = fun _ => 1 := by
      show (if ((0 : Fin (m + 1)) : ℕ) = j + 1 then G else fun _ => 1) = fun _ => 1
      rw [if_neg (show ¬ (((0 : Fin (m + 1)) : ℕ) = j + 1) by simp only [Fin.val_zero]; omega)]
    have IH := wk_single hβ hG hC m j (by omega)
    show ∫ c, kernel β a c * single1 G (m + 1) (j + 1) 0 c *
        wk β m (Fin.tail (single1 G (m + 1) (j + 1))) c b ∂(sHaar (L := L)) =
      ∫ d, kpow β (j + 1) (a, d) * G d * kpow β (m + 1 - 1 - (j + 1)) (d, b) ∂(sHaar (L := L))
    rw [ht, h0, show m + 1 - 1 - (j + 1) = m - 1 - j by omega]
    have hm : Measurable (Function.uncurry fun c d : SConfig L =>
        kernel β a c * (kpow β j (c, d) * G d * kpow β (m - 1 - j) (d, b))) :=
      ((measurable_kernel β).comp (measurable_const.prodMk measurable_fst)).mul
        ((((measurable_kpow β j).comp (measurable_fst.prodMk measurable_snd)).mul
          (hG.comp measurable_snd)).mul
          ((measurable_kpow β (m - 1 - j)).comp (measurable_snd.prodMk measurable_const)))
    have hb : ∀ c d : SConfig L,
        |kernel β a c * (kpow β j (c, d) * G d * kpow β (m - 1 - j) (d, b))| ≤ C := fun c d => by
      rw [abs_mul, abs_mul, abs_mul]
      calc |kernel β a c| * (|kpow β j (c, d)| * |G d| * |kpow β (m - 1 - j) (d, b)|)
          ≤ 1 * (1 * C * 1) :=
            mul_le_mul (abs_kernel_le hβ _ _)
              (mul_le_mul (mul_le_mul (abs_kpow_le hβ _ _) (hC _) (abs_nonneg _) zero_le_one)
                (abs_kpow_le hβ _ _) (abs_nonneg _) (mul_nonneg zero_le_one hC0))
              (by positivity) zero_le_one
        _ = C := by ring
    have hsw := integral_integral_swap_bdd hm hb
    calc ∫ c, kernel β a c * 1 * wk β m (single1 G m j) c b ∂(sHaar (L := L))
        = ∫ c, ∫ d, kernel β a c * (kpow β j (c, d) * G d * kpow β (m - 1 - j) (d, b))
            ∂(sHaar (L := L)) ∂(sHaar (L := L)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun c => by
            show kernel β a c * 1 * wk β m (single1 G m j) c b = _
            rw [mul_one, IH c b, ← integral_const_mul])
      _ = ∫ d, ∫ c, kernel β a c * (kpow β j (c, d) * G d * kpow β (m - 1 - j) (d, b))
            ∂(sHaar (L := L)) ∂(sHaar (L := L)) := hsw
      _ = ∫ d, kpow β (j + 1) (a, d) * G d * kpow β (m - 1 - j) (d, b) ∂(sHaar (L := L)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun d => by
            show _ = (∫ c, kernel β a c * kpow β j (c, d) ∂(sHaar (L := L))) * G d *
              kpow β (m - 1 - j) (d, b)
            rw [mul_assoc, ← integral_mul_const]
            refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
            show kernel β a c * (kpow β j (c, d) * G d * kpow β (m - 1 - j) (d, b)) =
              kernel β a c * kpow β j (c, d) * (G d * kpow β (m - 1 - j) (d, b))
            ring)

/-! ## The two-point function as a kernel integral -/

/-- Weights `F` at time `0`, `G` at time `t`, `1` elsewhere. -/
def twoW (F G : SConfig L → ℝ) (t : ℕ) : ZMod L → SConfig L → ℝ :=
  fun s => if s.val = 0 then F else if s.val = t then G else fun _ => 1

omit [NeZero L] in
theorem twoW_zero (F G : SConfig L → ℝ) (t : ℕ) : twoW F G t 0 = F := by
  simp [twoW]

omit [NeZero L] in
theorem val_natCast_lt {t : ℕ} (htL : t < L) : ((t : ZMod L)).val = t := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt htL]

theorem twoW_t (F G : SConfig L → ℝ) {t : ℕ} (ht0 : t ≠ 0) (htL : t < L) :
    twoW F G t (t : ZMod L) = G := by
  unfold twoW
  rw [val_natCast_lt htL, if_neg ht0, if_pos rfl]

theorem twoW_other (F G : SConfig L → ℝ) {t : ℕ} {c : ZMod L} (hc0 : c ≠ 0)
    (hct : c ≠ (t : ZMod L)) : twoW F G t c = fun _ => 1 := by
  have h1 : c.val ≠ 0 := fun h => hc0 ((ZMod.val_eq_zero c).1 h)
  have h2 : c.val ≠ t := fun h => hct (by rw [← ZMod.natCast_zmod_val c, h])
  unfold twoW
  rw [if_neg h1, if_neg h2]

omit [NeZero L] in
theorem measurable_twoW {F G : SConfig L → ℝ} (hF : Measurable F) (hG : Measurable G) (t : ℕ)
    (s : ZMod L) : Measurable (twoW F G t s) := by
  unfold twoW
  split_ifs
  · exact hF
  · exact hG
  · exact measurable_const

omit [NeZero L] in
theorem abs_twoW_le {F G : SConfig L → ℝ} {CF CG : ℝ} (hCF : ∀ V, |F V| ≤ CF)
    (hCG : ∀ V, |G V| ≤ CG) (t : ℕ) (s : ZMod L) (V : SConfig L) :
    |twoW F G t s V| ≤ CF + CG + 1 := by
  have h0F : 0 ≤ CF := (abs_nonneg _).trans (hCF V)
  have h0G : 0 ≤ CG := (abs_nonneg _).trans (hCG V)
  unfold twoW
  split_ifs
  · linarith [hCF V]
  · linarith [hCG V]
  · show |(1 : ℝ)| ≤ CF + CG + 1
    rw [abs_one]
    linarith

theorem prod_twoW (F G : SConfig L → ℝ) {t : ℕ} (ht0 : t ≠ 0) (htL : t < L)
    (U : GaugeConfig (Torus4D L)) :
    ∏ s : ZMod L, twoW F G t s (sliceV U s) = F (sliceV U 0) * G (sliceV U (t : ZMod L)) := by
  have hne : (0 : ZMod L) ≠ (t : ZMod L) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, val_natCast_lt htL] at hv
    exact ht0 hv.symm
  rw [Finset.prod_eq_mul (s := Finset.univ)
    (f := fun s : ZMod L => twoW F G t s (sliceV U s)) (0 : ZMod L) (t : ZMod L) hne
    (fun c _ hc => by
      show twoW F G t c (sliceV U c) = 1
      rw [twoW_other F G hc.1 hc.2])
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
    twoW_zero, twoW_t F G ht0 htL]

omit [NeZero L] in
theorem tail_twoW (F G : SConfig (L + 1) → ℝ) (p : ℕ) :
    Fin.tail (twoW F G (p + 1)) = single1 G L p := by
  funext i
  have hv : ZMod.val (n := L + 1) (Fin.succ i) = (i : ℕ) + 1 := rfl
  show twoW F G (p + 1) (Fin.succ i) = single1 G L p i
  unfold twoW single1
  rw [hv, if_neg (show ¬ ((i : ℕ) + 1 = 0) by omega)]
  by_cases h : (i : ℕ) = p
  · rw [if_pos (show (i : ℕ) + 1 = p + 1 by omega), if_pos h]
  · rw [if_neg (show ¬ ((i : ℕ) + 1 = p + 1) by omega), if_neg h]

/-- **The two-point function as a kernel integral**: on the torus with time extent `p + q + 2`,
`E_β[F(V₀) G(V_{p+1})] = Z⁻¹ ∫ F(a) ∫ K^{(p)}(a, c) G(c) K^{(q)}(c, a) dc da`. -/
theorem ym_two_point (p q : ℕ) {β : ℝ} (hβ : 0 ≤ β) {F G : SConfig (p + q + 1 + 1) → ℝ}
    (hF : Measurable F) (hG : Measurable G) {CF CG : ℝ} (hCF : ∀ V, |F V| ≤ CF)
    (hCG : ∀ V, |G V| ≤ CG) :
    ∫ U, F (sliceV U 0) * G (sliceV U ((p + 1 : ℕ) : ZMod (p + q + 1 + 1)))
        ∂(ymMeasure (Site := Torus4D (p + q + 1 + 1)) β) =
      (partition (Site := Torus4D (p + q + 1 + 1)) β)⁻¹ *
        ∫ a, F a * ∫ c, kpow β p (a, c) * G c * kpow β q (c, a) ∂(sHaar (L := p + q + 1 + 1))
          ∂(sHaar (L := p + q + 1 + 1)) := by
  have ht0 : p + 1 ≠ 0 := Nat.succ_ne_zero p
  have htL : p + 1 < p + q + 1 + 1 := by omega
  have h := ym_integral_prod_slices_trace hβ (twoW F G (p + 1)) (measurable_twoW hF hG _)
    (abs_twoW_le hCF hCG _)
  rw [show (∫ U, ∏ s : ZMod (p + q + 1 + 1), twoW F G (p + 1) s (sliceV U s)
      ∂(ymMeasure (Site := Torus4D (p + q + 1 + 1)) β)) =
      ∫ U, F (sliceV U 0) * G (sliceV U ((p + 1 : ℕ) : ZMod (p + q + 1 + 1)))
        ∂(ymMeasure (Site := Torus4D (p + q + 1 + 1)) β) from
      integral_congr_ae (Filter.Eventually.of_forall fun U => prod_twoW F G ht0 htL U)] at h
  rw [h, twoW_zero, tail_twoW]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  show F a * wk β (p + q + 1) (single1 G (p + q + 1) p) a a = _
  rw [wk_single hβ hG hCG (p + q + 1) p (by omega) a a, show p + q + 1 - 1 - p = q by omega]

/-! ## The decay estimate -/

theorem measurable_kpow_diag (β : ℝ) (n : ℕ) :
    Measurable fun a : SConfig L => kpow β n (a, a) :=
  (measurable_kpow β n).comp (measurable_id.prodMk measurable_id)

/-- The inner integral `I(a) = ∫ K^{(p)}(a, c) G(c) K^{(q)}(c, a) dc`, bounded and measurable. -/
theorem measurable_twoInner (β : ℝ) {G : SConfig L → ℝ} (hG : Measurable G) (p q : ℕ) :
    Measurable fun a : SConfig L =>
      ∫ c, kpow β p (a, c) * G c * kpow β q (c, a) ∂(sHaar (L := L)) := by
  have hk : Measurable fun x : SConfig L × SConfig L => kpow β p x * G x.2 :=
    (measurable_kpow β p).mul (hG.comp measurable_snd)
  exact (measurable_kcomp hk (measurable_kpow β q)).comp (measurable_id.prodMk measurable_id)

theorem abs_twoInner_le {β : ℝ} (hβ : 0 ≤ β) {G : SConfig L → ℝ} {C : ℝ}
    (hC : ∀ V, |G V| ≤ C) (p q : ℕ) (a : SConfig L) :
    |∫ c, kpow β p (a, c) * G c * kpow β q (c, a) ∂(sHaar (L := L))| ≤ C := by
  have hk : ∀ x : SConfig L × SConfig L, |kpow β p x * G x.2| ≤ 1 * C := fun x => by
    rw [abs_mul]
    exact mul_le_mul (abs_kpow_le hβ p x) (hC _) (abs_nonneg _) zero_le_one
  have h := abs_kcomp_le hk (abs_kpow_le hβ q) (a, a)
  rw [one_mul, mul_one] at h
  exact h

/-- **Pointwise estimate of the inner integral** (part 1 applied to the column `k_a`). -/
theorem twoInner_ae {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) {G : SConfig L → ℝ}
    (hG : Measurable G) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ V, |G V| ≤ C) (p q : ℕ) :
    ∀ᵐ a ∂(sHaar (L := L)),
      |(∫ c, kpow β p (a, c) * G c * kpow β q (c, a) ∂(sHaar (L := L))) -
          ‖transferOp (L := L) hβ‖ ^ (p + q + 2) * (∫ b, G b * ‖e b‖ ^ 2 ∂(sHaar (L := L))) *
            ‖e a‖ ^ 2| ≤
        C * (‖transferOp (L := L) hβ‖ ^ (p + 1) * ‖deflate hβ e‖ ^ q * ‖e a‖ +
          ‖transferOp (L := L) hβ‖ ^ (q + 1) * ‖deflate hβ e‖ ^ p * ‖e a‖ +
            ‖deflate hβ e‖ ^ (p + q)) := by
  filter_upwards [norm_inner_kcol_zero hβ he] with a ha
  have hM : ∀ x, ‖mulOp hG hC x‖ ≤ C * ‖x‖ := fun x => (mulOp hG hC).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ hC0 _) x
  have key := inner_pow_mul_pow_sub_le hβ he1 he (mulOp hG hC) hC0 hM (kcol hβ 0 a) p q
  rw [← kcol_eq_pow hβ a p, ← kcol_eq_pow hβ a q, inner_kcol_mul_kcol hβ hG hC p q a,
    inner_mulOp_self hG hC e, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ha]
    at key
  have hc : ((((‖transferOp (L := L) hβ‖ * ‖e a‖) ^ 2 : ℝ) : ℂ) *
      (‖transferOp (L := L) hβ‖ : ℂ) ^ (p + q) *
        ((∫ b, G b * ‖e b‖ ^ 2 ∂(sHaar (L := L)) : ℝ) : ℂ)) =
      ((‖transferOp (L := L) hβ‖ ^ (p + q + 2) * (∫ b, G b * ‖e b‖ ^ 2 ∂(sHaar (L := L))) *
        ‖e a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at key
  refine key.trans ?_
  have hf1 := norm_kcol_le hβ 0 a
  have hf0 := norm_nonneg (kcol hβ 0 a)
  have hl0 := norm_nonneg (transferOp (L := L) hβ)
  have hm0 := norm_nonneg (deflate hβ e)
  have he0 := norm_nonneg (e a)
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have t1 : ‖transferOp (L := L) hβ‖ ^ p * (‖transferOp (L := L) hβ‖ * ‖e a‖) *
      ‖deflate hβ e‖ ^ q * ‖kcol hβ 0 a‖ ≤
        ‖transferOp (L := L) hβ‖ ^ (p + 1) * ‖deflate hβ e‖ ^ q * ‖e a‖ := by
    calc ‖transferOp (L := L) hβ‖ ^ p * (‖transferOp (L := L) hβ‖ * ‖e a‖) *
          ‖deflate hβ e‖ ^ q * ‖kcol hβ 0 a‖
        ≤ ‖transferOp (L := L) hβ‖ ^ p * (‖transferOp (L := L) hβ‖ * ‖e a‖) *
          ‖deflate hβ e‖ ^ q * 1 :=
          mul_le_mul_of_nonneg_left hf1 (by positivity)
      _ = ‖transferOp (L := L) hβ‖ ^ (p + 1) * ‖deflate hβ e‖ ^ q * ‖e a‖ := by ring
  have t2 : ‖transferOp (L := L) hβ‖ ^ q * (‖transferOp (L := L) hβ‖ * ‖e a‖) *
      ‖deflate hβ e‖ ^ p * ‖kcol hβ 0 a‖ ≤
        ‖transferOp (L := L) hβ‖ ^ (q + 1) * ‖deflate hβ e‖ ^ p * ‖e a‖ := by
    calc ‖transferOp (L := L) hβ‖ ^ q * (‖transferOp (L := L) hβ‖ * ‖e a‖) *
          ‖deflate hβ e‖ ^ p * ‖kcol hβ 0 a‖
        ≤ ‖transferOp (L := L) hβ‖ ^ q * (‖transferOp (L := L) hβ‖ * ‖e a‖) *
          ‖deflate hβ e‖ ^ p * 1 :=
          mul_le_mul_of_nonneg_left hf1 (by positivity)
      _ = ‖transferOp (L := L) hβ‖ ^ (q + 1) * ‖deflate hβ e‖ ^ p * ‖e a‖ := by ring
  have t3 : ‖deflate hβ e‖ ^ (p + q) * ‖kcol hβ 0 a‖ ^ 2 ≤ ‖deflate hβ e‖ ^ (p + q) := by
    calc ‖deflate hβ e‖ ^ (p + q) * ‖kcol hβ 0 a‖ ^ 2 ≤ ‖deflate hβ e‖ ^ (p + q) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hf0 hf1) (by positivity)
      _ = ‖deflate hβ e‖ ^ (p + q) := mul_one _
  linarith

/-- **Pointwise bounds on the diagonal of `K^{(n+1)}`**:
`λ₀^{n+2} |e(a)|² ≤ K^{(n+1)}(a, a) ≤ λ₀^{n+2} |e(a)|² + λ₁^n`. -/
theorem kpow_diag_ae {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) (n : ℕ) :
    ∀ᵐ a ∂(sHaar (L := L)),
      ‖transferOp (L := L) hβ‖ ^ (n + 2) * ‖e a‖ ^ 2 ≤ kpow β (n + 1) (a, a) ∧
        kpow β (n + 1) (a, a) ≤
          ‖transferOp (L := L) hβ‖ ^ (n + 2) * ‖e a‖ ^ 2 + ‖deflate hβ e‖ ^ n := by
  filter_upwards [norm_inner_kcol_zero hβ he] with a ha
  have hb := re_inner_pow_bounds hβ he1 he (kcol hβ 0 a) n
  have hre : RCLike.re (inner ℂ (kcol hβ 0 a) (((transferOp hβ) ^ n) (kcol hβ 0 a))) =
      kpow β (n + 1) (a, a) := by
    rw [← kcol_eq_pow hβ a n, inner_kcol_kcol hβ 0 n a, RCLike.re_to_complex, Complex.ofReal_re]
    rfl
  rw [hre, ha] at hb
  have hf1 := norm_kcol_le hβ 0 a
  have hf0 := norm_nonneg (kcol hβ 0 a)
  have hsq : ‖kcol hβ 0 a‖ ^ 2 ≤ 1 := pow_le_one₀ hf0 hf1
  have hm0 : 0 ≤ ‖deflate hβ e‖ ^ n := pow_nonneg (norm_nonneg _) n
  have hx : ‖transferOp (L := L) hβ‖ ^ n * (‖transferOp (L := L) hβ‖ * ‖e a‖) ^ 2 =
      ‖transferOp (L := L) hβ‖ ^ (n + 2) * ‖e a‖ ^ 2 := by ring
  rw [hx] at hb
  refine ⟨hb.1, hb.2.trans ?_⟩
  have := mul_le_mul_of_nonneg_left hsq hm0
  linarith

/-- **`E_β[F(V₀) G(V_{p+1})]` approaches `⟨F⟩⟨G⟩` exponentially** (multiplied form): on the torus
with time extent `L = p + q + 2`, for the unit eigenvector `e` of `λ₀ = ‖T‖` and
`λ₁ = ‖T − λ₀ ⟪e, ·⟫ e‖`. -/
theorem two_point_bound (p q : ℕ) {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert (p + q + 1 + 1)}
    (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := p + q + 1 + 1) hβ‖ : ℂ) • e)
    {F G : SConfig (p + q + 1 + 1) → ℝ} (hF : Measurable F) (hG : Measurable G) {CF CG : ℝ}
    (hCF : ∀ V, |F V| ≤ CF) (hCG : ∀ V, |G V| ≤ CG) :
    |(∫ U, F (sliceV U 0) * G (sliceV U ((p + 1 : ℕ) : ZMod (p + q + 1 + 1)))
          ∂(ymMeasure (Site := Torus4D (p + q + 1 + 1)) β)) -
        (∫ a, F a * ‖e a‖ ^ 2 ∂(sHaar (L := p + q + 1 + 1))) *
          (∫ a, G a * ‖e a‖ ^ 2 ∂(sHaar (L := p + q + 1 + 1)))| *
        ‖transferOp (L := p + q + 1 + 1) hβ‖ ^ (p + q + 2) ≤
      CF * CG * (‖transferOp (L := p + q + 1 + 1) hβ‖ ^ (p + 1) * ‖deflate hβ e‖ ^ q +
        ‖transferOp (L := p + q + 1 + 1) hβ‖ ^ (q + 1) * ‖deflate hβ e‖ ^ p +
          2 * ‖deflate hβ e‖ ^ (p + q)) := by
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF (fun _ => 1))
  have hCG0 : 0 ≤ CG := (abs_nonneg _).trans (hCG (fun _ => 1))
  rw [ym_two_point p q hβ hF hG hCF hCG]
  -- names for the quantities involved
  obtain ⟨lam, hlam⟩ : ∃ x, x = ‖transferOp (L := p + q + 1 + 1) hβ‖ := ⟨_, rfl⟩
  obtain ⟨mu, hmu⟩ : ∃ x, x = ‖deflate hβ e‖ := ⟨_, rfl⟩
  obtain ⟨gF, hgF⟩ : ∃ x, x = ∫ a, F a * ‖e a‖ ^ 2 ∂(sHaar (L := p + q + 1 + 1)) := ⟨_, rfl⟩
  obtain ⟨gG, hgG⟩ : ∃ x, x = ∫ a, G a * ‖e a‖ ^ 2 ∂(sHaar (L := p + q + 1 + 1)) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ x, x = ∫ a, F a * ∫ c, kpow β p (a, c) * G c * kpow β q (c, a)
      ∂(sHaar (L := p + q + 1 + 1)) ∂(sHaar (L := p + q + 1 + 1)) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ x, x = partition (Site := Torus4D (p + q + 1 + 1)) β := ⟨_, rfl⟩
  rw [← hlam, ← hmu, ← hgF, ← hgG, ← hN, ← hZ]
  have hlam0 : 0 < lam := by rw [hlam]; exact norm_pos_iff.2 (transferOp_ne_zero hβ)
  have hmu0 : 0 ≤ mu := by rw [hmu]; exact norm_nonneg _
  -- |⟨F⟩| ≤ C_F, |⟨G⟩| ≤ C_G
  have hgFb : |gF| ≤ CF := by rw [hgF]; exact abs_integral_mul_norm_sq_le hF hCF he1
  have hgGb : |gG| ≤ CG := by rw [hgG]; exact abs_integral_mul_norm_sq_le hG hCG he1
  have hen : ∫ a, ‖e a‖ ∂(sHaar (L := p + q + 1 + 1)) ≤ 1 := by
    have := integral_norm_le_norm e
    rwa [he1] at this
  have hen0 : 0 ≤ ∫ a, ‖e a‖ ∂(sHaar (L := p + q + 1 + 1)) :=
    integral_nonneg fun a => norm_nonneg _
  -- the partition function
  have hZbd : lam ^ (p + q + 2) ≤ Z ∧ Z ≤ lam ^ (p + q + 2) + mu ^ (p + q) := by
    have hZe : Z = ∫ a, kpow β (p + q + 1) (a, a) ∂(sHaar (L := p + q + 1 + 1)) := by
      rw [hZ]; exact partition_eq_trace hβ
    have hint : Integrable (fun a => kpow β (p + q + 1) (a, a)) (sHaar (L := p + q + 1 + 1)) :=
      Integrable.of_bound (measurable_kpow_diag β _).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs]; exact abs_kpow_le hβ _ _)
    have hae := kpow_diag_ae hβ he1 he (p + q)
    have hi2 := integrable_norm_sq e
    have h1 : ∫ a, lam ^ (p + q + 2) * ‖e a‖ ^ 2 ∂(sHaar (L := p + q + 1 + 1)) =
        lam ^ (p + q + 2) := by
      rw [integral_const_mul, integral_norm_sq, he1, one_pow, mul_one]
    have h2 : ∫ a, (lam ^ (p + q + 2) * ‖e a‖ ^ 2 + mu ^ (p + q)) ∂(sHaar (L := p + q + 1 + 1)) =
        lam ^ (p + q + 2) + mu ^ (p + q) := by
      rw [integral_add (hi2.const_mul _) (integrable_const _), h1]
      simp
    constructor
    · rw [hZe, ← h1]
      refine integral_mono_ae (hi2.const_mul _) hint (hae.mono fun a ha => ?_)
      rw [← hlam] at ha; exact ha.1
    · rw [hZe, ← h2]
      refine integral_mono_ae hint ((hi2.const_mul _).add (integrable_const _))
        (hae.mono fun a ha => ?_)
      rw [← hlam, ← hmu] at ha; exact ha.2
  -- the numerator
  have hNbd : |N - lam ^ (p + q + 2) * gG * gF| ≤
      CF * CG * (lam ^ (p + 1) * mu ^ q + lam ^ (q + 1) * mu ^ p + mu ^ (p + q)) := by
    have hI := measurable_twoInner β hG p q
    have hint1 : Integrable (fun a => F a * ∫ c, kpow β p (a, c) * G c * kpow β q (c, a)
        ∂(sHaar (L := p + q + 1 + 1))) (sHaar (L := p + q + 1 + 1)) :=
      Integrable.of_bound (hF.mul hI).aestronglyMeasurable (CF * CG)
        (Filter.Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hCF a) (abs_twoInner_le hβ hCG p q a) (abs_nonneg _) hCF0)
    have hint2 := integrable_mul_norm_sq hF hCF e
    have hdiff : N - lam ^ (p + q + 2) * gG * gF =
        ∫ a, F a * ((∫ c, kpow β p (a, c) * G c * kpow β q (c, a)
          ∂(sHaar (L := p + q + 1 + 1))) - lam ^ (p + q + 2) * gG * ‖e a‖ ^ 2)
          ∂(sHaar (L := p + q + 1 + 1)) := by
      rw [hN, hgF, ← integral_const_mul,
        ← integral_sub hint1 (hint2.const_mul (lam ^ (p + q + 2) * gG))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      beta_reduce
      ring
    have hbound : Integrable (fun a => CF * (CG * ((lam ^ (p + 1) * mu ^ q +
        lam ^ (q + 1) * mu ^ p) * ‖e a‖ + mu ^ (p + q)))) (sHaar (L := p + q + 1 + 1)) :=
      ((((integrable_slice e).norm.const_mul _).add (integrable_const _)).const_mul _).const_mul _
    have hae := twoInner_ae hβ he1 he hG hCG0 hCG p q
    rw [hdiff]
    calc |∫ a, F a * ((∫ c, kpow β p (a, c) * G c * kpow β q (c, a)
          ∂(sHaar (L := p + q + 1 + 1))) - lam ^ (p + q + 2) * gG * ‖e a‖ ^ 2)
          ∂(sHaar (L := p + q + 1 + 1))|
        ≤ ∫ a, |F a * ((∫ c, kpow β p (a, c) * G c * kpow β q (c, a)
          ∂(sHaar (L := p + q + 1 + 1))) - lam ^ (p + q + 2) * gG * ‖e a‖ ^ 2)|
          ∂(sHaar (L := p + q + 1 + 1)) := abs_integral_le_integral_abs
      _ ≤ ∫ a, CF * (CG * ((lam ^ (p + 1) * mu ^ q + lam ^ (q + 1) * mu ^ p) * ‖e a‖ +
          mu ^ (p + q))) ∂(sHaar (L := p + q + 1 + 1)) := by
          refine integral_mono_ae ?_ hbound (hae.mono fun a ha => ?_)
          · exact (hint1.sub (hint2.const_mul (lam ^ (p + q + 2) * gG))).abs.congr
              (Filter.Eventually.of_forall fun a => by
                show |F a * (∫ c, kpow β p (a, c) * G c * kpow β q (c, a)
                    ∂(sHaar (L := p + q + 1 + 1))) - lam ^ (p + q + 2) * gG * (F a * ‖e a‖ ^ 2)| =
                  |F a * ((∫ c, kpow β p (a, c) * G c * kpow β q (c, a)
                    ∂(sHaar (L := p + q + 1 + 1))) - lam ^ (p + q + 2) * gG * ‖e a‖ ^ 2)|
                congr 1
                ring)
          · show |F a * ((∫ c, kpow β p (a, c) * G c * kpow β q (c, a)
                ∂(sHaar (L := p + q + 1 + 1))) - lam ^ (p + q + 2) * gG * ‖e a‖ ^ 2)| ≤
              CF * (CG * ((lam ^ (p + 1) * mu ^ q + lam ^ (q + 1) * mu ^ p) * ‖e a‖ +
                mu ^ (p + q)))
            rw [abs_mul]
            rw [← hlam, ← hmu, ← hgG] at ha
            refine mul_le_mul (hCF a) (ha.trans (le_of_eq (by ring))) (abs_nonneg _) hCF0
      _ = CF * (CG * ((lam ^ (p + 1) * mu ^ q + lam ^ (q + 1) * mu ^ p) *
          (∫ a, ‖e a‖ ∂(sHaar (L := p + q + 1 + 1))) + mu ^ (p + q))) := by
          rw [integral_const_mul, integral_const_mul,
            integral_add (((integrable_slice e).norm.const_mul _)) (integrable_const _),
            integral_const_mul]
          simp
      _ ≤ CF * (CG * ((lam ^ (p + 1) * mu ^ q + lam ^ (q + 1) * mu ^ p) * 1 + mu ^ (p + q))) := by
          have hX : 0 ≤ lam ^ (p + 1) * mu ^ q + lam ^ (q + 1) * mu ^ p :=
            add_nonneg (mul_nonneg (pow_nonneg hlam0.le _) (pow_nonneg hmu0 _))
              (mul_nonneg (pow_nonneg hlam0.le _) (pow_nonneg hmu0 _))
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left hen hX]) hCG0) hCF0
      _ = CF * CG * (lam ^ (p + 1) * mu ^ q + lam ^ (q + 1) * mu ^ p + mu ^ (p + q)) := by ring
  -- assembling
  obtain ⟨hZlo, hZhi⟩ := hZbd
  have hLpos : 0 < lam ^ (p + q + 2) := pow_pos hlam0 _
  have hZpos : 0 < Z := hLpos.trans_le hZlo
  have hZne : Z ≠ 0 := hZpos.ne'
  have hlin : (Z⁻¹ * N - gF * gG) * Z = N - gF * gG * Z := by
    rw [sub_mul, mul_comm Z⁻¹ N, inv_mul_cancel_right₀ hZne]
  have hkey : |Z⁻¹ * N - gF * gG| * Z = |N - gF * gG * Z| := by
    rw [← hlin, abs_mul, abs_of_pos hZpos]
  have hfg : |gF * gG| ≤ CF * CG := by
    rw [abs_mul]; exact mul_le_mul hgFb hgGb (abs_nonneg _) hCF0
  have hsplit : N - gF * gG * Z =
      (N - lam ^ (p + q + 2) * gG * gF) - gF * gG * (Z - lam ^ (p + q + 2)) := by ring
  have hZd : |gF * gG * (Z - lam ^ (p + q + 2))| ≤ CF * CG * mu ^ (p + q) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Z - lam ^ (p + q + 2))]
    exact mul_le_mul hfg (by linarith) (by linarith) (mul_nonneg hCF0 hCG0)
  calc |Z⁻¹ * N - gF * gG| * lam ^ (p + q + 2) ≤ |Z⁻¹ * N - gF * gG| * Z :=
        mul_le_mul_of_nonneg_left hZlo (abs_nonneg _)
    _ = |N - gF * gG * Z| := hkey
    _ ≤ |N - lam ^ (p + q + 2) * gG * gF| + |gF * gG * (Z - lam ^ (p + q + 2))| := by
        rw [hsplit]; exact abs_sub _ _
    _ ≤ CF * CG * (lam ^ (p + 1) * mu ^ q + lam ^ (q + 1) * mu ^ p + mu ^ (p + q)) +
        CF * CG * mu ^ (p + q) := add_le_add hNbd hZd
    _ = CF * CG * (lam ^ (p + 1) * mu ^ q + lam ^ (q + 1) * mu ^ p + 2 * mu ^ (p + q)) := by ring

/-- **Finite-volume decay of the two-point function (G5-C3.1).** On the torus with time extent
`L = p + q + 2` and `β ≥ 0` there are a ground state `e` (unit, `T e = λ₀ e`, real and `> 0`
a.e.) and `λ₁ < λ₀ = ‖T‖` such that for all bounded measurable slice observables,
`|E_β[F(V₀) G(V_{p+1})] − ⟨F⟩⟨G⟩| · λ₀^L ≤ C_F C_G (λ₀^{p+1} λ₁^q + λ₀^{q+1} λ₁^p + 2 λ₁^{p+q})`,
`⟨F⟩ = ∫ F |e|²`. Nothing is uniform in `L`. -/
theorem two_point_decay (p q : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ e : SliceHilbert (p + q + 1 + 1), ‖e‖ = 1 ∧
      transferOp hβ e = (‖transferOp (L := p + q + 1 + 1) hβ‖ : ℂ) • e ∧
      (∀ᵐ V ∂(sHaar (L := p + q + 1 + 1)), 0 < (e V).re ∧ (e V).im = 0) ∧
      ‖deflate hβ e‖ < ‖transferOp (L := p + q + 1 + 1) hβ‖ ∧
      ∀ (F G : SConfig (p + q + 1 + 1) → ℝ), Measurable F → Measurable G →
        ∀ CF CG : ℝ, (∀ V, |F V| ≤ CF) → (∀ V, |G V| ≤ CG) →
          |(∫ U, F (sliceV U 0) * G (sliceV U ((p + 1 : ℕ) : ZMod (p + q + 1 + 1)))
                ∂(ymMeasure (Site := Torus4D (p + q + 1 + 1)) β)) -
              (∫ a, F a * ‖e a‖ ^ 2 ∂(sHaar (L := p + q + 1 + 1))) *
                (∫ a, G a * ‖e a‖ ^ 2 ∂(sHaar (L := p + q + 1 + 1)))| *
              ‖transferOp (L := p + q + 1 + 1) hβ‖ ^ (p + q + 2) ≤
            CF * CG * (‖transferOp (L := p + q + 1 + 1) hβ‖ ^ (p + 1) * ‖deflate hβ e‖ ^ q +
              ‖transferOp (L := p + q + 1 + 1) hβ‖ ^ (q + 1) * ‖deflate hβ e‖ ^ p +
                2 * ‖deflate hβ e‖ ^ (p + q)) := by
  obtain ⟨e, he1, he, hepos⟩ := exists_pos_eigen (L := p + q + 1 + 1) hβ
  exact ⟨e, he1, he, hepos, deflate_norm_lt hβ he1 he hepos,
    fun F G hF hG CF CG hCF hCG => two_point_bound p q hβ he1 he hF hG hCF hCG⟩

end YangMillsMassGap.G5C3
