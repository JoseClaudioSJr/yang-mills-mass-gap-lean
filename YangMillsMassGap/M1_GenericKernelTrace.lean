import YangMillsMassGap.G5C2_HS

/-! M1.5-B: generic integral operators and trace powers. Adapted from the existing G5C2_Operator, G5C2_Compact, G5C2_Power and G5C2_HS proofs. No Wilson geometry used. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace YangMillsMassGap.M1.GenericKernel
abbrev H (X : Type*) [MeasureSpace X] := Lp ℂ 2 (volume : Measure X)
variable {X : Type*} [MeasureSpace X] [IsProbabilityMeasure (volume : Measure X)] [Nonempty X]

theorem integral_norm_le_norm (f : H X) : ∫ V, ‖f V‖ ∂(volume : Measure X) ≤ ‖f‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f),
    ← eLpNorm_one_eq_lintegral_enorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two (Lp.aestronglyMeasurable f))

theorem integrable_slice (f : H X) : Integrable (fun V => f V) (volume : Measure X) :=
  (Lp.memLp f).integrable one_le_two

theorem norm_slice_le_of_ae_bound (g : H X) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ V ∂(volume : Measure X), ‖g V‖ ≤ c) : ‖g‖ ≤ c := by
  have h' := Lp.norm_le_of_ae_bound hc h
  have hu : measureUnivNNReal (volume : Measure X) = 1 := by simp [measureUnivNNReal]
  rw [hu] at h'
  simpa using h'

theorem const_nonneg_of_bound {k : X × X → ℝ} {C : ℝ} (hC : ∀ p, |k p| ≤ C) :
    0 ≤ C :=
  (abs_nonneg _).trans (hC (Classical.choice ‹Nonempty X›, Classical.choice ‹Nonempty X›))

/-- `(T_k f)(V) = ∫ k(V, V') f(V') dV'`, as a function. -/
def applyK (k : X × X → ℝ) (f : H X) (V : X) : ℂ :=
  ∫ V', (k (V, V') : ℂ) * f V' ∂(volume : Measure X)

theorem integrable_applyK {k : X × X → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (V : X) (f : H X) :
    Integrable (fun V' => (k (V, V') : ℂ) * f V') (volume : Measure X) := by
  have hK : Measurable fun V' : X => k (V, V') := by
    have h := hk.comp
      (measurable_prodMk_left : Measurable (Prod.mk V : X → X × X))
    exact h
  have hm : AEStronglyMeasurable (fun V' => (k (V, V') : ℂ) * f V') (volume : Measure X) :=
    ((Complex.measurable_ofReal.comp hK).stronglyMeasurable.mul
      (Lp.stronglyMeasurable f)).aestronglyMeasurable
  refine Integrable.mono' ((integrable_slice f).norm.const_mul C) hm
    (Filter.Eventually.of_forall fun V' => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

theorem stronglyMeasurable_applyK {k : X × X → ℝ} (hk : Measurable k)
    (f : H X) : StronglyMeasurable (applyK k f) := by
  have hF : StronglyMeasurable fun p : X × X => (k p : ℂ) * f p.2 :=
    (Complex.measurable_ofReal.comp hk).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)
  exact hF.integral_prod_right'

theorem norm_applyK_le {k : X × X → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (f : H X) (V : X) :
    ‖applyK k f V‖ ≤ C * ‖f‖ := by
  show ‖∫ V', (k (V, V') : ℂ) * f V' ∂(volume : Measure X)‖ ≤ C * ‖f‖
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ V', ‖(k (V, V') : ℂ) * f V'‖ ∂(volume : Measure X)
      ≤ ∫ V', C * ‖f V'‖ ∂(volume : Measure X) :=
        integral_mono (integrable_applyK hk hC V f).norm ((integrable_slice f).norm.const_mul C)
          fun V' => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    _ = C * ∫ V', ‖f V'‖ ∂(volume : Measure X) := integral_const_mul _ _
    _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_left (integral_norm_le_norm f) (const_nonneg_of_bound hC)

theorem memLp_applyK {k : X × X → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (f : H X) : MemLp (applyK k f) 2 (volume : Measure X) :=
  MemLp.of_bound (stronglyMeasurable_applyK hk f).aestronglyMeasurable (C * ‖f‖)
    (Filter.Eventually.of_forall (norm_applyK_le hk hC f))

theorem applyK_add_fun {k : X × X → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (f g : H X) :
    applyK k (f + g) = applyK k f + applyK k g := by
  funext V
  show ∫ V', (k (V, V') : ℂ) * (f + g) V' ∂(volume : Measure X) =
    (∫ V', (k (V, V') : ℂ) * f V' ∂(volume : Measure X)) +
      ∫ V', (k (V, V') : ℂ) * g V' ∂(volume : Measure X)
  rw [← integral_add (integrable_applyK hk hC V f) (integrable_applyK hk hC V g)]
  refine integral_congr_ae ((Lp.coeFn_add f g).mono fun V' h => ?_)
  dsimp only
  rw [h, Pi.add_apply, mul_add]

theorem applyK_smul_fun (k : X × X → ℝ) (c : ℂ) (f : H X) :
    applyK k (c • f) = c • applyK k f := by
  funext V
  show ∫ V', (k (V, V') : ℂ) * (c • f) V' ∂(volume : Measure X) =
    c • ∫ V', (k (V, V') : ℂ) * f V' ∂(volume : Measure X)
  rw [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ((Lp.coeFn_smul c f).mono fun V' h => ?_)
  dsimp only
  rw [h, Pi.smul_apply, smul_eq_mul]
  ring

/-- `T_k` as a linear map on `L²(volume)`. -/
def kLin {k : X × X → ℝ} (hk : Measurable k) {C : ℝ} (hC : ∀ p, |k p| ≤ C) :
    H X →ₗ[ℂ] H X where
  toFun f := (memLp_applyK hk hC f).toLp (applyK k f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _
      (Filter.Eventually.of_forall fun V => by rw [applyK_add_fun hk hC f g])
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun V => by rw [applyK_smul_fun k c f])

/-- **The integral operator** `T_k`, with `‖T_k‖ ≤ C` when `|k| ≤ C`. -/
def kOp {k : X × X → ℝ} (hk : Measurable k) {C : ℝ} (hC : ∀ p, |k p| ≤ C) :
    H X →L[ℂ] H X :=
  (kLin hk hC).mkContinuous C fun f => by
    show ‖(memLp_applyK hk hC f).toLp (applyK k f)‖ ≤ C * ‖f‖
    refine norm_slice_le_of_ae_bound _
      (mul_nonneg (const_nonneg_of_bound hC) (norm_nonneg f)) ?_
    exact (memLp_applyK hk hC f).coeFn_toLp.mono fun V hV => by
      rw [hV]
      exact norm_applyK_le hk hC f V

theorem coeFn_kOp {k : X × X → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (f : H X) :
    ⇑(kOp hk hC f) =ᵐ[(volume : Measure X)] applyK k f :=
  (memLp_applyK hk hC f).coeFn_toLp

/-- Composition of kernels: `(k₁ ⋆ k₂)(V, V'') = ∫ k₁(V, V') k₂(V', V'') dV'`. -/
def kcomp (k₁ k₂ : X × X → ℝ) (p : X × X) : ℝ :=
  ∫ V', k₁ (p.1, V') * k₂ (V', p.2) ∂(volume : Measure X)

theorem measurable_kcomp {k₁ k₂ : X × X → ℝ} (hk₁ : Measurable k₁)
    (hk₂ : Measurable k₂) : Measurable (kcomp k₁ k₂) := by
  have hF : Measurable fun q : (X × X) × X =>
      k₁ (q.1.1, q.2) * k₂ (q.2, q.1.2) :=
    (hk₁.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hk₂.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have h := hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure X))
  exact h.measurable

theorem abs_kcomp_le {k₁ k₂ : X × X → ℝ} {C₁ C₂ : ℝ} (hC₁ : ∀ p, |k₁ p| ≤ C₁)
    (hC₂ : ∀ p, |k₂ p| ≤ C₂) (p : X × X) : |kcomp k₁ k₂ p| ≤ C₁ * C₂ := by
  unfold kcomp
  refine abs_integral_le_integral_abs.trans ?_
  have hb : ∀ V' : X, |k₁ (p.1, V') * k₂ (V', p.2)| ≤ C₁ * C₂ := fun V' => by
    rw [abs_mul]
    exact mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) (const_nonneg_of_bound hC₁)
  calc ∫ V', |k₁ (p.1, V') * k₂ (V', p.2)| ∂(volume : Measure X)
      ≤ ∫ _V', C₁ * C₂ ∂(volume : Measure X) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun V' => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hb)
    _ = C₁ * C₂ := by simp

/-- `(T_{k₁} (T_{k₂} f))(V) = (T_{k₁ ⋆ k₂} f)(V)` (Fubini). -/
theorem applyK_kOp {k₁ k₂ : X × X → ℝ} (hk₁ : Measurable k₁)
    (hk₂ : Measurable k₂) {C₁ C₂ : ℝ} (hC₁ : ∀ p, |k₁ p| ≤ C₁) (hC₂ : ∀ p, |k₂ p| ≤ C₂)
    (f : H X) (V : X) :
    applyK k₁ (kOp hk₂ hC₂ f) V = applyK (kcomp k₁ k₂) f V := by
  have h1 : applyK k₁ (kOp hk₂ hC₂ f) V =
      ∫ V', ∫ V'', (k₁ (V, V') : ℂ) * ((k₂ (V', V'') : ℂ) * f V'') ∂(volume : Measure X)
        ∂(volume : Measure X) := by
    show ∫ V', (k₁ (V, V') : ℂ) * (kOp hk₂ hC₂ f) V' ∂(volume : Measure X) = _
    refine integral_congr_ae ((coeFn_kOp hk₂ hC₂ f).mono fun V' h => ?_)
    show (k₁ (V, V') : ℂ) * (kOp hk₂ hC₂ f) V' =
      ∫ V'', (k₁ (V, V') : ℂ) * ((k₂ (V', V'') : ℂ) * f V'') ∂(volume : Measure X)
    rw [h, integral_const_mul]
    rfl
  have m1 : Measurable fun p : X × X => k₁ (V, p.1) := by
    have h := hk₁.comp ((measurable_prodMk_left :
      Measurable (Prod.mk V : X → X × X)).comp
        (measurable_fst : Measurable (Prod.fst : X × X → X)))
    exact h
  have m2 : Measurable fun p : X × X => k₂ (p.1, p.2) :=
    hk₂.comp (measurable_fst.prodMk measurable_snd)
  have hm : AEStronglyMeasurable (fun p : X × X =>
      (k₁ (V, p.1) : ℂ) * ((k₂ (p.1, p.2) : ℂ) * f p.2))
      ((volume : Measure X).prod (volume : Measure X)) :=
    ((Complex.measurable_ofReal.comp m1).stronglyMeasurable.mul
      ((Complex.measurable_ofReal.comp m2).stronglyMeasurable.mul
        ((Lp.stronglyMeasurable f).comp_measurable measurable_snd))).aestronglyMeasurable
  have hbd : Integrable (fun p : X × X => C₁ * C₂ * ‖f p.2‖)
      ((volume : Measure X).prod (volume : Measure X)) :=
    (integrable_const (C₁ * C₂)).mul_prod (integrable_slice f).norm
  have hint : Integrable (Function.uncurry fun V' V'' : X =>
      (k₁ (V, V') : ℂ) * ((k₂ (V', V'') : ℂ) * f V''))
      ((volume : Measure X).prod (volume : Measure X)) := by
    refine Integrable.mono' hbd hm (Filter.Eventually.of_forall fun p => ?_)
    show ‖(k₁ (V, p.1) : ℂ) * ((k₂ (p.1, p.2) : ℂ) * f p.2)‖ ≤ C₁ * C₂ * ‖f p.2‖
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) (const_nonneg_of_bound hC₁)) (norm_nonneg _)
  rw [h1, integral_integral_swap hint]
  show _ = ∫ V'', (kcomp k₁ k₂ (V, V'') : ℂ) * f V'' ∂(volume : Measure X)
  refine integral_congr_ae (Filter.Eventually.of_forall fun V'' => ?_)
  show ∫ V', (k₁ (V, V') : ℂ) * ((k₂ (V', V'') : ℂ) * f V'') ∂(volume : Measure X) =
    (kcomp k₁ k₂ (V, V'') : ℂ) * f V''
  rw [kcomp, ← integral_complex_ofReal, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
  show (k₁ (V, V') : ℂ) * ((k₂ (V', V'') : ℂ) * f V'') =
    ((k₁ (V, V') * k₂ (V', V'') : ℝ) : ℂ) * f V''
  push_cast
  ring

/-- **`T_{k₁} ∘ T_{k₂} = T_{k₁ ⋆ k₂}`.** -/
theorem kOp_comp {k₁ k₂ : X × X → ℝ} (hk₁ : Measurable k₁)
    (hk₂ : Measurable k₂) {C₁ C₂ : ℝ} (hC₁ : ∀ p, |k₁ p| ≤ C₁) (hC₂ : ∀ p, |k₂ p| ≤ C₂) :
    (kOp hk₁ hC₁).comp (kOp hk₂ hC₂) =
      kOp (measurable_kcomp hk₁ hk₂) (abs_kcomp_le hC₁ hC₂) := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_kOp hk₁ hC₁ (kOp hk₂ hC₂ f),
    coeFn_kOp (measurable_kcomp hk₁ hk₂) (abs_kcomp_le hC₁ hC₂) f] with V e1 e2
  show (kOp hk₁ hC₁ (kOp hk₂ hC₂ f)) V =
    (kOp (measurable_kcomp hk₁ hk₂) (abs_kcomp_le hC₁ hC₂) f) V
  rw [e1, e2]
  exact applyK_kOp hk₁ hk₂ hC₁ hC₂ f V

/-- `T_k` does not depend on the bound used to build it. -/
theorem kOp_congr {k₁ k₂ : X × X → ℝ} (h : k₁ = k₂) (hk₁ : Measurable k₁)
    (hk₂ : Measurable k₂) {C₁ C₂ : ℝ} (hC₁ : ∀ p, |k₁ p| ≤ C₁) (hC₂ : ∀ p, |k₂ p| ≤ C₂) :
    kOp hk₁ hC₁ = kOp hk₂ hC₂ := by
  subst h
  ext f : 1
  exact MemLp.toLp_congr (memLp_applyK hk₁ hC₁ f) (memLp_applyK hk₂ hC₂ f)
    (Filter.Eventually.of_forall fun _ => rfl)

theorem memLp_krow {k : X × X → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (x : X) :
    MemLp (fun y => (k (x, y) : ℂ)) 2 (volume : Measure X) := by
  have hK : Measurable fun y : X => k (x, y) := by
    have h := hk.comp
      (measurable_prodMk_left : Measurable (Prod.mk x : X → X × X))
    exact h
  exact MemLp.of_bound (Complex.measurable_ofReal.comp hK).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun y => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hC _)

/-- The row `k_x = k(x, ·)` as an element of `L²`. -/
def krow {k : X × X → ℝ} (hk : Measurable k) {C : ℝ} (hC : ∀ p, |k p| ≤ C)
    (x : X) : H X :=
  (memLp_krow hk hC x).toLp (fun y => (k (x, y) : ℂ))

theorem coeFn_krow {k : X × X → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (x : X) :
    ⇑(krow hk hC x) =ᵐ[(volume : Measure X)] fun y => (k (x, y) : ℂ) :=
  (memLp_krow hk hC x).coeFn_toLp

/-- `(T_k f)(x) = ⟪k_x, f⟫`. -/
theorem applyK_eq_inner {k : X × X → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (f : H X) (x : X) :
    applyK k f x = inner ℂ (krow hk hC x) f := by
  rw [MeasureTheory.L2.inner_def]
  show ∫ y, (k (x, y) : ℂ) * f y ∂(volume : Measure X) = _
  refine integral_congr_ae ?_
  filter_upwards [coeFn_krow hk hC x] with y hy
  show (k (x, y) : ℂ) * f y = inner ℂ ((krow hk hC x) y) (f y)
  rw [hy, RCLike.inner_apply', Complex.conj_ofReal]

theorem norm_krow_sq {k : X × X → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (x : X) :
    ‖krow hk hC x‖ ^ 2 = ∫ y, k (x, y) ^ 2 ∂(volume : Measure X) := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (krow hk hC x)
  rw [← h, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_krow hk hC x] with y hy
  show RCLike.re (inner ℂ ((krow hk hC x) y) ((krow hk hC x) y)) = k (x, y) ^ 2
  rw [hy, RCLike.inner_apply', Complex.conj_ofReal, RCLike.re_to_complex, ← Complex.ofReal_mul,
    Complex.ofReal_re, sq]

theorem norm_krow_le {k : X × X → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (x : X) : ‖krow hk hC x‖ ≤ C :=
  norm_slice_le_of_ae_bound _ (const_nonneg_of_bound hC)
    ((coeFn_krow hk hC x).mono fun y hy => by
      rw [hy, Complex.norm_real, Real.norm_eq_abs]
      exact hC _)

theorem measurable_rowSq {k : X × X → ℝ} (hk : Measurable k) :
    Measurable fun x : X => ∫ y, k (x, y) ^ 2 ∂(volume : Measure X) := by
  have h := (hk.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure X))
  exact h.measurable

/-- `⟪s_x, k_x⟫ = ∫ k(x, y) s(x, y) dy`. -/
theorem inner_krow {k s : X × X → ℝ} (hk : Measurable k) (hs : Measurable s)
    {C D : ℝ} (hC : ∀ p, |k p| ≤ C) (hD : ∀ p, |s p| ≤ D) (x : X) :
    inner ℂ (krow hs hD x) (krow hk hC x) =
      ((∫ y, k (x, y) * s (x, y) ∂(volume : Measure X) : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_krow hs hD x, coeFn_krow hk hC x] with y e1 e2
  show inner ℂ ((krow hs hD x) y) ((krow hk hC x) y) = ((k (x, y) * s (x, y) : ℝ) : ℂ)
  rw [e1, e2, RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]

/-- Parseval: `Σ_i |⟪b_i, u⟫|² = ‖u‖²`. -/
theorem hasSum_norm_inner_sq {ι : Type*} (b : HilbertBasis ι ℂ (H X))
    (u : H X) : HasSum (fun i => ‖inner ℂ (b i) u‖ ^ 2) (‖u‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner u u)
  have e1 : ∀ i, Complex.reCLM (inner ℂ u (b i) * inner ℂ (b i) u) =
      ‖inner ℂ (b i) u‖ ^ 2 := fun i => by
    rw [Complex.reCLM_apply, ← inner_conj_symm u (b i), Complex.mul_re, Complex.conj_re,
      Complex.conj_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have e2 : Complex.reCLM (inner ℂ u u) = ‖u‖ ^ 2 := by
    rw [Complex.reCLM_apply, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  simp only [e1, e2] at h
  exact h

/-! ## 8b: `Σ_i ⟪T_k b_i, T_s b_i⟫ = ∫∫ k s` -/

/-- **The trace of `T_k^* T_s`** for bounded measurable real kernels, in any Hilbert basis. -/
theorem hasSum_inner_kOp {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (H X))
    {k s : X × X → ℝ} (hk : Measurable k) (hs : Measurable s) {C D : ℝ}
    (hC : ∀ p, |k p| ≤ C) (hD : ∀ p, |s p| ≤ D) :
    HasSum (fun i => inner ℂ (kOp hk hC (b i)) (kOp hs hD (b i)))
      ((∫ x, ∫ y, k (x, y) * s (x, y) ∂(volume : Measure X) ∂(volume : Measure X) : ℝ) : ℂ) := by
  have hterm : ∀ i, inner ℂ (kOp hk hC (b i)) (kOp hs hD (b i)) =
      ∫ x, applyK s (b i) x * conj (applyK k (b i) x) ∂(volume : Measure X) := fun i => by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_kOp hk hC (b i), coeFn_kOp hs hD (b i)] with x e1 e2
    show inner ℂ ((kOp hk hC (b i)) x) ((kOp hs hD (b i)) x) =
      applyK s (b i) x * conj (applyK k (b i) x)
    rw [e1, e2, RCLike.inner_apply', mul_comm]
  have hFm : ∀ i, AEStronglyMeasurable
      (fun x => applyK s (b i) x * conj (applyK k (b i) x)) (volume : Measure X) := fun i =>
    ((stronglyMeasurable_applyK hs (b i)).mul
      (Complex.continuous_conj.comp_stronglyMeasurable
        (stronglyMeasurable_applyK hk (b i)))).aestronglyMeasurable
  have hbound : ∀ i, ∀ᵐ x ∂(volume : Measure X),
      ‖applyK s (b i) x * conj (applyK k (b i) x)‖ ≤
        (‖inner ℂ (b i) (krow hs hD x)‖ ^ 2 + ‖inner ℂ (b i) (krow hk hC x)‖ ^ 2) / 2 :=
    fun i => Filter.Eventually.of_forall fun x => by
      rw [norm_mul, RCLike.norm_conj, applyK_eq_inner hs hD, applyK_eq_inner hk hC,
        norm_inner_symm (krow hs hD x), norm_inner_symm (krow hk hC x)]
      nlinarith [sq_nonneg (‖inner ℂ (b i) (krow hs hD x)‖ - ‖inner ℂ (b i) (krow hk hC x)‖)]
  have hsum : ∀ x, HasSum (fun i =>
      (‖inner ℂ (b i) (krow hs hD x)‖ ^ 2 + ‖inner ℂ (b i) (krow hk hC x)‖ ^ 2) / 2)
      ((‖krow hs hD x‖ ^ 2 + ‖krow hk hC x‖ ^ 2) / 2) := fun x =>
    ((hasSum_norm_inner_sq b _).add (hasSum_norm_inner_sq b _)).div_const 2
  have hgm : Measurable fun x : X => (‖krow hs hD x‖ ^ 2 + ‖krow hk hC x‖ ^ 2) / 2 := by
    have e : (fun x : X => (‖krow hs hD x‖ ^ 2 + ‖krow hk hC x‖ ^ 2) / 2) =
        fun x => ((∫ y, s (x, y) ^ 2 ∂(volume : Measure X)) + ∫ y, k (x, y) ^ 2 ∂(volume : Measure X)) / 2 := by
      funext x
      rw [norm_krow_sq, norm_krow_sq]
    rw [e]
    exact ((measurable_rowSq hs).add (measurable_rowSq hk)).div_const 2
  have hgi : Integrable (fun x : X => (‖krow hs hD x‖ ^ 2 + ‖krow hk hC x‖ ^ 2) / 2)
      (volume : Measure X) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable ((D ^ 2 + C ^ 2) / 2)
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 := norm_krow_le hs hD x
    have h2 := norm_krow_le hk hC x
    have n1 := norm_nonneg (krow hs hD x)
    have n2 := norm_nonneg (krow hk hC x)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg n1 (sub_nonneg.2 h1), mul_nonneg n2 (sub_nonneg.2 h2)]
  have hbi : Integrable (fun x : X => ∑' i,
      (‖inner ℂ (b i) (krow hs hD x)‖ ^ 2 + ‖inner ℂ (b i) (krow hk hC x)‖ ^ 2) / 2)
      (volume : Measure X) :=
    hgi.congr (Filter.Eventually.of_forall fun x => (hsum x).tsum_eq.symm)
  have hlim : ∀ x, HasSum (fun i => applyK s (b i) x * conj (applyK k (b i) x))
      (inner ℂ (krow hs hD x) (krow hk hC x)) := fun x => by
    have h := b.hasSum_inner_mul_inner (krow hs hD x) (krow hk hC x)
    have e : (fun i => applyK s (b i) x * conj (applyK k (b i) x)) =
        fun i => inner ℂ (krow hs hD x) (b i) * inner ℂ (b i) (krow hk hC x) := funext fun i => by
      rw [applyK_eq_inner hs hD, applyK_eq_inner hk hC, inner_conj_symm]
    rw [e]
    exact h
  have hmain := hasSum_integral_of_dominated_convergence
    (F := fun i x => applyK s (b i) x * conj (applyK k (b i) x))
    (f := fun x => inner ℂ (krow hs hD x) (krow hk hC x))
    (fun i x => (‖inner ℂ (b i) (krow hs hD x)‖ ^ 2 + ‖inner ℂ (b i) (krow hk hC x)‖ ^ 2) / 2)
    hFm hbound (Filter.Eventually.of_forall fun x => (hsum x).summable) hbi
    (Filter.Eventually.of_forall hlim)
  have hval : ∫ x, inner ℂ (krow hs hD x) (krow hk hC x) ∂(volume : Measure X) =
      ((∫ x, ∫ y, k (x, y) * s (x, y) ∂(volume : Measure X) ∂(volume : Measure X) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => inner_krow hk hs hC hD x)
  rw [hval] at hmain
  have hfun : (fun i => inner ℂ (kOp hk hC (b i)) (kOp hs hD (b i))) =
      fun i => ∫ x, applyK s (b i) x * conj (applyK k (b i) x) ∂(volume : Measure X) :=
    funext hterm
  rw [hfun]
  exact hmain


/-- Iterated kernel, starting with the one-step kernel. -/
def kpow (k : X × X → ℝ) : ℕ → X × X → ℝ
  | 0 => k
  | n+1 => kcomp k (kpow k n)

theorem measurable_kpow {k : X × X → ℝ} (hk : Measurable k) :
    ∀ n, Measurable (kpow k n)
  | 0 => hk
  | n+1 => measurable_kcomp hk (measurable_kpow hk n)

theorem abs_kpow_le {k : X × X → ℝ} (hb : ∀ p, |k p| ≤ 1) :
    ∀ (n : ℕ) (p : X × X), |kpow k n p| ≤ 1
  | 0, p => hb p
  | n+1, p => (abs_kcomp_le hb (abs_kpow_le hb n) p).trans_eq (mul_one 1)

theorem kOp_pow {k : X × X → ℝ} (hk : Measurable k) (hb : ∀ p, |k p| ≤ 1) :
    ∀ n : ℕ, (kOp hk hb) ^ (n+1) = kOp (measurable_kpow hk n) (abs_kpow_le hb n)
  | 0 => by
    rw [zero_add, pow_one]
    exact kOp_congr rfl _ _ _ _
  | n+1 => by
    rw [pow_succ', kOp_pow hk hb n, ContinuousLinearMap.mul_def, kOp_comp]
    exact kOp_congr rfl _ _ _ _

/-- Trace of a power in any countable Hilbert basis.
The operator symmetry is an explicit hypothesis; it must be established for
the Wilson kernel separately. The result is a convergent basis trace, not a
definition of the Wilson partition function. -/
theorem hasSum_trace_kernel_pow {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (H X))
    {k : X × X → ℝ} (hk : Measurable k) (hb : ∀ p, |k p| ≤ 1)
    (hsym : (kOp hk hb).IsSymmetric) (m : ℕ) :
    HasSum (fun i => inner ℂ (b i) (((kOp hk hb) ^ (m+2)) (b i)))
      ((∫ x, ∫ y, k (x,y) * kpow k m (x,y) ∂(volume : Measure X) ∂(volume : Measure X) : ℝ) : ℂ) := by
  have h := hasSum_inner_kOp b hk (measurable_kpow hk m) hb (abs_kpow_le hb m)
  have he : (fun i => inner ℂ (b i) (((kOp hk hb) ^ (m+2)) (b i))) =
      fun i => inner ℂ (kOp hk hb (b i))
        (kOp (measurable_kpow hk m) (abs_kpow_le hb m) (b i)) := by
    funext i
    rw [← kOp_pow hk hb m]
    rw [show (kOp hk hb) ^ (m+2) = kOp hk hb * (kOp hk hb) ^ (m+1) from pow_succ' _ _]
    exact (hsym (b i) _).symm
  rw [he]
  exact h

/-- For a symmetric kernel the double integral above equals the integral of
the diagonal of the next iterated kernel. -/
theorem trace_integral_diagonal {k : X × X → ℝ}
    (hk : Measurable k) (hb : ∀ p, |k p| ≤ 1)
    (hsym : ∀ x y, k (x,y) = k (y,x)) (m : ℕ) :
    (∫ x, ∫ y, k (x,y) * kpow k m (x,y) ∂(volume : Measure X) ∂(volume : Measure X)) =
      ∫ x, kpow k (m+1) (x,x) ∂(volume : Measure X) := by
  have hint : Integrable (Function.uncurry fun a c : X => k (a,c) * kpow k m (c,a))
      ((volume : Measure X).prod volume) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p => ?_)
    · exact (hk.mul ((measurable_kpow hk m).comp measurable_swap)).aestronglyMeasurable
    · show ‖k (p.1,p.2) * kpow k m (p.2,p.1)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hb _) (abs_kpow_le hb m _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  calc
    _ = ∫ c, ∫ a, k (a,c) * kpow k m (c,a) ∂(volume : Measure X) ∂(volume : Measure X) :=
      integral_congr_ae (Filter.Eventually.of_forall fun c =>
        integral_congr_ae (Filter.Eventually.of_forall fun a => by rw [hsym c a]))
    _ = ∫ a, ∫ c, k (a,c) * kpow k m (c,a) ∂(volume : Measure X) ∂(volume : Measure X) :=
      (integral_integral_swap hint).symm
    _ = _ := rfl

theorem hasSum_trace_diagonal {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (H X))
    {k : X × X → ℝ} (hk : Measurable k) (hb : ∀ p, |k p| ≤ 1)
    (hsym : ∀ x y, k (x,y) = k (y,x)) (hop : (kOp hk hb).IsSymmetric) (m : ℕ) :
    HasSum (fun i => inner ℂ (b i) (((kOp hk hb) ^ (m+2)) (b i)))
      ((∫ x, kpow k (m+1) (x,x) ∂(volume : Measure X) : ℝ) : ℂ) := by
  rw [← trace_integral_diagonal hk hb hsym m]
  exact hasSum_trace_kernel_pow b hk hb hop m

end YangMillsMassGap.M1.GenericKernel
#print axioms YangMillsMassGap.M1.GenericKernel.hasSum_trace_diagonal
