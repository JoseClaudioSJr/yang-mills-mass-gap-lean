import YangMillsMassGap.R5_Gap

/-!
**R5 copy** (rectangular spatial slice `(ℤ/S₀) × (ℤ/S₁) × (ℤ/S₂)`), generated from
`G5C2_Power.lean` by replacing the cubic side `L` with a side vector `S`; proofs unchanged
unless noted. In the text below, `L` refers to the spatial sides `S`.

# G5-C2 (part 6b): the kernel of `T^n`

**Theorem** (`transferOp_pow`). For `β ≥ 0` and `n : ℕ`, the operator power `T^{n+1}` is the
integral operator with the iterated kernel

  `K^{(0)} = K_β`,   `K^{(n+1)}(V, V'') = ∫ K_β(V, V') K^{(n)}(V', V'') dV'`

(`kpow`), with `|K^{(n)}| ≤ 1`. The key step is `kOp_comp`: for bounded measurable kernels,
`T_{k₁} ∘ T_{k₂} = T_{k₁ ⋆ k₂}` with `(k₁ ⋆ k₂)(V, V'') = ∫ k₁(V, V') k₂(V', V'') dV'` (Fubini).

Together with `ym_integral_prod_slices` this is the operator side of the transfer-matrix formalism:
time evolution over `n + 1` slices is `T^{n+1}`, an integral operator whose kernel is the integral
over the intermediate slices. The kernels `K^{(n)}` are bounded and measurable (continuity is not
proved). Later parts: the cyclic integral with insertions as a diagonal integral (part 6c) and the
operators `T M_{g₀} T ⋯ T` (part 7). Not formalized: operator traces, any spectral decomposition of
`T^n`.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C

noncomputable section

namespace YangMillsMassGap.R5

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "transferOp" => YangMillsMassGap.R5.transferOpG G

local notation "slices" => YangMillsMassGap.R5.slicesG G

local notation "SConfig" => YangMillsMassGap.R5.SConfigG G

local notation "sHaar" => YangMillsMassGap.R5.sHaarG G

local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G


variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- Composition of kernels: `(k₁ ⋆ k₂)(V, V'') = ∫ k₁(V, V') k₂(V', V'') dV'`. -/
def kcomp (k₁ k₂ : SConfig S × SConfig S → ℝ) (p : SConfig S × SConfig S) : ℝ :=
  ∫ V', k₁ (p.1, V') * k₂ (V', p.2) ∂((YangMillsMassGap.R5.sHaarG G (S := S)))

theorem measurable_kcomp {k₁ k₂ : SConfig S × SConfig S → ℝ} (hk₁ : Measurable k₁)
    (hk₂ : Measurable k₂) : Measurable (kcomp k₁ k₂) := by
  have hF : Measurable fun q : (SConfig S × SConfig S) × SConfig S =>
      k₁ (q.1.1, q.2) * k₂ (q.2, q.1.2) :=
    (hk₁.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hk₂.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have h := hF.stronglyMeasurable.integral_prod_right' (ν := (YangMillsMassGap.R5.sHaarG G (S := S)))
  exact h.measurable

theorem abs_kcomp_le {k₁ k₂ : SConfig S × SConfig S → ℝ} {C₁ C₂ : ℝ} (hC₁ : ∀ p, |k₁ p| ≤ C₁)
    (hC₂ : ∀ p, |k₂ p| ≤ C₂) (p : SConfig S × SConfig S) : |kcomp k₁ k₂ p| ≤ C₁ * C₂ := by
  unfold kcomp
  refine abs_integral_le_integral_abs.trans ?_
  have hb : ∀ V' : SConfig S, |k₁ (p.1, V') * k₂ (V', p.2)| ≤ C₁ * C₂ := fun V' => by
    rw [abs_mul]
    exact mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) (const_nonneg_of_bound hC₁)
  calc ∫ V', |k₁ (p.1, V') * k₂ (V', p.2)| ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
      ≤ ∫ _V', C₁ * C₂ ∂((YangMillsMassGap.R5.sHaarG G (S := S))) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun V' => abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hb)
    _ = C₁ * C₂ := by simp

/-- `(T_{k₁} (T_{k₂} f))(V) = (T_{k₁ ⋆ k₂} f)(V)` (Fubini). -/
theorem applyK_kOp {k₁ k₂ : SConfig S × SConfig S → ℝ} (hk₁ : Measurable k₁)
    (hk₂ : Measurable k₂) {C₁ C₂ : ℝ} (hC₁ : ∀ p, |k₁ p| ≤ C₁) (hC₂ : ∀ p, |k₂ p| ≤ C₂)
    (f : SliceHilbert S) (V : SConfig S) :
    applyK k₁ (kOp hk₂ hC₂ f) V = applyK (kcomp k₁ k₂) f V := by
  have h1 : applyK k₁ (kOp hk₂ hC₂ f) V =
      ∫ V', ∫ V'', (k₁ (V, V') : ℂ) * ((k₂ (V', V'') : ℂ) * f V'') ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
        ∂((YangMillsMassGap.R5.sHaarG G (S := S))) := by
    show ∫ V', (k₁ (V, V') : ℂ) * (kOp hk₂ hC₂ f) V' ∂((YangMillsMassGap.R5.sHaarG G (S := S))) = _
    refine integral_congr_ae ((coeFn_kOp hk₂ hC₂ f).mono fun V' h => ?_)
    show (k₁ (V, V') : ℂ) * (kOp hk₂ hC₂ f) V' =
      ∫ V'', (k₁ (V, V') : ℂ) * ((k₂ (V', V'') : ℂ) * f V'') ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
    rw [h, integral_const_mul]
    rfl
  have m1 : Measurable fun p : SConfig S × SConfig S => k₁ (V, p.1) := by
    have h := hk₁.comp ((measurable_prodMk_left :
      Measurable (Prod.mk V : SConfig S → SConfig S × SConfig S)).comp
        (measurable_fst : Measurable (Prod.fst : SConfig S × SConfig S → SConfig S)))
    exact h
  have m2 : Measurable fun p : SConfig S × SConfig S => k₂ (p.1, p.2) :=
    hk₂.comp (measurable_fst.prodMk measurable_snd)
  have hm : AEStronglyMeasurable (fun p : SConfig S × SConfig S =>
      (k₁ (V, p.1) : ℂ) * ((k₂ (p.1, p.2) : ℂ) * f p.2))
      (((YangMillsMassGap.R5.sHaarG G (S := S))).prod ((YangMillsMassGap.R5.sHaarG G (S := S)))) :=
    ((Complex.measurable_ofReal.comp m1).stronglyMeasurable.mul
      ((Complex.measurable_ofReal.comp m2).stronglyMeasurable.mul
        ((Lp.stronglyMeasurable f).comp_measurable measurable_snd))).aestronglyMeasurable
  have hbd : Integrable (fun p : SConfig S × SConfig S => C₁ * C₂ * ‖f p.2‖)
      (((YangMillsMassGap.R5.sHaarG G (S := S))).prod ((YangMillsMassGap.R5.sHaarG G (S := S)))) :=
    (integrable_const (C₁ * C₂)).mul_prod (integrable_slice f).norm
  have hint : Integrable (Function.uncurry fun V' V'' : SConfig S =>
      (k₁ (V, V') : ℂ) * ((k₂ (V', V'') : ℂ) * f V''))
      (((YangMillsMassGap.R5.sHaarG G (S := S))).prod ((YangMillsMassGap.R5.sHaarG G (S := S)))) := by
    refine Integrable.mono' hbd hm (Filter.Eventually.of_forall fun p => ?_)
    show ‖(k₁ (V, p.1) : ℂ) * ((k₂ (p.1, p.2) : ℂ) * f p.2)‖ ≤ C₁ * C₂ * ‖f p.2‖
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) (const_nonneg_of_bound hC₁)) (norm_nonneg _)
  rw [h1, integral_integral_swap hint]
  show _ = ∫ V'', (kcomp k₁ k₂ (V, V'') : ℂ) * f V'' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
  refine integral_congr_ae (Filter.Eventually.of_forall fun V'' => ?_)
  show ∫ V', (k₁ (V, V') : ℂ) * ((k₂ (V', V'') : ℂ) * f V'') ∂((YangMillsMassGap.R5.sHaarG G (S := S))) =
    (kcomp k₁ k₂ (V, V'') : ℂ) * f V''
  rw [kcomp, ← integral_complex_ofReal, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
  show (k₁ (V, V') : ℂ) * ((k₂ (V', V'') : ℂ) * f V'') =
    ((k₁ (V, V') * k₂ (V', V'') : ℝ) : ℂ) * f V''
  push_cast
  ring

/-- **`T_{k₁} ∘ T_{k₂} = T_{k₁ ⋆ k₂}`.** -/
theorem kOp_comp {k₁ k₂ : SConfig S × SConfig S → ℝ} (hk₁ : Measurable k₁)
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
theorem kOp_congr {k₁ k₂ : SConfig S × SConfig S → ℝ} (h : k₁ = k₂) (hk₁ : Measurable k₁)
    (hk₂ : Measurable k₂) {C₁ C₂ : ℝ} (hC₁ : ∀ p, |k₁ p| ≤ C₁) (hC₂ : ∀ p, |k₂ p| ≤ C₂) :
    kOp hk₁ hC₁ = kOp hk₂ hC₂ := by
  subst h
  ext f : 1
  exact MemLp.toLp_congr (memLp_applyK hk₁ hC₁ f) (memLp_applyK hk₂ hC₂ f)
    (Filter.Eventually.of_forall fun _ => rfl)

variable (G) in
/-- The iterated transfer kernel: `K^{(0)} = K_β`, `K^{(n+1)} = K_β ⋆ K^{(n)}`. -/
def kpowG (β : ℝ) : ℕ → SConfig S × SConfig S → ℝ
  | 0 => fun p => kernel β p.1 p.2
  | n + 1 => kcomp (fun p => kernel β p.1 p.2) (kpowG β n)

local notation "kpow" => kpowG G

theorem measurable_kpow (β : ℝ) : ∀ n : ℕ, Measurable ((kpowG G (S := S)) β n)
  | 0 => measurable_kernel β
  | n + 1 => measurable_kcomp (measurable_kernel β) (measurable_kpow β n)

theorem abs_kpow_le {β : ℝ} (hβ : 0 ≤ β) : ∀ (n : ℕ) (p : SConfig S × SConfig S),
    |kpow β n p| ≤ 1
  | 0, p => abs_kernel_le hβ p.1 p.2
  | n + 1, p =>
    (abs_kcomp_le (fun q : SConfig S × SConfig S => abs_kernel_le hβ q.1 q.2)
      (abs_kpow_le hβ n) p).trans_eq (mul_one 1)

/-- **`T^{n+1}` is the integral operator with kernel `K^{(n)}`.** -/
theorem transferOp_pow {β : ℝ} (hβ : 0 ≤ β) :
    ∀ n : ℕ, ((YangMillsMassGap.R5.transferOpG G (S := S)) hβ) ^ (n + 1) =
      kOp (measurable_kpow β n) (abs_kpow_le hβ n)
  | 0 => by
    rw [zero_add, pow_one]
    exact transferOp_eq_kOp hβ
  | n + 1 => by
    rw [pow_succ', transferOp_pow hβ n, transferOp_eq_kOp hβ, ContinuousLinearMap.mul_def,
      kOp_comp]
    exact kOp_congr rfl _ _ _ _

/-- `(T^{n+1} f)(V) = ∫ K^{(n)}(V, V') f(V') dV'` almost everywhere. -/
theorem coeFn_transferOp_pow {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (f : SliceHilbert S) :
    ⇑((((YangMillsMassGap.R5.transferOpG G (S := S)) hβ) ^ (n + 1)) f) =ᵐ[(YangMillsMassGap.R5.sHaarG G (S := S))] applyK (kpow β n) f := by
  rw [transferOp_pow hβ n]
  exact coeFn_kOp _ _ f

end YangMillsMassGap.R5
