import YangMillsMassGap.R5_Positivity

/-!
**R5 copy** (rectangular spatial slice `(ℤ/S₀) × (ℤ/S₁) × (ℤ/S₂)`), generated from
`G5C2_Operator.lean` by replacing the cubic side `L` with a side vector `S`; proofs unchanged
unless noted. In the text below, `L` refers to the spatial sides `S`.

# G5-C2 (part 3): the transfer operator on `L²` — bounded, self-adjoint, positive

`H = L²(sHaar; ℂ)` is the Hilbert space of a time slice (`SliceHilbert`). For `β ≥ 0` the
transfer operator

  `(T f)(V) = ∫ K_β(V, V') f(V') dV'`

is built as a continuous linear map `H →L[ℂ] H` (`transferOp`) and:

* `‖T‖ ≤ 1` (`transferOp_norm_le`): `0 < K_β ≤ 1` and `∫ |f| ≤ ‖f‖₂` on a probability space;
* `T` is symmetric, i.e. self-adjoint (`transferOp_isSymmetric`): `K_β` is real and symmetric,
  and Fubini;
* `T` is **positive** (`transferOp_isPositive`, Mathlib's `ContinuousLinearMap.IsPositive`):
  `Re ⟪T f, f⟫ = Q(Re f) + Q(Im f)` with `Q(u) = ∫∫ u(V) K_β(V, V') u(V') ≥ 0`.

For the last point the kernel positivity of part 2 is first extended from bounded to
integrable real functions (`kernel_form_nonneg_of_integrable`): in the series argument of
C1-E part 3 the dominating function becomes `|Obs(x)| |Obs(y)| (γB)^k/k!`, integrable on the
product because `G` is integrable.

Later parts: compactness of `T` (`G5C2_Compact.lean`), the spectral gap `λ₀ > λ₁` in finite
volume (`G5C2_Gap.lean`), and `Z_β` as a cyclic kernel integral (`G5C2_Partition.lean`). Not
formalized: `T^L` and its trace as operators. Nothing here concerns the infinite-volume or
continuum limits.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open scoped ComplexConjugate

noncomputable section

namespace YangMillsMassGap.R5

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G

local notation "coord" => YangMillsMassGap.G5C.coordG G

local notation "tdouble" => YangMillsMassGap.R5.tdoubleG G

local notation "SConfig" => YangMillsMassGap.R5.SConfigG G

local notation "TConfig" => YangMillsMassGap.R5.TConfigG G

local notation "sAction" => YangMillsMassGap.R5.sActionG G

local notation "tHaar" => YangMillsMassGap.R5.tHaarG G

local notation "sHaar" => YangMillsMassGap.R5.sHaarG G


/-! ## Kernel positivity for integrable functions -/

/-- **Integrated exponential kernel, integrable weight**: as `integral_exp_inner_nonneg`, with
`G` integrable instead of bounded. -/
theorem integral_exp_inner_nonneg_of_integrable {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {ι : Type*} [Fintype ι] (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    {M : ℝ} (hM : ∀ i x, |u i x| ≤ M) {γ : ℝ} (hγ : 0 ≤ γ) (Obs : X → ℝ) (hG : Measurable Obs)
    (hGi : Integrable Obs ν) :
    0 ≤ ∫ p, Obs p.1 * Obs p.2 * Real.exp (γ * ∑ i, u i p.1 * u i p.2) ∂(ν.prod ν) := by
  set s : X × X → ℝ := fun p => ∑ i, u i p.1 * u i p.2 with hs_def
  set B : ℝ := Fintype.card ι * M ^ 2 with hB_def
  have hs_meas : Measurable s := by
    show Measurable fun p : X × X => ∑ i, u i p.1 * u i p.2
    exact Finset.measurable_sum _ fun i _ =>
      ((hu i).comp measurable_fst).mul ((hu i).comp measurable_snd)
  have hs_bd : ∀ p, |s p| ≤ B := by
    intro p
    calc |s p| ≤ ∑ i, |u i p.1 * u i p.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, M ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, sq]
          exact mul_le_mul (hM i p.1) (hM i p.2) (abs_nonneg _) ((abs_nonneg _).trans (hM i p.1))
      _ = B := by simp [hB_def]
  have hB0 : 0 ≤ B := by rw [hB_def]; positivity
  set F : ℕ → X × X → ℝ := fun k p => Obs p.1 * Obs p.2 * ((γ * s p) ^ k / k.factorial) with hF_def
  have hF_meas : ∀ k, Measurable (F k) := fun k => by
    show Measurable fun p : X × X => Obs p.1 * Obs p.2 * ((γ * s p) ^ k / k.factorial)
    exact ((hG.comp measurable_fst).mul (hG.comp measurable_snd)).mul
      ((measurable_const.mul hs_meas).pow_const k |>.div_const _)
  have hbound : ∀ k p, ‖F k p‖ ≤ |Obs p.1| * |Obs p.2| * ((γ * B) ^ k / k.factorial) := by
    intro k p
    rw [Real.norm_eq_abs]
    show |Obs p.1 * Obs p.2 * ((γ * s p) ^ k / k.factorial)| ≤ _
    rw [abs_mul, abs_mul, abs_div, abs_pow, abs_mul, abs_of_nonneg hγ, Nat.abs_cast]
    have h2 : (γ * |s p|) ^ k / k.factorial ≤ (γ * B) ^ k / k.factorial :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hγ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hs_bd p) hγ) k) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hlim : ∀ p, HasSum (fun k => F k p) (Obs p.1 * Obs p.2 * Real.exp (γ * s p)) := by
    intro p
    have h := NormedSpace.expSeries_div_hasSum_exp (γ * s p)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_left (Obs p.1 * Obs p.2)
  have hbint : Integrable (fun p : X × X =>
      ∑' k, |Obs p.1| * |Obs p.2| * ((γ * B) ^ k / k.factorial)) (ν.prod ν) := by
    simp_rw [tsum_mul_left]
    exact (hGi.abs.mul_prod hGi.abs).mul_const _
  have hsum : HasSum (fun k => ∫ p, F k p ∂(ν.prod ν))
      (∫ p, Obs p.1 * Obs p.2 * Real.exp (γ * s p) ∂(ν.prod ν)) :=
    hasSum_integral_of_dominated_convergence
      (fun k p => |Obs p.1| * |Obs p.2| * ((γ * B) ^ k / k.factorial))
      (fun k => (hF_meas k).aestronglyMeasurable)
      (fun k => Filter.Eventually.of_forall fun p => hbound k p)
      (Filter.Eventually.of_forall fun _ =>
        (Real.summable_pow_div_factorial (γ * B)).mul_left _)
      hbint
      (Filter.Eventually.of_forall hlim)
  refine hsum.nonneg fun k => ?_
  have hexp : ∀ p, F k p = (γ ^ k / k.factorial) * ∑ f : Fin k → ι,
      (Obs p.1 * ∏ j, u (f j) p.1) * (Obs p.2 * ∏ j, u (f j) p.2) := by
    intro p
    have hpow : s p ^ k = ∑ f : Fin k → ι, (∏ j, u (f j) p.1) * ∏ j, u (f j) p.2 :=
      sum_mul_pow_eq (fun i => u i p.1) (fun i => u i p.2) k
    show Obs p.1 * Obs p.2 * ((γ * s p) ^ k / k.factorial) = _
    rw [mul_pow, hpow]
    simp only [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => ?_
    ring
  have hint : ∀ f : Fin k → ι, Integrable
      (fun p : X × X => (Obs p.1 * ∏ j, u (f j) p.1) * (Obs p.2 * ∏ j, u (f j) p.2)) (ν.prod ν) := by
    intro f
    have hφ : Integrable (fun x => Obs x * ∏ j, u (f j) x) ν := by
      refine Integrable.mono' (hGi.abs.const_mul (M ^ k))
        (hG.mul (Finset.measurable_prod _ fun j _ => hu (f j))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, mul_comm |Obs x|]
      have hprod : ∏ j, |u (f j) x| ≤ M ^ k :=
        calc ∏ j, |u (f j) x| ≤ ∏ _j : Fin k, M :=
              Finset.prod_le_prod (fun j _ => abs_nonneg _) fun j _ => hM (f j) x
          _ = M ^ k := by simp
      exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
    exact hφ.mul_prod hφ
  show 0 ≤ ∫ p, F k p ∂(ν.prod ν)
  simp_rw [hexp]
  rw [integral_const_mul, integral_finsetSum _ fun f _ => hint f]
  refine mul_nonneg (div_nonneg (pow_nonneg hγ k) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun f _ => ?_)
  rw [integral_prod_mul (fun x => Obs x * ∏ j, u (f j) x) (fun y => Obs y * ∏ j, u (f j) y)]
  exact mul_self_nonneg _

/-- Matrix form, integrable weight: as `integral_exp_frob_nonneg`. -/
theorem integral_exp_frob_nonneg_of_integrable {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {κ : Type*} (s : Finset κ) (V : κ → X → SU2)
    (hV : ∀ p, Measurable (V p)) {γ : ℝ} (hγ : 0 ≤ γ) (Obs : X → ℝ) (hG : Measurable Obs)
    (hGi : Integrable Obs ν) :
    0 ≤ ∫ q, Obs q.1 * Obs q.2 *
      Real.exp (γ * ∑ p ∈ s, frob (V p q.1 : Matrix (Fin d) (Fin d) ℂ) (V p q.2)) ∂(ν.prod ν) := by
  let u : (s × Fin d × Fin d × Bool) → X → ℝ := fun i x => coord i.2 (V i.1 x)
  have hsum : ∀ a b : X, ∑ p ∈ s, frob (V p a : Matrix (Fin d) (Fin d) ℂ) (V p b) =
      ∑ i, u i a * u i b := by
    intro a b
    rw [← Finset.sum_coe_sort s, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [frob_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_bool]
    rfl
  have key := integral_exp_inner_nonneg_of_integrable ν u
    (fun i => (continuous_coord i.2).measurable.comp (hV i.1)) (M := 1)
    (fun i x => abs_coord_le _ _) hγ Obs hG hGi
  simp_rw [hsum]
  exact key

variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

theorem integrable_qIntegrand_of_integrable {β : ℝ} (hβ : 0 ≤ β) (f : SConfig S → ℝ)
    (hf : Measurable f) (hfi : Integrable f ((YangMillsMassGap.R5.sHaarG G (S := S)))) :
    Integrable (qIntegrand (S := S) β f)
      ((((YangMillsMassGap.R5.sHaarG G (S := S))).prod sHaar).prod (((YangMillsMassGap.R5.tHaarG G (S := S))).prod tHaar)) := by
  have hmeas : Measurable (qIntegrand (S := S) β f) := by
    unfold qIntegrand
    refine ((hf.comp measurable_fst.fst).mul (hf.comp measurable_fst.snd)).mul ?_
    exact (Real.continuous_exp.comp
      (((continuous_const.mul (continuous_sAction.comp continuous_fst.fst)).add
        (continuous_const.mul (continuous_sAction.comp continuous_fst.snd))).add
          (continuous_const.mul continuous_tAction_joint))).measurable
  refine Integrable.mono' ((hfi.abs.mul_prod hfi.abs).mul_prod
      (integrable_const (1 : ℝ) (μ := ((YangMillsMassGap.R5.tHaarG G (S := S))).prod tHaar)))
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  have he : Real.exp (-(β / 2) * sAction q.1.1 + -(β / 2) * sAction q.1.2 +
      -β * tAction q.1.1 q.1.2 (tdouble q.2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by
      nlinarith [sAction_nonneg q.1.1, sAction_nonneg q.1.2,
        tAction_nonneg q.1.1 q.1.2 (tdouble q.2)])
  unfold qIntegrand
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem doubled_form_nonneg_of_integrable {β : ℝ} (hβ : 0 ≤ β) (f : SConfig S → ℝ)
    (hf : Measurable f) (hfi : Integrable f ((YangMillsMassGap.R5.sHaarG G (S := S)))) :
    0 ≤ ∫ z, gWeight β f z.1 * gWeight β f z.2 * Real.exp (β / (d : ℝ) * ∑ e : SLink S,
          frob (slX e z.1.1 z.1.2 : Matrix (Fin d) (Fin d) ℂ) (slX e z.2.1 z.2.2))
          ∂((((YangMillsMassGap.R5.sHaarG G (S := S))).prod tHaar).prod (((YangMillsMassGap.R5.sHaarG G (S := S))).prod tHaar)) := by
  have hGm : Measurable (gWeight (S := S) β f) := by
    show Measurable fun p : SConfig S × TConfig S => f p.1 * Real.exp (-(β / 2) * sAction p.1)
    exact (hf.comp measurable_fst).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_sAction.comp continuous_fst))).measurable
  have hGi : Integrable (gWeight (S := S) β f) (((YangMillsMassGap.R5.sHaarG G (S := S))).prod tHaar) := by
    refine Integrable.mono' (hfi.abs.mul_prod (integrable_const (1 : ℝ) (μ := (YangMillsMassGap.R5.tHaarG G (S := S)))))
      hGm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    have he : Real.exp (-(β / 2) * sAction p.1) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sAction_nonneg p.1])
    unfold gWeight
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have hX : ∀ e : SLink S, Measurable fun p : SConfig S × TConfig S => slX e p.1 p.2 := by
    intro e
    have h : Continuous fun p : SConfig S × TConfig S => slX e p.1 p.2 := by
      unfold slX
      fun_prop
    exact h.measurable
  have key := integral_exp_frob_nonneg_of_integrable (((YangMillsMassGap.R5.sHaarG G (S := S))).prod tHaar) Finset.univ
    (fun e p => slX e p.1 p.2) hX (div_nonneg hβ (Nat.cast_nonneg d)) (gWeight β f) hGm hGi
  exact key

/-- **Positivity of the transfer kernel on integrable functions.** -/
theorem kernel_form_nonneg_of_integrable {β : ℝ} (hβ : 0 ≤ β) (f : SConfig S → ℝ)
    (hf : Measurable f) (hfi : Integrable f ((YangMillsMassGap.R5.sHaarG G (S := S)))) :
    0 ≤ ∫ p, f p.1 * kernel β p.1 p.2 * f p.2 ∂(((YangMillsMassGap.R5.sHaarG G (S := S))).prod sHaar) := by
  rw [kernel_form_eq f (integrable_qIntegrand_of_integrable hβ f hf hfi)]
  exact mul_nonneg (Real.exp_pos _).le (doubled_form_nonneg_of_integrable hβ f hf hfi)

/-! ## The transfer operator on `L²` -/

theorem continuous_tAction_full :
    Continuous fun q : (SConfig S × SConfig S) × TConfig S => tAction q.1.1 q.1.2 q.2 := by
  unfold tAction
  refine continuous_finsetSum _ fun e _ => ?_
  have h : Continuous fun q : (SConfig S × SConfig S) × TConfig S =>
      q.2 e.1 * q.1.2 e * (q.2 (sshift e.1 e.2))⁻¹ * (q.1.1 e)⁻¹ := by
    fun_prop
  exact continuous_const.sub ((continuous_reTr.comp h).div_const (d : ℝ))

/-- The transfer kernel is jointly measurable. -/
theorem measurable_kernel (β : ℝ) :
    Measurable fun p : SConfig S × SConfig S => kernel β p.1 p.2 := by
  have hT : Continuous fun q : (SConfig S × SConfig S) × TConfig S =>
      Real.exp (-β * tAction q.1.1 q.1.2 q.2) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_tAction_full)
  have hI : StronglyMeasurable fun p : SConfig S × SConfig S =>
      ∫ W, Real.exp (-β * tAction p.1 p.2 W) ∂((YangMillsMassGap.R5.tHaarG G (S := S))) :=
    hT.stronglyMeasurable.integral_prod_right'
  have h1 : Continuous fun p : SConfig S × SConfig S => Real.exp (-(β / 2) * sAction p.1) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_sAction.comp continuous_fst))
  have h2 : Continuous fun p : SConfig S × SConfig S => Real.exp (-(β / 2) * sAction p.2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_sAction.comp continuous_snd))
  show Measurable fun p : SConfig S × SConfig S => Real.exp (-(β / 2) * sAction p.1) *
    Real.exp (-(β / 2) * sAction p.2) * ∫ W, Real.exp (-β * tAction p.1 p.2 W) ∂((YangMillsMassGap.R5.tHaarG G (S := S)))
  exact (h1.measurable.mul h2.measurable).mul hI.measurable

theorem abs_kernel_le {β : ℝ} (hβ : 0 ≤ β) (V V' : SConfig S) : |kernel β V V'| ≤ 1 :=
  abs_le.2 ⟨by linarith [kernel_pos hβ V V'], kernel_le_one hβ V V'⟩

/-- On a probability space, `∫ |f| ≤ ‖f‖₂`. -/
theorem integral_norm_le_norm (f : SliceHilbert S) : ∫ V, ‖f V‖ ∂((YangMillsMassGap.R5.sHaarG G (S := S))) ≤ ‖f‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f),
    ← eLpNorm_one_eq_lintegral_enorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two (Lp.aestronglyMeasurable f))

theorem integrable_slice (f : SliceHilbert S) : Integrable (fun V => f V) ((YangMillsMassGap.R5.sHaarG G (S := S))) :=
  (Lp.memLp f).integrable one_le_two

variable (G) in
/-- `(T f)(V) = ∫ K_β(V, V') f(V') dV'`, as a function. -/
def applyFunG (β : ℝ) (f : SliceHilbert S) (V : SConfig S) : ℂ :=
  ∫ V', (kernel β V V' : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))

local notation "applyFun" => applyFunG G

theorem integrable_kernel_mul {β : ℝ} (hβ : 0 ≤ β) (V : SConfig S) (f : SliceHilbert S) :
    Integrable (fun V' => (kernel β V V' : ℂ) * f V') ((YangMillsMassGap.R5.sHaarG G (S := S))) := by
  have hK : Measurable fun V' : SConfig S => kernel β V V' := by
    have h := (measurable_kernel (S := S) β).comp
      (measurable_prodMk_left : Measurable (Prod.mk V : SConfig S → SConfig S × SConfig S))
    exact h
  have hm : AEStronglyMeasurable (fun V' => (kernel β V V' : ℂ) * f V') ((YangMillsMassGap.R5.sHaarG G (S := S))) :=
    ((Complex.measurable_ofReal.comp hK).stronglyMeasurable.mul
      (Lp.stronglyMeasurable f)).aestronglyMeasurable
  refine Integrable.mono' (integrable_slice f).norm hm (Filter.Eventually.of_forall fun V' => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_kernel_le hβ V V')

theorem stronglyMeasurable_applyFun (β : ℝ) (f : SliceHilbert S) :
    StronglyMeasurable ((applyFunG G (S := S)) β f) := by
  have hF : StronglyMeasurable fun p : SConfig S × SConfig S => (kernel β p.1 p.2 : ℂ) * f p.2 :=
    (Complex.measurable_ofReal.comp (measurable_kernel β)).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)
  exact hF.integral_prod_right'

theorem norm_applyFun_le {β : ℝ} (hβ : 0 ≤ β) (f : SliceHilbert S) (V : SConfig S) :
    ‖applyFun β f V‖ ≤ ‖f‖ := by
  show ‖∫ V', (kernel β V V' : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))‖ ≤ ‖f‖
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_kernel_mul hβ V f).norm (integrable_slice f).norm fun V' => ?_).trans
      (integral_norm_le_norm f))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_kernel_le hβ V V')

theorem memLp_applyFun {β : ℝ} (hβ : 0 ≤ β) (f : SliceHilbert S) :
    MemLp (applyFun β f) 2 ((YangMillsMassGap.R5.sHaarG G (S := S))) :=
  MemLp.of_bound (stronglyMeasurable_applyFun β f).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall (norm_applyFun_le hβ f))

theorem applyFun_add {β : ℝ} (hβ : 0 ≤ β) (f g : SliceHilbert S) :
    applyFun β (f + g) = applyFun β f + applyFun β g := by
  funext V
  show ∫ V', (kernel β V V' : ℂ) * (f + g) V' ∂((YangMillsMassGap.R5.sHaarG G (S := S))) =
    (∫ V', (kernel β V V' : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))) +
      ∫ V', (kernel β V V' : ℂ) * g V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
  rw [← integral_add (integrable_kernel_mul hβ V f) (integrable_kernel_mul hβ V g)]
  refine integral_congr_ae ((Lp.coeFn_add f g).mono fun V' h => ?_)
  dsimp only
  rw [h, Pi.add_apply, mul_add]

theorem applyFun_smul (β : ℝ) (c : ℂ) (f : SliceHilbert S) :
    applyFun β (c • f) = c • applyFun β f := by
  funext V
  show ∫ V', (kernel β V V' : ℂ) * (c • f) V' ∂((YangMillsMassGap.R5.sHaarG G (S := S))) =
    c • ∫ V', (kernel β V V' : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
  rw [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ((Lp.coeFn_smul c f).mono fun V' h => ?_)
  dsimp only
  rw [h, Pi.smul_apply, smul_eq_mul]
  ring

/-- The transfer operator as a linear map on `L²(sHaar)`. -/
def transferLin {β : ℝ} (hβ : 0 ≤ β) : SliceHilbert S →ₗ[ℂ] SliceHilbert S where
  toFun f := (memLp_applyFun hβ f).toLp (applyFun β f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun V => by rw [applyFun_add hβ f g])
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun V => by rw [applyFun_smul β c f])

variable (G) in
/-- **The transfer operator** `T : L²(sHaar) →L[ℂ] L²(sHaar)`, with `‖T‖ ≤ 1`. -/
def transferOpG {β : ℝ} (hβ : 0 ≤ β) : SliceHilbert S →L[ℂ] SliceHilbert S :=
  (transferLin hβ).mkContinuous 1 fun f => by
    show ‖(memLp_applyFun hβ f).toLp (applyFun β f)‖ ≤ 1 * ‖f‖
    have hb : ∀ᵐ V ∂((YangMillsMassGap.R5.sHaarG G (S := S))), ‖(memLp_applyFun hβ f).toLp (applyFun β f) V‖ ≤ ‖f‖ :=
      (memLp_applyFun hβ f).coeFn_toLp.mono fun V hV => by
        rw [hV]
        exact norm_applyFun_le hβ f V
    have h := Lp.norm_le_of_ae_bound (norm_nonneg f) hb
    have hu : measureUnivNNReal ((YangMillsMassGap.R5.sHaarG G (S := S))) = 1 := by simp [measureUnivNNReal]
    rw [hu] at h
    simpa using h

local notation "transferOp" => transferOpG G

/-- **`‖T‖ ≤ 1`.** -/
theorem transferOp_norm_le {β : ℝ} (hβ : 0 ≤ β) : ‖(transferOpG G (S := S)) hβ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem coeFn_transferOp {β : ℝ} (hβ : 0 ≤ β) (f : SliceHilbert S) :
    ⇑(transferOp hβ f) =ᵐ[(YangMillsMassGap.R5.sHaarG G (S := S))] applyFun β f :=
  (memLp_applyFun hβ f).coeFn_toLp

/-! ## Self-adjointness and positivity -/

theorem integrable_dbl {β : ℝ} (hβ : 0 ≤ β) (f g : SliceHilbert S) :
    Integrable (fun p : SConfig S × SConfig S => (kernel β p.1 p.2 : ℂ) * (conj (f p.2) * g p.1))
      (((YangMillsMassGap.R5.sHaarG G (S := S))).prod sHaar) := by
  have hm : AEStronglyMeasurable
      (fun p : SConfig S × SConfig S => (kernel β p.1 p.2 : ℂ) * (conj (f p.2) * g p.1))
      (((YangMillsMassGap.R5.sHaarG G (S := S))).prod sHaar) :=
    ((Complex.measurable_ofReal.comp (measurable_kernel β)).stronglyMeasurable.mul
      ((Complex.continuous_conj.comp_stronglyMeasurable
        ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)).mul
          ((Lp.stronglyMeasurable g).comp_measurable measurable_fst))).aestronglyMeasurable
  refine Integrable.mono' ((integrable_slice g).norm.mul_prod (integrable_slice f).norm) hm
    (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
  calc |kernel β p.1 p.2| * (‖f p.2‖ * ‖g p.1‖) ≤ 1 * (‖f p.2‖ * ‖g p.1‖) :=
        mul_le_mul_of_nonneg_right (abs_kernel_le hβ _ _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖g p.1‖ * ‖f p.2‖ := by ring

/-- `⟪T f, g⟫ = ∫∫ K_β(V, V') conj(f(V')) g(V) dV dV'`. -/
theorem inner_transferOp {β : ℝ} (hβ : 0 ≤ β) (f g : SliceHilbert S) :
    inner ℂ (transferOp hβ f) g =
      ∫ p, (kernel β p.1 p.2 : ℂ) * (conj (f p.2) * g p.1) ∂(((YangMillsMassGap.R5.sHaarG G (S := S))).prod sHaar) := by
  rw [MeasureTheory.L2.inner_def, integral_prod _ (integrable_dbl hβ f g)]
  refine integral_congr_ae ((coeFn_transferOp hβ f).mono fun V hV => ?_)
  dsimp only
  rw [hV, RCLike.inner_apply', applyFunG, ← integral_conj, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
  simp only [map_mul, Complex.conj_ofReal]
  ring

/-- **`T` is symmetric (self-adjoint).** -/
theorem transferOp_isSymmetric {β : ℝ} (hβ : 0 ≤ β) : ((transferOpG G (S := S)) hβ).IsSymmetric := by
  intro f g
  show inner ℂ (transferOp hβ f) g = inner ℂ f (transferOp hβ g)
  rw [inner_transferOp, ← inner_conj_symm, inner_transferOp, ← integral_conj,
    ← integral_prod_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  rw [kernel_symm]
  ring

theorem integrable_quad {β : ℝ} (hβ : 0 ≤ β) (u : SConfig S → ℝ) (hu : Measurable u)
    (hui : Integrable u ((YangMillsMassGap.R5.sHaarG G (S := S)))) :
    Integrable (fun p : SConfig S × SConfig S => u p.1 * kernel β p.1 p.2 * u p.2)
      (((YangMillsMassGap.R5.sHaarG G (S := S))).prod sHaar) := by
  refine Integrable.mono' (hui.abs.mul_prod hui.abs)
    (((hu.comp measurable_fst).mul (measurable_kernel β)).mul
      (hu.comp measurable_snd)).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |u p.1| * |kernel β p.1 p.2| * |u p.2| ≤ |u p.1| * 1 * |u p.2| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_kernel_le hβ _ _) (abs_nonneg _)) (abs_nonneg _)
    _ = |u p.1| * |u p.2| := by ring

/-- `Re ⟪T f, f⟫ = Q(Re f) + Q(Im f) ≥ 0`. -/
theorem re_inner_transferOp_nonneg {β : ℝ} (hβ : 0 ≤ β) (f : SliceHilbert S) :
    0 ≤ RCLike.re (inner ℂ (transferOp hβ f) f) := by
  set u : SConfig S → ℝ := fun V => (f V).re with hu_def
  set v : SConfig S → ℝ := fun V => (f V).im with hv_def
  have hum : Measurable u := Complex.measurable_re.comp (Lp.stronglyMeasurable f).measurable
  have hvm : Measurable v := Complex.measurable_im.comp (Lp.stronglyMeasurable f).measurable
  have hui : Integrable u ((YangMillsMassGap.R5.sHaarG G (S := S))) := (integrable_slice f).re
  have hvi : Integrable v ((YangMillsMassGap.R5.sHaarG G (S := S))) := (integrable_slice f).im
  rw [inner_transferOp, ← integral_re (integrable_dbl hβ f f)]
  have hpt : ∀ p : SConfig S × SConfig S,
      RCLike.re ((kernel β p.1 p.2 : ℂ) * (conj (f p.2) * f p.1)) =
        u p.1 * kernel β p.1 p.2 * u p.2 + v p.1 * kernel β p.1 p.2 * v p.2 := by
    intro p
    simp only [hu_def, hv_def, RCLike.re_to_complex, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (integrable_quad hβ u hum hui) (integrable_quad hβ v hvm hvi)]
  exact add_nonneg (kernel_form_nonneg_of_integrable hβ u hum hui)
    (kernel_form_nonneg_of_integrable hβ v hvm hvi)

/-- **The transfer operator is positive**: `T` is symmetric and `Re ⟪T f, f⟫ ≥ 0` for every
`f ∈ L²(sHaar)` (Mathlib's `ContinuousLinearMap.IsPositive`). -/
theorem transferOp_isPositive {β : ℝ} (hβ : 0 ≤ β) : ((transferOpG G (S := S)) hβ).IsPositive :=
  ⟨transferOp_isSymmetric hβ, fun f => by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    exact re_inner_transferOp_nonneg hβ f⟩

end YangMillsMassGap.R5
