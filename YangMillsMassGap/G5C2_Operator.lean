import YangMillsMassGap.G5C2_Positivity

/-!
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
C1-E part 3 the dominating function becomes `|G(x)| |G(y)| (γB)^k/k!`, integrable on the
product because `G` is integrable.

Not yet: compactness of `T`, the spectral gap `λ₀ > λ₁` in finite volume, the identity
`Z_β = tr T^L` (as an iterated kernel integral). Nothing here concerns the infinite-volume or
continuum limits.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open scoped ComplexConjugate

noncomputable section

namespace YangMillsMassGap.G5C2

/-! ## Kernel positivity for integrable functions -/

/-- **Integrated exponential kernel, integrable weight**: as `integral_exp_inner_nonneg`, with
`G` integrable instead of bounded. -/
theorem integral_exp_inner_nonneg_of_integrable {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {ι : Type*} [Fintype ι] (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    {M : ℝ} (hM : ∀ i x, |u i x| ≤ M) {γ : ℝ} (hγ : 0 ≤ γ) (G : X → ℝ) (hG : Measurable G)
    (hGi : Integrable G ν) :
    0 ≤ ∫ p, G p.1 * G p.2 * Real.exp (γ * ∑ i, u i p.1 * u i p.2) ∂(ν.prod ν) := by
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
  set F : ℕ → X × X → ℝ := fun k p => G p.1 * G p.2 * ((γ * s p) ^ k / k.factorial) with hF_def
  have hF_meas : ∀ k, Measurable (F k) := fun k => by
    show Measurable fun p : X × X => G p.1 * G p.2 * ((γ * s p) ^ k / k.factorial)
    exact ((hG.comp measurable_fst).mul (hG.comp measurable_snd)).mul
      ((measurable_const.mul hs_meas).pow_const k |>.div_const _)
  have hbound : ∀ k p, ‖F k p‖ ≤ |G p.1| * |G p.2| * ((γ * B) ^ k / k.factorial) := by
    intro k p
    rw [Real.norm_eq_abs]
    show |G p.1 * G p.2 * ((γ * s p) ^ k / k.factorial)| ≤ _
    rw [abs_mul, abs_mul, abs_div, abs_pow, abs_mul, abs_of_nonneg hγ, Nat.abs_cast]
    have h2 : (γ * |s p|) ^ k / k.factorial ≤ (γ * B) ^ k / k.factorial :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hγ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hs_bd p) hγ) k) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hlim : ∀ p, HasSum (fun k => F k p) (G p.1 * G p.2 * Real.exp (γ * s p)) := by
    intro p
    have h := NormedSpace.expSeries_div_hasSum_exp (γ * s p)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_left (G p.1 * G p.2)
  have hbint : Integrable (fun p : X × X =>
      ∑' k, |G p.1| * |G p.2| * ((γ * B) ^ k / k.factorial)) (ν.prod ν) := by
    simp_rw [tsum_mul_left]
    exact (hGi.abs.mul_prod hGi.abs).mul_const _
  have hsum : HasSum (fun k => ∫ p, F k p ∂(ν.prod ν))
      (∫ p, G p.1 * G p.2 * Real.exp (γ * s p) ∂(ν.prod ν)) :=
    hasSum_integral_of_dominated_convergence
      (fun k p => |G p.1| * |G p.2| * ((γ * B) ^ k / k.factorial))
      (fun k => (hF_meas k).aestronglyMeasurable)
      (fun k => Filter.Eventually.of_forall fun p => hbound k p)
      (Filter.Eventually.of_forall fun _ =>
        (Real.summable_pow_div_factorial (γ * B)).mul_left _)
      hbint
      (Filter.Eventually.of_forall hlim)
  refine hsum.nonneg fun k => ?_
  have hexp : ∀ p, F k p = (γ ^ k / k.factorial) * ∑ f : Fin k → ι,
      (G p.1 * ∏ j, u (f j) p.1) * (G p.2 * ∏ j, u (f j) p.2) := by
    intro p
    have hpow : s p ^ k = ∑ f : Fin k → ι, (∏ j, u (f j) p.1) * ∏ j, u (f j) p.2 :=
      sum_mul_pow_eq (fun i => u i p.1) (fun i => u i p.2) k
    show G p.1 * G p.2 * ((γ * s p) ^ k / k.factorial) = _
    rw [mul_pow, hpow]
    simp only [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => ?_
    ring
  have hint : ∀ f : Fin k → ι, Integrable
      (fun p : X × X => (G p.1 * ∏ j, u (f j) p.1) * (G p.2 * ∏ j, u (f j) p.2)) (ν.prod ν) := by
    intro f
    have hφ : Integrable (fun x => G x * ∏ j, u (f j) x) ν := by
      refine Integrable.mono' (hGi.abs.const_mul (M ^ k))
        (hG.mul (Finset.measurable_prod _ fun j _ => hu (f j))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, mul_comm |G x|]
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
  rw [integral_prod_mul (fun x => G x * ∏ j, u (f j) x) (fun y => G y * ∏ j, u (f j) y)]
  exact mul_self_nonneg _

/-- Matrix form, integrable weight: as `integral_exp_frob_nonneg`. -/
theorem integral_exp_frob_nonneg_of_integrable {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {κ : Type*} (s : Finset κ) (V : κ → X → SU2)
    (hV : ∀ p, Measurable (V p)) {γ : ℝ} (hγ : 0 ≤ γ) (G : X → ℝ) (hG : Measurable G)
    (hGi : Integrable G ν) :
    0 ≤ ∫ q, G q.1 * G q.2 *
      Real.exp (γ * ∑ p ∈ s, frob (V p q.1 : Matrix (Fin 2) (Fin 2) ℂ) (V p q.2)) ∂(ν.prod ν) := by
  let u : (s × Fin 2 × Fin 2 × Bool) → X → ℝ := fun i x => coord i.2 (V i.1 x)
  have hsum : ∀ a b : X, ∑ p ∈ s, frob (V p a : Matrix (Fin 2) (Fin 2) ℂ) (V p b) =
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
    (fun i x => abs_coord_le _ _) hγ G hG hGi
  simp_rw [hsum]
  exact key

variable {L : ℕ} [NeZero L]

theorem integrable_qIntegrand_of_integrable {β : ℝ} (hβ : 0 ≤ β) (f : SConfig L → ℝ)
    (hf : Measurable f) (hfi : Integrable f (sHaar (L := L))) :
    Integrable (qIntegrand (L := L) β f)
      (((sHaar (L := L)).prod sHaar).prod ((tHaar (L := L)).prod tHaar)) := by
  have hmeas : Measurable (qIntegrand (L := L) β f) := by
    unfold qIntegrand
    refine ((hf.comp measurable_fst.fst).mul (hf.comp measurable_fst.snd)).mul ?_
    exact (Real.continuous_exp.comp
      (((continuous_const.mul (continuous_sAction.comp continuous_fst.fst)).add
        (continuous_const.mul (continuous_sAction.comp continuous_fst.snd))).add
          (continuous_const.mul continuous_tAction_joint))).measurable
  refine Integrable.mono' ((hfi.abs.mul_prod hfi.abs).mul_prod
      (integrable_const (1 : ℝ) (μ := (tHaar (L := L)).prod tHaar)))
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  have he : Real.exp (-(β / 2) * sAction q.1.1 + -(β / 2) * sAction q.1.2 +
      -β * tAction q.1.1 q.1.2 (tdouble q.2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by
      nlinarith [sAction_nonneg q.1.1, sAction_nonneg q.1.2,
        tAction_nonneg q.1.1 q.1.2 (tdouble q.2)])
  unfold qIntegrand
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem doubled_form_nonneg_of_integrable {β : ℝ} (hβ : 0 ≤ β) (f : SConfig L → ℝ)
    (hf : Measurable f) (hfi : Integrable f (sHaar (L := L))) :
    0 ≤ ∫ z, gWeight β f z.1 * gWeight β f z.2 * Real.exp (β / 2 * ∑ e : SLink L,
          frob (slX e z.1.1 z.1.2 : Matrix (Fin 2) (Fin 2) ℂ) (slX e z.2.1 z.2.2))
          ∂(((sHaar (L := L)).prod tHaar).prod ((sHaar (L := L)).prod tHaar)) := by
  have hGm : Measurable (gWeight (L := L) β f) := by
    show Measurable fun p : SConfig L × TConfig L => f p.1 * Real.exp (-(β / 2) * sAction p.1)
    exact (hf.comp measurable_fst).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_sAction.comp continuous_fst))).measurable
  have hGi : Integrable (gWeight (L := L) β f) ((sHaar (L := L)).prod tHaar) := by
    refine Integrable.mono' (hfi.abs.mul_prod (integrable_const (1 : ℝ) (μ := tHaar (L := L))))
      hGm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    have he : Real.exp (-(β / 2) * sAction p.1) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sAction_nonneg p.1])
    unfold gWeight
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have hX : ∀ e : SLink L, Measurable fun p : SConfig L × TConfig L => slX e p.1 p.2 := by
    intro e
    have h : Continuous fun p : SConfig L × TConfig L => slX e p.1 p.2 := by
      unfold slX
      fun_prop
    exact h.measurable
  have key := integral_exp_frob_nonneg_of_integrable ((sHaar (L := L)).prod tHaar) Finset.univ
    (fun e p => slX e p.1 p.2) hX (div_nonneg hβ zero_le_two) (gWeight β f) hGm hGi
  exact key

/-- **Positivity of the transfer kernel on integrable functions.** -/
theorem kernel_form_nonneg_of_integrable {β : ℝ} (hβ : 0 ≤ β) (f : SConfig L → ℝ)
    (hf : Measurable f) (hfi : Integrable f (sHaar (L := L))) :
    0 ≤ ∫ p, f p.1 * kernel β p.1 p.2 * f p.2 ∂((sHaar (L := L)).prod sHaar) := by
  rw [kernel_form_eq f (integrable_qIntegrand_of_integrable hβ f hf hfi)]
  exact mul_nonneg (Real.exp_pos _).le (doubled_form_nonneg_of_integrable hβ f hf hfi)

end YangMillsMassGap.G5C2
