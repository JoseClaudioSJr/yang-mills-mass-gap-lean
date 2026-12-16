import YangMillsMassGap.G5C_Boundary

/-!
# G5-C1-E (part 3): the integral form of the positive kernel

Integral version of the C1-D kernel lemma. `ν` is a probability measure on `X`, `u_i : X → ℝ`
(`i` in a finite type) are bounded measurable "feature" functions, `γ ≥ 0`, and `G` is a
bounded measurable real function. Then

  `∫∫ G(x) G(y) exp(γ Σ_i u_i(x) u_i(y)) dν(x) dν(y) ≥ 0`   (`integral_exp_inner_nonneg`).

Proof: `exp(γ s) = Σ_k γ^k s^k / k!` with `s = Σ_i u_i(x) u_i(y)`, and

  `s^k = Σ_{f : Fin k → ι} (Π_j u_{f j}(x)) (Π_j u_{f j}(y))`   (`sum_mul_pow_eq`),

so the `k`-th term integrates to `γ^k/k! · Σ_f (∫ G Π_j u_{f j})² ≥ 0` (`integral_prod_mul`).
The series may be integrated term by term because it is dominated by the constant summable
series `C² (γ B)^k / k!`, `B = |ι| M²` (`hasSum_integral_of_dominated_convergence`).

In the application `X` carries the configurations of one half (with its doubled crossing
variables), `G(x) = F(x) e^{−β S₊(x)}`, and `Σ_i u_i(x) u_i(y) = Σ_p Re tr(X_p(x) X_p(y)ᴴ)`
over the boundary plaquettes.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G5C

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier


/-- `(Σ_i a_i b_i)^k = Σ_{f : Fin k → ι} (Π_j a_{f j}) (Π_j b_{f j})`. -/
theorem sum_mul_pow_eq {ι : Type*} [Fintype ι] (a b : ι → ℝ) (k : ℕ) :
    (∑ i, a i * b i) ^ k = ∑ f : Fin k → ι, (∏ j, a (f j)) * ∏ j, b (f j) := by
  rw [Fintype.sum_pow]
  simp_rw [Finset.prod_mul_distrib]

variable {X : Type*} [MeasurableSpace X]

/-- **Positivity of the exponential inner-product kernel, integrated.** -/
theorem integral_exp_inner_nonneg (ν : Measure X) [IsProbabilityMeasure ν] {ι : Type*}
    [Fintype ι] (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i)) {M : ℝ} (hM : ∀ i x, |u i x| ≤ M)
    {γ : ℝ} (hγ : 0 ≤ γ) (G : X → ℝ) (hG : Measurable G) {C : ℝ} (hC : ∀ x, |G x| ≤ C) :
    0 ≤ ∫ p, G p.1 * G p.2 * Real.exp (γ * ∑ i, u i p.1 * u i p.2) ∂(ν.prod ν) := by
  set s : X × X → ℝ := fun p => ∑ i, u i p.1 * u i p.2 with hs_def
  set B : ℝ := Fintype.card ι * M ^ 2 with hB_def
  have hs_meas : Measurable s := by
    show Measurable fun p : X × X => ∑ i, u i p.1 * u i p.2
    exact Finset.measurable_sum _ fun i _ => ((hu i).comp measurable_fst).mul ((hu i).comp measurable_snd)
  have hs_bd : ∀ p, |s p| ≤ B := by
    intro p
    calc |s p| ≤ ∑ i, |u i p.1 * u i p.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, M ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, sq]
          exact mul_le_mul (hM i p.1) (hM i p.2) (abs_nonneg _) ((abs_nonneg _).trans (hM i p.1))
      _ = B := by simp [hB_def]
  have hB0 : 0 ≤ B := by rw [hB_def]; positivity
  -- the terms of the exponential series
  set F : ℕ → X × X → ℝ := fun k p => G p.1 * G p.2 * ((γ * s p) ^ k / k.factorial) with hF_def
  have hF_meas : ∀ k, Measurable (F k) := fun k => by
    show Measurable fun p : X × X => G p.1 * G p.2 * ((γ * s p) ^ k / k.factorial)
    exact ((hG.comp measurable_fst).mul (hG.comp measurable_snd)).mul
      ((measurable_const.mul hs_meas).pow_const k |>.div_const _)
  have hbound : ∀ k p, ‖F k p‖ ≤ C ^ 2 * ((γ * B) ^ k / k.factorial) := by
    intro k p
    rw [Real.norm_eq_abs]
    show |G p.1 * G p.2 * ((γ * s p) ^ k / k.factorial)| ≤ _
    rw [abs_mul, abs_mul, abs_div, abs_pow, abs_mul, abs_of_nonneg hγ, Nat.abs_cast]
    have h1 : |G p.1| * |G p.2| ≤ C ^ 2 := by
      rw [sq]
      exact mul_le_mul (hC _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hC p.1))
    have h2 : (γ * |s p|) ^ k / k.factorial ≤ (γ * B) ^ k / k.factorial :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hγ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hs_bd p) hγ) k) (Nat.cast_nonneg _)
    exact mul_le_mul h1 h2
      (div_nonneg (pow_nonneg (mul_nonneg hγ (abs_nonneg _)) k) (Nat.cast_nonneg _)) (sq_nonneg _)
  have hlim : ∀ p, HasSum (fun k => F k p) (G p.1 * G p.2 * Real.exp (γ * s p)) := by
    intro p
    have h := NormedSpace.expSeries_div_hasSum_exp (γ * s p)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_left (G p.1 * G p.2)
  have hsum : HasSum (fun k => ∫ p, F k p ∂(ν.prod ν))
      (∫ p, G p.1 * G p.2 * Real.exp (γ * s p) ∂(ν.prod ν)) :=
    hasSum_integral_of_dominated_convergence (fun k _ => C ^ 2 * ((γ * B) ^ k / k.factorial))
      (fun k => (hF_meas k).aestronglyMeasurable)
      (fun k => Filter.Eventually.of_forall fun p => hbound k p)
      (Filter.Eventually.of_forall fun _ =>
        (Real.summable_pow_div_factorial (γ * B)).mul_left _)
      (integrable_const _)
      (Filter.Eventually.of_forall hlim)
  refine hsum.nonneg fun k => ?_
  -- each term is a sum of squares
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
    have hp : ∀ x, |G x * ∏ j, u (f j) x| ≤ C * M ^ k := by
      intro x
      rw [abs_mul, Finset.abs_prod]
      have hprod : ∏ j, |u (f j) x| ≤ M ^ k :=
        calc ∏ j, |u (f j) x| ≤ ∏ _j : Fin k, M :=
              Finset.prod_le_prod (fun j _ => abs_nonneg _) fun j _ => hM (f j) x
          _ = M ^ k := by simp
      exact mul_le_mul (hC x) hprod (Finset.prod_nonneg fun j _ => abs_nonneg _)
        ((abs_nonneg _).trans (hC x))
    refine Integrable.of_bound ?_ ((C * M ^ k) ^ 2) (Filter.Eventually.of_forall fun p => ?_)
    · exact (((hG.comp measurable_fst).mul (Finset.measurable_prod _ fun j _ =>
        (hu (f j)).comp measurable_fst)).mul ((hG.comp measurable_snd).mul
          (Finset.measurable_prod _ fun j _ => (hu (f j)).comp measurable_snd))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (hp _) (hp _) (abs_nonneg _) ((abs_nonneg _).trans (hp p.1))
  show 0 ≤ ∫ p, F k p ∂(ν.prod ν)
  simp_rw [hexp]
  rw [integral_const_mul, integral_finsetSum _ fun f _ => hint f]
  refine mul_nonneg (div_nonneg (pow_nonneg hγ k) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun f _ => ?_)
  rw [integral_prod_mul (fun x => G x * ∏ j, u (f j) x) (fun y => G y * ∏ j, u (f j) y)]
  exact mul_self_nonneg _

end YangMillsMassGap.G5C
