import Mathlib

/-!
# Summable RG losses keep a correlation ratio positive

`ρ k = C_k(r₂) / C_k(r₁)` is a ratio of correlations at two physical distances
after `k` RG steps. If each step loses at most a factor `1 − x k`,

  `ρ (k+1) ≥ ρ k · (1 − x k)`,  `0 ≤ x k ≤ 1/2`,  `∑ x k < ∞`,

then `ρ n ≥ ρ 0 · e^{-2 ∑ x k} > 0` for every `n`. With asymptotic freedom
`g_k² ≍ 1/k`, losses `x k = C g_k⁴ ≍ 1/k²` are summable while losses
`C g_k² ≍ 1/k` are not: the first-order effects in numerator and denominator
must cancel. Showing that the RG satisfies this recurrence, with that
cancellation, is the analytic input; this file only certifies the consequence.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.RG

/-- `e^{-2x} ≤ 1 − x` for `0 ≤ x ≤ 1/2`. -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have hx1 : 0 < 1 - x := by linarith
  have hy : x / (1 - x) ≤ 2 * x := by
    rw [div_le_iff₀ hx1]
    nlinarith
  have hE : x / (1 - x) + 1 ≤ Real.exp (2 * x) :=
    (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 hy)
  have he : x / (1 - x) + 1 = (1 - x)⁻¹ := by
    rw [div_add_one hx1.ne', inv_eq_one_div]
    congr 1
    ring
  rw [he] at hE
  rw [Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos _) hx1).2 hE

/-- **Summable losses keep the ratio bounded below.** -/
theorem ratio_lower_bound (ρ x : ℕ → ℝ) (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∀ k, x k ≤ 1 / 2)
    (hsum : Summable x) (hρ0 : 0 < ρ 0) (hrec : ∀ k, ρ k * (1 - x k) ≤ ρ (k + 1)) :
    ∀ n, ρ 0 * Real.exp (-(2 * ∑' k, x k)) ≤ ρ n := by
  have key : ∀ n, ρ 0 * Real.exp (-(2 * ∑ k ∈ Finset.range n, x k)) ≤ ρ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, neg_add, Real.exp_add, ← mul_assoc]
      have hpos : 0 ≤ ρ n := le_trans (mul_nonneg hρ0.le (Real.exp_pos _).le) ih
      calc ρ 0 * Real.exp (-(2 * ∑ k ∈ Finset.range n, x k)) * Real.exp (-(2 * x n))
          ≤ ρ n * Real.exp (-(2 * x n)) :=
            mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ ≤ ρ n * (1 - x n) :=
            mul_le_mul_of_nonneg_left (exp_neg_two_mul_le_one_sub (hx0 n) (hx1 n)) hpos
        _ ≤ ρ (n + 1) := hrec n
  intro n
  refine le_trans ?_ (key n)
  apply mul_le_mul_of_nonneg_left _ hρ0.le
  apply Real.exp_le_exp.2
  have := Summable.sum_le_tsum (Finset.range n) (fun k _ => hx0 k) hsum
  linarith

theorem ratio_pos (ρ x : ℕ → ℝ) (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∀ k, x k ≤ 1 / 2)
    (hsum : Summable x) (hρ0 : 0 < ρ 0) (hrec : ∀ k, ρ k * (1 - x k) ≤ ρ (k + 1)) :
    ∀ n, 0 < ρ n := fun n =>
  lt_of_lt_of_le (mul_pos hρ0 (Real.exp_pos _)) (ratio_lower_bound ρ x hx0 hx1 hsum hρ0 hrec n)

end YangMillsMassGap.RG
