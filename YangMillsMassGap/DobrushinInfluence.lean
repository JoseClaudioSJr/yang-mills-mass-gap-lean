import Mathlib

/-!
# Weighted Dobrushin influence ⇒ exponential decay

Finite set of blocks `I` with a distance satisfying the triangle inequality,
and a nonnegative influence matrix `c` with the weighted Dobrushin condition

  `∑_{y} c x y · e^{α d(x,y)} ≤ 1 − ε`   for every block `x`   (`α ≥ 0`, `ε > 0`).

If a nonnegative disagreement profile `δ` (e.g. the Wasserstein distance, on
each block, between two conditional laws coupled block by block) satisfies

  `δ x ≤ ∑_{y} c x y · δ y + b x`,

then `δ x · e^{α d(x,x₀)} ≤ β / ε` whenever `b y · e^{α d(y,x₀)} ≤ β` for all `y`. For
a perturbation localized at `x₀` this is `δ x ≤ (b x₀ / ε) e^{-α d(x,x₀)}`: the
influence of `x₀` decays exponentially at rate `α`, with constants depending
only on `ε`. All constants are independent of the number of blocks.

This is the deterministic core of the Dobrushin comparison theorem. Producing
`c` with the weighted condition uniformly in the volume and the spacing, at a
fixed physical block scale, is the analytic input (and essentially the gap
itself); producing `δ ≤ c δ + b` from a block coupling is the probabilistic
step, not formalized here.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.Dobrushin

open Finset

variable {I : Type*} [Fintype I] [Nonempty I]

/-- **Weighted Dobrushin condition ⇒ weighted bound on the disagreement.** -/
theorem weighted_le_of_influence (d : I → I → ℝ)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (c : I → I → ℝ) (hc : ∀ x y, 0 ≤ c x y) {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (hDob : ∀ x, ∑ y, c x y * Real.exp (α * d x y) ≤ 1 - ε)
    (δ b : I → ℝ) (hδ : ∀ x, 0 ≤ δ x)
    (hrec : ∀ x, δ x ≤ ∑ y, c x y * δ y + b x)
    (x₀ : I) {β : ℝ} (hb : ∀ y, b y * Real.exp (α * d y x₀) ≤ β) :
    ∀ x, δ x * Real.exp (α * d x x₀) ≤ β / ε := by
  obtain ⟨xm, -, hxm⟩ := Finset.exists_max_image univ
    (fun x => δ x * Real.exp (α * d x x₀)) univ_nonempty
  have hM0 : 0 ≤ δ xm * Real.exp (α * d xm x₀) := mul_nonneg (hδ xm) (Real.exp_pos _).le
  have key : ∀ x, δ x * Real.exp (α * d x x₀) ≤
      (1 - ε) * (δ xm * Real.exp (α * d xm x₀)) + β := by
    intro x
    have h1 : δ x * Real.exp (α * d x x₀) ≤
        (∑ y, c x y * δ y) * Real.exp (α * d x x₀) + b x * Real.exp (α * d x x₀) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hrec x) (Real.exp_pos _).le
    have h2 : (∑ y, c x y * δ y) * Real.exp (α * d x x₀) ≤
        ∑ y, c x y * Real.exp (α * d x y) * (δ y * Real.exp (α * d y x₀)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro y _
      have hexp : Real.exp (α * d x x₀) ≤ Real.exp (α * d x y) * Real.exp (α * d y x₀) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left (htri x y x₀) hα
        linarith
      calc c x y * δ y * Real.exp (α * d x x₀)
          ≤ c x y * δ y * (Real.exp (α * d x y) * Real.exp (α * d y x₀)) :=
            mul_le_mul_of_nonneg_left hexp (mul_nonneg (hc x y) (hδ y))
        _ = c x y * Real.exp (α * d x y) * (δ y * Real.exp (α * d y x₀)) := by ring
    have h3 : ∑ y, c x y * Real.exp (α * d x y) * (δ y * Real.exp (α * d y x₀)) ≤
        ∑ y, c x y * Real.exp (α * d x y) * (δ xm * Real.exp (α * d xm x₀)) :=
      Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hxm y (mem_univ y))
          (mul_nonneg (hc x y) (Real.exp_pos _).le)
    have h4 : ∑ y, c x y * Real.exp (α * d x y) * (δ xm * Real.exp (α * d xm x₀)) ≤
        (1 - ε) * (δ xm * Real.exp (α * d xm x₀)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hDob x) hM0
    linarith [hb x]
  have hmax := key xm
  intro x
  refine (hxm x (mem_univ x)).trans ?_
  rw [le_div_iff₀ hε]
  nlinarith

/-- **Exponential decay of a localized influence.** If the perturbation `b` is
supported at `x₀` (and `d x₀ x₀ = 0`), then `δ x ≤ (b x₀ / ε) e^{-α d(x, x₀)}`. -/
theorem decay_of_influence (d : I → I → ℝ)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (hd0 : ∀ x, d x x = 0)
    (c : I → I → ℝ) (hc : ∀ x y, 0 ≤ c x y) {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (hDob : ∀ x, ∑ y, c x y * Real.exp (α * d x y) ≤ 1 - ε)
    (δ b : I → ℝ) (hδ : ∀ x, 0 ≤ δ x)
    (hrec : ∀ x, δ x ≤ ∑ y, c x y * δ y + b x)
    (x₀ : I) (hb0 : ∀ y, y ≠ x₀ → b y = 0) (hbx : 0 ≤ b x₀) :
    ∀ x, δ x ≤ b x₀ / ε * Real.exp (-(α * d x x₀)) := by
  have hb : ∀ y, b y * Real.exp (α * d y x₀) ≤ b x₀ := by
    intro y
    by_cases hy : y = x₀
    · subst hy
      rw [hd0, mul_zero, Real.exp_zero, mul_one]
    · rw [hb0 y hy, zero_mul]
      exact hbx
  intro x
  have h := weighted_le_of_influence d htri c hc hα hε hDob δ b hδ hrec x₀ hb x
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h

end YangMillsMassGap.Dobrushin
