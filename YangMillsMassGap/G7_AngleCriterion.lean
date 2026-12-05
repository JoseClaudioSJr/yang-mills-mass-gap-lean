import Mathlib
import YangMillsMassGap.BlockDrift

/-!
# G7 — Angle criterion for heat-bath dynamics (algebraic core)

This file formalizes the **summation step** of the strong-coupling argument developed in the
Frente C/E reports C23–C26 (`β ≤ 0.161` for SU(2), d = 4, uniform in the volume).

Setting. `Q i = I − P i` are the complements of the single-link conditional expectations of a
Gibbs measure, viewed in `L²`. The heat-bath generator is `L f = ∑ᵢ (P i f − f)`.

* `angle_sum` (pure algebra in a real inner-product space): if the vectors `x i` satisfy the
  pairwise lower bounds `⟨x i, x j⟩ ≥ −(c i j / 2)(‖x i‖² + ‖x j‖²)` for `i ≠ j`, with a symmetric
  coefficient matrix whose off-diagonal row sums are `≤ S`, then
  `(1 − S) ∑ᵢ ‖x i‖² ≤ ‖∑ᵢ x i‖²`.

* `generator_sq_ge`: applied to `x i = f − P i f` and combined with the block Dirichlet identity
  (`Block.dirichlet_identity`), this gives the quadratic-form inequality
  `(1 − S) · (−⟨f, L f⟩) ≤ ‖L f‖²`, i.e. `H² ≥ (1 − S) H` for `H = −L`.

What is **not** formalized here (see the reports): the two-subspace lemma giving the pairwise
bound with `c i j` = cosine of the Friedrichs angle (= maximal conditional correlation of the two
links), the Birkhoff / perturbative bounds `c ≤ tanh β`, `c ≤ B(β)`, and the spectral step
`H² ≥ γ H ⇒ spec H ⊆ {0} ∪ [γ, ∞)`. Pairs of links that share no plaquette are conditionally
independent, so `P i` and `P j` commute and `⟨Q i f, Q j f⟩ ≥ 0` (take `c i j = 0`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.Angle

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Off-diagonal part of a coefficient matrix. -/
def offd {ι : Type*} [DecidableEq ι] (c : ι → ι → ℝ) (i j : ι) : ℝ :=
  if i = j then 0 else c i j

theorem offd_symm {ι : Type*} [DecidableEq ι] {c : ι → ι → ℝ}
    (hsymm : ∀ i j, c i j = c j i) (i j : ι) : offd c i j = offd c j i := by
  unfold offd
  by_cases h : i = j
  · subst h
    rfl
  · rw [if_neg h, if_neg (Ne.symm h), hsymm]

/-- **Angle summation.** Pairwise lower bounds on inner products, with a symmetric coefficient
matrix of off-diagonal row sums `≤ S`, give `(1 − S) ∑ ‖x i‖² ≤ ‖∑ x i‖²`. -/
theorem angle_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → E) (c : ι → ι → ℝ)
    (S : ℝ)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      -(c i j / 2) * (‖x i‖ ^ 2 + ‖x j‖ ^ 2) ≤ inner ℝ (x i) (x j))
    (hsymm : ∀ i j, c i j = c j i)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, offd c i j ≤ S) :
    (1 - S) * ∑ i ∈ s, ‖x i‖ ^ 2 ≤ ‖∑ i ∈ s, x i‖ ^ 2 := by
  -- pointwise lower bound for every ordered pair (diagonal included)
  have hpt : ∀ i ∈ s, ∀ j ∈ s,
      (if i = j then ‖x i‖ ^ 2 else 0) - offd c i j / 2 * ‖x i‖ ^ 2
        - offd c i j / 2 * ‖x j‖ ^ 2 ≤ inner ℝ (x i) (x j) := by
    intro i hi j hj
    by_cases h : i = j
    · subst h
      simp [offd, real_inner_self_eq_norm_sq]
    · have hp := hpair i hi j hj h
      have hr : -(c i j / 2) * (‖x i‖ ^ 2 + ‖x j‖ ^ 2)
          = 0 - c i j / 2 * ‖x i‖ ^ 2 - c i j / 2 * ‖x j‖ ^ 2 := by ring
      simp only [offd, if_neg h]
      linarith
  -- expansion of the squared norm of the sum
  have hexp : ‖∑ i ∈ s, x i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, inner ℝ (x i) (x j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
  have hlow : ∑ i ∈ s, ∑ j ∈ s,
      ((if i = j then ‖x i‖ ^ 2 else 0) - offd c i j / 2 * ‖x i‖ ^ 2
        - offd c i j / 2 * ‖x j‖ ^ 2) ≤ ‖∑ i ∈ s, x i‖ ^ 2 := by
    rw [hexp]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
  -- evaluation of the lower bound
  have hA : ∑ i ∈ s, ∑ j ∈ s, (if i = j then ‖x i‖ ^ 2 else (0 : ℝ))
      = ∑ i ∈ s, ‖x i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [hi]
  have hB : ∑ i ∈ s, ∑ j ∈ s, offd c i j / 2 * ‖x i‖ ^ 2
      = ∑ i ∈ s, (∑ j ∈ s, offd c i j) / 2 * ‖x i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_mul]
  have hC : ∑ i ∈ s, ∑ j ∈ s, offd c i j / 2 * ‖x j‖ ^ 2
      = ∑ i ∈ s, (∑ j ∈ s, offd c i j) / 2 * ‖x i‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [offd_symm hsymm i j]
  have hsplit : ∑ i ∈ s, ∑ j ∈ s,
      ((if i = j then ‖x i‖ ^ 2 else 0) - offd c i j / 2 * ‖x i‖ ^ 2
        - offd c i j / 2 * ‖x j‖ ^ 2)
      = ∑ i ∈ s, ‖x i‖ ^ 2 - ∑ i ∈ s, (∑ j ∈ s, offd c i j) * ‖x i‖ ^ 2 := by
    simp only [Finset.sum_sub_distrib]
    rw [hA, hB, hC]
    have hhalf : ∑ i ∈ s, (∑ j ∈ s, offd c i j) * ‖x i‖ ^ 2
        = ∑ i ∈ s, (∑ j ∈ s, offd c i j) / 2 * ‖x i‖ ^ 2
          + ∑ i ∈ s, (∑ j ∈ s, offd c i j) / 2 * ‖x i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hhalf]
    ring
  have hrowsum : ∑ i ∈ s, (∑ j ∈ s, offd c i j) * ‖x i‖ ^ 2
      ≤ S * ∑ i ∈ s, ‖x i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
  rw [hsplit] at hlow
  have hmul : (1 - S) * ∑ i ∈ s, ‖x i‖ ^ 2
      = ∑ i ∈ s, ‖x i‖ ^ 2 - S * ∑ i ∈ s, ‖x i‖ ^ 2 := by ring
  rw [hmul]
  linarith

/-- **Quadratic-form inequality `H² ≥ (1 − S) H` for the heat-bath generator.**
For orthogonal projections `P i` (e.g. single-link conditional expectations in `L²`) and the
generator `L f = ∑ᵢ (P i f − f)`, pairwise angle bounds on `f − P i f` give
`(1 − S) · (−⟨f, L f⟩) ≤ ‖L f‖²`. -/
theorem generator_sq_ge {ι : Type*} [DecidableEq ι] (s : Finset ι) (P : ι → E →L[ℝ] E)
    (hidem : ∀ i, (P i).comp (P i) = P i)
    (hsym : ∀ i u v, inner ℝ (P i u) v = inner ℝ u (P i v))
    (c : ι → ι → ℝ) (S : ℝ) (f : E)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      -(c i j / 2) * (‖f - P i f‖ ^ 2 + ‖f - P j f‖ ^ 2)
        ≤ inner ℝ (f - P i f) (f - P j f))
    (hsymm : ∀ i j, c i j = c j i)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, offd c i j ≤ S) :
    (1 - S) * (-inner ℝ f (∑ i ∈ s, (P i f - f))) ≤ ‖∑ i ∈ s, (P i f - f)‖ ^ 2 := by
  rw [Block.dirichlet_identity s P hidem hsym f]
  have hneg : ∑ i ∈ s, (P i f - f) = -∑ i ∈ s, (f - P i f) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_sub]
  rw [hneg, norm_neg]
  exact angle_sum s (fun i => f - P i f) c S hpair hsymm hrow

end YangMillsMassGap.Angle
