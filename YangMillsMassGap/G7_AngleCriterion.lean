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

/-! ## Two-subspace lemma (pair bound from the angle) -/

/-- **Two-subspace lemma (elementary form).** Let `A`, `B` be symmetric operators and `R` an
orthogonal projection whose range lies in both "ranges" (`A ∘ R = R`, `B ∘ R = R`); in the
application `A = I − P i`, `B = I − P j` and `R` projects onto the functions left invariant by
both complements. If the angle bound `⟨A g, B g⟩ ≥ −c ‖A g‖ ‖B g‖` holds on `ker R`
(`c` = cosine of the Friedrichs angle), then for every `f`
`⟨A f, B f⟩ ≥ −(c/2)(‖A f‖² + ‖B f‖²)`. -/
theorem two_subspace {A B R : E →L[ℝ] E}
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (hB : ∀ u v, inner ℝ (B u) v = inner ℝ u (B v))
    (hR : ∀ u v, inner ℝ (R u) v = inner ℝ u (R v))
    (hRR : ∀ u, R (R u) = R u)
    (hAR : ∀ u, A (R u) = R u) (hBR : ∀ u, B (R u) = R u)
    {c : ℝ} (hc : 0 ≤ c)
    (hang : ∀ g, R g = 0 → -(c * (‖A g‖ * ‖B g‖)) ≤ inner ℝ (A g) (B g))
    (f : E) :
    -(c / 2) * (‖A f‖ ^ 2 + ‖B f‖ ^ 2) ≤ inner ℝ (A f) (B f) := by
  have hRg : R (f - R f) = 0 := by rw [map_sub, hRR, sub_self]
  have hdec : f = R f + (f - R f) := by abel
  have hAf : A f = R f + A (f - R f) := by
    calc A f = A (R f + (f - R f)) := by rw [← hdec]
      _ = R f + A (f - R f) := by rw [map_add, hAR]
  have hBf : B f = R f + B (f - R f) := by
    calc B f = B (R f + (f - R f)) := by rw [← hdec]
      _ = R f + B (f - R f) := by rw [map_add, hBR]
  have o1 : inner ℝ (R f) (A (f - R f)) = 0 := by
    rw [← hA (R f) (f - R f), hAR, hR, hRg, inner_zero_right]
  have o2 : inner ℝ (R f) (B (f - R f)) = 0 := by
    rw [← hB (R f) (f - R f), hBR, hR, hRg, inner_zero_right]
  have o1' : inner ℝ (A (f - R f)) (R f) = 0 := by
    rw [real_inner_comm, o1]
  have hAn : ‖A f‖ ^ 2 = ‖R f‖ ^ 2 + ‖A (f - R f)‖ ^ 2 := by
    rw [hAf, norm_add_sq_real, o1]
    ring
  have hBn : ‖B f‖ ^ 2 = ‖R f‖ ^ 2 + ‖B (f - R f)‖ ^ 2 := by
    rw [hBf, norm_add_sq_real, o2]
    ring
  have hin : inner ℝ (A f) (B f)
      = ‖R f‖ ^ 2 + inner ℝ (A (f - R f)) (B (f - R f)) := by
    rw [hAf, hBf, inner_add_left, inner_add_right, inner_add_right, o2, o1',
      real_inner_self_eq_norm_sq]
    ring
  have hg := hang (f - R f) hRg
  rw [hin, hAn, hBn]
  nlinarith [hg, mul_nonneg hc (sq_nonneg (‖A (f - R f)‖ - ‖B (f - R f)‖)),
    sq_nonneg ‖R f‖, mul_nonneg hc (sq_nonneg ‖R f‖)]

/-- **Heat-bath quadratic gap from pairwise angles.** Combines `two_subspace` (with
`A = I − P i`, `B = I − P j` and a projection `R i j` onto functions invariant under both
complements) and `generator_sq_ge`: angle constants `c i j ≥ 0`, symmetric, with off-diagonal
row sums `≤ S`, give `(1 − S) · (−⟨f, L f⟩) ≤ ‖L f‖²`. -/
theorem generator_sq_ge_of_angles {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → E →L[ℝ] E)
    (hidem : ∀ i, (P i).comp (P i) = P i)
    (hsym : ∀ i u v, inner ℝ (P i u) v = inner ℝ u (P i v))
    (R : ι → ι → E →L[ℝ] E)
    (hRsym : ∀ i j u v, inner ℝ (R i j u) v = inner ℝ u (R i j v))
    (hRR : ∀ i j u, R i j (R i j u) = R i j u)
    (hPRi : ∀ i j u, P i (R i j u) = 0) (hPRj : ∀ i j u, P j (R i j u) = 0)
    (c : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ c i j)
    (hang : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ g, R i j g = 0 →
      -(c i j * (‖g - P i g‖ * ‖g - P j g‖)) ≤ inner ℝ (g - P i g) (g - P j g))
    (hsymm : ∀ i j, c i j = c j i) (S : ℝ)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, offd c i j ≤ S) (f : E) :
    (1 - S) * (-inner ℝ f (∑ i ∈ s, (P i f - f))) ≤ ‖∑ i ∈ s, (P i f - f)‖ ^ 2 := by
  refine generator_sq_ge s P hidem hsym c S f ?_ hsymm hrow
  intro i hi j hj hij
  have hsA : ∀ k u v, inner ℝ ((ContinuousLinearMap.id ℝ E - P k) u) v
      = inner ℝ u ((ContinuousLinearMap.id ℝ E - P k) v) := by
    intro k u v
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, hsym]
  have key := two_subspace (A := ContinuousLinearMap.id ℝ E - P i)
    (B := ContinuousLinearMap.id ℝ E - P j) (R := R i j)
    (hsA i) (hsA j) (hRsym i j) (hRR i j)
    (fun u => by simp [hPRi]) (fun u => by simp [hPRj]) (hc i j)
    (fun g hg => by simpa using hang i hi j hj hij g hg) f
  simpa using key

end YangMillsMassGap.Angle
