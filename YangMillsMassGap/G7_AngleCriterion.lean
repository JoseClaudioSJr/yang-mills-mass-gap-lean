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

/-! ## Spectral step: `H² ≥ γ H` gives a gap on the closure of the range -/

/-- **Gap on the range.** For a symmetric positive operator `H` with `γ⟨Hu,u⟩ ≤ ‖Hu‖²` for all
`u` (the quadratic-form version of `H² ≥ γ H`) and `γ ≥ 0`, every `f = H g` satisfies
`γ ‖f‖² ≤ ⟨H f, f⟩`. Proof: positivity of `H` at `H g − γ g`. -/
theorem gap_on_range {H : E →L[ℝ] E}
    (hsym : ∀ u v, inner ℝ (H u) v = inner ℝ u (H v))
    (hpos : ∀ u, 0 ≤ inner ℝ (H u) u) {γ : ℝ} (hγ : 0 ≤ γ)
    (hsq : ∀ u, γ * inner ℝ (H u) u ≤ ‖H u‖ ^ 2) (g : E) :
    γ * ‖H g‖ ^ 2 ≤ inner ℝ (H (H g)) (H g) := by
  have h0 := hpos (H g - γ • g)
  have e1 : inner ℝ (H (H g)) g = ‖H g‖ ^ 2 := by
    rw [hsym, real_inner_self_eq_norm_sq]
  have e2 : inner ℝ (H g) (H g) = ‖H g‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hexp : inner ℝ (H (H g - γ • g)) (H g - γ • g)
      = inner ℝ (H (H g)) (H g) - 2 * γ * ‖H g‖ ^ 2 + γ ^ 2 * inner ℝ (H g) g := by
    rw [map_sub, map_smul]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      e1, e2]
    ring
  rw [hexp] at h0
  have hs := hsq g
  have hs' : γ * (γ * inner ℝ (H g) g) ≤ γ * ‖H g‖ ^ 2 := mul_le_mul_of_nonneg_left hs hγ
  nlinarith [h0, hs']

/-- **Gap on the closure of the range** (= `(ker H)ᗮ` for a symmetric bounded `H` on a Hilbert
space): `γ ‖f‖² ≤ ⟨H f, f⟩`. -/
theorem gap_on_closure_range {H : E →L[ℝ] E}
    (hsym : ∀ u v, inner ℝ (H u) v = inner ℝ u (H v))
    (hpos : ∀ u, 0 ≤ inner ℝ (H u) u) {γ : ℝ} (hγ : 0 ≤ γ)
    (hsq : ∀ u, γ * inner ℝ (H u) u ≤ ‖H u‖ ^ 2) {f : E}
    (hf : f ∈ closure (Set.range H)) :
    γ * ‖f‖ ^ 2 ≤ inner ℝ (H f) f := by
  have hclosed : IsClosed {u : E | γ * ‖u‖ ^ 2 ≤ inner ℝ (H u) u} :=
    isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (H.continuous.inner continuous_id)
  have hsub : Set.range H ⊆ {u : E | γ * ‖u‖ ^ 2 ≤ inner ℝ (H u) u} := by
    rintro _ ⟨g, rfl⟩
    exact gap_on_range hsym hpos hγ hsq g
  exact closure_minimal hsub hclosed hf

/-- The heat-bath operator `H = ∑ᵢ (I − P i)` (minus the generator). -/
def heatbathOp {ι : Type*} (s : Finset ι) (P : ι → E →L[ℝ] E) : E →L[ℝ] E :=
  ∑ i ∈ s, (ContinuousLinearMap.id ℝ E - P i)

theorem heatbathOp_apply {ι : Type*} (s : Finset ι) (P : ι → E →L[ℝ] E) (f : E) :
    heatbathOp s P f = ∑ i ∈ s, (f - P i f) := by
  simp [heatbathOp, ContinuousLinearMap.sum_apply]

/-- **Uniform gap of the heat-bath dynamics from pairwise angles.** Under the hypotheses of
`generator_sq_ge_of_angles` and `S ≤ 1`, the heat-bath operator `H = ∑ᵢ (I − P i)` satisfies
`(1 − S) ‖f‖² ≤ ⟨H f, f⟩` on the closure of its range (the orthogonal complement of its kernel).
For SU(2) Wilson in d = 4 the reports give `S = 18 c` with `c ≤ tanh β` (or `c ≤ B(β)`), hence a
gap for `β ≤ 0.161`; those pair bounds are not formalized here. -/
theorem heatbath_gap_of_angles {ι : Type*} [DecidableEq ι] (s : Finset ι)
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
    (hsymm : ∀ i j, c i j = c j i) (S : ℝ) (hS : S ≤ 1)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, offd c i j ≤ S) {f : E}
    (hf : f ∈ closure (Set.range (heatbathOp s P))) :
    (1 - S) * ‖f‖ ^ 2 ≤ inner ℝ (heatbathOp s P f) f := by
  have hH : ∀ u, heatbathOp s P u = -∑ i ∈ s, (P i u - u) := by
    intro u
    rw [heatbathOp_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (neg_sub _ _).symm
  have hin : ∀ u, inner ℝ (heatbathOp s P u) u = -inner ℝ u (∑ i ∈ s, (P i u - u)) := by
    intro u
    rw [hH, inner_neg_left, real_inner_comm]
  have hHsym : ∀ u v, inner ℝ (heatbathOp s P u) v = inner ℝ u (heatbathOp s P v) := by
    intro u v
    rw [heatbathOp_apply, heatbathOp_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sub_left, inner_sub_right, hsym]
  have hpos : ∀ u, 0 ≤ inner ℝ (heatbathOp s P u) u := by
    intro u
    rw [hin]
    exact Block.dirichlet_nonneg s P hidem hsym u
  have hsq : ∀ u, (1 - S) * inner ℝ (heatbathOp s P u) u ≤ ‖heatbathOp s P u‖ ^ 2 := by
    intro u
    rw [hin, hH, norm_neg]
    exact generator_sq_ge_of_angles s P hidem hsym R hRsym hRR hPRi hPRj c hc hang hsymm S
      hrow u
  exact gap_on_closure_range hHsym hpos (by linarith) hsq hf

/-! ## Commuting pairs: angle constant zero -/

/-- For a symmetric idempotent `P`, `⟨x − P x, y⟩ = ⟨x − P x, y − P y⟩`. -/
theorem inner_sub_proj {P : E →L[ℝ] E} (hid : ∀ u, P (P u) = P u)
    (hs : ∀ u v, inner ℝ (P u) v = inner ℝ u (P v)) (x y : E) :
    inner ℝ (x - P x) y = inner ℝ (x - P x) (y - P y) := by
  rw [inner_sub_right (x - P x) y (P y)]
  have h0 : inner ℝ (x - P x) (P y) = 0 := by
    rw [← hs, map_sub, hid, sub_self, inner_zero_left]
  rw [h0, sub_zero]

/-- **Commuting pairs.** If two symmetric idempotents commute (e.g. the conditional expectations
of two links that share no plaquette), then `⟨f − P₁ f, f − P₂ f⟩ = ‖(I − P₂)(I − P₁) f‖² ≥ 0`:
the pair bound of `generator_sq_ge` holds with angle constant `0`. -/
theorem inner_sub_nonneg_of_comm {P₁ P₂ : E →L[ℝ] E}
    (hidem₁ : ∀ u, P₁ (P₁ u) = P₁ u) (hidem₂ : ∀ u, P₂ (P₂ u) = P₂ u)
    (hsym₁ : ∀ u v, inner ℝ (P₁ u) v = inner ℝ u (P₁ v))
    (hsym₂ : ∀ u v, inner ℝ (P₂ u) v = inner ℝ u (P₂ v))
    (hcomm : ∀ u, P₁ (P₂ u) = P₂ (P₁ u)) (f : E) :
    0 ≤ inner ℝ (f - P₁ f) (f - P₂ f) := by
  have hQ : (f - P₂ f) - P₁ (f - P₂ f) = (f - P₁ f) - P₂ (f - P₁ f) := by
    simp only [map_sub, hcomm]
    abel
  calc (0 : ℝ) ≤ ‖(f - P₁ f) - P₂ (f - P₁ f)‖ ^ 2 := sq_nonneg _
    _ = inner ℝ ((f - P₁ f) - P₂ (f - P₁ f)) ((f - P₁ f) - P₂ (f - P₁ f)) :=
        (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ ((f - P₁ f) - P₂ (f - P₁ f)) (f - P₁ f) :=
        (inner_sub_proj hidem₂ hsym₂ (f - P₁ f) (f - P₁ f)).symm
    _ = inner ℝ (f - P₁ f) ((f - P₂ f) - P₁ (f - P₂ f)) := by
        rw [real_inner_comm, hQ]
    _ = inner ℝ (f - P₁ f) (f - P₂ f) := (inner_sub_proj hidem₁ hsym₁ f (f - P₂ f)).symm

/-! ## Pair bound from the operator norm `‖P₁P₂ − P₀‖ ≤ c` -/

/-- **Pair bound from the angle between the conditional expectations.** Let `P₁`, `P₂`, `P₀` be
symmetric idempotents with `P₁ P₀ = P₀`, `P₂ P₀ = P₀` (in the application: the conditional
expectations given the links other than `i`, other than `j`, and other than `{i, j}`). If
`‖P₁ P₂ u − P₀ u‖ ≤ c ‖u‖` for all `u`, with `0 ≤ c ≤ 1` (for conditional expectations, `c`
is the maximal conditional correlation of the two links), then for every `f`
`⟨f − P₁ f, f − P₂ f⟩ ≥ −(c/2)(‖f − P₁ f‖² + ‖f − P₂ f‖²)`, i.e. the pair hypothesis of
`generator_sq_ge`. Proof: reduce to `P₀ f = 0`, bound `⟨P₁f, P₂f⟩ ≤ c‖P₁f‖‖P₂f‖`, and use
`‖(1 + c) f − (P₁ f + P₂ f)‖² ≥ 0`. -/
theorem pair_bound_of_proj {P₁ P₂ P₀ : E →L[ℝ] E}
    (hid₁ : ∀ u, P₁ (P₁ u) = P₁ u) (hid₂ : ∀ u, P₂ (P₂ u) = P₂ u)
    (hid₀ : ∀ u, P₀ (P₀ u) = P₀ u)
    (hs₁ : ∀ u v, inner ℝ (P₁ u) v = inner ℝ u (P₁ v))
    (hs₂ : ∀ u v, inner ℝ (P₂ u) v = inner ℝ u (P₂ v))
    (hs₀ : ∀ u v, inner ℝ (P₀ u) v = inner ℝ u (P₀ v))
    (h₁₀ : ∀ u, P₁ (P₀ u) = P₀ u) (h₂₀ : ∀ u, P₂ (P₀ u) = P₀ u)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hD : ∀ u, ‖P₁ (P₂ u) - P₀ u‖ ≤ c * ‖u‖) (f : E) :
    -(c / 2) * (‖f - P₁ f‖ ^ 2 + ‖f - P₂ f‖ ^ 2) ≤ inner ℝ (f - P₁ f) (f - P₂ f) := by
  -- reduction to g = f − P₀ f
  set g := f - P₀ f with hg
  have hQ₁ : f - P₁ f = g - P₁ g := by
    rw [hg, map_sub, h₁₀]
    abel
  have hQ₂ : f - P₂ f = g - P₂ g := by
    rw [hg, map_sub, h₂₀]
    abel
  have hP₀g : P₀ g = 0 := by rw [hg, map_sub, hid₀, sub_self]
  rw [hQ₁, hQ₂]
  clear_value g
  -- basic inner products
  have ea : inner ℝ g (P₁ g) = ‖P₁ g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hs₁, hid₁]
  have eb : inner ℝ g (P₂ g) = ‖P₂ g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hs₂, hid₂]
  have ea' : inner ℝ (P₁ g) g = ‖P₁ g‖ ^ 2 := by rw [real_inner_comm, ea]
  -- the cross term
  have h0b : inner ℝ (P₁ g) (P₀ (P₂ g)) = 0 := by
    rw [hs₁, h₁₀, ← hs₀, hP₀g, inner_zero_left]
  have hab : inner ℝ (P₁ g) (P₂ g) = inner ℝ (P₁ g) (P₁ (P₂ (P₂ g)) - P₀ (P₂ g)) := by
    rw [inner_sub_right, h0b, sub_zero, ← hs₁, hid₁, hid₂]
  have ht : inner ℝ (P₁ g) (P₂ g) ≤ c * (‖P₁ g‖ * ‖P₂ g‖) := by
    rw [hab]
    calc inner ℝ (P₁ g) (P₁ (P₂ (P₂ g)) - P₀ (P₂ g))
        ≤ ‖P₁ g‖ * ‖P₁ (P₂ (P₂ g)) - P₀ (P₂ g)‖ := real_inner_le_norm _ _
      _ ≤ ‖P₁ g‖ * (c * ‖P₂ g‖) := mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _)
      _ = c * (‖P₁ g‖ * ‖P₂ g‖) := by ring
  -- expansions
  have hin : inner ℝ (g - P₁ g) (g - P₂ g)
      = ‖g‖ ^ 2 - ‖P₂ g‖ ^ 2 - ‖P₁ g‖ ^ 2 + inner ℝ (P₁ g) (P₂ g) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, eb, ea']
    ring
  have hn₁ : ‖g - P₁ g‖ ^ 2 = ‖g‖ ^ 2 - ‖P₁ g‖ ^ 2 := by
    rw [norm_sub_sq_real, ea]
    ring
  have hn₂ : ‖g - P₂ g‖ ^ 2 = ‖g‖ ^ 2 - ‖P₂ g‖ ^ 2 := by
    rw [norm_sub_sq_real, eb]
    ring
  have hgram : 0 ≤ ‖(1 + c) • g - (P₁ g + P₂ g)‖ ^ 2 := sq_nonneg _
  have hgram' : ‖(1 + c) • g - (P₁ g + P₂ g)‖ ^ 2
      = (1 + c) ^ 2 * ‖g‖ ^ 2 - 2 * (1 + c) * (‖P₁ g‖ ^ 2 + ‖P₂ g‖ ^ 2)
        + (‖P₁ g‖ ^ 2 + ‖P₂ g‖ ^ 2 + 2 * inner ℝ (P₁ g) (P₂ g)) := by
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, inner_smul_left, inner_add_right, ea,
      eb, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + c)]
    simp only [conj_trivial]
    ring
  rw [hin, hn₁, hn₂]
  have hkey : 0 ≤ (1 + c) * (‖g‖ ^ 2 - ‖P₂ g‖ ^ 2 - ‖P₁ g‖ ^ 2 + inner ℝ (P₁ g) (P₂ g)
      + (c / 2) * ((‖g‖ ^ 2 - ‖P₁ g‖ ^ 2) + (‖g‖ ^ 2 - ‖P₂ g‖ ^ 2))) := by
    have h1 : 0 ≤ (1 - c) * (c * (‖P₁ g‖ * ‖P₂ g‖) - inner ℝ (P₁ g) (P₂ g)) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1 - c) * (c / 2) * (‖P₁ g‖ - ‖P₂ g‖) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    nlinarith [hgram, hgram', h1, h2]
  have hpos : (0 : ℝ) < 1 + c := by linarith
  have := (mul_nonneg_iff_of_pos_left hpos).mp hkey
  linarith

end YangMillsMassGap.Angle
