import Mathlib

/-!
# Block Dirichlet form and weighted column drift

Two algebraic lemmas for block (heat-bath) dynamics, with no probability yet.

* `dirichlet_identity`: for orthogonal projections `P x` (idempotent and
  self-adjoint, e.g. conditional expectations given the outside of a cube),
  the block generator `L f = ∑ₓ (Pₓ f − f)` satisfies
  `−⟨f, L f⟩ = ∑ₓ ‖f − Pₓ f‖²`.

* `drift_le` / `drift_le_uniform`: cubes `x`, units `e` (links), cube contents
  `V x`, weights `w e ≥ 0`, distances `d e ≥ 0`, influences `c x e e'`, and
  multiplicity `m e = #{x | e ∈ V x}`. If the weighted columns satisfy
  `∑ₓ ∑_{e ∈ V x} w e · c x e e' ≤ (1 − ω) · m e' · w e'`, then the drift
  `∑ₓ ∑_{e ∈ V x} w e (∑_{e'} c x e e' d e' − d e) ≤ −ω ∑ₑ m e w e d e`, and
  `≤ −ω m_min ∑ₑ w e d e` when `m e ≥ m_min > 0`.

These do **not** yet show Wasserstein contraction or a gap of the block
dynamics: that needs `Pₓ` to be the conditional expectations of the Gibbs
measure (and to preserve the neutral sector), and the drift above to be the
generator of a genuine coupling of block kernels applied to `D_w = ∑ w e d e`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.Block

open Finset

/-! ## Dirichlet form of a block generator -/

section Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Block Dirichlet identity.** -/
theorem dirichlet_identity {ι : Type*} (s : Finset ι) (P : ι → E →L[ℝ] E)
    (hidem : ∀ x, (P x).comp (P x) = P x)
    (hsym : ∀ x u v, inner ℝ (P x u) v = inner ℝ u (P x v)) (f : E) :
    -inner ℝ f (∑ x ∈ s, (P x f - f)) = ∑ x ∈ s, ‖f - P x f‖ ^ 2 := by
  have key : ∀ x, inner ℝ f (f - P x f) = ‖f - P x f‖ ^ 2 := by
    intro x
    have hPP : P x (P x f) = P x f := by
      rw [← ContinuousLinearMap.comp_apply, hidem]
    have h0 : inner ℝ (P x f) (f - P x f) = 0 := by
      rw [inner_sub_right, hsym x f f, hsym x f (P x f), hPP, sub_self]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, h0, sub_zero]
  rw [inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← key, ← inner_neg_right, neg_sub]

/-- The block Dirichlet form is nonnegative. -/
theorem dirichlet_nonneg {ι : Type*} (s : Finset ι) (P : ι → E →L[ℝ] E)
    (hidem : ∀ x, (P x).comp (P x) = P x)
    (hsym : ∀ x u v, inner ℝ (P x u) v = inner ℝ u (P x v)) (f : E) :
    0 ≤ -inner ℝ f (∑ x ∈ s, (P x f - f)) := by
  rw [dirichlet_identity s P hidem hsym f]
  exact Finset.sum_nonneg fun x _ => sq_nonneg _

end Dirichlet

/-! ## Weighted column drift -/

section Drift

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq U]

/-- Multiplicity of a unit: the number of cubes containing it. -/
def mult (V : X → Finset U) (e : U) : ℝ := ∑ x, if e ∈ V x then (1 : ℝ) else 0

omit [Fintype U] in
theorem mult_nonneg (V : X → Finset U) (e : U) : 0 ≤ mult V e :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num

/-- `∑ₓ ∑_{e ∈ V x} g e = ∑ₑ m e · g e`. -/
theorem sum_cubes (V : X → Finset U) (g : U → ℝ) :
    ∑ x, ∑ e ∈ V x, g e = ∑ e, mult V e * g e := by
  simp only [mult, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **Weighted column drift.** -/
theorem drift_le (V : X → Finset U) (w d : U → ℝ) (c : X → U → U → ℝ)
    (hd : ∀ e, 0 ≤ d e) {ω : ℝ}
    (hcol : ∀ e', ∑ x, ∑ e ∈ V x, w e * c x e e' ≤ (1 - ω) * mult V e' * w e') :
    ∑ x, ∑ e ∈ V x, w e * (∑ e', c x e e' * d e' - d e) ≤
      -ω * ∑ e, mult V e * w e * d e := by
  have hS : ∑ x, ∑ e ∈ V x, w e * (∑ e', c x e e' * d e' - d e) =
      ∑ x, ∑ e ∈ V x, ∑ e', w e * c x e e' * d e' - ∑ x, ∑ e ∈ V x, w e * d e := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_sub, Finset.mul_sum]
    simp only [mul_assoc]
  have h1 : ∑ x, ∑ e ∈ V x, ∑ e', w e * c x e e' * d e' =
      ∑ e', (∑ x, ∑ e ∈ V x, w e * c x e e') * d e' := by
    calc ∑ x, ∑ e ∈ V x, ∑ e', w e * c x e e' * d e'
        = ∑ x, ∑ e', ∑ e ∈ V x, w e * c x e e' * d e' :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ e', ∑ x, ∑ e ∈ V x, w e * c x e e' * d e' := Finset.sum_comm
      _ = ∑ e', (∑ x, ∑ e ∈ V x, w e * c x e e') * d e' := by simp only [Finset.sum_mul]
  have h2 : ∑ e', (∑ x, ∑ e ∈ V x, w e * c x e e') * d e' ≤
      ∑ e', (1 - ω) * mult V e' * w e' * d e' :=
    Finset.sum_le_sum fun e' _ => mul_le_mul_of_nonneg_right (hcol e') (hd e')
  have h3 : ∑ x, ∑ e ∈ V x, w e * d e = ∑ e, mult V e * (w e * d e) :=
    sum_cubes V (fun e => w e * d e)
  have h4 : ∑ e, (1 - ω) * mult V e * w e * d e - ∑ e, mult V e * (w e * d e) =
      -ω * ∑ e, mult V e * w e * d e := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hS, h1, h3, ← h4]
  linarith

/-- **Uniform drift.** With `m e ≥ m_min > 0`, `ω ≥ 0` and `w e ≥ 0`, the drift is
at most `−ω m_min D_w`, `D_w = ∑ₑ w e d e`. -/
theorem drift_le_uniform (V : X → Finset U) (w d : U → ℝ) (c : X → U → U → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hd : ∀ e, 0 ≤ d e) {ω mmin : ℝ} (hω : 0 ≤ ω)
    (hm : ∀ e, mmin ≤ mult V e)
    (hcol : ∀ e', ∑ x, ∑ e ∈ V x, w e * c x e e' ≤ (1 - ω) * mult V e' * w e') :
    ∑ x, ∑ e ∈ V x, w e * (∑ e', c x e e' * d e' - d e) ≤
      -(ω * mmin) * ∑ e, w e * d e := by
  refine (drift_le V w d c hd hcol).trans ?_
  have hsum : mmin * ∑ e, w e * d e ≤ ∑ e, mult V e * w e * d e := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => by
      have := mul_le_mul_of_nonneg_right (hm e) (mul_nonneg (hw e) (hd e))
      calc mmin * (w e * d e) ≤ mult V e * (w e * d e) := this
        _ = mult V e * w e * d e := by ring
  have h := mul_le_mul_of_nonneg_left hsum hω
  have e1 : -(ω * mmin) * ∑ e, w e * d e = -(ω * (mmin * ∑ e, w e * d e)) := by ring
  have e2 : -ω * ∑ e, mult V e * w e * d e = -(ω * ∑ e, mult V e * w e * d e) := by ring
  rw [e1, e2]
  exact neg_le_neg h

end Drift

end YangMillsMassGap.Block
