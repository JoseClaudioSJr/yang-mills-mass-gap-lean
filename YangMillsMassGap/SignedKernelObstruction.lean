import YangMillsMassGap.BlockDrift

/-!
# G2-B (abstract part): row conservation obstructs the weighted column contraction

`Block.drift_le` needs the weighted column condition

  `∑ₓ ∑_{e ∈ V x} w e · c x e e' ≤ (1 − ω) · mult V e' · w e'`  for every `e'`.

* `no_positive_drift_of_row_ge_one`: if every row of every cube has total
  influence `∑_{e'} c x e e' ≥ 1`, the weights are nonnegative and the weighted
  volume `∑ₓ ∑_{e ∈ V x} w e` is positive, then the column condition forces
  `ω ≤ 0`. No translation invariance is used.
* `one_le_sum_abs_of_witness`: a signed kernel `K` with a witness `w`,
  `|w| ≤ 1`, `∑ K · w = 1`, has `∑ |K| ≥ 1`.
* `no_positive_drift_of_witness`: hence the absolute influences `|K|` of any
  linear response that reproduces a bounded mode exactly cannot contract.

For the scalar Gaussian benchmark (G1) the mode is the constant (`H ≥ 0`, row sum
1). For Maxwell it is the uniform field `F_{μν} = 1`, seen through the
gauge-invariant boundary fluxes (`MaxwellUniformField`). What is *not* proved
here is that a given conditional Gaussian measure reproduces the mode: that is
the hypothesis `hmode` (checked numerically in `scripts/maxwell/uniform_field.py`
for Maxwell, `d = 3, 4`).
-/

set_option autoImplicit false

namespace YangMillsMassGap.SignedKernel

open YangMillsMassGap.Block

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq U]

/-- **Rows of total influence `≥ 1` exclude a positive weighted column contraction.** -/
theorem no_positive_drift_of_row_ge_one (V : X → Finset U) (w : U → ℝ)
    (c : X → U → U → ℝ) (hw : ∀ e, 0 ≤ w e) (hpos : 0 < ∑ x, ∑ e ∈ V x, w e)
    (hrow : ∀ x, ∀ e ∈ V x, 1 ≤ ∑ e', c x e e') {ω : ℝ}
    (hcol : ∀ e', ∑ x, ∑ e ∈ V x, w e * c x e e' ≤ (1 - ω) * mult V e' * w e') :
    ω ≤ 0 := by
  have h := drift_le V w (fun _ => 1) c (fun _ => zero_le_one) hcol
  simp only [mul_one] at h
  have hl : 0 ≤ ∑ x, ∑ e ∈ V x, w e * (∑ e', c x e e' - 1) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun e he =>
      mul_nonneg (hw e) (sub_nonneg.2 (hrow x e he))
  have hm : ∑ e, mult V e * w e = ∑ x, ∑ e ∈ V x, w e := (sum_cubes V w).symm
  rw [hm] at h
  nlinarith

/-- Unweighted form (the shape used in G1). -/
theorem no_positive_contraction_of_row_ge_one (V : X → Finset U) (c : X → U → U → ℝ)
    (hne : ∃ x, (V x).Nonempty) (hrow : ∀ x, ∀ e ∈ V x, 1 ≤ ∑ e', c x e e') {ω : ℝ}
    (hcol : ∀ e', ∑ x, ∑ e ∈ V x, c x e e' ≤ (1 - ω) * mult V e') :
    ω ≤ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hpos : 0 < ∑ x, ∑ e ∈ V x, (fun _ => (1 : ℝ)) e := by
    have h1 : ∑ e ∈ V x₀, (1 : ℝ) ≤ ∑ x, ∑ e ∈ V x, (1 : ℝ) :=
      Finset.single_le_sum (f := fun x => ∑ e ∈ V x, (1 : ℝ))
        (fun x _ => Finset.sum_nonneg fun _ _ => zero_le_one) (Finset.mem_univ x₀)
    have h2 : (0 : ℝ) < ∑ e ∈ V x₀, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_pos.2 hx₀.card_pos
    exact lt_of_lt_of_le h2 h1
  refine no_positive_drift_of_row_ge_one V (fun _ => 1) c (fun _ => zero_le_one) hpos hrow
    fun e' => ?_
  simpa only [one_mul, mul_one] using hcol e'

/-- **A bounded witness forces `ℓ¹` mass `≥ 1`.** -/
theorem one_le_sum_abs_of_witness {ι : Type*} (s : Finset ι) (K w : ι → ℝ)
    (hw : ∀ i ∈ s, |w i| ≤ 1) (h : ∑ i ∈ s, K i * w i = 1) :
    1 ≤ ∑ i ∈ s, |K i| := by
  calc (1 : ℝ) = |∑ i ∈ s, K i * w i| := by rw [h, abs_one]
    _ ≤ ∑ i ∈ s, |K i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |K i| := Finset.sum_le_sum fun i hi => by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hw i hi)

/-- **Signed linear responses that reproduce a bounded mode cannot contract.**
`K x e e'`: response of unit `e` to the input `e'` in cube `x`; `mode x e'`: the
input values of the reproduced mode (`|mode| ≤ 1`, response `1` on `V x`). -/
theorem no_positive_drift_of_witness (V : X → Finset U) (w : U → ℝ)
    (K : X → U → U → ℝ) (mode : X → U → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hpos : 0 < ∑ x, ∑ e ∈ V x, w e) (hbound : ∀ x e', |mode x e'| ≤ 1)
    (hmode : ∀ x, ∀ e ∈ V x, ∑ e', K x e e' * mode x e' = 1) {ω : ℝ}
    (hcol : ∀ e', ∑ x, ∑ e ∈ V x, w e * |K x e e'| ≤ (1 - ω) * mult V e' * w e') :
    ω ≤ 0 :=
  no_positive_drift_of_row_ge_one V w (fun x e e' => |K x e e'|) hw hpos
    (fun x e he => one_le_sum_abs_of_witness _ _ _ (fun e' _ => hbound x e') (hmode x e he))
    hcol

end YangMillsMassGap.SignedKernel
