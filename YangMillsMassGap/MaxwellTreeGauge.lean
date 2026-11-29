import Mathlib

/-!
# Tree (axial) gauge for the lattice Maxwell field on a cube

`D_I` is the plaquette–link incidence matrix restricted to the free links `I`
(links not in the gauge-fixing forest `T` and not on the boundary `B`). If
`D_I` is injective (the forest fixes all interior gauge freedom), then
`M_II = D_Iᵀ D_I` is positive definite, hence invertible, and the Gaussian
conditional mean of the free links given the boundary is `−M_II⁻¹ D_Iᵀ D_B a_B`.

`D2` checks the `d = 2, n = 2` case exactly: `M_II = [[2,0,1],[0,2,−1],[1,−1,2]]`,
`det M_II = 4`.

Caveat: link variables in axial gauge are gauge dependent. Influence sums
computed for them (`∑ |K_T|`) grow with the cube size because of the gauge, not
because of the physics; Dobrushin-type conditions must be measured on gauge
invariant data (plaquettes, Wilson loops) or on gauge orbits.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.Maxwell

open Matrix

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq L]

omit [DecidableEq L] in
/-- **Tree gauge: `D_I` injective ⇒ `M_II = D_Iᵀ D_I` positive definite.** -/
theorem treeGauge_positiveDefinite (D : Matrix P L ℝ) (hD : Function.Injective D.mulVec) :
    (Dᵀ * D).PosDef := by
  have h := PosDef.conjTranspose_mul_self D hD
  rwa [conjTranspose_eq_transpose_of_trivial] at h

theorem treeGauge_isUnit (D : Matrix P L ℝ) (hD : Function.Injective D.mulVec) :
    IsUnit (Dᵀ * D) :=
  (treeGauge_positiveDefinite D hD).isUnit

theorem treeGauge_det_ne_zero (D : Matrix P L ℝ) (hD : Function.Injective D.mulVec) :
    (Dᵀ * D).det ≠ 0 :=
  ((isUnit_iff_isUnit_det _).1 (treeGauge_isUnit D hD)).ne_zero

/-! ## The `d = 2, n = 2` example -/

/-- Plaquettes `(p₀₀, p₁₀, p₀₁, p₁₁)` × free links `(e_L, e_R, e_U)`. -/
def D2 : Matrix (Fin 4) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 1, 0, 1; 0, 1, -1]

theorem D2_gram : D2ᵀ * D2 = !![2, 0, 1; 0, 2, -1; 1, -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D2, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply] <;> norm_num

theorem D2_gram_det : (D2ᵀ * D2).det = 4 := by
  rw [D2_gram]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  norm_num

theorem D2_injective : Function.Injective D2.mulVec := by
  have hU : IsUnit (D2ᵀ * D2) :=
    (isUnit_iff_isUnit_det _).2 (by rw [D2_gram_det]; norm_num)
  intro v w h
  apply mulVec_injective_of_isUnit hU
  rw [← mulVec_mulVec, ← mulVec_mulVec, h]

theorem D2_gram_posDef : (D2ᵀ * D2).PosDef :=
  treeGauge_positiveDefinite D2 D2_injective

end YangMillsMassGap.Maxwell
