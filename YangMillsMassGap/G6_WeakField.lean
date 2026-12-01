import YangMillsMassGap.G5B_Wilson

/-!
# G6.1 (part a): the SU(2) Wilson plaquette term is exactly quadratic in `U_p − 1`

For a 2×2 unitary matrix `U`, with the squared Frobenius norm `‖M‖²_F = Σ_{ij} |M_ij|²`:

  `‖U − 1‖²_F = 4 − 2 Re tr U`        (`fro2_sub_one_of_unitary`).

Hence, for every SU(2) configuration and plaquette,

  `1 − ½ Re tr U_p = ¼ ‖U_p − 1‖²_F`   (`plaqTerm_eq_fro2`),

and the Wilson action is `S_β(U) = (β/4) Σ_p ‖U_p − 1‖²_F` (`wilsonAction_eq_fro2`), **exactly**,
with no remainder. In the weak-field regime `U_p = 1 + (dA)_p + O(A²)` the action is therefore a
sum of squares of the plaquette deviations; the linearization of `U_p − 1` in the link deviations
(with an explicit remainder) is part (b).

Caution (gauge invariance): small plaquette deviations do **not** make the link variables close to
`1`; that only holds after a gauge fixing (e.g. the axial gauge of `AxialGaugeInjective.lean`).
Nothing here is probabilistic: no statement that plaquettes are small with high probability.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B

/-- Squared Frobenius norm of a 2×2 complex matrix. -/
def fro2 (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (M i j)

theorem fro2_nonneg (M : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ fro2 M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- **`‖U − 1‖²_F = 4 − 2 Re tr U`** for a 2×2 unitary matrix. -/
theorem fro2_sub_one_of_unitary {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    fro2 (U - 1) = 4 - 2 * (Matrix.trace U).re := by
  have h := Matrix.mem_unitaryGroup_iff'.1 hU
  have h00 := congrArg Complex.re (congrFun (congrFun h 0) 0)
  have h11 := congrArg Complex.re (congrFun (congrFun h 1) 1)
  simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re] at h00 h11
  simp [fro2, Fin.sum_univ_two, Matrix.one_apply, Complex.normSq_apply, Matrix.trace_fin_two]
  nlinarith [h00, h11]

/-- **The Wilson plaquette term is exactly quadratic**: `1 − ½ Re tr U_p = ¼ ‖U_p − 1‖²_F`. -/
theorem plaqTerm_eq_fro2 {Site : Type*} [Lattice4D Site] (U : GaugeConfig Site)
    (p : Plaquette Site) :
    plaqTerm U p = fro2 (((plaquetteHolonomy U p : SU2) : Matrix (Fin 2) (Fin 2) ℂ) - 1) / 4 := by
  have hU : ((plaquetteHolonomy U p : SU2) : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.unitaryGroup (Fin 2) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.1 (plaquetteHolonomy U p).prop).1
  rw [fro2_sub_one_of_unitary hU, plaqTerm]
  ring

/-- **The Wilson action as a sum of squares**: `S_β(U) = (β/4) Σ_p ‖U_p − 1‖²_F`. -/
theorem wilsonAction_eq_fro2 {Site : Type*} [Lattice4D Site] [Fintype Site] (β : ℝ)
    (U : GaugeConfig Site) :
    wilsonAction β U = β / 4 * ∑ p : Plaquette Site,
      fro2 (((plaquetteHolonomy U p : SU2) : Matrix (Fin 2) (Fin 2) ℂ) - 1) := by
  rw [wilsonAction, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [plaqTerm_eq_fro2]; ring

end YangMillsMassGap.G6
