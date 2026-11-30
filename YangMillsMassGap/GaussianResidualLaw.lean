import YangMillsMassGap.GaussianConditioning

/-!
# G4-D1: the full law of the residual

For `X ∼ N(0, Q⁻¹)` on `I ⊕ B` (`gaussPrec Q`), the residual vector

  `Y = X_I + K X_B`,  `K = Q_II⁻¹ Q_IB`,

(`resid Q`, a continuous linear map to `EuclideanSpace ℝ I`) has law exactly
`N(0, Q_II⁻¹)` (`law_residual`), not only mean `0` and covariance `Q_II⁻¹`.

Proof: the image of a Gaussian under a continuous linear map is Gaussian
(`isGaussian_map`); its mean is `resid (𝔼 X) = 0`; its covariance form is computed
through the adjoint, `resid† e_i = yvec i` (`resid_adjoint`), and equals
`Cov(Y_i, Y_j) = (Q_II⁻¹)_{ij}` (`cov_yvec`, G4-A) on the basis; a Gaussian measure on
a Hilbert space is determined by its mean and covariance (`IsGaussian.ext`).

Together with `indep_residual` (G4-A) this gives the conditional law of `X_I`
given `X_B`: `X_I = Y − K X_B` with `Y ∼ N(0, Q_II⁻¹)` independent of `X_B`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace YangMillsMassGap.GaussianCond

variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]

/-- The residual `Y = X_I + K X_B` as a continuous linear map. -/
def resid (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) :
    EuclideanSpace ℝ (I ⊕ B) →L[ℝ] EuclideanSpace ℝ I :=
  ∑ i, (innerSL ℝ (yvec Q i)).smulRight (EuclideanSpace.basisFun I ℝ i)

omit [DecidableEq B] in
theorem resid_apply (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) (x : EuclideanSpace ℝ (I ⊕ B)) (i : I) :
    resid Q x i = innerSL ℝ (yvec Q i) x := by
  simp [resid, EuclideanSpace.basisFun_apply, Finset.sum_apply, Pi.single_apply]

omit [DecidableEq B] in
theorem inner_basis_resid (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) (x : EuclideanSpace ℝ (I ⊕ B)) (i : I) :
    ⟪EuclideanSpace.basisFun I ℝ i, resid Q x⟫ = innerSL ℝ (yvec Q i) x := by
  rw [EuclideanSpace.basisFun_inner, resid_apply]

omit [DecidableEq B] in
/-- `resid† e_i = yvec i`. -/
theorem resid_adjoint (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) (i : I) :
    (resid Q).adjoint (EuclideanSpace.basisFun I ℝ i) = yvec Q i := by
  refine ext_inner_right ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_basis_resid, innerSL_apply_apply]

/-- **G4-D1: the residual has law `N(0, Q_II⁻¹)`.** -/
theorem law_residual {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) :
    (gaussPrec Q).map (resid Q) = multivariateGaussian 0 (Q.toBlocks₁₁⁻¹) := by
  have hS : (Q.toBlocks₁₁⁻¹).PosSemidef := (block11_posDef hQ).inv.posSemidef
  apply IsGaussian.ext
  · -- means
    simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id]
    simp [gaussPrec]
  · -- covariances, on the basis
    rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun I ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply]
    simp only [OrthonormalBasis.coe_toBasis]
    rw [covarianceBilin_map IsGaussian.memLp_two_id, resid_adjoint, resid_adjoint,
      cov_yvec hQ, covarianceBilin_multivariateGaussian hS]
    simp [EuclideanSpace.basisFun_apply]

/-- The same statement as a `HasLaw`. -/
theorem hasLaw_residual {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) :
    HasLaw (resid Q) (multivariateGaussian 0 (Q.toBlocks₁₁⁻¹)) (gaussPrec Q) :=
  ⟨(resid Q).continuous.measurable.aemeasurable, law_residual hQ⟩

end YangMillsMassGap.GaussianCond
