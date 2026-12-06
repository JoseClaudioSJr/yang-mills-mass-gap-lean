import YangMillsMassGap.G5C2_Gap
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! M1.5-C2a: density of eigenspaces of a positive compact operator.
The pinned Mathlib already proves the more general compact self-adjoint
spectral theorem. Reuse it directly instead of duplicating its proof.
No external dependency and no assumption of a spectral gap. -/
set_option autoImplicit false
noncomputable section
namespace YangMillsMassGap.M1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem positive_eigenspaces_orthogonal_eq_bot (T : E →L[ℂ] E)
    (hc : IsCompactOperator T) (hp : T.IsPositive) :
    (⨆ c : ℂ, Module.End.eigenspace (T : Module.End ℂ E) c)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hp.isSymmetric

end YangMillsMassGap.M1
#print axioms YangMillsMassGap.M1.positive_eigenspaces_orthogonal_eq_bot
