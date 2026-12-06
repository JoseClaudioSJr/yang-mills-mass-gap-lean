import YangMillsMassGap.M1_EigenbasisTrace
import Mathlib.Analysis.InnerProductSpace.Positive

/-! M1.5-C2c1: the eigenvalues of a positive operator are real and nonnegative.
The statement applies to any normalized eigenvector, independently of the
construction or enumeration of the full Hilbert basis. -/
set_option autoImplicit false
noncomputable section
namespace YangMillsMassGap.M1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem positive_eigenvalue_real (T : E →L[ℂ] E)
    (hp : T.IsPositive) (v : E) (hv : ‖v‖ = 1)
    (c : ℂ) (he : T v = c • v) :
    0 ≤ c.re ∧ c.im = 0 := by
  have hself : inner ℂ v v = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  have hc : inner ℂ v (T v) = c := by
    rw [he, inner_smul_right, hself, mul_one]
  have hn := hp.re_inner_nonneg_right v
  rw [hc] at hn
  have hs : inner ℂ (T v) v = inner ℂ v (T v) :=
    hp.inner_left_eq_inner_right v v
  have hleft : inner ℂ (T v) v = (starRingEnd ℂ) c := by
    rw [he, inner_smul_left, hself, mul_one]
  rw [hleft, hc] at hs
  refine ⟨hn, ?_⟩
  have hi := congrArg Complex.im hs
  change -c.im = c.im at hi
  linarith

theorem positive_eigenbasis_real {ι : Type*} (T : E →L[ℂ] E)
    (hp : T.IsPositive) (b : HilbertBasis ι ℂ E) (lam : ι → ℂ)
    (he : ∀ i, T (b i) = lam i • b i) :
    ∃ r : ι → ℝ, (∀ i, 0 ≤ r i) ∧
      (∀ i, T (b i) = (r i : ℂ) • b i) := by
  refine ⟨fun i => (lam i).re, ?_, ?_⟩
  · intro i
    exact (positive_eigenvalue_real T hp (b i) (b.orthonormal.1 i) (lam i) (he i)).1
  · intro i
    have hi := (positive_eigenvalue_real T hp (b i) (b.orthonormal.1 i) (lam i) (he i)).2
    have hcast : ((lam i).re : ℂ) = lam i := by
      apply Complex.ext
      · simp
      · simpa using hi.symm
    rw [hcast, he i]

end YangMillsMassGap.M1
#print axioms YangMillsMassGap.M1.positive_eigenbasis_real
