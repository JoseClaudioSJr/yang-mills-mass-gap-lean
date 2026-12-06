import YangMillsMassGap.G5C2_HS
import YangMillsMassGap.M1_SpectralBridge

/-! M1.5-C1: from a convergent basis trace to a sum of eigenvalues.
The existence of a complete eigenbasis is NOT assumed to follow from this
module: it is an explicit hypothesis. No ordering or enumeration of the
zero eigenspace is required. -/
set_option autoImplicit false
noncomputable section
namespace YangMillsMassGap.M1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem eigen_power (T : E →L[ℂ] E) (v : E) (c : ℂ)
    (he : T v = c • v) (n : ℕ) :
    (T ^ n) v = c ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, he,
      smul_smul, pow_succ]

theorem eigen_trace_term (T : E →L[ℂ] E) (v : E) (c : ℝ)
    (hv : ‖v‖ = 1) (he : T v = (c : ℂ) • v) (n : ℕ) :
    inner ℂ v ((T ^ n) v) = ((c ^ n : ℝ) : ℂ) := by
  have hself : inner ℂ v v = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  rw [eigen_power T v (c : ℂ) he n, inner_smul_right, hself, mul_one]
  push_cast <;> rfl

/-- Convert a convergent complex basis trace into a real spectral sum.
The basis need not be indexed by natural numbers and may contain a kernel. -/
theorem hasSum_eigen_trace {ι : Type*} (T : E →L[ℂ] E)
    (b : HilbertBasis ι ℂ E) (lam : ι → ℝ)
    (he : ∀ i, T (b i) = (lam i : ℂ) • b i)
    (n : ℕ) (z : ℝ)
    (htr : HasSum (fun i => inner ℂ (b i) ((T ^ n) (b i))) (z : ℂ)) :
    HasSum (fun i => lam i ^ n) z := by
  have ht : (fun i => inner ℂ (b i) ((T ^ n) (b i))) =
      fun i => ((lam i ^ n : ℝ) : ℂ) := by
    funext i
    exact eigen_trace_term T (b i) (lam i) (b.orthonormal.1 i) (he i) n
  rw [ht] at htr
  have h := Complex.reCLM.hasSum htr
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using h

/-- The summability needed for the infinite E8 recurrence follows from
the convergent basis trace, under the eigenbasis hypothesis. -/
theorem eigen_trace_summable {ι : Type*} (T : E →L[ℂ] E)
    (b : HilbertBasis ι ℂ E) (lam : ι → ℝ)
    (he : ∀ i, T (b i) = (lam i : ℂ) • b i)
    (n : ℕ) (z : ℝ)
    (htr : HasSum (fun i => inner ℂ (b i) ((T ^ n) (b i))) (z : ℂ)) :
    Summable (fun i => lam i ^ n) :=
  (hasSum_eigen_trace T b lam he n z htr).summable

end YangMillsMassGap.M1
#print axioms YangMillsMassGap.M1.hasSum_eigen_trace
