import YangMillsMassGap.G5C2_HS
import YangMillsMassGap.G5C2_Gap
import YangMillsMassGap.LemaRPrime

/-!
# Eigenvector Hilbert basis of the transfer operator and `tr Tᵗ = Σ μᵢᵗ`

* `exists_eigen_hilbertBasis`: a compact symmetric operator on a complex Hilbert space has a
  Hilbert basis of eigenvectors (orthonormal bases of the eigenspaces, glued together; the
  spectral theorem `orthogonalComplement_iSup_eigenspaces_eq_bot` gives completeness).
* `exists_pos_eigen_hilbertBasis`: for a compact positive operator the eigenvalues are real,
  in `[0, ‖T‖]`.
* `exists_index_of_eigen`: every eigenvalue of `T` occurs in such a basis.
* `transferOp_eigen_trace`: for the Wilson transfer operator on the spatial torus `(ℤ/L)³`, there is
  a family `μ ≥ 0` indexed by an eigenbasis, with largest entry `μ j0 = ‖T‖ > 0`, such that
  `Σ μᵢ^(m+2) = ∫ K^{(m+1)}(a, a) da = tr T^(m+2)` for every `m`.
* `partition_eq_eigen_sum`: `Z_β((ℤ/L)⁴) = Σ μᵢᴸ` for `L ≥ 2`.
* `ordTraceRep_transfer`: `t ↦ log tr Tᵗ` is an `OrdTraceRep` (Lemma R′, §6) — the transfer input
  of `hyp_of_ordSpectral` in the time direction, at fixed spatial torus.

No mass gap is assumed.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace YangMillsMassGap.EigenBasis


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem isClosed_eigenspace (T : E →L[ℂ] E) (μ : ℂ) :
    IsClosed ((Module.End.eigenspace (T : Module.End ℂ E) μ : Submodule ℂ E) : Set E) := by
  have e : ((Module.End.eigenspace (T : Module.End ℂ E) μ : Submodule ℂ E) : Set E) =
      {x | T x = μ • x} := by
    ext x
    simp
  rw [e]
  exact isClosed_eq T.continuous (continuous_const_smul μ)

theorem pow_apply_eigen (T : E →L[ℂ] E) {x : E} {c : ℂ} (h : T x = c • x) :
    ∀ k : ℕ, (T ^ k) x = c ^ k • x
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ]
    show (T ^ k) (T x) = _
    rw [h, map_smul, pow_apply_eigen T h k, smul_smul, pow_succ, mul_comm]

/-- Every eigenvalue of a symmetric `T` occurs in an eigenbasis. -/
theorem exists_index_of_eigen {ι : Type} (T : E →L[ℂ] E) (hs : T.IsSymmetric)
    (b : HilbertBasis ι ℂ E) (μ : ι → ℝ) (hb : ∀ i, T (b i) = (μ i : ℂ) • b i)
    {e : E} (he0 : e ≠ 0) {c : ℝ} (he : T e = (c : ℂ) • e) : ∃ i, μ i = c := by
  by_contra H
  push Not at H
  have hz : ∀ i, inner ℂ (b i) e = 0 := by
    intro i
    have h1 : inner ℂ (T (b i)) e = inner ℂ (b i) (T e) := hs (b i) e
    rw [hb i, he, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
    have h2 : ((μ i : ℂ) - c) * inner ℂ (b i) e = 0 := by rw [sub_mul, h1, sub_self]
    have h3 : (μ i : ℂ) - c ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast H i
    exact (mul_eq_zero.1 h2).resolve_left h3
  apply he0
  have hs' := b.hasSum_repr e
  have hterm : (fun i => b.repr e i • b i) = fun _ => (0 : E) := by
    funext i
    rw [b.repr_apply_apply, hz i, zero_smul]
  rw [hterm] at hs'
  exact (hasSum_zero.unique hs').symm

variable [CompleteSpace E]

/-- **Hilbert basis of eigenvectors** of a compact symmetric operator. -/
theorem exists_eigen_hilbertBasis (T : E →L[ℂ] E) (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ E) (μ : ι → ℂ), ∀ i, T (b i) = μ i • b i := by
  classical
  let V : ℂ → Submodule ℂ E := fun μ => Module.End.eigenspace (T : Module.End ℂ E) μ
  haveI : ∀ μ, CompleteSpace (V μ) := fun μ => (isClosed_eigenspace T μ).completeSpace_coe
  let α : ℂ → Type := fun μ => (exists_hilbertBasis ℂ (V μ)).choose
  let bb : ∀ μ, HilbertBasis (α μ) ℂ (V μ) := fun μ =>
    (exists_hilbertBasis ℂ (V μ)).choose_spec.choose
  let v : (Σ μ, α μ) → E := fun a => (V a.1).subtypeₗᵢ (bb a.1 a.2)
  have hv : Orthonormal ℂ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun μ => (bb μ).orthonormal)
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hbot : (⨆ μ, V μ)ᗮ = ⊥ :=
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs
    have hw' : w ∈ (⨆ μ, V μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro μ
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hzero : ∀ i, inner ℂ w ((bb μ i : V μ) : E) = 0 := fun i =>
        (Submodule.mem_orthogonal' _ _).1 hw (v ⟨μ, i⟩) (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)
      have hmap := ((bb μ).hasSum_repr ⟨u, hu⟩).mapL ((innerSL ℂ w).comp (V μ).subtypeL)
      have hterm : (fun i => ((innerSL ℂ w).comp (V μ).subtypeL) ((bb μ).repr ⟨u, hu⟩ i • bb μ i)) =
          fun _ => (0 : ℂ) := by
        funext i
        simp [hzero i]
      rw [hterm] at hmap
      have h0 : inner ℂ w u = 0 := by
        have := hasSum_zero.unique hmap
        simpa using this.symm
      exact inner_eq_zero_symm.1 h0
    rw [hbot] at hw'
    exact (Submodule.mem_bot ℂ).1 hw'
  refine ⟨Σ μ, α μ, HilbertBasis.mkOfOrthogonalEqBot hv hsp, fun a => a.1, fun a => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact Module.End.mem_eigenspace_iff.1 (bb a.1 a.2).2

/-- For a compact **positive** operator the eigenvalues in an eigenbasis are real and in `[0, ‖T‖]`. -/
theorem exists_pos_eigen_hilbertBasis (T : E →L[ℂ] E) (hc : IsCompactOperator T)
    (hp : T.IsPositive) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ E) (μ : ι → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ ‖T‖) ∧
      ∀ i, T (b i) = (μ i : ℂ) • b i := by
  obtain ⟨ι, b, c, hb⟩ := exists_eigen_hilbertBasis T hc hp.isSymmetric
  have hn : ∀ i, inner ℂ (b i) (b i) = 1 := fun i => by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hreal : ∀ i, c i = ((c i).re : ℂ) := by
    intro i
    have h1 : inner ℂ (T (b i)) (b i) = inner ℂ (b i) (T (b i)) := hp.isSymmetric (b i) (b i)
    rw [hb i, inner_smul_left, inner_smul_right, hn i, mul_one, mul_one] at h1
    exact (Complex.conj_eq_iff_re.1 h1).symm
  refine ⟨ι, b, fun i => (c i).re, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have h := hp.re_inner_nonneg_left (b i)
    rw [hb i, inner_smul_left, hn i, mul_one] at h
    simpa using h
  · have h1 : ‖T (b i)‖ ≤ ‖T‖ := by
      have := T.le_opNorm (b i)
      rwa [b.orthonormal.1 i, mul_one] at this
    rw [hb i, norm_smul, b.orthonormal.1 i, mul_one] at h1
    exact (Complex.re_le_norm (c i)).trans h1
  · rw [hb i, ← hreal i]

end YangMillsMassGap.EigenBasis

namespace YangMillsMassGap.G5C2

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "partition" => YangMillsMassGap.G5B.partitionG G

local notation "sHaar" => YangMillsMassGap.G5C2.sHaarG G

local notation "transferOp" => YangMillsMassGap.G5C2.transferOpG G

local notation "kpow" => YangMillsMassGap.G5C2.kpowG G


open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.EigenBasis

variable {L : ℕ} [NeZero L]

/-- **`tr T^(m+2) = Σ μᵢ^(m+2)`** in an eigenbasis of the Wilson transfer operator, with all
`μᵢ ∈ [0, μ j0]` and `μ j0 = ‖T‖ > 0`. -/
theorem transferOp_eigen_trace {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧
      μ j0 = ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ ∧ 0 < μ j0 ∧
      ∀ m : ℕ, HasSum (fun i => μ i ^ (m + 2)) (∫ a, kpow β (m + 1) (a, a) ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))) := by
  obtain ⟨ι, b, μ, h0, hle, hb⟩ := exists_pos_eigen_hilbertBasis ((YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ)
    (transferOp_isCompactOperator hβ) (transferOp_isPositive hβ)
  obtain ⟨hlam, e, he1, he, -, -⟩ := transferOp_spectral_gap (L := L) hβ
  have he0 : e ≠ 0 := by
    intro h; rw [h, norm_zero] at he1; exact zero_ne_one he1
  obtain ⟨j0, hj0⟩ := exists_index_of_eigen _ (transferOp_isSymmetric hβ) b μ hb he0 he
  refine ⟨ι, μ, j0, h0, fun i => hj0 ▸ hle i, hj0, hj0 ▸ hlam, fun m => ?_⟩
  have hn : ∀ i, inner ℂ (b i) (b i) = 1 := fun i => by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hs := hasSum_trace_transferOp_pow hβ b m
  have hf : (fun i => inner ℂ (b i) ((((YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ) ^ (m + 2)) (b i))) =
      fun i => ((μ i ^ (m + 2) : ℝ) : ℂ) := by
    funext i
    rw [pow_apply_eigen _ (hb i), inner_smul_right, hn i, mul_one]
    push_cast; rfl
  rw [hf] at hs
  exact Complex.hasSum_ofReal.1 hs

/-- **`Z_β = Σ μᵢᴸ`** on the torus `(ℤ/L)⁴`, `L = n + 2`, with `μ` the eigenvalues of the transfer
operator of the spatial torus `(ℤ/L)³` (with multiplicity, in an eigenbasis). -/
theorem partition_eq_eigen_sum {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧
      μ j0 = ‖(YangMillsMassGap.G5C2.transferOpG G (L := n + 2)) hβ‖ ∧ 0 < μ j0 ∧
      HasSum (fun i => μ i ^ (n + 2)) ((YangMillsMassGap.G5B.partitionG G (Site := Torus4D (n + 2))) β) := by
  obtain ⟨ι, μ, j0, h0, hmax, hj0, hpos, hs⟩ := transferOp_eigen_trace (L := n + 2) hβ
  refine ⟨ι, μ, j0, h0, hmax, hj0, hpos, ?_⟩
  rw [partition_eq_trace (n := n + 1) hβ]
  exact hs n

/-- **Transfer input of Lemma R′ in the time direction**: at fixed spatial torus `(ℤ/L)³`,
`t ↦ log tr Tᵗ = log ∫ K^{(t−1)}(a, a) da` is an ordered positive trace representation. -/
theorem ordTraceRep_transfer {β : ℝ} (hβ : 0 ≤ β) :
    RPrime.OrdTraceRep (fun t => Real.log (∫ a, kpow β (t - 1) (a, a) ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))))) := by
  obtain ⟨ι, μ, j0, h0, hmax, -, hpos, hs⟩ := transferOp_eigen_trace (L := L) hβ
  have key : ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (∫ a, kpow β (t - 1) (a, a) ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))) := by
    intro t ht
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
    have e : m + 2 - 1 = m + 1 := by omega
    rw [e]
    exact hs m
  exact ⟨ι, μ, j0, h0, hmax, hpos, fun t ht => (key t ht).summable,
    fun t ht => by rw [(key t ht).tsum_eq]⟩

end YangMillsMassGap.G5C2
