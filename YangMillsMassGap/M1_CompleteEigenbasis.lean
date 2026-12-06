import YangMillsMassGap.M1_EigenbasisTrace
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! M1.5-C2: construct a complete Hilbert basis of eigenvectors.
The compact spectral density theorem is provided by the pinned Mathlib.
No spectral gap or simplicity of the largest eigenvalue is assumed. -/
set_option autoImplicit false
noncomputable section
namespace YangMillsMassGap.M1

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem compact_eigenspaces_dense (T : E →L[ℂ] E)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric) :
    (⨆ c : ℂ, Module.End.eigenspace (T : Module.End ℂ E) c)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs

/-- A basis of each closed eigenspace gives a complete eigenbasis. -/
theorem exists_complete_eigenbasis (T : E →L[ℂ] E)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (ι : Type (max u 0)) (b : HilbertBasis ι ℂ E) (lam : ι → ℂ),
      ∀ i, T (b i) = lam i • b i := by
  classical
  let K : ℂ → Submodule ℂ E := fun c => Module.End.eigenspace (T : Module.End ℂ E) c
  have hcK (c : ℂ) : IsClosed (K c : Set E) := by
    change IsClosed (Module.End.eigenspace (T : Module.End ℂ E) c : Set E)
    infer_instance
  letI (c : ℂ) : CompleteSpace (K c) := (hcK c).completeSpace_coe
  choose w b hb using (fun c : ℂ => @exists_hilbertBasis ℂ _ (K c) _ _ (inferInstance : CompleteSpace (K c)))
  let ι := Σ c : ℂ, w c
  let v : ι → E := fun i => (b i.1 i.2 : K i.1)
  have hortho : Orthonormal ℂ v := by
    refine ⟨?_, ?_⟩
    · intro i
      exact (b i.1).orthonormal.1 i.2
    · intro i j hij
      rcases i with ⟨c,i⟩
      rcases j with ⟨d,j⟩
      by_cases h : c = d
      · subst d
        have hne : i ≠ j := fun e => hij (by subst j; rfl)
        exact (b c).orthonormal.2 hne
      · have hsym : (T : Module.End ℂ E).IsSymmetric := hs
        exact hsym.orthogonalFamily_eigenspaces h (b c i) (b d j)
  have hspan : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hxi (i : ι) : inner ℂ (v i) x = 0 := by
      have hi : v i ∈ Set.range v := ⟨i, rfl⟩
      have hj : v i ∈ Submodule.span ℂ (Set.range v) := Submodule.subset_span hi
      exact Submodule.inner_right_of_mem_orthogonal hj hx
    have hxK (c : ℂ) : x ∈ (K c)ᗮ := by
      refine (Submodule.mem_orthogonal _ _).2 (fun y hy => ?_)
      let f : K c →L[ℂ] ℂ := (innerSL ℂ x).comp (K c).subtypeL
      have hf (i : w c) : f (b c i) = 0 := by
        change inner ℂ x (v ⟨c,i⟩) = 0
        exact inner_eq_zero_symm.mp (hxi ⟨c,i⟩)
      have hsum := ((b c).hasSum_repr (⟨y,hy⟩ : K c)).mapL f
      have hzero : HasSum (fun i : w c => f ((b c).repr ⟨y,hy⟩ i • b c i)) 0 := by
        have he : (fun i : w c => f ((b c).repr ⟨y,hy⟩ i • b c i)) = fun _ => 0 := by
          funext i
          rw [map_smul, hf, smul_zero]
        rw [he]
        exact hasSum_zero
      have hz : f ⟨y,hy⟩ = 0 := hsum.unique hzero
      exact inner_eq_zero_symm.mp hz
    have hmem : x ∈ (⨆ c, K c)ᗮ := by
      rw [← Submodule.iInf_orthogonal]
      exact (Submodule.mem_iInf (fun c => (K c)ᗮ)).2 hxK
    have hd : (⨆ c, K c)ᗮ = ⊥ := compact_eigenspaces_dense T hc hs
    rwa [hd] at hmem
  let B := HilbertBasis.mkOfOrthogonalEqBot hortho hspan
  refine ⟨ι,B,fun i => i.1,?_⟩
  intro i
  have hB : B i = v i := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hortho hspan) i
  rw [hB]
  exact Module.End.mem_eigenspace_iff.mp (b i.1 i.2).property

end YangMillsMassGap.M1
#print axioms YangMillsMassGap.M1.compact_eigenspaces_dense
#print axioms YangMillsMassGap.M1.exists_complete_eigenbasis
