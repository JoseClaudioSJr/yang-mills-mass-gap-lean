import YangMillsMassGap.G5C2_Gap

/-! M1.5-C2a: density of eigenspaces of a positive compact operator.
Use the existing G5 top eigenvalue theorem on the invariant orthogonal
complement. No external dependency and no assumption of a spectral gap. -/
set_option autoImplicit false
noncomputable section
namespace YangMillsMassGap.M1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem positive_eigenspaces_orthogonal_eq_bot (T : E →L[ℂ] E)
    (hc : IsCompactOperator T) (hp : T.IsPositive) :
    (⨆ c : ℂ, (T : Module.End ℂ E).eigenspace c)ᗮ = ⊥ := by
  classical
  let K : Submodule ℂ E := ⨆ c : ℂ, (T : Module.End ℂ E).eigenspace c
  change Kᗮ = ⊥
  have hinv : ∀ x ∈ Kᗮ, T x ∈ Kᗮ := by
    intro x hx
    have hx' : ∀ c : ℂ, x ∈ ((T : Module.End ℂ E).eigenspace c)ᗮ :=
      fun c => Submodule.orthogonal_le (le_iSup (fun c : ℂ =>
        (T : Module.End ℂ E).eigenspace c) c) hx
    change T x ∈ (⨆ c : ℂ, (T : Module.End ℂ E).eigenspace c)ᗮ
    rw [← Submodule.iInf_orthogonal]
    refine Submodule.mem_iInf.2 (fun c => ?_)
    refine Submodule.mem_orthogonal.2 (fun y hy => ?_)
    have hy' : T y = c • y := (Module.End.mem_eigenspace_iff.mp hy)
    rw [← hp.isSymmetric y x, hy', inner_smul_left,
      Submodule.mem_orthogonal.mp (hx' c) y hy, mul_zero]
  let S : Kᗮ →L[ℂ] Kᗮ := T.restrict hinv
  have hSc : IsCompactOperator S := by
    have h := hc.restrict (f := (T : Module.End ℂ E)) hinv
      (Submodule.isClosed_orthogonal K)
    exact h
  have hSp : S.IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      change inner ℂ (T (x : E)) (y : E) = inner ℂ (x : E) (T (y : E))
      exact hp.isSymmetric _ _
    · intro x
      rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      change 0 ≤ RCLike.re (inner ℂ (T (x : E)) (x : E))
      have h := hp.2 (x : E)
      rw [ContinuousLinearMap.reApplyInnerSelf_apply] at h
      exact h
  have hS0 : S = 0 := by
    by_contra hS
    haveI : Nontrivial (Kᗮ : Submodule ℂ E) := by
      by_contra h
      haveI : Subsingleton (Kᗮ : Submodule ℂ E) :=
        not_nontrivial_iff_subsingleton.mp h
      exact hS (Subsingleton.elim _ _)
    obtain ⟨v, hv0, hv⟩ := G5C2.exists_eigenvector_norm hSc hSp hS
    have hve : T (v : E) = (‖S‖ : ℂ) • (v : E) :=
      congrArg Subtype.val hv
    have hvK : (v : E) ∈ K :=
      (le_iSup (fun c : ℂ => (T : Module.End ℂ E).eigenspace c) (‖S‖ : ℂ))
        (Module.End.mem_eigenspace_iff.mpr hve)
    have hz := Submodule.mem_orthogonal.mp v.property (v : E) hvK
    have hvz : (v : E) = 0 := inner_self_eq_zero.mp hz
    exact hv0 (Subtype.ext hvz)
  apply le_antisymm _ bot_le
  intro x hx
  let v : Kᗮ := ⟨x, hx⟩
  have hTx : T x = 0 := by
    have h := congrArg (fun A : Kᗮ →L[ℂ] Kᗮ => (A v : E)) hS0
    exact h
  have hxK : x ∈ K :=
    (le_iSup (fun c : ℂ => (T : Module.End ℂ E).eigenspace c) 0)
      (Module.End.mem_eigenspace_iff.mpr (by simpa using hTx))
  exact Submodule.mem_bot.2 (inner_self_eq_zero.mp (Submodule.mem_orthogonal.mp hx x hxK))

end YangMillsMassGap.M1
#print axioms YangMillsMassGap.M1.positive_eigenspaces_orthogonal_eq_bot
