import HB114X

/-! # HB-114 (O-108, part 2): the four-slab moment `H₁` is a Wilson moment

Slab calculus of HB-104 (`hat`, `hat_word3`, `trace_hat`), with `K = Kop μ₀`, `X = hat F_R` and
`X† = hat F_L`:
`C = X† K^{e+1} X = hat W`, `W = (F_L ⊠ 1_{e+1}) ⊠ F_R`, `C K^{ev+1} C = hat ((W ⊠ 1_{ev+1}) ⊠ W)`, and
`Σᵢ λᵢ^{r+1} Re⟪C bᵢ, K^{ev+1} C bᵢ⟫ = Re(Z_M · ⟨(W ⊠ 1) ⊠ W⟩)` (`fourSlab_hasSum`). Exact; no
bound. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open MassGapBridge MassGapBridge.Slab MassGapBridge.Slab.HB104
open scoped InnerProductSpace

noncomputable section

namespace HB114

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- **O-108 core.** -/
theorem fourSlab_hasSum {ι : Type} (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG G S))
    {μ₀ β : ℝ} (hβ : 0 ≤ β) (lam : ι → ℝ)
    (hK : ∀ i, Kop (G := G) (S := S) μ₀ hβ (b i) = (lam i : ℂ) • b i)
    (hKs : (Kop (G := G) (S := S) μ₀ hβ).IsSymmetric)
    {mL mR : ℕ} {FL : SlabObs G S mL → ℂ} {FR : SlabObs G S mR → ℂ}
    (hFL : Measurable FL) (hFR : Measurable FR) {cL cR : ℝ}
    (hcL : ∀ x, ‖FL x‖ ≤ cL) (hcR : ∀ x, ‖FR x‖ ≤ cR)
    (hadj : ContinuousLinearMap.adjoint (hat μ₀ hβ hFR hcR) = hat μ₀ hβ hFL hcL)
    (e ev r : ℕ) {M : ℕ}
    (hM : r + 1 + (((((mL + (e + 1)) + (mR + 1)) + (ev + 1)) + (((mL + (e + 1)) + (mR + 1)) + 1)) + 1) = M)
    {Zc : ℂ} (hZ : HasSum (fun i => ⟪b i, ((Kop (G := G) (S := S) μ₀ hβ) ^ M) (b i)⟫_ℂ) Zc) :
    HasSum (fun i => lam i ^ (r + 1) *
        RCLike.re ⟪(ContinuousLinearMap.adjoint (hat μ₀ hβ hFR hcR) *
            (Kop (G := G) (S := S) μ₀ hβ) ^ (e + 1) * hat μ₀ hβ hFR hcR) (b i),
          ((Kop (G := G) (S := S) μ₀ hβ) ^ (ev + 1))
            ((ContinuousLinearMap.adjoint (hat μ₀ hβ hFR hcR) *
              (Kop (G := G) (S := S) μ₀ hβ) ^ (e + 1) * hat μ₀ hβ hFR hcR) (b i))⟫_ℂ)
      (Zc * wilsonMoment (G := G) (S := S) β r
        (word3 (word3 FL e FR) ev (word3 FL e FR))).re := by
  set K := Kop (G := G) (S := S) μ₀ hβ with hKdef
  set X := hat μ₀ hβ hFR hcR with hX
  set Cop := ContinuousLinearMap.adjoint X * K ^ (e + 1) * X with hCop
  have hKs' : ∀ x y, ⟪K x, y⟫_ℂ = ⟪x, K y⟫_ℂ := fun x y => hKs x y
  -- `C` is self-adjoint
  have hKsa : IsSelfAdjoint K := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 hKs
  have hCsa : IsSelfAdjoint Cop := by
    have h := (hKsa.pow (e + 1)).conjugate' X
    rwa [ContinuousLinearMap.star_eq_adjoint] at h
  -- `C = hat W`, `C K^{ev+1} C = hat ((W ⊠ 1) ⊠ W)`
  have hW : Cop = hat μ₀ hβ (measurable_word3 hFL e hFR) (norm_word3_le hcL e hcR) := by
    rw [hCop, hadj]
    exact hat_word3 hFL hFR hcL hcR e
  have hCC : Cop * K ^ (ev + 1) * Cop =
      hat μ₀ hβ (measurable_word3 (measurable_word3 hFL e hFR) ev (measurable_word3 hFL e hFR))
        (norm_word3_le (norm_word3_le hcL e hcR) ev (norm_word3_le hcL e hcR)) := by
    rw [hW]
    exact hat_word3 _ _ _ _ ev
  have htr := trace_hat b (m := (((mL + (e + 1)) + (mR + 1)) + (ev + 1)) +
    (((mL + (e + 1)) + (mR + 1)) + 1)) hM (measurable_word3 (measurable_word3 hFL e hFR) ev
    (measurable_word3 hFL e hFR))
    (norm_word3_le (norm_word3_le hcL e hcR) ev (norm_word3_le hcL e hcR)) hZ
  rw [← hCC] at htr
  have hre := htr.mapL Complex.reCLM
  refine hre.congr_fun fun i => ?_
  simp only [Complex.reCLM_apply]
  have e1 : ⟪Cop (b i), (K ^ (ev + 1)) (Cop (b i))⟫_ℂ =
      ⟪b i, (Cop * K ^ (ev + 1) * Cop) (b i)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hCsa.adjoint_eq]
    rfl
  rw [e1, HB097P.inner_basis_pow b K lam hKs' hK (r + 1) i, Complex.re_ofReal_mul]
  rfl

end HB114
