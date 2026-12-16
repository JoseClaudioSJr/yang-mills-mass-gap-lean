import HB096D3Geo

/-! # HB-096r-D3 (slab level): two-factor trace identity (middle exponent `t = 0`) -/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5

noncomputable section

namespace MassGapBridge.Slab

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}
local notation "transferOp" => YangMillsMassGap.R5.transferOpG G
local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G
local notation "slices" => YangMillsMassGap.R5.slicesG G
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- The observable `F₁ ⊗ F₂ ⊗ 1_c` (no transfer step between the two blocks). -/
def obs2 {m₁ m₂ c : ℕ} (F₁ : SlabObs G S m₁ → ℂ) (F₂ : SlabObs G S m₂ → ℂ) :
    SlabObs G S (m₁ + ((m₂ + (c + 1)) + 1)) → ℂ :=
  prodObsC F₁ (prodObsC F₂ (fun _ : SlabObs G S c => (1 : ℂ)))

set_option maxHeartbeats 1000000 in
/-- **Two-factor trace identity.** `Σᵢ ⟪bᵢ, T^{r+1} A_{F₁} A_{F₂} T^{c+1} bᵢ⟫` is the moment of
`F₁ ⊗ F₂ ⊗ 1` on the torus of time extent `r + m₁ + m₂ + c + 4`. -/
theorem hasSum_trace_two {β : ℝ} (hβ : 0 ≤ β) {r m₁ m₂ c : ℕ}
    {F₁ : SlabObs G S m₁ → ℂ} {F₂ : SlabObs G S m₂ → ℂ} (hF₁ : Measurable F₁)
    (hF₂ : Measurable F₂) {C₁ C₂ : ℝ} (hC₁ : ∀ x, ‖F₁ x‖ ≤ C₁) (hC₂ : ∀ x, ‖F₂ x‖ ≤ C₂)
    {ι : Type*} (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => inner ℂ (b i) (((transferOp hβ) ^ (r + 1)) (slabOpC hβ hF₁ hC₁
        (slabOpC hβ hF₂ hC₂ (((transferOp hβ) ^ (c + 1)) (b i))))))
      (((∫ U, placeG G r (Complex.re ∘ obs2 (c := c) F₁ F₂) (slices U) * boltz β U
          ∂(YangMillsMassGap.G5B.haarConfigG G
            (Site := RTorus (r + ((m₁ + ((m₂ + (c + 1)) + 1)) + 2)) S)) : ℝ) : ℂ) +
        Complex.I * ((∫ U, placeG G r (Complex.im ∘ obs2 (c := c) F₁ F₂) (slices U) *
          boltz β U ∂(YangMillsMassGap.G5B.haarConfigG G
            (Site := RTorus (r + ((m₁ + ((m₂ + (c + 1)) + 1)) + 2)) S)) : ℝ) : ℂ)) := by
  have h1' : Measurable fun _ : SlabObs G S c => (1 : ℂ) := measurable_const
  have E : (slabOpC hβ hF₁ hC₁).comp ((slabOpC hβ hF₂ hC₂).comp ((transferOp hβ) ^ (c + 1))) =
      slabOpC hβ (measurable_prodObsC hF₁ (measurable_prodObsC hF₂ h1'))
        (norm_prodObsC_le hC₁ (norm_prodObsC_le hC₂ (C' := 1) (fun _ => by simp))) := by
    rw [← slabOpC_one hβ c, slabOpC_comp, slabOpC_comp]
  have e : ∀ v, slabOpC hβ hF₁ hC₁ (slabOpC hβ hF₂ hC₂ (((transferOp hβ) ^ (c + 1)) v)) =
      slabOpC hβ (measurable_prodObsC hF₁ (measurable_prodObsC hF₂ h1'))
        (norm_prodObsC_le hC₁ (norm_prodObsC_le hC₂ (C' := 1) (fun _ => by simp))) v :=
    fun v => by rw [← E]; rfl
  simp only [e]
  exact hasSum_trace_torus_slabC hβ _ _ b

end MassGapBridge.Slab
