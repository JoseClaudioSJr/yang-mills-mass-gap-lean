import HB096Final

/-! # HB-096r (D, slab level): the positive forms are torus moments of slab observables -/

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

/-- The observable `F₁ ⊗ 1_a ⊗ F₂ ⊗ 1_c` on one slab of `m₁ + a + m₂ + c + 3` steps. -/
def obs3 {m₁ a m₂ c : ℕ} (F₁ : SlabObs G S m₁ → ℂ) (F₂ : SlabObs G S m₂ → ℂ) :
    SlabObs G S (m₁ + ((a + ((m₂ + (c + 1)) + 1)) + 1)) → ℂ :=
  prodObsC F₁ (prodObsC (fun _ : SlabObs G S a => (1 : ℂ))
    (prodObsC F₂ (fun _ : SlabObs G S c => (1 : ℂ))))

set_option maxHeartbeats 1000000 in
/-- **Three-factor trace identity.** `Σᵢ ⟪bᵢ, T^{r+1} A_{F₁} T^{a+1} A_{F₂} T^{c+1} bᵢ⟫` is the
moment of `F₁ ⊗ 1 ⊗ F₂ ⊗ 1` on the torus of time extent `r + m₁ + a + m₂ + c + 5`. -/
theorem hasSum_trace_three {β : ℝ} (hβ : 0 ≤ β) {r m₁ a m₂ c : ℕ}
    {F₁ : SlabObs G S m₁ → ℂ} {F₂ : SlabObs G S m₂ → ℂ} (hF₁ : Measurable F₁)
    (hF₂ : Measurable F₂) {C₁ C₂ : ℝ} (hC₁ : ∀ x, ‖F₁ x‖ ≤ C₁) (hC₂ : ∀ x, ‖F₂ x‖ ≤ C₂)
    {ι : Type*} (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => inner ℂ (b i) (((transferOp hβ) ^ (r + 1)) (slabOpC hβ hF₁ hC₁
        (((transferOp hβ) ^ (a + 1)) (slabOpC hβ hF₂ hC₂ (((transferOp hβ) ^ (c + 1)) (b i)))))))
      (((∫ U, placeG G r (Complex.re ∘ obs3 (a := a) (c := c) F₁ F₂) (slices U) * boltz β U
          ∂(YangMillsMassGap.G5B.haarConfigG G
            (Site := RTorus (r + ((m₁ + ((a + ((m₂ + (c + 1)) + 1)) + 1)) + 2)) S)) : ℝ) : ℂ) +
        Complex.I * ((∫ U, placeG G r (Complex.im ∘ obs3 (a := a) (c := c) F₁ F₂) (slices U) *
          boltz β U ∂(YangMillsMassGap.G5B.haarConfigG G
            (Site := RTorus (r + ((m₁ + ((a + ((m₂ + (c + 1)) + 1)) + 1)) + 2)) S)) : ℝ) : ℂ)) := by
  have h1 : Measurable fun _ : SlabObs G S a => (1 : ℂ) := measurable_const
  have h1' : Measurable fun _ : SlabObs G S c => (1 : ℂ) := measurable_const
  have E : (slabOpC hβ hF₁ hC₁).comp ((((transferOp hβ) ^ (a + 1))).comp
      ((slabOpC hβ hF₂ hC₂).comp ((transferOp hβ) ^ (c + 1)))) =
      slabOpC hβ (measurable_prodObsC hF₁ (measurable_prodObsC h1 (measurable_prodObsC hF₂ h1')))
        (norm_prodObsC_le hC₁ (norm_prodObsC_le (C := 1) (fun _ => by simp)
          (norm_prodObsC_le hC₂ (C' := 1) (fun _ => by simp)))) := by
    rw [← slabOpC_one hβ a, ← slabOpC_one hβ c, slabOpC_comp, slabOpC_comp, slabOpC_comp]
  have e : ∀ v, slabOpC hβ hF₁ hC₁ (((transferOp hβ) ^ (a + 1))
      (slabOpC hβ hF₂ hC₂ (((transferOp hβ) ^ (c + 1)) v))) =
      slabOpC hβ (measurable_prodObsC hF₁ (measurable_prodObsC h1 (measurable_prodObsC hF₂ h1')))
        (norm_prodObsC_le hC₁ (norm_prodObsC_le (C := 1) (fun _ => by simp)
          (norm_prodObsC_le hC₂ (C' := 1) (fun _ => by simp)))) v := fun v => by
    rw [← E]; rfl
  simp only [e]
  exact hasSum_trace_torus_slabC hβ _ _ b

/-- **`Q_L` is a torus moment**: `Σᵢ ⟪bᵢ, T² A_F T^{2(j'+1)} A_{ΘF} T² bᵢ⟫` is the moment of
`F ⊗ 1 ⊗ ΘF ⊗ 1` on the torus of time extent `2 m₁ + 2(j'+1) + 6` (reflection-symmetric). -/
theorem hasSum_QL {β : ℝ} (hβ : 0 ≤ β) {m₁ j' : ℕ} {F : SlabObs G S m₁ → ℂ}
    (hF : Measurable F) {K : ℝ} (hK : ∀ x, ‖F x‖ ≤ K) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => inner ℂ (b i) (((transferOp hβ) ^ (1 + 1)) (slabOpC hβ hF hK
        (((transferOp hβ) ^ ((j' + 1) + (j' + 1))) (slabOpC hβ (measurable_reflC hF)
          (norm_reflect_le hK) (((transferOp hβ) ^ (1 + 1)) (b i)))))))
      (((∫ U, placeG G 1 (Complex.re ∘ obs3 (a := j' + j' + 1) (c := 1) F (reflC F)) (slices U) *
          boltz β U ∂(YangMillsMassGap.G5B.haarConfigG G
            (Site := RTorus (1 + ((m₁ + (((j' + j' + 1) + ((m₁ + (1 + 1)) + 1)) + 1)) + 2)) S)) :
              ℝ) : ℂ) +
        Complex.I * ((∫ U, placeG G 1 (Complex.im ∘ obs3 (a := j' + j' + 1) (c := 1) F (reflC F))
          (slices U) * boltz β U ∂(YangMillsMassGap.G5B.haarConfigG G
            (Site := RTorus (1 + ((m₁ + (((j' + j' + 1) + ((m₁ + (1 + 1)) + 1)) + 1)) + 2)) S)) :
              ℝ) : ℂ)) := by
  have e : (j' + 1) + (j' + 1) = (j' + j' + 1) + 1 := by omega
  rw [e]
  exact hasSum_trace_three hβ (r := 1) hF (measurable_reflC hF) hK (norm_reflect_le hK) b

/-- **`Q_R` is a torus moment**: `Σᵢ ⟪bᵢ, T^{e+1} A_{ΘF} T^{2(k'+1)} A_F T^{e+1} bᵢ⟫` is the
moment of `ΘF ⊗ 1 ⊗ F ⊗ 1` on the torus of time extent `2 m₂ + 2(k'+1) + 2(e+1) + 2`. -/
theorem hasSum_QR {β : ℝ} (hβ : 0 ≤ β) {m₂ k' e : ℕ} {F : SlabObs G S m₂ → ℂ}
    (hF : Measurable F) {K : ℝ} (hK : ∀ x, ‖F x‖ ≤ K) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => inner ℂ (b i) (((transferOp hβ) ^ (e + 1)) (slabOpC hβ (measurable_reflC hF)
        (norm_reflect_le hK) (((transferOp hβ) ^ ((k' + 1) + (k' + 1)))
          (slabOpC hβ hF hK (((transferOp hβ) ^ (e + 1)) (b i)))))))
      (((∫ U, placeG G e (Complex.re ∘ obs3 (a := k' + k' + 1) (c := e) (reflC F) F) (slices U) *
          boltz β U ∂(YangMillsMassGap.G5B.haarConfigG G
            (Site := RTorus (e + ((m₂ + (((k' + k' + 1) + ((m₂ + (e + 1)) + 1)) + 1)) + 2)) S)) :
              ℝ) : ℂ) +
        Complex.I * ((∫ U, placeG G e (Complex.im ∘ obs3 (a := k' + k' + 1) (c := e) (reflC F) F)
          (slices U) * boltz β U ∂(YangMillsMassGap.G5B.haarConfigG G
            (Site := RTorus (e + ((m₂ + (((k' + k' + 1) + ((m₂ + (e + 1)) + 1)) + 1)) + 2)) S)) :
              ℝ) : ℂ)) := by
  have e' : (k' + 1) + (k' + 1) = (k' + k' + 1) + 1 := by omega
  rw [e']
  exact hasSum_trace_three hβ (r := e) (measurable_reflC hF) hF (norm_reflect_le hK) hK b

end MassGapBridge.Slab
