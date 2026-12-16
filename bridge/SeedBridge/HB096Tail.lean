import HB096Refl

/-! # HB-096r (B, slab level): the right block reads only a sub-window; tail `T^{e+1}` -/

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
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

omit [∀ k, NeZero (S k)] in
/-- A sub-window-local observable at offset `r+M+1` is right-local. -/
theorem LocalSub.toLocalR {r M m₂s m₂ : ℕ} (hm : m₂s ≤ m₂) {E : Type*}
    {I : GaugeConfig G (RTorus (r + (M + (m₂ + 1) + 2)) S) → E}
    (h : LocalSub (r + M + 1) m₂s I) : LocalR r M m₂ I := fun U U' hU =>
  h U U' fun ℓ hℓ => hU ℓ ⟨hℓ.1, fun h0 => by have := hℓ.2.2 h0; omega⟩

omit [∀ k, NeZero (S k)] in
/-- The right observable of a sub-window-local `I` reads only the first `m₂s + 2` slices. -/
theorem obsR_dep {r M m₂s e : ℕ}
    {I : GaugeConfig G (RTorus (r + (M + ((m₂s + (e + 1)) + 1) + 2)) S) → ℂ}
    (hI : LocalSub (r + M + 1) m₂s I) (y y' : SlabObs G S (m₂s + (e + 1)))
    (h : splitL (m₂ := e) y = splitL y') :
    obsR (m₁ := M) r I y = obsR (m₁ := M) r I y' := by
  have h1' := congrArg Prod.fst h
  have h2' := congrArg Prod.snd h
  unfold obsR slabObsOf
  refine hI _ _ fun ℓ hℓ => ?_
  obtain ⟨ha, hb, hc⟩ := hℓ
  have ht : ℓ.site.1.val < r + (M + ((m₂s + (e + 1)) + 1) + 2) := ZMod.val_lt _
  unfold fillConfig
  rw [dif_pos (by omega : r ≤ ℓ.site.1.val), dif_pos (by omega : r ≤ ℓ.site.1.val)]
  by_cases h0 : ℓ.dir = 0
  · have := hc h0
    rw [dif_pos h0, dif_pos h0, dif_pos (by omega), dif_pos (by omega)]
    simp only [extR, dif_pos (show M + 1 ≤ ℓ.site.1.val - r by omega)]
    have := congrFun (congrFun h2' ⟨ℓ.site.1.val - r - (M + 1), by omega⟩) ℓ.site.2
    simpa only [splitL] using this
  · rw [dif_neg h0, dif_neg h0]
    simp only [extR, dif_pos (show M + 1 ≤ ℓ.site.1.val - r by omega)]
    have := congrFun (congrFun h1' ⟨ℓ.site.1.val - r - (M + 1), by omega⟩)
      (ℓ.site.2, ℓ.dir.pred h0)
    simpa only [splitL] using this

variable {m₁ d' m₂s e : ℕ}

/-- **Two-slab trace identity with gap and tail**:
`Σᵢ ⟪bᵢ, T^{r+1} A_{F_L} T^{d'+1} A_{F_R} T^{e+1} bᵢ⟫ = ∫ I_L I_R e^{-βS}`, the right block
occupying only the sub-window `[r+M+1, r+M+m₂s+2]`. -/
theorem hasSum_trace_window_gap_tail {β : ℝ} (hβ : 0 ≤ β) {r : ℕ}
    {IL IR : GaugeConfig G (RTorus (r + ((m₁ + (d' + 1)) + ((m₂s + (e + 1)) + 1) + 2)) S) → ℂ}
    (hL : LocalSub r m₁ IL) (hR : LocalSub (r + (m₁ + (d' + 1)) + 1) m₂s IR)
    (hLm : Measurable IL) (hRm : Measurable IR)
    {CL CR : ℝ} (hCL : ∀ U, ‖IL U‖ ≤ CL) (hCR : ∀ U, ‖IR U‖ ≤ CR) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => inner ℂ (b i) (((transferOp hβ) ^ (r + 1))
        (slabOpC hβ ((measurable_obsL (m₂ := m₂s + (e + 1)) hLm).comp (measurable_extL (m₂ := d')))
            (fun _ => norm_obsL_le hCL _)
          (((transferOp hβ) ^ (d' + 1))
            (slabOpC hβ ((measurable_obsR (m₁ := m₁ + (d' + 1)) hRm).comp
                (measurable_extL (m₂ := e))) (fun _ => norm_obsR_le hCR _)
              (((transferOp hβ) ^ (e + 1)) (b i)))))))
      (((∫ U, (IL U * IR U).re * boltz β U ∂(YangMillsMassGap.G5B.haarConfigG G
          (Site := RTorus (r + ((m₁ + (d' + 1)) + ((m₂s + (e + 1)) + 1) + 2)) S)) : ℝ) : ℂ) +
        Complex.I * ((∫ U, (IL U * IR U).im * boltz β U ∂(YangMillsMassGap.G5B.haarConfigG G
          (Site := RTorus (r + ((m₁ + (d' + 1)) + ((m₂s + (e + 1)) + 1) + 2)) S)) : ℝ) : ℂ)) := by
  have hR' : LocalR r (m₁ + (d' + 1)) (m₂s + (e + 1)) IR := hR.toLocalR (by omega)
  have h := hasSum_trace_window_gap hβ hL hR' hLm hRm hCL hCR b
  rw [slabOpC_pad hβ (measurable_obsR hRm) (norm_obsR_le hCR)
    (fun y y' hy => obsR_dep hR y y' hy)] at h
  simpa only [ContinuousLinearMap.comp_apply] using h

end MassGapBridge.Slab
