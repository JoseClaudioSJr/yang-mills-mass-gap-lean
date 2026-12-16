import PonteHb095Base

/-! # HB-095r (D, slab level): a gap `T^{d}` between the two blocks -/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5

noncomputable section

namespace MassGapBridge.Slab

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}
local notation "transferOp" => YangMillsMassGap.R5.transferOpG G
local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- Links of the sub-window `r … r+m₁+1` of any torus. -/
def InSub (r m₁ : ℕ) {n : ℕ} (ℓ : Link (RTorus n S)) : Prop :=
  r ≤ ℓ.site.1.val ∧ ℓ.site.1.val ≤ r + m₁ + 1 ∧ (ℓ.dir = 0 → ℓ.site.1.val ≤ r + m₁)

def LocalSub (r m₁ : ℕ) {n : ℕ} {E : Type*} (I : GaugeConfig G (RTorus n S) → E) : Prop :=
  ∀ U U', (∀ ℓ, InSub r m₁ ℓ → U ℓ = U' ℓ) → I U = I U'

omit [∀ k, NeZero (S k)] in
theorem LocalSub.mono {r m₁ M₁ n : ℕ} {E : Type*} {I : GaugeConfig G (RTorus n S) → E}
    (h : LocalSub r m₁ I) (hm : m₁ ≤ M₁) : LocalSub r M₁ I := fun U U' hU =>
  h U U' fun ℓ hℓ => hU ℓ ⟨hℓ.1, by have := hℓ.2.1; omega, fun h0 => by have := hℓ.2.2 h0; omega⟩

omit [∀ k, NeZero (S k)] in
theorem fillConfig_sub (r tot m₁ : ℕ) (x x' : SlabObs G S tot)
    (h1 : ∀ j : Fin (tot + 2), j.val ≤ m₁ + 1 → x.1 j = x'.1 j)
    (h2 : ∀ j : Fin (tot + 1), j.val ≤ m₁ → x.2 j = x'.2 j)
    (ℓ : Link (RTorus (r + (tot + 2)) S)) (hℓ : InSub r m₁ ℓ) :
    fillConfig r tot x ℓ = fillConfig r tot x' ℓ := by
  obtain ⟨hr, hm, h0'⟩ := hℓ
  unfold fillConfig
  rw [dif_pos hr, dif_pos hr]
  by_cases h0 : ℓ.dir = 0
  · by_cases hk : ℓ.site.1.val - r < tot + 1
    · rw [dif_pos h0, dif_pos h0, dif_pos hk, dif_pos hk]
      rw [h2 ⟨ℓ.site.1.val - r, hk⟩ (by have := h0' h0; show ℓ.site.1.val - r ≤ m₁; omega)]
    · rw [dif_pos h0, dif_pos h0, dif_neg hk, dif_neg hk]
  · rw [dif_neg h0, dif_neg h0]
    rw [h1 ⟨ℓ.site.1.val - r, _⟩ (by show ℓ.site.1.val - r ≤ m₁ + 1; omega)]

variable {m₁ d' m₂ : ℕ}

omit [∀ k, NeZero (S k)] in
/-- The left observable of a sub-window-local `I` reads only the first `m₁ + 2` slices. -/
theorem obsL_dep {r : ℕ}
    {I : GaugeConfig G (RTorus (r + ((m₁ + (d' + 1)) + (m₂ + 1) + 2)) S) → ℂ}
    (hI : LocalSub r m₁ I) (y y' : SlabObs G S (m₁ + (d' + 1)))
    (h : splitL (m₂ := d') y = splitL y') :
    obsL (m₂ := m₂) r I y = obsL r I y' := by
  have h1' := congrArg Prod.fst h
  have h2' := congrArg Prod.snd h
  unfold obsL slabObsOf
  refine hI _ _ fun ℓ hℓ => fillConfig_sub r _ m₁ _ _ (fun j hj => ?_) (fun j hj => ?_) ℓ hℓ
  · simp only [extL, dif_pos (show j.val < m₁ + (d' + 1) + 2 by omega)]
    exact congrFun h1' ⟨j.val, by omega⟩
  · simp only [extL, dif_pos (show j.val < m₁ + (d' + 1) + 1 by omega)]
    exact congrFun h2' ⟨j.val, by omega⟩

omit [∀ k, NeZero (S k)] in
theorem eq_prodObsC_one {a b : ℕ} {F : SlabObs G S (a + (b + 1)) → ℂ}
    (hdep : ∀ y y', splitL (m₂ := b) y = splitL y' → F y = F y') :
    F = prodObsC (F ∘ extL (m₂ := b)) (fun _ : SlabObs G S b => (1 : ℂ)) := by
  funext y
  unfold prodObsC
  rw [mul_one]
  exact hdep _ _ (splitL_extL _).symm

/-- **Padding.** `A_F = A_{F ∘ extL} ∘ T^{b+1}` when `F` reads only the first `a + 2` slices. -/
theorem slabOpC_pad {β : ℝ} (hβ : 0 ≤ β) {a b : ℕ} {F : SlabObs G S (a + (b + 1)) → ℂ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C)
    (hdep : ∀ y y', splitL (m₂ := b) y = splitL y' → F y = F y') :
    slabOpC hβ hF hC = (slabOpC hβ (hF.comp measurable_extL) (fun _ => hC _)).comp
      ((transferOp hβ) ^ (b + 1)) := by
  rw [← slabOpC_one hβ b, slabOpC_comp]
  exact slabOpC_congr hβ (eq_prodObsC_one hdep) _ _ _ _

/-- **Two-slab trace identity with a gap `T^{d'+1}`.** -/
theorem hasSum_trace_window_gap {β : ℝ} (hβ : 0 ≤ β) {r : ℕ}
    {IL IR : GaugeConfig G (RTorus (r + ((m₁ + (d' + 1)) + (m₂ + 1) + 2)) S) → ℂ}
    (hL : LocalSub r m₁ IL) (hR : LocalR r (m₁ + (d' + 1)) m₂ IR)
    (hLm : Measurable IL) (hRm : Measurable IR)
    {CL CR : ℝ} (hCL : ∀ U, ‖IL U‖ ≤ CL) (hCR : ∀ U, ‖IR U‖ ≤ CR) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => inner ℂ (b i) (((transferOp hβ) ^ (r + 1))
        (slabOpC hβ ((measurable_obsL (m₂ := m₂) hLm).comp (measurable_extL (m₂ := d')))
            (fun _ => norm_obsL_le hCL _)
          (((transferOp hβ) ^ (d' + 1))
            (slabOpC hβ (measurable_obsR (m₁ := m₁ + (d' + 1)) hRm) (norm_obsR_le hCR) (b i))))))
      (((∫ U, (IL U * IR U).re * boltz β U ∂(YangMillsMassGap.G5B.haarConfigG G
          (Site := RTorus (r + ((m₁ + (d' + 1)) + (m₂ + 1) + 2)) S)) : ℝ) : ℂ) +
        Complex.I * ((∫ U, (IL U * IR U).im * boltz β U ∂(YangMillsMassGap.G5B.haarConfigG G
          (Site := RTorus (r + ((m₁ + (d' + 1)) + (m₂ + 1) + 2)) S)) : ℝ) : ℂ)) := by
  have hL' : LocalL r (m₁ + (d' + 1)) m₂ IL := hL.mono (by omega)
  have h := hasSum_trace_window_split hβ hL' hR hLm hRm hCL hCR b
  rw [slabOpC_pad hβ (measurable_obsL hLm) (norm_obsL_le hCL)
    (fun y y' hy => obsL_dep hL y y' hy)] at h
  exact h

end MassGapBridge.Slab
