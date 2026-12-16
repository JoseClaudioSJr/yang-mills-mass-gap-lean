import HB108Word

/-! # HB-108: public identification of the four-block (thermal) moment

* `corr_public`: for any bounded measurable `PublicLocal` observables `I_L`, `I_R` in the two windows
  of `HB097.hasSum_trace_split_place`, `Zpub · ⟨(F_L ⊠ 1) ⊠ F_R⟩ = ∫ I_L I_R e^{−βE}` (re + i im),
  `F = obsAt I` (trace uniqueness, `μ₀ = 1`).
* `four_block_public` (**`smear_tensor_blocks`, k = 4**): the thermal word
  `((F₁ ⊠ 1) ⊠ F₂) ⊠ 1 ⊠ ((F₃ ⊠ 1) ⊠ F₄)` has Wilson moment `∫ I₁I₂I₃I₄ e^{−βE} / Zpub`: two
  applications of `obsAt_word3` (pure locality) reduce it to `corr_public`. No new four-slab
  integral theory. -/

set_option autoImplicit false

noncomputable section

namespace HB108

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  MassGapBridge MassGapBridge.Slab MassGapBridge.Public YangMillsMassGap.PublicBridge

variable (g : YangMills.GaugeGroup)

theorem publicLocal_mul {l : ℕ+} {s₁ s₂ : Finset (YangMills.Site l)}
    {I₁ I₂ : YangMills.Configuration g l → ℂ} (h₁ : PublicLocal g l s₁ I₁)
    (h₂ : PublicLocal g l s₂ I₂) : PublicLocal g l (s₁ ∪ s₂) (fun V => I₁ V * I₂ V) := by
  intro V V' h
  show I₁ V * I₂ V = I₁ V' * I₂ V'
  rw [publicLocal_mono g Finset.subset_union_left h₁ V V' h,
    publicLocal_mono g Finset.subset_union_right h₂ V V' h]

/-- **`HB108.corr_public`.** -/
theorem corr_public (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) {r m₁ m₀ m₂ : ℕ}
    (hr : 1 ≤ r) (l : ℕ+) (hl : l = lw r (m₁ + ((m₀ + (m₂ + 1)) + 1)))
    {sL sR : Finset (YangMills.Site l)}
    (hsL : ∀ s ∈ sL, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1)
    (hsR : ∀ s ∈ sR, r + (m₁ + 1 + (m₀ + 1)) ≤ (s YangMills.timeAxis).val)
    {IL IR : YangMills.Configuration g l → ℂ}
    (hIL : PublicLocal g _ sL IL) (hIR : PublicLocal g _ sR IR)
    (hmL : Measurable IL) (hmR : Measurable IR) {KL KR : ℝ}
    (hKL : ∀ V, ‖IL V‖ ≤ KL) (hKR : ∀ V, ‖IR V‖ ≤ KR) :
    (Zpub g l C β : ℂ) * Slab.wilsonMoment β r
        (Slab.HB104.word3 (HB097.obsAt g l IL r (m := m₁)) m₀
          (HB097.obsAt g l IR (r + (m₁ + 1 + (m₀ + 1))) (m := m₂))) =
      ((∫ V, ((IL * IR) V).re * Real.exp (-β * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ) +
        Complex.I * ((∫ V, ((IL * IR) V).im * Real.exp (-β * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
      ![l.val, l.val, l.val])
  have h1 := HB097.hasSum_trace_split_place g C hβ hr l hl hsL hsR hIL hIR hmL hmR hKL hKR b
  have hlv : l.val = r + ((m₁ + ((m₀ + (m₂ + 1)) + 1)) + 2) := by rw [hl]; rfl
  have hZT := HB097.hasSum_trace_Zpub C hβ l (by omega) b
  rw [← HB106.Kop_one hβ] at hZT
  have hM : r + 1 + ((m₁ + (m₀ + 1)) + (m₂ + 1) + 1) = l.val := by omega
  have hFL := HB097.measurable_obsAt g l hmL r (m := m₁)
  have hFR := HB097.measurable_obsAt g l hmR (r + (m₁ + 1 + (m₀ + 1))) (m := m₂)
  have h2 := Slab.HB104.trace_hat b hM (Slab.HB104.measurable_word3 hFL m₀ hFR)
    (Slab.HB104.norm_word3_le (fun _ => hKL _) m₀ (fun _ => hKR _)) hZT
  rw [← Slab.HB104.hat_word3 hFL hFR (fun _ => hKL _) (fun _ => hKR _) m₀, HB106.hat_one_eq,
    HB106.hat_one_eq, HB106.Kop_one] at h2
  exact h2.unique h1

set_option maxHeartbeats 1000000 in
/-- **`HB108.four_block_public`** (`smear_tensor_blocks`, `k = 4`, public-observable form). The
thermal word made of four explicit public insertions `I₁ … I₄` (windows of widths `m_i+1`, inner
gaps `e₁+1`, `e₃+1`, middle gap `e_v+1`) has
`Zpub · ⟨word⟩ = ∫ (I₁I₂)(I₃I₄) e^{−βE}` (re + i im). -/
theorem four_block_public (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    {r m₁ e₁ m₂ ev m₃ e₃ m₄ : ℕ} (hr : 1 ≤ r) (l : ℕ+)
    (hl : l = lw r (((m₁ + (e₁ + 1)) + (m₂ + 1)) +
      ((ev + (((m₃ + (e₃ + 1)) + (m₄ + 1)) + 1)) + 1)))
    {s₁ s₂ s₃ s₄ : Finset (YangMills.Site l)}
    {I₁ I₂ I₃ I₄ : YangMills.Configuration g l → ℂ}
    (h₁ : PublicLocal g l s₁ I₁) (h₂ : PublicLocal g l s₂ I₂) (h₃ : PublicLocal g l s₃ I₃)
    (h₄ : PublicLocal g l s₄ I₄)
    (hs₁ : ∀ s ∈ s₁, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1)
    (hs₂ : ∀ s ∈ s₂, r + (m₁ + 1 + (e₁ + 1)) ≤ (s YangMills.timeAxis).val ∧
      (s YangMills.timeAxis).val ≤ r + (m₁ + 1 + (e₁ + 1)) + m₂ + 1)
    (hs₃ : ∀ s ∈ s₃, r + (((m₁ + (e₁ + 1)) + (m₂ + 1)) + 1 + (ev + 1)) ≤ (s YangMills.timeAxis).val ∧
      (s YangMills.timeAxis).val ≤ r + (((m₁ + (e₁ + 1)) + (m₂ + 1)) + 1 + (ev + 1)) + m₃ + 1)
    (hs₄ : ∀ s ∈ s₄, r + (((m₁ + (e₁ + 1)) + (m₂ + 1)) + 1 + (ev + 1)) + (m₃ + 1 + (e₃ + 1)) ≤
      (s YangMills.timeAxis).val)
    (hm₁ : Measurable I₁) (hm₂ : Measurable I₂) (hm₃ : Measurable I₃) (hm₄ : Measurable I₄)
    {K₁ K₂ K₃ K₄ : ℝ} (hK₁ : ∀ V, ‖I₁ V‖ ≤ K₁) (hK₂ : ∀ V, ‖I₂ V‖ ≤ K₂)
    (hK₃ : ∀ V, ‖I₃ V‖ ≤ K₃) (hK₄ : ∀ V, ‖I₄ V‖ ≤ K₄) :
    (Zpub g l C β : ℂ) * Slab.wilsonMoment β r
        (Slab.HB104.word3
          (Slab.HB104.word3 (HB097.obsAt g l I₁ r (m := m₁)) e₁
            (HB097.obsAt g l I₂ (r + (m₁ + 1 + (e₁ + 1))) (m := m₂))) ev
          (Slab.HB104.word3
            (HB097.obsAt g l I₃ (r + (((m₁ + (e₁ + 1)) + (m₂ + 1)) + 1 + (ev + 1))) (m := m₃)) e₃
            (HB097.obsAt g l I₄ (r + (((m₁ + (e₁ + 1)) + (m₂ + 1)) + 1 + (ev + 1)) +
              (m₃ + 1 + (e₃ + 1))) (m := m₄)))) =
      ((∫ V, (((fun V => I₁ V * I₂ V) * (fun V => I₃ V * I₄ V)) V).re *
          Real.exp (-β * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ) +
        Complex.I * ((∫ V, (((fun V => I₁ V * I₂ V) * (fun V => I₃ V * I₄ V)) V).im *
          Real.exp (-β * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ) := by
  have hlv : l.val = r + ((((m₁ + (e₁ + 1)) + (m₂ + 1)) +
      ((ev + (((m₃ + (e₃ + 1)) + (m₄ + 1)) + 1)) + 1)) + 2) := by rw [hl]; rfl
  set r' := r + (((m₁ + (e₁ + 1)) + (m₂ + 1)) + 1 + (ev + 1)) with hr'
  have hs₄' : ∀ s ∈ s₄, r' + (m₃ + 1 + (e₃ + 1)) ≤ (s YangMills.timeAxis).val ∧
      (s YangMills.timeAxis).val ≤ r' + (m₃ + 1 + (e₃ + 1)) + m₄ + 1 := fun s hs =>
    ⟨hs₄ s hs, by have := ZMod.val_lt (s YangMills.timeAxis); omega⟩
  rw [obsAt_word3 (g := g) hr (by omega) h₁ h₂ hs₁ hs₂,
    obsAt_word3 (g := g) (by omega) (by omega) h₃ h₄ hs₃ hs₄']
  have hK12 : ∀ V, ‖I₁ V * I₂ V‖ ≤ K₁ * K₂ := fun V => by
    rw [norm_mul]; exact mul_le_mul (hK₁ V) (hK₂ V) (norm_nonneg _) ((norm_nonneg _).trans (hK₁ V))
  have hK34 : ∀ V, ‖I₃ V * I₄ V‖ ≤ K₃ * K₄ := fun V => by
    rw [norm_mul]; exact mul_le_mul (hK₃ V) (hK₄ V) (norm_nonneg _) ((norm_nonneg _).trans (hK₃ V))
  exact corr_public g C hβ hr l hl
    (fun s hs => by
      rcases Finset.mem_union.1 hs with h | h
      · have := hs₁ s h; omega
      · have := hs₂ s h; omega)
    (fun s hs => by
      rcases Finset.mem_union.1 hs with h | h
      · exact (hs₃ s h).1
      · have := hs₄ s h; omega)
    (publicLocal_mul g h₁ h₂) (publicLocal_mul g h₃ h₄) (hm₁.mul hm₂) (hm₃.mul hm₄) hK12 hK34

/-- **Geometry of the single thermal moment** (item 4): with `u = cD − q`, `v = l − cD − q`,
`2q + u + v = l`, and `u, v ≥ 2` as soon as `q + 2 ≤ cD` and `cD + q + 2 ≤ l`. -/
theorem thermal_geometry {q c D l : ℕ} (h1 : q + 2 ≤ c * D) (h2 : c * D + q + 2 ≤ l) :
    2 * q + (c * D - q) + (l - c * D - q) = l ∧ 2 ≤ c * D - q ∧ 2 ≤ l - c * D - q := by
  generalize c * D = M at h1 h2 ⊢
  omega

end HB108
