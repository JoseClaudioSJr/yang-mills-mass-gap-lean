import HB106Smear

/-! # HB-106 (reference moments): `M_A` is the reflected public smear

`HB106.ref_moment_smear`: the reference moment of HB-106, the Wilson moment of the composite
`(F_L ⊠ 1_{d₀}) ⊠ F_L♯` (slab reflection `F♯ = conj ∘ F ∘ Θ`), equals the smeared public moment of
`sobs_L` with its explicit public reflection `J = sobs (starToken ∘ lab_L) (wRef w_L c₀ b_R) 0`
(HB-097 B1+B2, `left_adjoint_eq_refl`), with positive separation `d₀ = m₀ + 1`. Exact, eventually in
the mesh (as `left_adjoint_eq_refl`). -/

set_option autoImplicit false

noncomputable section

namespace HB106

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  MassGapBridge MassGapBridge.Slab MassGapBridge.Public YangMillsMassGap.PublicBridge

variable {g : YangMills.GaugeGroup} {B : YangMills.Maxwell.Reference g} {C : YangMills.WilsonFamily g}

/-- Two words with the same normalized operator have the same Wilson moment (trace uniqueness). -/
theorem wilsonMoment_eq_of_hat_eq {l : ℕ+} {β : ℝ} (hβ : 0 ≤ β) {r m : ℕ}
    (hM : r + 1 + (m + 1) = l.val) (h3 : 3 ≤ l.val)
    {F F' : SlabObs (toUGroup g) ![l.val, l.val, l.val] m → ℂ} (hF : Measurable F)
    (hF' : Measurable F') {c c' : ℝ} (hc : ∀ x, ‖F x‖ ≤ c) (hc' : ∀ x, ‖F' x‖ ≤ c')
    (h : Slab.HB104.hat 1 hβ hF hc = Slab.HB104.hat 1 hβ hF' hc') (C : YangMills.WilsonFamily g) :
    Slab.wilsonMoment β r F = Slab.wilsonMoment β r F' := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
      ![l.val, l.val, l.val])
  have hZT := HB097.hasSum_trace_Zpub C hβ l h3 b
  rw [← Kop_one hβ] at hZT
  have h1 := Slab.HB104.trace_hat b hM hF hc hZT
  have h2 := Slab.HB104.trace_hat b hM hF' hc' hZT
  rw [h] at h1
  have hZ0 : (Zpub g l C β : ℂ) ≠ 0 := by exact_mod_cast (Zpub_pos g _ C hβ).ne'
  exact mul_left_cancel₀ hZ0 (h1.unique h2)

set_option maxHeartbeats 1000000 in
/-- **`HB106.ref_moment_smear`.** -/
theorem ref_moment_smear (D : YangMills.Wilson.WilsonData B C)
    (hreg : YangMills.WilsonRegularity C) (st : C.Token → Finset (YangMills.Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : YangMills.Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    {n : ℕ} (labL : Fin n → C.Token) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (p : ℕ) (hβ : 0 ≤ C.beta N p) {r₀ M m₀ : ℕ} (hr₀ : 1 ≤ r₀)
      (hl : C.period p * C.denominator N = lw r₀ (M + ((m₀ + (M + 1)) + 1)))
      (wL : (Fin n → YangMills.Site (C.period p * C.denominator N)) → ℂ)
      (c₀ : YangMills.Site (C.period p * C.denominator N))
      (hsL : ∀ s ∈ HB097.sobsSites C N p st labL wL c₀,
        r₀ ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r₀ + M + 1)
      (hsJ : ∀ s ∈ HB097.sobsSites C N p st (fun i => D.starToken (labL i))
          (HB097.wRef wL c₀ (HB097.bRefl (C.period p * C.denominator N) r₀ M m₀)) 0,
        r₀ + (M + 1 + (m₀ + 1)) ≤ (s YangMills.timeAxis).val)
      {K : ℝ} (hK : ∀ V, ‖HB097.sobs C N p labL wL c₀ V‖ ≤ K)
      (hJK : ∀ V, ‖HB097.sobs C N p (fun i => D.starToken (labL i))
        (HB097.wRef wL c₀ (HB097.bRefl (C.period p * C.denominator N) r₀ M m₀)) 0 V‖ ≤ K),
      Slab.wilsonMoment (C.beta N p) r₀
          (Slab.HB104.word3 (HB097.obsAt g (C.period p * C.denominator N)
              (HB097.sobs C N p labL wL c₀) r₀ (m := M)) m₀
            (Slab.HB104.refl (HB097.obsAt g (C.period p * C.denominator N)
              (HB097.sobs C N p labL wL c₀) r₀ (m := M)))) =
        ∑ xL, ∑ xR, wL xL *
          HB097.wRef wL c₀ (HB097.bRefl (C.period p * C.denominator N) r₀ M m₀) xR *
          C.finiteMoment N p (Fin.append labL (fun i => D.starToken (labL i)))
            (Fin.append (fun i => xL i + c₀) (fun j => xR j + 0)) := by
  filter_upwards [HB097.left_adjoint_eq_refl D hreg st hst labL] with N hN
  intro p hβ r₀ M m₀ hr₀ hl wL c₀ hsL hsJ K hK hJK
  have hadj := hN p hβ hr₀ hl wL c₀ hsL hK hJK
  have hFL := HB097.measurable_obsAt g _ (HB097.measurable_sobs C hreg N p labL wL c₀) r₀ (m := M)
  have hFJ := HB097.measurable_obsAt g _ (HB097.measurable_sobs C hreg N p
    (fun i => D.starToken (labL i))
    (HB097.wRef wL c₀ (HB097.bRefl (C.period p * C.denominator N) r₀ M m₀)) 0)
    (r₀ + (M + 1 + (m₀ + 1))) (m := M)
  have hlv : (C.period p * C.denominator N).val = r₀ + (M + ((m₀ + (M + 1)) + 1) + 2) := by
    rw [hl]; rfl
  have hM : r₀ + 1 + ((M + (m₀ + 1)) + (M + 1) + 1) = (C.period p * C.denominator N).val := by
    omega
  -- the two words have the same operator
  have hop : Slab.HB104.hat 1 hβ (Slab.HB104.measurable_word3 hFL m₀ (Slab.HB104.measurable_refl hFL))
        (Slab.HB104.norm_word3_le (fun _ => hK _) m₀ (Slab.norm_reflect_le (fun _ => hK _))) =
      Slab.HB104.hat 1 hβ (Slab.HB104.measurable_word3 hFL m₀ hFJ)
        (Slab.HB104.norm_word3_le (fun _ => hK _) m₀ (fun _ => hJK _)) := by
    have e1 := Slab.HB104.hat_word3 (μ₀ := 1) (hβ := hβ) hFL (Slab.HB104.measurable_refl hFL)
      (fun _ => hK _) (Slab.norm_reflect_le (fun _ => hK _)) m₀
    have e2 := Slab.HB104.hat_word3 (μ₀ := 1) (hβ := hβ) hFL hFJ (fun _ => hK _) (fun _ => hJK _) m₀
    have e3 := Slab.HB104.hat_adjoint (μ₀ := 1) (hβ := hβ) hFL (fun _ => hK _)
    rw [← e1, ← e2, ← e3]
    simp only [hat_one_eq]
    rw [hadj]
  rw [wilsonMoment_eq_of_hat_eq hβ hM (by omega) _ _ _ _ hop C]
  exact corr_smear C hreg st hst hr₀ N p hβ hl labL _ wL _ c₀ 0 hsL hsJ hK hJK

end HB106
