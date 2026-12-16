import HB106W
import HB097Pair

/-! # HB-106 (smear layer): the HB-104 correlation *is* the HB-097 public smear

`HB106.corr_smear`: for the explicit slab observables of HB-097 (`F = obsAt (sobs …)`), the
Wilson moment of the composite `(F_L ⊠ 1_{m₀+1}) ⊠ F_R` used in HB-104/HB-106 equals the smeared
public moment `Σ_{x_L,x_R} w_L w_R ⟨Π I⟩` (exact, no limit), by uniqueness of the trace:
`trace_hat` (with `μ₀ = 1`) against `HB097.smear_split`. -/

set_option autoImplicit false

noncomputable section

namespace HB106

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  MassGapBridge MassGapBridge.Slab MassGapBridge.Public YangMillsMassGap.PublicBridge

variable {g : YangMills.GaugeGroup}

theorem Kop_one {l : ℕ+} {β : ℝ} (hβ : 0 ≤ β) :
    Slab.Kop (G := toUGroup g) (S := ![l.val, l.val, l.val]) 1 hβ =
      YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![l.val, l.val, l.val]) hβ := by
  simp [Slab.Kop]

theorem hat_one_eq {l : ℕ+} {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    {F : SlabObs (toUGroup g) ![l.val, l.val, l.val] m → ℂ} (hF : Measurable F) {c : ℝ}
    (hc : ∀ x, ‖F x‖ ≤ c) : Slab.HB104.hat 1 hβ hF hc = slabOpC hβ hF hc := by
  simp [Slab.HB104.hat]

/-- **`HB106.corr_smear`** (`k = 2` of `smear_tensor_blocks`, trace form): the HB-104 correlation
of the HB-097 explicit observables is the smeared public moment. -/
theorem corr_smear (C : YangMills.WilsonFamily g) (hreg : YangMills.WilsonRegularity C)
    (st : C.Token → Finset (YangMills.Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : YangMills.Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    {r m₁ m₀ m₂ : ℕ} (hr : 1 ≤ r) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (hl : C.period p * C.denominator N = lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))) {a bn : ℕ}
    (labL : Fin a → C.Token) (labR : Fin bn → C.Token)
    (wL : (Fin a → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (wR : (Fin bn → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (cL cR : YangMills.Site (C.period p * C.denominator N))
    (hsL : ∀ s ∈ HB097.sobsSites C N p st labL wL cL,
      r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1)
    (hsR : ∀ s ∈ HB097.sobsSites C N p st labR wR cR,
      r + (m₁ + 1 + (m₀ + 1)) ≤ (s YangMills.timeAxis).val)
    {KL KR : ℝ} (hKL : ∀ V, ‖HB097.sobs C N p labL wL cL V‖ ≤ KL)
    (hKR : ∀ V, ‖HB097.sobs C N p labR wR cR V‖ ≤ KR) :
    Slab.wilsonMoment (C.beta N p) r
        (Slab.HB104.word3 (HB097.obsAt g (C.period p * C.denominator N)
            (HB097.sobs C N p labL wL cL) r (m := m₁)) m₀
          (HB097.obsAt g (C.period p * C.denominator N) (HB097.sobs C N p labR wR cR)
            (r + (m₁ + 1 + (m₀ + 1))) (m := m₂))) =
      ∑ xL, ∑ xR, wL xL * wR xR * C.finiteMoment N p (Fin.append labL labR)
        (Fin.append (fun i => xL i + cL) (fun j => xR j + cR)) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
      ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
        (C.period p * C.denominator N).val])
  have h1 := HB097.smear_split C hreg st hst hr N p hβ hl labL labR wL wR cL cR hsL hsR hKL hKR b
  have hlv : (C.period p * C.denominator N).val = r + ((m₁ + ((m₀ + (m₂ + 1)) + 1)) + 2) := by
    rw [hl]; rfl
  have hZT := HB097.hasSum_trace_Zpub C hβ (C.period p * C.denominator N) (by omega) b
  rw [← Kop_one hβ] at hZT
  have hM : r + 1 + ((m₁ + (m₀ + 1)) + (m₂ + 1) + 1) = (C.period p * C.denominator N).val := by
    omega
  have hFL := HB097.measurable_obsAt g _ (HB097.measurable_sobs C hreg N p labL wL cL) r (m := m₁)
  have hFR := HB097.measurable_obsAt g _ (HB097.measurable_sobs C hreg N p labR wR cR)
    (r + (m₁ + 1 + (m₀ + 1))) (m := m₂)
  have h2 := Slab.HB104.trace_hat b hM (Slab.HB104.measurable_word3 hFL m₀ hFR)
    (Slab.HB104.norm_word3_le (fun _ => hKL _) m₀ (fun _ => hKR _)) hZT
  rw [← Slab.HB104.hat_word3 hFL hFR (fun _ => hKL _) (fun _ => hKR _) m₀, hat_one_eq, hat_one_eq,
    Kop_one] at h2
  have h3 := h2.unique h1
  have hZ0 : (Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) ≠ 0 := by
    exact_mod_cast (Zpub_pos g _ C hβ).ne'
  exact mul_left_cancel₀ hZ0 h3

end HB106
