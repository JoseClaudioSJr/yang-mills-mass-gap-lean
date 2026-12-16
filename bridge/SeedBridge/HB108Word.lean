import HB106Ref

/-! # HB-108: `obsAt_word3` — two public windows are one public observable

Pure restriction identity (no integration, no positivity, no seed): if `I_L`, `I_R` are
`PublicLocal` on site sets whose times lie in the left window `[a, a+m₁+1]` and the right window
`[b, b+m₂+1]`, `b = a + (m₁+1) + (e+1)`, then the composite slab observable
`(obsAt I_L a ⊠ 1_{e+1}) ⊠ obsAt I_R b` equals `obsAt (I_L · I_R) a`. -/

set_option autoImplicit false

noncomputable section

namespace HB108

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  MassGapBridge MassGapBridge.Slab MassGapBridge.Public YangMillsMassGap.PublicBridge

variable (g : YangMills.GaugeGroup)

/-- **Public locality ⇒ locality on the R5 links of an interior window** `[a, a+m+1]`
(generalizes `windowLocal_of_publicLocal`, which is the case of the window at the end). -/
theorem publicLocal_window {l : ℕ+} {a m : ℕ} (ha : 1 ≤ a) (hfit : a + m + 2 ≤ l.val)
    {sites : Finset (YangMills.Site l)}
    (hs : ∀ s ∈ sites, a ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ a + m + 1)
    {E : Type*} {I : YangMills.Configuration g l → E} (hI : PublicLocal g l sites I)
    (U U' : GaugeConfig (toUGroup g) (RT l))
    (h : ∀ ℓ : Link (RT l), a ≤ ℓ.site.1.val → ℓ.site.1.val ≤ a + m + 1 →
      (ℓ.dir = 0 → ℓ.site.1.val ≤ a + m) → U ℓ = U' ℓ) :
    I (toPublic g l U) = I (toPublic g l U') := by
  apply hI
  rintro ⟨s, i⟩ hs1 hs2
  apply (imageEquiv g).injective
  rw [toPublic_apply, toPublic_apply]
  apply h _ (hs s hs1).1 (hs s hs1).2
  intro h0
  have h0' : axisPerm.symm i = 0 := h0
  have hi : i = YangMills.timeAxis := by
    clear h0 hs2 h
    revert h0'; fin_cases i <;> decide
  subst hi
  have hs2' : s + Pi.single YangMills.timeAxis (1 : ZMod l.val) ∈ sites := hs2
  have h2 := hs _ hs2'
  have e : ((s + Pi.single YangMills.timeAxis (1 : ZMod l.val) : YangMills.Site l)
      YangMills.timeAxis) = s YangMills.timeAxis + 1 := by
    simp
  rw [e] at h2
  have h1 := (hs s hs1).2
  show (s YangMills.timeAxis).val ≤ a + m
  by_contra hc
  by_cases hv : (s YangMills.timeAxis).val = l.val - 1
  · have := val_add_one_last (n := l.val) (by omega) _ hv
    omega
  · have hlt : (s YangMills.timeAxis).val + 1 < l.val := by
      have := ZMod.val_lt (s YangMills.timeAxis); omega
    have : ((s YangMills.timeAxis) + 1).val = (s YangMills.timeAxis).val + 1 := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < l.val),
        Nat.mod_eq_of_lt hlt]
    omega

variable {g}

/-- Left restriction: `placeAt a (x|left)` and `placeAt a x` agree on the left window. -/
theorem placeAt_splitL_agree {n : ℕ} {a m₁ m₂ : ℕ} {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ}
    (x : SlabObs G S (m₁ + (m₂ + 1))) (ℓ : Link (RTorus n S)) (h1 : a ≤ ℓ.site.1.val)
    (h2 : ℓ.site.1.val ≤ a + m₁ + 1) (h3 : ℓ.dir = 0 → ℓ.site.1.val ≤ a + m₁) :
    HB097.placeAt (n := n) a (splitL x) ℓ = HB097.placeAt (n := n) a x ℓ := by
  simp only [HB097.placeAt, splitL]
  split_ifs <;> first | rfl | (exfalso; omega) |
    (exact congrFun (HB097.fin_app_congr _ _ _ (by omega)) _) |
    (exfalso; simp_all; omega)

/-- Right restriction: `placeAt (a+m₁+1) (x|right)` and `placeAt a x` agree on the right window. -/
theorem placeAt_splitR_agree {n : ℕ} {a m₁ m₂ : ℕ} {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ}
    (x : SlabObs G S (m₁ + (m₂ + 1))) (ℓ : Link (RTorus n S))
    (h1 : a + (m₁ + 1) ≤ ℓ.site.1.val) (h2 : ℓ.site.1.val ≤ a + (m₁ + 1) + m₂ + 1)
    (h3 : ℓ.dir = 0 → ℓ.site.1.val ≤ a + (m₁ + 1) + m₂) :
    HB097.placeAt (n := n) (a + (m₁ + 1)) (splitR x) ℓ = HB097.placeAt (n := n) a x ℓ := by
  simp only [HB097.placeAt, splitR]
  split_ifs <;> first | rfl | (exfalso; omega) |
    (exact congrFun (HB097.fin_app_congr _ _ _ (by omega)) _) |
    (exfalso; simp_all; omega)

/-- **`HB108.obsAt_word3`.** Two `PublicLocal` observables in disjoint windows (left
`[a, a+m₁+1]`, right `[b, b+m₂+1]`, `b = a+(m₁+1)+(e+1)`) give one public observable:
`(obsAt I_L a ⊠ 1_{e+1}) ⊠ obsAt I_R b = obsAt (I_L · I_R) a`. -/
theorem obsAt_word3 {l : ℕ+} {a m₁ e m₂ : ℕ} (ha : 1 ≤ a)
    (hfit : a + ((m₁ + (e + 1)) + (m₂ + 1)) + 2 ≤ l.val)
    {sL sR : Finset (YangMills.Site l)} {IL IR : YangMills.Configuration g l → ℂ}
    (hIL : PublicLocal g l sL IL) (hIR : PublicLocal g l sR IR)
    (hsL : ∀ s ∈ sL, a ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ a + m₁ + 1)
    (hsR : ∀ s ∈ sR, a + (m₁ + 1 + (e + 1)) ≤ (s YangMills.timeAxis).val ∧
      (s YangMills.timeAxis).val ≤ a + (m₁ + 1 + (e + 1)) + m₂ + 1) :
    Slab.HB104.word3 (HB097.obsAt g l IL a (m := m₁)) e
        (HB097.obsAt g l IR (a + (m₁ + 1 + (e + 1))) (m := m₂)) =
      HB097.obsAt g l (fun V => IL V * IR V) a (m := (m₁ + (e + 1)) + (m₂ + 1)) := by
  funext x
  simp only [Slab.HB104.word3, prodObsC, Slab.HB104.one, HB097.obsAt, mul_one]
  congr 1
  · apply publicLocal_window g ha (m := m₁) (by omega) hsL hIL
    intro ℓ h1 h2 h3
    rw [placeAt_splitL_agree (splitL x) ℓ h1 h2 h3]
    exact placeAt_splitL_agree x ℓ h1 (by omega) (fun h0 => by have := h3 h0; omega)
  · apply publicLocal_window g (by omega) (m := m₂) (by omega) hsR hIR
    intro ℓ h1 h2 h3
    have := placeAt_splitR_agree (n := l.val) (a := a) (m₁ := m₁ + (e + 1)) (m₂ := m₂) x ℓ
      (by omega) (by omega) (fun h0 => by have := h3 h0; omega)
    rwa [show a + (m₁ + (e + 1) + 1) = a + (m₁ + 1 + (e + 1)) by omega] at this

end HB108
