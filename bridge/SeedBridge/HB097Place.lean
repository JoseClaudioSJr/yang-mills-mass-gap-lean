import HB096Mix

/-! # HB-097 (A.3): window-relative placement of slabs and translation covariance

`placeAt a y` puts the slab variables `y` (width `m`) on the times `a, …, a+m+1` of any torus
`RTorus n S` and `1` elsewhere. It is the `fillConfig ∘ padHead` / `fillConfig ∘ padTail`
configuration of the HB-094 split (`fill_padHead`, `fill_padTail`), but stated for a generic
side `n`, so that windows at different offsets live on the **same** torus. Then
`placeAt (a + d) y` is `placeAt a y` translated by `d` (`placeAt_add`), and through `toPublic`
the translation is the public `tshift` (`toPublic_shiftL`). -/

set_option autoImplicit false

noncomputable section

namespace HB097

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  MassGapBridge MassGapBridge.Slab

section Place

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ}

theorem fin_app_congr {α : Sort*} {k : ℕ} (f : Fin k → α) {i j : ℕ} (hi : i < k) (hj : j < k)
    (h : i = j) : f ⟨i, hi⟩ = f ⟨j, hj⟩ := by
  subst h; rfl

/-- The slab `y` (width `m`) on the times `a, …, a+m+1` of `RTorus n S`, `1` elsewhere. -/
def placeAt {n : ℕ} (a : ℕ) {m : ℕ} (y : SlabObs G S m) : GaugeConfig G (RTorus n S) :=
  fun ℓ =>
    if h : a ≤ ℓ.site.1.val ∧ ℓ.site.1.val < a + (m + 2) then
      if h0 : ℓ.dir = 0 then
        if hk : ℓ.site.1.val - a < m + 1 then y.2 ⟨ℓ.site.1.val - a, hk⟩ ℓ.site.2 else 1
      else y.1 ⟨ℓ.site.1.val - a, by omega⟩ (ℓ.site.2, ℓ.dir.pred h0)
    else 1

theorem fill_padHead {r M m₁ : ℕ} (hm : m₁ ≤ M) (y : SlabObs G S m₁) :
    fillConfig r M (HB096.padHead (M := M) m₁ y) = placeAt (n := r + (M + 2)) r y := by
  funext ℓ
  have ht := ZMod.val_lt ℓ.site.1
  simp only [fillConfig, placeAt, HB096.padHead]
  split_ifs <;> first | rfl | (exfalso; omega) |
    (exact congrFun (fin_app_congr _ _ _ (by omega)) _)

theorem fill_padTail {r M c m₂ : ℕ} (hcm : c + m₂ = M) (y : SlabObs G S m₂) :
    fillConfig r M (HB096.padTail (M := M) c m₂ hcm y) = placeAt (n := r + (M + 2)) (r + c) y := by
  funext ℓ
  have ht : ℓ.site.1.val < r + (M + 2) := ZMod.val_lt ℓ.site.1
  simp only [fillConfig, placeAt, HB096.padTail]
  split_ifs <;> first | rfl | (exfalso; omega) |
    (exact congrFun (fin_app_congr _ _ _ (by omega)) _)

/-- Time translation of a configuration by `d` sites: `(shiftL d U) ℓ = U (ℓ − d·e₀)`. -/
def shiftL {n : ℕ} (dd : ℕ) (U : GaugeConfig G (RTorus n S)) : GaugeConfig G (RTorus n S) :=
  fun ℓ => U ⟨(ℓ.site.1 - (dd : ZMod n), ℓ.site.2), ℓ.dir⟩

theorem val_sub_natCast_of_lt {n : ℕ} [NeZero n] (t : ZMod n) {dd : ℕ} (hd : dd < n)
    (ht : t.val < dd) : n - dd ≤ (t - (dd : ZMod n)).val := by
  have hdv : ((dd : ZMod n)).val = dd := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd]
  have e : t = (t - (dd : ZMod n)) + (dd : ZMod n) := by ring
  have h := congrArg ZMod.val e
  rw [ZMod.val_add, hdv] at h
  have hv := ZMod.val_lt (t - (dd : ZMod n))
  by_contra hc
  rw [Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem val_sub_natCast_of_le {n : ℕ} [NeZero n] (t : ZMod n) {dd : ℕ} (hd : dd < n)
    (ht : dd ≤ t.val) : (t - (dd : ZMod n)).val = t.val - dd := by
  have hdv : ((dd : ZMod n)).val = dd := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd]
  rw [ZMod.val_sub (by rw [hdv]; exact ht), hdv]

/-- **Translation covariance of the placement.** If the window `a+d, …, a+d+m+1` fits in the torus,
`placeAt (a + d) y` is `placeAt a y` translated by `d`. -/
theorem placeAt_add {n : ℕ} [NeZero n] {a dd m : ℕ} (hfit : a + dd + (m + 2) ≤ n)
    (y : SlabObs G S m) :
    placeAt (n := n) (a + dd) y = shiftL dd (placeAt (n := n) a y) := by
  funext ℓ
  simp only [shiftL, placeAt]
  have hd : dd < n := by omega
  have hlt := ZMod.val_lt ℓ.site.1
  by_cases ht : dd ≤ ℓ.site.1.val
  · have hv := val_sub_natCast_of_le ℓ.site.1 hd ht
    simp only [hv]
    split_ifs <;> first | rfl | (exfalso; omega) |
      (exact congrFun (fin_app_congr _ _ _ (by omega)) _)
  · have hv := val_sub_natCast_of_lt ℓ.site.1 hd (by omega)
    rw [dif_neg (fun h => ht (by omega)), dif_neg (fun h => by omega)]

end Place

/-! ## Translation through `toPublic` -/

section Public

open MassGapBridge.Public YangMillsMassGap.PublicBridge

variable (g : YangMills.GaugeGroup)

/-- The public time vector `−d·e_t`. -/
def tvecN (l : ℕ+) (dd : ℕ) : YangMills.Site l := Pi.single YangMills.timeAxis (-(dd : ZMod l.val))

/-- **`toPublic` intertwines the R5 translation with the public `tshift`.** -/
theorem toPublic_shiftL (l : ℕ+) (dd : ℕ) (U : GaugeConfig (toUGroup g) (RT l)) :
    toPublic g l (shiftL dd U) = tshift g l (tvecN l dd) (toPublic g l U) := by
  funext e
  obtain ⟨s, i⟩ := e
  apply (imageEquiv g).injective
  rw [toPublic_apply]
  simp only [tshift]
  rw [toPublic_apply]
  simp only [shiftL]
  congr 1
  have d0 : ((0 : Fin 4) = YangMills.timeAxis) = False := eq_false (by decide)
  have d1 : ((1 : Fin 4) = YangMills.timeAxis) = False := eq_false (by decide)
  have d2 : ((2 : Fin 4) = YangMills.timeAxis) = False := eq_false (by decide)
  have ps : ∀ x : ZMod l.val,
      (Pi.single YangMills.timeAxis x : YangMills.Axis → ZMod l.val) 3 = x :=
    fun x => Pi.single_eq_same (M := fun _ => ZMod l.val) YangMills.timeAxis x
  refine congrArg (fun x => (⟨x, axisPerm.symm i⟩ : Link (RT l))) (Prod.ext ?_ (funext fun k => ?_))
  · show s 3 - (dd : ZMod l.val) = (s + tvecN l dd) 3
    simp [tvecN, ps, sub_eq_add_neg]
  · fin_cases k <;> simp [siteE, tvecN, Pi.single_apply, d0, d1, d2]

/-- **Window slab observables are translation invariant.** If `I'` is `I` composed with the public
translation by `+d` (`I' V = I (tshift (−(−d)) V)`), the observable read by `I'` in the window at
offset `a` equals the one read by `I` at offset `a + d`. -/
theorem obs_placeAt_add (l : ℕ+) {a dd m : ℕ} (hfit : a + dd + (m + 2) ≤ l.val)
    {E : Type*} (I : YangMills.Configuration g l → E) (y : SlabObs (toUGroup g) ![l.val, l.val, l.val] m) :
    I (toPublic g l (placeAt (n := l.val) (a + dd) y)) =
      I (tshift g l (tvecN l dd) (toPublic g l (placeAt (n := l.val) a y))) := by
  rw [placeAt_add hfit, toPublic_shiftL]

end Public

end HB097
