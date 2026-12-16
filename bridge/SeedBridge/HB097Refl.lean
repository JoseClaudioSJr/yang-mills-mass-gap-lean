import HB097SmearPhi

/-! # HB-101 B2: reflection of slab operators built with `obsAt`

Upstream `slabOpC_public_reflect` works for the window that ends at the torus end
(`fillConfig r m` on `lw r m`). Here:

* `slabOpC_obsAt_end_reflect`: the same statement for `obsAt` slab observables, any `l = lw r m`;
* `slabOpC_obsAt_reflect_shift`: an observable `I` on the window starting at `a` is moved by the
  time translation `dd = r − a` to the end window; its reflection `J` (an observable of the end
  window) has `A_J = A_I†`.

In the three-block trace of HB-097 the right slab *is* the end window, so `Y = A_L†` becomes the
slab operator of one explicit reflected observable on the right window. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace HB097

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  MassGapBridge MassGapBridge.Slab MassGapBridge.Public YangMillsMassGap.PublicBridge

section Refl

variable (g : YangMills.GaugeGroup)

theorem padHead_self {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} {m : ℕ} (y : SlabObs G S m) :
    HB096.padHead (M := m) m y = y := by
  obtain ⟨y1, y2⟩ := y
  simp only [HB096.padHead]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · simp only [dif_pos k.isLt]
  · simp only [dif_pos k.isLt]

theorem placeAt_end {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} {r m : ℕ} (y : SlabObs G S m) :
    placeAt (n := r + (m + 2)) r y = fillConfig r m y := by
  rw [← fill_padHead le_rfl, padHead_self]

/-- **End-window reflection for `obsAt`.** -/
theorem slabOpC_obsAt_end_reflect {β : ℝ} (hβ : 0 ≤ β) {r m : ℕ} (hr : 1 ≤ r) {l : ℕ+}
    (hl : l = lw r m) {sites : Finset (YangMills.Site l)}
    (hs : ∀ s ∈ sites, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m + 1)
    {I J : YangMills.Configuration g l → ℂ} (hI : PublicLocal g l sites I)
    (hIm : Measurable I) (hJm : Measurable J) {K : ℝ} (hK : ∀ V, ‖I V‖ ≤ K)
    (hJK : ∀ V, ‖J V‖ ≤ K)
    (hJ : ∀ V, J V = star (I (tshift g l (tvec l ((2 * r + m + 1 : ℕ) : ZMod l.val))
      (YangMills.Wilson.timeMirrorLinks V)))) :
    slabOpC hβ (measurable_obsAt g l hJm r (m := m)) (fun _ => hJK _) =
      ContinuousLinearMap.adjoint (slabOpC hβ (measurable_obsAt g l hIm r (m := m))
        (fun _ => hK _)) := by
  subst hl
  have eI : obsAt g (lw r m) I r (m := m) =
      (I ∘ toPublic g (lw r m)) ∘ fillConfig r m := funext fun y => by
    show I (toPublic g (lw r m) (placeAt (n := r + (m + 2)) r y)) = _
    rw [placeAt_end]; rfl
  have eJ : obsAt g (lw r m) J r (m := m) =
      (J ∘ toPublic g (lw r m)) ∘ fillConfig r m := funext fun y => by
    show J (toPublic g (lw r m) (placeAt (n := r + (m + 2)) r y)) = _
    rw [placeAt_end]; rfl
  refine (slabOpC_congr hβ eJ _ _ _ _).trans
    ((slabOpC_public_reflect g hβ hr hs hI hIm hJm hK hJK hJ).trans ?_)
  exact congrArg ContinuousLinearMap.adjoint (slabOpC_congr hβ eI.symm _ _ _ _)

theorem tshift_neg_tshift {l : ℕ+} (b : YangMills.Site l) (V : YangMills.Configuration g l) :
    tshift g l (-b) (tshift g l b V) = V := by
  funext e
  simp only [tshift, neg_add_cancel_right]

/-- **B2. Reflection of a left-window observable onto the end window.** `I` lives on the
window starting at `a`; `I' = I ∘ τ_{−tvecN dd}` is its translate to the end window `r = a + dd`
(`l = lw r m`), assumed local there. If `J V = conj I(τ_{−tvecN dd} τ_{tvec τ}(Θ V))` with
`τ = 2r + m + 1`, then `A_J = A_I†` (`A_J` on the end window, `A_I` on the window `a`). -/
theorem slabOpC_obsAt_reflect_shift {β : ℝ} (hβ : 0 ≤ β) {a dd r m : ℕ} (had : a + dd = r)
    (hr : 1 ≤ r) {l : ℕ+} (hl : l = lw r m) {sites : Finset (YangMills.Site l)}
    (hs : ∀ s ∈ sites, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m + 1)
    {I J : YangMills.Configuration g l → ℂ}
    (hI' : PublicLocal g l sites (fun W => I (tshift g l (-tvecN l dd) W)))
    (hIm : Measurable I) (hI'm : Measurable fun W => I (tshift g l (-tvecN l dd) W))
    (hJm : Measurable J) {K : ℝ} (hK : ∀ V, ‖I V‖ ≤ K) (hJK : ∀ V, ‖J V‖ ≤ K)
    (hJ : ∀ V, J V = star (I (tshift g l (-tvecN l dd)
      (tshift g l (tvec l ((2 * r + m + 1 : ℕ) : ZMod l.val))
        (YangMills.Wilson.timeMirrorLinks V))))) :
    slabOpC hβ (measurable_obsAt g l hJm r (m := m)) (fun _ => hJK _) =
      ContinuousLinearMap.adjoint (slabOpC hβ (measurable_obsAt g l hIm a (m := m))
        (fun _ => hK _)) := by
  have hfit : a + dd + (m + 2) ≤ l.val := by
    have : l.val = r + (m + 2) := congrArg PNat.val hl
    omega
  have e : obsAt g l (fun W => I (tshift g l (-tvecN l dd) W)) r (m := m) = obsAt g l I a (m := m) :=
    funext fun y => by
      simp only [obsAt]
      rw [← had, obs_placeAt_add g l hfit (fun W => I (tshift g l (-tvecN l dd) W)) y,
        tshift_neg_tshift]
  rw [slabOpC_obsAt_end_reflect g hβ hr hl hs hI' hI'm hJm (fun V => hK _) hJK hJ]
  exact congrArg ContinuousLinearMap.adjoint (slabOpC_congr hβ e _ _ _ _)

end Refl

/-! ## B1. Reflection of a smeared (finite-sum) insertion -/

section Smeared

variable {g : YangMills.GaugeGroup} {B : YangMills.Maxwell.Reference g} {C : YangMills.WilsonFamily g}

theorem timeMirror_timeMirror {l : ℕ+} (x : YangMills.Site l) :
    YangMills.Wilson.timeMirror (YangMills.Wilson.timeMirror x) = x := by
  funext j
  simp only [YangMills.Wilson.timeMirror]
  split_ifs <;> simp

/-- The geometric reflection `x ↦ Θ(x + c + b)` on configurations of `n` points. -/
def mirrorEquiv {l : ℕ+} (n : ℕ) (c b : YangMills.Site l) :
    (Fin n → YangMills.Site l) ≃ (Fin n → YangMills.Site l) where
  toFun x := fun i => YangMills.Wilson.timeMirror (x i + c + b)
  invFun y := fun i => YangMills.Wilson.timeMirror (y i) - b - c
  left_inv x := funext fun i => by simp only [timeMirror_timeMirror]; abel
  right_inv y := funext fun i => by
    simp only [sub_add_cancel]; exact timeMirror_timeMirror _

/-- Reflected test `f♯(y) = conj f(R⁻¹ y)`, `R x = Θ(x + c + b)`. -/
def wRef {l : ℕ+} {n : ℕ} (w : (Fin n → YangMills.Site l) → ℂ) (c b : YangMills.Site l) :
    (Fin n → YangMills.Site l) → ℂ :=
  fun y => star (w ((mirrorEquiv n c b).symm y))

/-- **B1. `I_{f♯, v♯}(V) = conj I_{f,v}(τ_b Θ V)`** for the smeared insertions of HB-097, eventually
in the mesh (finitely many tokens, `insertion_reflect_shift`). The mesh factor is real and is not
part of `sobs`. -/
theorem sobs_reflect (D : YangMills.Wilson.WilsonData B C) {n : ℕ} (lab : Fin n → C.Token) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (p : ℕ)
      (w : (Fin n → YangMills.Site (C.period p * C.denominator N)) → ℂ)
      (c b : YangMills.Site (C.period p * C.denominator N))
      (V : YangMills.Configuration g (C.period p * C.denominator N)),
      sobs C N p (fun i => D.starToken (lab i)) (wRef w c b) 0 V =
        star (sobs C N p lab w c (tshift g _ b (YangMills.Wilson.timeMirrorLinks V))) := by
  have h := Filter.eventually_all.2 fun i : Fin n => insertion_reflect_shift g D (lab i)
  filter_upwards [h] with N hN p w c b V
  unfold sobs
  rw [← (mirrorEquiv n c b).sum_comp]
  simp only [Complex.star_def, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hw : wRef w c b (mirrorEquiv n c b x) = (starRingEnd ℂ) (w x) := by
    simp only [wRef, Equiv.symm_apply_apply, Complex.star_def]
  rw [hw]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have := hN i p (x i + c) b V
  rw [Complex.star_def] at this
  simpa only [mirrorEquiv, Equiv.coe_fn_mk, add_zero] using this

end Smeared


section Left

variable {g : YangMills.GaugeGroup} {B : YangMills.Maxwell.Reference g} {C : YangMills.WilsonFamily g}

theorem tshift_tshift' {l : ℕ+} (a b : YangMills.Site l) (W : YangMills.Configuration g l) :
    tshift g l a (tshift g l b W) = tshift g l (a + b) W := by
  funext e
  simp only [tshift, add_assoc]

/-- The reflection shift of the left slab: `b_R = −tvecN dd + tvec τ`. -/
def bRefl (l : ℕ+) (r₀ M m₀ : ℕ) : YangMills.Site l :=
  -tvecN l (M + 1 + (m₀ + 1)) + tvec l ((2 * (r₀ + (M + 1 + (m₀ + 1))) + M + 1 : ℕ) : ZMod l.val)

/-- **B1 + B2 for the left slab of HB-097.** The adjoint of the left slab operator is the slab
operator, on the right (end) window, of the explicit reflected smeared insertion
`J = sobs (starToken ∘ labL) (wRef wL c₀ b_R) 0`, `b_R = −tvecN dd + tvec τ`,
`dd = M+1+m₀+1`, `τ = 2 r_R + M + 1`. Eventually in the mesh (finitely many tokens). -/
theorem left_adjoint_eq_refl (D : YangMills.Wilson.WilsonData B C)
    (hreg : YangMills.WilsonRegularity C) (st : C.Token → Finset (YangMills.Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : YangMills.Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    {n : ℕ} (labL : Fin n → C.Token) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (p : ℕ) (hβ : 0 ≤ C.beta N p) {r₀ M m₀ : ℕ} (hr₀ : 1 ≤ r₀)
      (hl : C.period p * C.denominator N = lw r₀ (M + ((m₀ + (M + 1)) + 1)))
      (wL : (Fin n → YangMills.Site (C.period p * C.denominator N)) → ℂ)
      (c₀ : YangMills.Site (C.period p * C.denominator N))
      (hsL : ∀ s ∈ sobsSites C N p st labL wL c₀,
        r₀ ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r₀ + M + 1)
      {K : ℝ} (hK : ∀ V, ‖sobs C N p labL wL c₀ V‖ ≤ K)
      (hJK : ∀ V, ‖sobs C N p (fun i => D.starToken (labL i))
        (wRef wL c₀ (bRefl (C.period p * C.denominator N) r₀ M m₀)) 0 V‖ ≤ K),
      ContinuousLinearMap.adjoint
          (slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labL wL c₀) r₀ (m := M))
            (fun _ => hK _)) =
        slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p
          (fun i => D.starToken (labL i))
          (wRef wL c₀ (bRefl (C.period p * C.denominator N) r₀ M m₀)) 0)
          (r₀ + (M + 1 + (m₀ + 1))) (m := M)) (fun _ => hJK _) := by
  refine (sobs_reflect D labL).mono fun N hN => ?_
  intro p hβ r₀ M m₀ hr₀ hl wL c₀ hsL K hK hJK
  obtain ⟨dd, hdd⟩ : ∃ dd, dd = M + 1 + (m₀ + 1) := ⟨_, rfl⟩
  have hLv : (C.period p * C.denominator N).val = r₀ + (M + ((m₀ + (M + 1)) + 1) + 2) :=
    congrArg PNat.val hl
  have hlR : C.period p * C.denominator N = lw (r₀ + dd) M :=
    PNat.eq (by show _ = r₀ + dd + (M + 2); omega)
  have e : (fun W => sobs C N p labL wL c₀ (tshift g _ (-tvecN (C.period p * C.denominator N) dd) W)) =
      sobs C N p labL wL (c₀ + -tvecN (C.period p * C.denominator N) dd) :=
    funext fun W => (sobs_add D N p labL wL c₀ _ W).symm
  have hI' : PublicLocal g _ (sobsSites C N p st labL wL (c₀ + -tvecN (C.period p * C.denominator N) dd))
      (fun W => sobs C N p labL wL c₀ (tshift g _ (-tvecN (C.period p * C.denominator N) dd) W)) := by
    rw [e]; exact publicLocal_sobs C N p st hst labL wL _
  have hI'm : Measurable (fun W => sobs C N p labL wL c₀ (tshift g _ (-tvecN (C.period p * C.denominator N) dd) W)) := by
    rw [e]; exact measurable_sobs C hreg N p labL wL _
  have hs' : ∀ s ∈ sobsSites C N p st labL wL (c₀ + -tvecN (C.period p * C.denominator N) dd),
      r₀ + dd ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r₀ + dd + M + 1 := by
    intro s hs
    obtain ⟨x, hx, i, z, hz, rfl⟩ := mem_sobsSites C hs
    have h0 := hsL _ (mem_sobsSites_of C st labL wL c₀ x hx i hz)
    have ee : ((fun j => (z j : ZMod (C.period p * C.denominator N).val)) +
        (x i + (c₀ + -tvecN (C.period p * C.denominator N) dd))) YangMills.timeAxis =
        ((fun j => (z j : ZMod (C.period p * C.denominator N).val)) + (x i + c₀))
          YangMills.timeAxis + (dd : ZMod (C.period p * C.denominator N).val) := by
      simp only [Pi.add_apply, Pi.neg_apply, tvecN, Pi.single_eq_same, neg_neg]
      abel
    rw [ee, ZMod.val_add_of_lt, ZMod.val_natCast_of_lt (by omega)]
    · omega
    · rw [ZMod.val_natCast_of_lt (by omega)]; omega
  have hJ : ∀ V, sobs C N p (fun i => D.starToken (labL i))
      (wRef wL c₀ (bRefl (C.period p * C.denominator N) r₀ M m₀)) 0 V =
      star ((fun W => sobs C N p labL wL c₀
        (tshift g (C.period p * C.denominator N) (-tvecN (C.period p * C.denominator N) dd) W))
        (tshift g (C.period p * C.denominator N)
          (tvec (C.period p * C.denominator N) ((2 * (r₀ + dd) + M + 1 : ℕ) :
            ZMod (C.period p * C.denominator N).val))
          (YangMills.Wilson.timeMirrorLinks V))) := fun V => by
    rw [hN p wL c₀ _ V]
    beta_reduce
    rw [tshift_tshift', bRefl, hdd]
  subst hdd
  exact (slabOpC_obsAt_reflect_shift g hβ (a := r₀) (dd := M + 1 + (m₀ + 1)) rfl (by omega) hlR hs' hI'
    (measurable_sobs C hreg N p labL wL c₀) hI'm (measurable_sobs C hreg N p _ _ 0) hK hJK hJ).symm

end Left

end HB097
