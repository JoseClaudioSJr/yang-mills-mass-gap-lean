import YangMillsMassGap.G6_RPTransport
import YangMillsMassGap.G5C5_SingleLink

/-!
# G6 (chessboard, step 3): Cauchy–Schwarz for the reflections and the chessboard inequality

Setting: the torus `(ℤ/L)^4` with `L = 2N`, `N = 2^k`, the SU(2) Wilson measure `μ_β`, and the
reflections `reflAt κ c` of step 2 (planes between sites at `x_κ = c − ½`, `c + N − ½`; positive
half `posAt N κ c`).

**1. Cauchy–Schwarz.** `B(F, G) = ∫ F(RU) G(U) dμ_β` (`rpForm`) is symmetric (`rpForm_symm`:
`R` is an involution preserving `μ_β`), and for bounded measurable real `F, G` depending only on
the positive half, `B(F,G)² ≤ B(F,F) B(G,G)` (`rp_cauchy_schwarz`, from `B(F+tG, F+tG) ≥ 0` for
all `t`); with `G = 1`: `(∫ F dμ_β)² ≤ B(F,F)` (`sq_integral_le_rpForm`).

**2. Plaquettes under a reflection.** For a fixed pair of directions `d1 < d2`, the plaquette with
base `b` is `⟨b, d1, d2⟩`. The reflection maps its plaquette term to that of the plaquette with
base `rbase κ c b` (`plaqTerm_reflAt`), whose coordinates are (`rbase_self`, `rbase_ne`)
`x_κ ↦ 2c − 1 − x_κ − δ` (`δ = 1` if `κ ∈ {d1, d2}`, else `0`) and `x_ν ↦ x_ν` for `ν ≠ κ`.

**3. Support control.** A plaquette lies in the *window* of width `w` in direction `κ` if its base
has `x_κ = n` with `n + δ < w`, i.e. all its vertices have `κ`-coordinate in `{0, …, w − 1}`
(`Win`). With `c_j = 2^{j+1} + N` (`cAt`) the positive half of `reflAt κ c_j` is
`x_κ ∈ {2^{j+1} − N, …, 2^{j+1} − 1}`, which contains the window of width `2^{j+1}`
(`plaq_links_posAt`: every link of every such plaquette is in the positive half; plaquettes are
never cut by a plane), and the reflection maps the window `{0, …, 2^{j+1} − 1}` onto
`{2^{j+1}, …, 2^{j+2} − 1}` (`rbase_window`).

**4. Doubling** (`step_sq`, `step_card`): for a finite set `Q` of bases in the window of width
`2^{j+1}`, with `P(Q) = μ_β(⋂_{b∈Q} {plaqTerm_b ≥ θ})`,
`P(Q)² ≤ P(Q ∪ r_j(Q))` and `|Q ∪ r_j(Q)| = 2|Q|` (the copies are in the adjacent window, hence
distinct), and the new set is in the window of width `2^{j+2}`.

**5. Chessboard** (`chessboard`, `chessboard_at`): doubling `k` times in each of the four
directions, starting from one plaquette, gives a set `chessQ` of exactly `M = N^4 = (L/2)^4` bases
(`card_chessQ`), and
`μ_β(plaqTerm_p ≥ θ)^M ≤ μ_β(⋂_{b∈chessQ} {plaqTerm_{b+x} ≥ θ})`
for the plaquette `p` with base `x` and directions `d1 < d2`, any threshold `θ` and `β ≥ 0`.
The `M` plaquettes are distinct (distinct bases, same directions). `L = 2` (`k = 0`, `M = 1`) is
included: no reflection is used.

Scope: dyadic tori `L = 2^{k+1}` only; no estimate of `μ_β(Ã)` yet (step 4).
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.G5C5

variable {L : ℕ} [NeZero L] {N : ℕ}

/-! ## 1. Cauchy–Schwarz for the reflection form -/

theorem integrable_of_abs_le {β : ℝ} (hβ : 0 ≤ β) {f : GaugeConfig (Torus4D L) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ U, |f U| ≤ C) :
    Integrable f (ymMeasure (Site := Torus4D L) β) := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Torus4D L) hβ
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs]
      exact hC U)

/-- The reflection form `B(F, G) = ∫ F(RU) G(U) dμ_β`. -/
def rpForm (β : ℝ) (κ : Fin 4) (c : ZMod L) (F G : GaugeConfig (Torus4D L) → ℝ) : ℝ :=
  ∫ U, F (reflAt κ c U) * G U ∂(ymMeasure (Site := Torus4D L) β)

/-- **Symmetry of the reflection form.** -/
theorem rpForm_symm (β : ℝ) (κ : Fin 4) (c : ZMod L) {F G : GaugeConfig (Torus4D L) → ℝ}
    (hF : Measurable F) (hG : Measurable G) : rpForm β κ c F G = rpForm β κ c G F := by
  unfold rpForm
  have hR := measurable_reflAt (L := L) κ c
  have hm : Measurable fun U => F (reflAt κ c U) * G U := (hF.comp hR).mul hG
  conv_lhs => rw [← ymMeasure_reflAt β κ c]
  rw [integral_map hR.aemeasurable hm.aestronglyMeasurable]
  simp only [reflAt_reflAt]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => mul_comm _ _)

theorem abs_mul_le_mul_of {a b C D : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ D) : |a * b| ≤ C * D := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- **Cauchy–Schwarz for the reflection form**, for bounded measurable real functions depending
only on the positive half `posAt N κ c`. -/
theorem rp_cauchy_schwarz (hLN : L = 2 * N) (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (κ : Fin 4)
    (c : ZMod L) {F G : GaugeConfig (Torus4D L) → ℝ} (hF : Measurable F) (hG : Measurable G)
    {C D : ℝ} (hC : ∀ U, |F U| ≤ C) (hD : ∀ U, |G U| ≤ D)
    (hFloc : ∀ U U' : GaugeConfig (Torus4D L), (∀ ℓ, posAt N κ c ℓ → U ℓ = U' ℓ) → F U = F U')
    (hGloc : ∀ U U' : GaugeConfig (Torus4D L), (∀ ℓ, posAt N κ c ℓ → U ℓ = U' ℓ) → G U = G U') :
    rpForm β κ c F G ^ 2 ≤ rpForm β κ c F F * rpForm β κ c G G := by
  have hR := measurable_reflAt (L := L) κ c
  have i1 : Integrable (fun U => F (reflAt κ c U) * F U) (ymMeasure (Site := Torus4D L) β) :=
    integrable_of_abs_le hβ ((hF.comp hR).mul hF) (fun U => abs_mul_le_mul_of (hC _) (hC _))
  have i2 : Integrable (fun U => F (reflAt κ c U) * G U) (ymMeasure (Site := Torus4D L) β) :=
    integrable_of_abs_le hβ ((hF.comp hR).mul hG) (fun U => abs_mul_le_mul_of (hC _) (hD _))
  have i3 : Integrable (fun U => G (reflAt κ c U) * F U) (ymMeasure (Site := Torus4D L) β) :=
    integrable_of_abs_le hβ ((hG.comp hR).mul hF) (fun U => abs_mul_le_mul_of (hD _) (hC _))
  have i4 : Integrable (fun U => G (reflAt κ c U) * G U) (ymMeasure (Site := Torus4D L) β) :=
    integrable_of_abs_le hβ ((hG.comp hR).mul hG) (fun U => abs_mul_le_mul_of (hD _) (hD _))
  have hsym := rpForm_symm β κ c hG hF
  have hpos : ∀ t : ℝ, 0 ≤ rpForm β κ c G G * (t * t) + 2 * rpForm β κ c F G * t +
      rpForm β κ c F F := by
    intro t
    have h0 := reflection_positivity_at hLN hN hβ κ c (fun U => F U + t * G U)
      (hF.add (hG.const_mul t)) (C := C + |t| * D)
      (fun U => by
        refine (abs_add_le _ _).trans (add_le_add (hC U) ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hD U) (abs_nonneg t))
      (fun U U' h => by simp only [hFloc U U' h, hGloc U U' h])
    have hexp : ∫ U, (F (reflAt κ c U) + t * G (reflAt κ c U)) * (F U + t * G U)
        ∂(ymMeasure (Site := Torus4D L) β) =
        rpForm β κ c F F + t * rpForm β κ c F G + t * rpForm β κ c G F +
          t ^ 2 * rpForm β κ c G G := by
      have hfun : (fun U => (F (reflAt κ c U) + t * G (reflAt κ c U)) * (F U + t * G U)) =
          fun U => F (reflAt κ c U) * F U + t * (F (reflAt κ c U) * G U) +
            t * (G (reflAt κ c U) * F U) + t ^ 2 * (G (reflAt κ c U) * G U) := by
        funext U
        ring
      have j12 : Integrable (fun U => F (reflAt κ c U) * F U + t * (F (reflAt κ c U) * G U))
          (ymMeasure (Site := Torus4D L) β) := i1.add (i2.const_mul t)
      have j123 : Integrable (fun U => F (reflAt κ c U) * F U + t * (F (reflAt κ c U) * G U) +
          t * (G (reflAt κ c U) * F U)) (ymMeasure (Site := Torus4D L) β) :=
        j12.add (i3.const_mul t)
      rw [hfun, integral_add j123 (i4.const_mul (t ^ 2)), integral_add j12 (i3.const_mul t),
        integral_add i1 (i2.const_mul t), integral_const_mul, integral_const_mul,
        integral_const_mul]
      rfl
    have h0' : 0 ≤ ∫ U, (F (reflAt κ c U) + t * G (reflAt κ c U)) * (F U + t * G U)
        ∂(ymMeasure (Site := Torus4D L) β) := h0
    rw [hexp, hsym] at h0'
    have e : rpForm β κ c G G * (t * t) + 2 * rpForm β κ c F G * t + rpForm β κ c F F =
        rpForm β κ c F F + t * rpForm β κ c F G + t * rpForm β κ c F G +
          t ^ 2 * rpForm β κ c G G := by ring
    rw [e]
    exact h0'
  have hd := discrim_le_zero hpos
  rw [discrim] at hd
  nlinarith [hd]

/-- **`(∫ F dμ_β)² ≤ ∫ F(RU) F(U) dμ_β`** for bounded measurable real `F` depending only on the
positive half. -/
theorem sq_integral_le_rpForm (hLN : L = 2 * N) (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (κ : Fin 4)
    (c : ZMod L) {F : GaugeConfig (Torus4D L) → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ U, |F U| ≤ C)
    (hloc : ∀ U U' : GaugeConfig (Torus4D L), (∀ ℓ, posAt N κ c ℓ → U ℓ = U' ℓ) → F U = F U') :
    (∫ U, F U ∂(ymMeasure (Site := Torus4D L) β)) ^ 2 ≤ rpForm β κ c F F := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Torus4D L) hβ
  have h := rp_cauchy_schwarz hLN hN hβ κ c hF (measurable_const (a := (1 : ℝ))) (C := C)
    (D := 1) hC (fun _ => by simp) hloc (fun _ _ _ => rfl)
  have h1 : rpForm β κ c F (fun _ => 1) = ∫ U, F U ∂(ymMeasure (Site := Torus4D L) β) := by
    unfold rpForm
    simp only [mul_one]
    conv_rhs => rw [← ymMeasure_reflAt β κ c]
    rw [integral_map (measurable_reflAt κ c).aemeasurable hF.aestronglyMeasurable]
  have h2 : rpForm β κ c (fun _ => (1 : ℝ)) (fun _ => 1) = 1 := by
    unfold rpForm
    simp
  rw [h1, h2, mul_one] at h
  exact h

/-! ## 2. Plaquettes under a reflection -/

omit [NeZero L] in
theorem permSite_apply (σ : Equiv.Perm (Fin 4)) (z : Torus4D L) (ν : Fin 4) :
    permSite σ z ν = z (σ.symm ν) := rfl

theorem holDir_trans (a : Torus4D L) (U : GaugeConfig (Torus4D L)) (x : Torus4D L)
    (d1 d2 : Fin 4) : holDir (transConfig a U) x d1 d2 = holDir U (x + a) d1 d2 := by
  simp only [holDir, transConfig, transLink, shift_add]

theorem holDir_frameInv (κ : Fin 4) (c : ZMod L) (V : GaugeConfig (Torus4D L)) (x : Torus4D L)
    (d1 d2 : Fin 4) :
    holDir (frameInv κ c V) x d1 d2 =
      holDir V (permSite (Equiv.swap 0 κ) (x + -frameShift κ c)) (Equiv.swap 0 κ d1)
        (Equiv.swap 0 κ d2) := by
  rw [show frameInv κ c V = transConfig (-frameShift κ c) (dirPermConfig (Equiv.swap 0 κ) V)
    from rfl, holDir_trans, holDir_dirPerm]

theorem holDir_frameConfig (κ : Fin 4) (c : ZMod L) (U : GaugeConfig (Torus4D L))
    (z : Torus4D L) (e1 e2 : Fin 4) :
    holDir (frameConfig κ c U) z e1 e2 =
      holDir U (permSite (Equiv.swap 0 κ) z + frameShift κ c) (Equiv.swap 0 κ e1)
        (Equiv.swap 0 κ e2) := by
  rw [show frameConfig κ c U = dirPermConfig (Equiv.swap 0 κ) (transConfig (frameShift κ c) U)
    from rfl, holDir_dirPerm, holDir_trans]

/-- Base of the time-reflected plaquette with directions `(e1, e2)`. -/
def thetaBase (y : Torus4D L) (e1 e2 : Fin 4) : Torus4D L :=
  if e1 = 0 ∨ e2 = 0 then trefl (torusShift y 0) else trefl y

omit [NeZero L] in
theorem thetaBase_comm (y : Torus4D L) (a b : Fin 4) : thetaBase y a b = thetaBase y b a := by
  unfold thetaBase
  simp only [or_comm]

theorem trTerm_holDir_refl_lt (W : GaugeConfig (Torus4D L)) (y : Torus4D L) {e1 e2 : Fin 4}
    (h : e1 < e2) :
    trTerm (holDir (reflConfig W) y e1 e2) = trTerm (holDir W (thetaBase y e1 e2) e1 e2) := by
  have hq := plaqTerm_refl W (reflPlaq (⟨y, e1, e2, h⟩ : Plaquette (Torus4D L)))
  rw [reflPlaq_reflPlaq] at hq
  have he2 : e2 ≠ 0 := fun h0 => absurd (h0 ▸ h) (Fin.not_lt_zero e1)
  by_cases h0 : e1 = 0
  · have hr : reflPlaq (⟨y, e1, e2, h⟩ : Plaquette (Torus4D L)) =
        ⟨trefl (torusShift y 0), e1, e2, h⟩ := by
      unfold reflPlaq
      exact if_pos h0
    rw [hr] at hq
    rw [show thetaBase y e1 e2 = trefl (torusShift y 0) from if_pos (Or.inl h0)]
    exact hq
  · have hr : reflPlaq (⟨y, e1, e2, h⟩ : Plaquette (Torus4D L)) = ⟨trefl y, e1, e2, h⟩ := by
      unfold reflPlaq
      exact if_neg h0
    rw [hr] at hq
    rw [show thetaBase y e1 e2 = trefl y from if_neg (not_or.2 ⟨h0, he2⟩)]
    exact hq

theorem trTerm_holDir_refl (W : GaugeConfig (Torus4D L)) (y : Torus4D L) {e1 e2 : Fin 4}
    (hne : e1 ≠ e2) :
    trTerm (holDir (reflConfig W) y e1 e2) = trTerm (holDir W (thetaBase y e1 e2) e1 e2) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact trTerm_holDir_refl_lt W y h
  · rw [trTerm_holDir_swap (reflConfig W) y e2 e1, trTerm_holDir_refl_lt W y h,
      thetaBase_comm y e2 e1, trTerm_holDir_swap W (thetaBase y e1 e2) e2 e1]

/-- Base of the reflected plaquette (directions `d1, d2`), for `reflAt κ c`. -/
def rbase (κ : Fin 4) (c : ZMod L) (d1 d2 : Fin 4) (x : Torus4D L) : Torus4D L :=
  permSite (Equiv.swap 0 κ)
      (thetaBase (permSite (Equiv.swap 0 κ) (x + -frameShift κ c)) (Equiv.swap 0 κ d1)
        (Equiv.swap 0 κ d2)) + frameShift κ c

/-- **The reflected plaquette term.** -/
theorem trTerm_holDir_reflAt (κ : Fin 4) (c : ZMod L) (U : GaugeConfig (Torus4D L))
    (x : Torus4D L) {d1 d2 : Fin 4} (hne : d1 ≠ d2) :
    trTerm (holDir (reflAt κ c U) x d1 d2) = trTerm (holDir U (rbase κ c d1 d2 x) d1 d2) := by
  rw [show reflAt κ c U = frameInv κ c (reflConfig (frameConfig κ c U)) from rfl,
    holDir_frameInv, trTerm_holDir_refl _ _ ((Equiv.swap 0 κ).injective.ne hne),
    holDir_frameConfig, Equiv.swap_apply_self, Equiv.swap_apply_self]
  rfl

theorem plaqTerm_reflAt (κ : Fin 4) (c : ZMod L) (U : GaugeConfig (Torus4D L)) (x : Torus4D L)
    {d1 d2 : Fin 4} (h12 : d1 < d2) :
    plaqTerm (reflAt κ c U) (⟨x, d1, d2, h12⟩ : Plaquette (Torus4D L)) =
      plaqTerm U ⟨rbase κ c d1 d2 x, d1, d2, h12⟩ :=
  trTerm_holDir_reflAt κ c U x h12.ne

/-- `δ = 1` if `κ ∈ {d1, d2}` (the plaquette extends in direction `κ`), else `0`. -/
def dl (κ d1 d2 : Fin 4) : ℕ := if κ = d1 ∨ κ = d2 then 1 else 0

omit [NeZero L] in
theorem swap_eq_zero_iff (κ d : Fin 4) : Equiv.swap (0 : Fin 4) κ d = 0 ↔ d = κ := by
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

omit [NeZero L] in
theorem permSite_frame_zero (κ : Fin 4) (c : ZMod L) (x : Torus4D L) :
    permSite (Equiv.swap 0 κ) (x + -frameShift κ c) 0 = x κ - c := by
  rw [permSite_apply, Equiv.symm_swap, Equiv.swap_apply_left, Pi.add_apply, Pi.neg_apply,
    show frameShift κ c κ = c from if_pos rfl, sub_eq_add_neg]

omit [NeZero L] in
/-- **Reflected coordinate**: `x_κ ↦ 2c − 1 − x_κ − δ`. -/
theorem rbase_self (κ : Fin 4) (c : ZMod L) (d1 d2 : Fin 4) (x : Torus4D L) :
    rbase κ c d1 d2 x κ = 2 * c - 1 - x κ - ((dl κ d1 d2 : ℕ) : ZMod L) := by
  have hy := permSite_frame_zero κ c x
  unfold rbase
  rw [Pi.add_apply, permSite_apply, Equiv.symm_swap, Equiv.swap_apply_right,
    show frameShift κ c κ = c from if_pos rfl]
  unfold thetaBase dl
  by_cases h : κ = d1 ∨ κ = d2
  · have h' : Equiv.swap 0 κ d1 = 0 ∨ Equiv.swap 0 κ d2 = 0 := by
      rcases h with h | h
      · exact Or.inl ((swap_eq_zero_iff κ d1).2 h.symm)
      · exact Or.inr ((swap_eq_zero_iff κ d2).2 h.symm)
    rw [if_pos h', if_pos h, trefl_time]
    show -1 - (permSite (Equiv.swap 0 κ) (x + -frameShift κ c) 0 +
      (if (0 : Fin 4) = 0 then 1 else 0)) + c = _
    rw [if_pos rfl, hy, Nat.cast_one]
    ring
  · have h' : ¬(Equiv.swap 0 κ d1 = 0 ∨ Equiv.swap 0 κ d2 = 0) := fun h'' =>
      h (h''.imp (fun e => ((swap_eq_zero_iff κ d1).1 e).symm)
        (fun e => ((swap_eq_zero_iff κ d2).1 e).symm))
    rw [if_neg h', if_neg h, trefl_time, hy, Nat.cast_zero]
    ring

omit [NeZero L] in
/-- **The other coordinates are unchanged.** -/
theorem rbase_ne (κ : Fin 4) (c : ZMod L) (d1 d2 : Fin 4) (x : Torus4D L) {ν : Fin 4}
    (hν : ν ≠ κ) : rbase κ c d1 d2 x ν = x ν := by
  have hσν : Equiv.swap 0 κ ν ≠ 0 := fun h => hν ((swap_eq_zero_iff κ ν).1 h)
  have ha : frameShift κ c ν = 0 := if_neg hν
  have hy : permSite (Equiv.swap 0 κ) (x + -frameShift κ c) (Equiv.swap 0 κ ν) = x ν := by
    rw [permSite_apply, Equiv.symm_swap, Equiv.swap_apply_self, Pi.add_apply, Pi.neg_apply, ha,
      neg_zero, add_zero]
  unfold rbase
  rw [Pi.add_apply, ha, add_zero, permSite_apply, Equiv.symm_swap]
  unfold thetaBase
  split_ifs
  · simp only [trefl, if_neg hσν, torusShift, add_zero]
    exact hy
  · simp only [trefl, if_neg hσν]
    exact hy

omit [NeZero L] in
theorem rbase_injective (κ : Fin 4) (c : ZMod L) (d1 d2 : Fin 4) :
    Function.Injective (rbase κ c d1 d2) := by
  intro x y h
  funext ν
  by_cases hν : ν = κ
  · subst hν
    have := congrFun h ν
    rw [rbase_self, rbase_self] at this
    linear_combination -this
  · have := congrFun h ν
    rwa [rbase_ne _ _ _ _ _ hν, rbase_ne _ _ _ _ _ hν] at this

/-! ## 3. Windows and positive halves -/

/-- Offset of the reflection at doubling step `j`: `c_j = 2^{j+1} + N` (planes at `2^{j+1} − ½`
and `2^{j+1} + N − ½`). -/
def cAt (N j : ℕ) : ZMod L := ((2 ^ (j + 1) + N : ℕ) : ZMod L)

/-- The plaquette with base `b` (directions `d1 < d2`) lies in the window `{0, …, w − 1}` in
direction `κ`. -/
def Win (κ d1 d2 : Fin 4) (w : ℕ) (b : Torus4D L) : Prop :=
  ∃ n : ℕ, b κ = (n : ZMod L) ∧ n + dl κ d1 d2 < w

omit [NeZero L] in
theorem two_N_eq_zero (hLN : L = 2 * N) : (2 : ZMod L) * (N : ZMod L) = 0 := by
  have h : ((2 * N : ℕ) : ZMod L) = 0 := by rw [← hLN, ZMod.natCast_self]
  push_cast at h
  exact h

omit [NeZero L] in
theorem val_sub_cAt (hLN : L = 2 * N) {j m : ℕ} (hj : 2 ^ (j + 1) ≤ N) (hm : m < 2 ^ (j + 1)) :
    ((m : ZMod L) - cAt N j).val = m + N - 2 ^ (j + 1) := by
  have e : (m : ZMod L) - cAt N j = ((m + N - 2 ^ (j + 1) : ℕ) : ZMod L) := by
    unfold cAt
    rw [Nat.cast_sub (show 2 ^ (j + 1) ≤ m + N by omega)]
    push_cast
    linear_combination (-1 : ZMod L) * two_N_eq_zero hLN
  rw [e, ZMod.val_natCast_of_lt (show m + N - 2 ^ (j + 1) < L by omega)]

omit [NeZero L] in
theorem posAt_of_coord (hLN : L = 2 * N) {κ : Fin 4} {j m : ℕ} (hj : 2 ^ (j + 1) ≤ N)
    {ℓ : Link (Torus4D L)} (hm : ℓ.site κ = (m : ZMod L))
    (hlt : m + (if ℓ.dir = κ then 1 else 0) < 2 ^ (j + 1)) : posAt N κ (cAt N j) ℓ := by
  unfold posAt
  have hm' : m < 2 ^ (j + 1) := by split_ifs at hlt <;> omega
  rw [hm, val_sub_cAt hLN hj hm']
  split_ifs with h
  · rw [if_pos h] at hlt
    omega
  · omega

theorem shift_coord {κ : Fin 4} {b : Torus4D L} {n : ℕ} (hn : b κ = n) (d : Fin 4) :
    (Lattice4D.shift b d) κ = ((n + (if κ = d then 1 else 0) : ℕ) : ZMod L) := by
  show b κ + (if κ = d then 1 else 0) = _
  rw [hn]
  split_ifs <;> simp

omit [NeZero L] in
theorem dl_bounds {κ d1 d2 : Fin 4} (h12 : d1 ≠ d2) :
    (if d1 = κ then 1 else 0) ≤ dl κ d1 d2 ∧ (if d2 = κ then 1 else 0) ≤ dl κ d1 d2 ∧
      (if κ = d1 then 1 else 0) + (if d2 = κ then 1 else 0) ≤ dl κ d1 d2 ∧
      (if κ = d2 then 1 else 0) + (if d1 = κ then 1 else 0) ≤ dl κ d1 d2 := by
  unfold dl
  by_cases h1 : κ = d1 <;> by_cases h2 : κ = d2
  · exact absurd (h1.symm.trans h2) h12
  · simp [h1, h12, Ne.symm h12]
  · simp [h2, h12, Ne.symm h12]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- **Support control**: every link of a plaquette in the window of width `2^{j+1}` lies in the
positive half of `reflAt κ c_j`. -/
theorem plaq_links_posAt (hLN : L = 2 * N) {κ d1 d2 : Fin 4} (h12 : d1 < d2) {j : ℕ}
    (hj : 2 ^ (j + 1) ≤ N) {b : Torus4D L} (hb : Win κ d1 d2 (2 ^ (j + 1)) b) :
    ∀ ℓ ∈ plaqLinkSet (⟨b, d1, d2, h12⟩ : Plaquette (Torus4D L)), posAt N κ (cAt N j) ℓ := by
  obtain ⟨n, hn, hlt⟩ := hb
  obtain ⟨b1, b2, b3, b4⟩ := dl_bounds (κ := κ) h12.ne
  intro ℓ hℓ
  simp only [plaqLinkSet, Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl
  · exact posAt_of_coord hLN hj (m := n) hn
      (show n + (if d1 = κ then 1 else 0) < 2 ^ (j + 1) by omega)
  · exact posAt_of_coord hLN hj (shift_coord hn d1)
      (show n + (if κ = d1 then 1 else 0) + (if d2 = κ then 1 else 0) < 2 ^ (j + 1) by omega)
  · exact posAt_of_coord hLN hj (shift_coord hn d2)
      (show n + (if κ = d2 then 1 else 0) + (if d1 = κ then 1 else 0) < 2 ^ (j + 1) by omega)
  · exact posAt_of_coord hLN hj (m := n) hn
      (show n + (if d2 = κ then 1 else 0) < 2 ^ (j + 1) by omega)

omit [NeZero L] in
/-- **The reflection maps the window `{0, …, 2^{j+1} − 1}` onto `{2^{j+1}, …, 2^{j+2} − 1}`.** -/
theorem rbase_window (hLN : L = 2 * N) {κ d1 d2 : Fin 4} {j n : ℕ} {b : Torus4D L}
    (hn : b κ = (n : ZMod L)) (hlt : n + dl κ d1 d2 < 2 ^ (j + 1)) :
    rbase κ (cAt N j) d1 d2 b κ = ((2 ^ (j + 2) - 1 - n - dl κ d1 d2 : ℕ) : ZMod L) := by
  have hp : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
  rw [rbase_self, hn]
  unfold cAt
  rw [Nat.cast_sub (show dl κ d1 d2 ≤ 2 ^ (j + 2) - 1 - n by omega),
    Nat.cast_sub (show n ≤ 2 ^ (j + 2) - 1 by omega), Nat.cast_sub (show 1 ≤ 2 ^ (j + 2) by omega)]
  push_cast
  linear_combination two_N_eq_zero hLN

theorem dl_le_one (κ d1 d2 : Fin 4) : dl κ d1 d2 ≤ 1 := by
  unfold dl
  split_ifs <;> omega

/-! ## 4. One doubling step -/

section Doubling

variable {d1 d2 : Fin 4} (h12 : d1 < d2) (θ : ℝ)

/-- The event `plaqTerm ≥ θ` for the plaquette with base `b`. -/
def plaqEvent (b : Torus4D L) : Set (GaugeConfig (Torus4D L)) :=
  {U | θ ≤ plaqTerm U (⟨b, d1, d2, h12⟩ : Plaquette (Torus4D L))}

/-- All the plaquettes with bases in `Q` are bad. -/
def allBad (Q : Finset (Torus4D L)) : Set (GaugeConfig (Torus4D L)) :=
  ⋂ b ∈ Q, plaqEvent h12 θ b

theorem measurableSet_plaqEvent (b : Torus4D L) : MeasurableSet (plaqEvent (L := L) h12 θ b) :=
  measurableSet_le measurable_const (continuous_plaqTerm _).measurable

theorem measurableSet_allBad (Q : Finset (Torus4D L)) :
    MeasurableSet (allBad (L := L) h12 θ Q) :=
  Finset.measurableSet_biInter Q fun b _ => measurableSet_plaqEvent h12 θ b

/-- The reflection of the event: `R U ∈ allBad Q ↔ U ∈ allBad (r Q)`. -/
theorem reflAt_mem_allBad (κ : Fin 4) (c : ZMod L) (Q : Finset (Torus4D L))
    (U : GaugeConfig (Torus4D L)) :
    reflAt κ c U ∈ allBad h12 θ Q ↔ U ∈ allBad h12 θ (Q.image (rbase κ c d1 d2)) := by
  simp only [allBad, plaqEvent, Set.mem_iInter, Set.mem_setOf_eq, Finset.mem_image]
  constructor
  · rintro h _ ⟨b, hb, rfl⟩
    rw [← plaqTerm_reflAt κ c U b h12]
    exact h b hb
  · intro h b hb
    rw [plaqTerm_reflAt κ c U b h12]
    exact h _ ⟨b, hb, rfl⟩

theorem allBad_union_image (κ : Fin 4) (c : ZMod L) (Q : Finset (Torus4D L)) :
    allBad h12 θ (Q ∪ Q.image (rbase κ c d1 d2)) =
      allBad h12 θ (Q.image (rbase κ c d1 d2)) ∩ allBad h12 θ Q := by
  ext U
  simp only [allBad, Set.mem_iInter, Set.mem_inter_iff, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun b hb => h b (Or.inr hb), fun b hb => h b (Or.inl hb)⟩
  · rintro ⟨h1, h2⟩ b (hb | hb)
    · exact h2 b hb
    · exact h1 b hb

/-- `P(Q) = μ_β(all plaquettes with bases in `Q` are bad)`. -/
def probBad (β : ℝ) (Q : Finset (Torus4D L)) : ℝ :=
  (ymMeasure (Site := Torus4D L) β).real (allBad h12 θ Q)

/-- **Doubling inequality**: `P(Q)² ≤ P(Q ∪ r_j Q)` for `Q` in the window of width `2^{j+1}`. -/
theorem step_sq (hLN : L = 2 * N) (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (κ : Fin 4) {j : ℕ}
    (hj : 2 ^ (j + 1) ≤ N) {Q : Finset (Torus4D L)}
    (hQ : ∀ b ∈ Q, Win κ d1 d2 (2 ^ (j + 1)) b) :
    probBad h12 θ β Q ^ 2 ≤
      probBad h12 θ β (Q ∪ Q.image (rbase κ (cAt N j) d1 d2)) := by
  set F : GaugeConfig (Torus4D L) → ℝ := (allBad h12 θ Q).indicator 1 with hFdef
  have hm := measurableSet_allBad (L := L) h12 θ Q
  have hF : Measurable F := measurable_const.indicator hm
  have hC : ∀ U, |F U| ≤ 1 := fun U => by
    rw [hFdef]
    by_cases h : U ∈ allBad h12 θ Q <;> simp [h]
  have hloc : ∀ U U' : GaugeConfig (Torus4D L),
      (∀ ℓ, posAt N κ (cAt N j) ℓ → U ℓ = U' ℓ) → F U = F U' := by
    intro U U' h
    have hiff : U ∈ allBad h12 θ Q ↔ U' ∈ allBad h12 θ Q := by
      simp only [allBad, plaqEvent, Set.mem_iInter, Set.mem_setOf_eq]
      have he : ∀ b ∈ Q, plaqTerm U (⟨b, d1, d2, h12⟩ : Plaquette (Torus4D L)) =
          plaqTerm U' ⟨b, d1, d2, h12⟩ := fun b hb =>
        plaqTerm_congr fun ℓ hℓ => h ℓ (plaq_links_posAt hLN h12 hj (hQ b hb) ℓ hℓ)
      constructor
      · intro hU b hb
        rw [← he b hb]
        exact hU b hb
      · intro hU b hb
        rw [he b hb]
        exact hU b hb
    rw [hFdef]
    by_cases hU : U ∈ allBad h12 θ Q
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (hiff.1 hU)]
      rfl
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem (mt hiff.2 hU)]
  have hcs := sq_integral_le_rpForm hLN hN hβ κ (cAt N j) hF hC hloc
  have hint : ∫ U, F U ∂(ymMeasure (Site := Torus4D L) β) = probBad h12 θ β Q :=
    integral_indicator_one hm
  have hR : rpForm β κ (cAt N j) F F =
      probBad h12 θ β (Q ∪ Q.image (rbase κ (cAt N j) d1 d2)) := by
    unfold rpForm probBad
    rw [allBad_union_image, ← integral_indicator_one
      ((measurableSet_allBad h12 θ _).inter hm), Set.inter_indicator_one]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    show F (reflAt κ (cAt N j) U) * F U = _
    rw [Pi.mul_apply, hFdef]
    congr 1
    by_cases hU : U ∈ allBad h12 θ (Q.image (rbase κ (cAt N j) d1 d2))
    · rw [Set.indicator_of_mem hU,
        Set.indicator_of_mem ((reflAt_mem_allBad h12 θ κ (cAt N j) Q U).2 hU)]
      rfl
    · rw [Set.indicator_of_notMem hU,
        Set.indicator_of_notMem (mt (reflAt_mem_allBad h12 θ κ (cAt N j) Q U).1 hU)]
  rw [← hint, ← hR]
  exact hcs

omit [NeZero L] in
theorem win_mono {κ : Fin 4} {w w' : ℕ} (hw : w ≤ w') {b : Torus4D L}
    (hb : Win κ d1 d2 w b) : Win κ d1 d2 w' b := by
  obtain ⟨n, hn, hlt⟩ := hb
  exact ⟨n, hn, by omega⟩

omit [NeZero L] in
/-- After a doubling step the set is in the window of width `2^{j+2}`. -/
theorem step_win (hLN : L = 2 * N) {κ : Fin 4} {j : ℕ} (_hj : 2 ^ (j + 1) ≤ N)
    {Q : Finset (Torus4D L)} (hQ : ∀ b ∈ Q, Win κ d1 d2 (2 ^ (j + 1)) b) :
    ∀ b ∈ Q ∪ Q.image (rbase κ (cAt N j) d1 d2), Win κ d1 d2 (2 ^ (j + 2)) b := by
  have hp : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
  intro b hb
  rcases Finset.mem_union.1 hb with hb | hb
  · exact win_mono (by omega) (hQ b hb)
  · obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨n, hn, hlt⟩ := hQ b' hb'
    have hd := dl_le_one κ d1 d2
    exact ⟨_, rbase_window hLN hn hlt, by omega⟩

omit [NeZero L] in
/-- **The copies are distinct**: a doubling step doubles the number of plaquettes. -/
theorem step_card (hLN : L = 2 * N) {κ : Fin 4} {j : ℕ} (hj : 2 ^ (j + 1) ≤ N)
    {Q : Finset (Torus4D L)} (hQ : ∀ b ∈ Q, Win κ d1 d2 (2 ^ (j + 1)) b) :
    (Q ∪ Q.image (rbase κ (cAt N j) d1 d2)).card = 2 * Q.card := by
  have hp : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
  have hL : 2 ^ (j + 2) ≤ L := by omega
  have hdisj : Disjoint Q (Q.image (rbase κ (cAt N j) d1 d2)) := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨b', hb'Q, hbb⟩ := Finset.mem_image.1 hb'
    obtain ⟨n, hn, hlt⟩ := hQ b hb
    obtain ⟨n', hn', hlt'⟩ := hQ b' hb'Q
    have hw := rbase_window (N := N) hLN hn' hlt'
    rw [hbb, hn] at hw
    have hv := congrArg ZMod.val hw
    rw [ZMod.val_natCast_of_lt (show n < L by omega),
      ZMod.val_natCast_of_lt (show 2 ^ (j + 2) - 1 - n' - dl κ d1 d2 < L by omega)] at hv
    omega
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (rbase_injective κ (cAt N j) d1 d2)]
  ring

omit [NeZero L] in
/-- Doubling does not change the coordinates other than `κ`. -/
theorem step_other {κ : Fin 4} {c : ZMod L} {Q : Finset (Torus4D L)} {T : Finset (Fin 4)}
    (hκT : κ ∉ T) (hQ : ∀ b ∈ Q, ∀ ν ∈ T, b ν = 0) :
    ∀ b ∈ Q ∪ Q.image (rbase κ c d1 d2), ∀ ν ∈ T, b ν = 0 := by
  intro b hb ν hν
  rcases Finset.mem_union.1 hb with hb | hb
  · exact hQ b hb ν hν
  · obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    rw [rbase_ne _ _ _ _ _ (fun h => hκT (by rw [← h]; exact hν))]
    exact hQ b' hb' ν hν

/-! ## 5. Iterating in one direction, then in all four -/

variable (N) in
/-- `j` doubling steps in direction `κ`. -/
def iterDir (κ : Fin 4) : ℕ → Finset (Torus4D L) → Finset (Torus4D L)
  | 0, Q => Q
  | j + 1, Q => iterDir κ j Q ∪ (iterDir κ j Q).image (rbase κ (cAt N j) d1 d2)

theorem probBad_nonneg (β : ℝ) (Q : Finset (Torus4D L)) : 0 ≤ probBad h12 θ β Q :=
  measureReal_nonneg

/-- **One direction**: `k` doublings, starting from a set with `x_κ = 0`. -/
theorem iterDir_spec (hLN : L = 2 * N) {k : ℕ} (hNk : N = 2 ^ k) {β : ℝ} (hβ : 0 ≤ β)
    (κ : Fin 4) {T : Finset (Fin 4)} (hκT : κ ∉ T) {Q : Finset (Torus4D L)}
    (hQ0 : ∀ b ∈ Q, b κ = 0) (hQT : ∀ b ∈ Q, ∀ ν ∈ T, b ν = 0) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ^ Q.card ≤ probBad h12 θ β Q) :
    ∀ j ≤ k, (∀ b ∈ iterDir (d1 := d1) (d2 := d2) N κ j Q, Win κ d1 d2 (2 ^ (j + 1)) b) ∧
      (iterDir (d1 := d1) (d2 := d2) N κ j Q).card = 2 ^ j * Q.card ∧
      (∀ b ∈ iterDir (d1 := d1) (d2 := d2) N κ j Q, ∀ ν ∈ T, b ν = 0) ∧
      x ^ (iterDir (d1 := d1) (d2 := d2) N κ j Q).card ≤
        probBad h12 θ β (iterDir (d1 := d1) (d2 := d2) N κ j Q) := by
  have hN : 1 ≤ N := by
    rw [hNk]
    exact Nat.one_le_two_pow
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun b hb => ⟨0, by rw [hQ0 b hb, Nat.cast_zero], ?_⟩, by simp [iterDir], hQT, hx⟩
    have := dl_le_one κ d1 d2
    simp only [zero_add, pow_one]
    omega
  | succ j ih =>
    intro hjk
    obtain ⟨hW, hcard, hT, hP⟩ := ih (by omega)
    have hj : 2 ^ (j + 1) ≤ N := by
      rw [hNk]
      exact Nat.pow_le_pow_right (by norm_num) hjk
    refine ⟨step_win hLN hj hW, ?_, step_other hκT hT, ?_⟩
    · show (iterDir N κ j Q ∪ (iterDir N κ j Q).image (rbase κ (cAt N j) d1 d2)).card = _
      rw [step_card hLN hj hW, hcard]
      ring
    · show x ^ (iterDir N κ j Q ∪ (iterDir N κ j Q).image (rbase κ (cAt N j) d1 d2)).card ≤
        probBad h12 θ β (iterDir N κ j Q ∪ (iterDir N κ j Q).image (rbase κ (cAt N j) d1 d2))
      rw [step_card hLN hj hW, pow_mul']
      calc (x ^ (iterDir (d1 := d1) (d2 := d2) N κ j Q).card) ^ 2
          ≤ probBad h12 θ β (iterDir (d1 := d1) (d2 := d2) N κ j Q) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg hx0 _) hP 2
        _ ≤ _ := step_sq h12 θ hLN hN hβ κ hj hW

variable (N) in
/-- **The chessboard set**: `k` doublings in each of the four directions, starting from the base
`0`. -/
def chessQ (k : ℕ) : Finset (Torus4D L) :=
  iterDir (d1 := d1) (d2 := d2) N 3 k
    (iterDir (d1 := d1) (d2 := d2) N 2 k
      (iterDir (d1 := d1) (d2 := d2) N 1 k
        (iterDir (d1 := d1) (d2 := d2) N 0 k ({0} : Finset (Torus4D L)))))

/-- **Chessboard inequality and count, at the origin.** -/
theorem chessboard_origin (hLN : L = 2 * N) {k : ℕ} (hNk : N = 2 ^ k) {β : ℝ} (hβ : 0 ≤ β) :
    (chessQ (d1 := d1) (d2 := d2) (L := L) N k).card = N ^ 4 ∧
      probBad h12 θ β ({0} : Finset (Torus4D L)) ^ (N ^ 4) ≤
        probBad h12 θ β (chessQ (d1 := d1) (d2 := d2) (L := L) N k) := by
  set x := probBad h12 θ β ({0} : Finset (Torus4D L)) with hxdef
  have hx0 : 0 ≤ x := probBad_nonneg h12 θ β _
  have h0 := iterDir_spec h12 θ hLN hNk hβ 0 (T := {1, 2, 3}) (by decide)
    (Q := ({0} : Finset (Torus4D L)))
    (by simp) (by simp) hx0 (by simp [hxdef]) k le_rfl
  obtain ⟨_, c0, t0, p0⟩ := h0
  have h1 := iterDir_spec h12 θ hLN hNk hβ 1 (T := {2, 3}) (by decide)
    (fun b hb => t0 b hb 1 (by decide)) (fun b hb ν hν => t0 b hb ν (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hν ⊢
      tauto)) hx0 p0 k le_rfl
  obtain ⟨_, c1, t1, p1⟩ := h1
  have h2 := iterDir_spec h12 θ hLN hNk hβ 2 (T := {3}) (by decide)
    (fun b hb => t1 b hb 2 (by decide)) (fun b hb ν hν => t1 b hb ν (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hν ⊢
      tauto)) hx0 p1 k le_rfl
  obtain ⟨_, c2, t2, p2⟩ := h2
  have h3 := iterDir_spec h12 θ hLN hNk hβ 3 (T := ∅) (by decide)
    (fun b hb => t2 b hb 3 (by decide)) (by simp) hx0 p2 k le_rfl
  obtain ⟨_, c3, _, p3⟩ := h3
  have hcard : (chessQ (d1 := d1) (d2 := d2) (L := L) N k).card = N ^ 4 := by
    show (iterDir N 3 k (iterDir N 2 k (iterDir N 1 k (iterDir N 0 k {0})))).card = N ^ 4
    rw [c3, c2, c1, c0, Finset.card_singleton, hNk]
    ring
  refine ⟨hcard, ?_⟩
  rw [← hcard]
  exact p3

end Doubling

/-! ## 6. Any plaquette, by translation -/

/-- **Chessboard inequality for the plaquette `⟨x, d1, d2⟩`.** On the torus `(ℤ/L)^4` with
`L = 2N`, `N = 2^k`, `β ≥ 0`, and any threshold `θ`: with `M = N^4 = (L/2)^4`,
`μ_β(plaqTerm_{⟨x,d1,d2⟩} ≥ θ)^M ≤ μ_β(plaqTerm_{⟨b+x,d1,d2⟩} ≥ θ for all b ∈ chessQ)`,
and `chessQ` has exactly `M` elements (distinct plaquettes). -/
theorem chessboard_at (hLN : L = 2 * N) {k : ℕ} (hNk : N = 2 ^ k) {β : ℝ} (hβ : 0 ≤ β)
    {d1 d2 : Fin 4} (h12 : d1 < d2) (θ : ℝ) (x : Torus4D L) :
    (chessQ (d1 := d1) (d2 := d2) (L := L) N k).card = N ^ 4 ∧
      (ymMeasure (Site := Torus4D L) β).real
          {U | θ ≤ plaqTerm U (⟨x, d1, d2, h12⟩ : Plaquette (Torus4D L))} ^ (N ^ 4) ≤
        (ymMeasure (Site := Torus4D L) β).real
          (⋂ b ∈ chessQ (d1 := d1) (d2 := d2) (L := L) N k,
            {U | θ ≤ plaqTerm U (⟨b + x, d1, d2, h12⟩ : Plaquette (Torus4D L))}) := by
  obtain ⟨hcard, hineq⟩ := chessboard_origin h12 θ hLN hNk hβ
  refine ⟨hcard, ?_⟩
  have hT := measurable_transConfig (L := L) x
  have hpre : ∀ S : Set (GaugeConfig (Torus4D L)), MeasurableSet S →
      (ymMeasure (Site := Torus4D L) β).real (transConfig x ⁻¹' S) =
        (ymMeasure (Site := Torus4D L) β).real S := fun S hS => by
    rw [measureReal_def, measureReal_def, ← Measure.map_apply hT hS, ymMeasure_trans]
  have e1 : {U | θ ≤ plaqTerm U (⟨x, d1, d2, h12⟩ : Plaquette (Torus4D L))} =
      transConfig x ⁻¹' allBad h12 θ {0} := by
    ext U
    simp only [allBad, plaqEvent, Set.mem_preimage, Set.mem_iInter, Finset.mem_singleton,
      Set.mem_setOf_eq, plaqTerm_trans]
    constructor
    · rintro h b rfl
      simpa [transPlaq] using h
    · intro h
      simpa [transPlaq] using h 0 rfl
  have e2 : (⋂ b ∈ chessQ (d1 := d1) (d2 := d2) (L := L) N k,
      {U | θ ≤ plaqTerm U (⟨b + x, d1, d2, h12⟩ : Plaquette (Torus4D L))}) =
      transConfig x ⁻¹' allBad h12 θ (chessQ (d1 := d1) (d2 := d2) (L := L) N k) := by
    ext U
    simp only [allBad, plaqEvent, Set.mem_preimage, Set.mem_iInter, Set.mem_setOf_eq,
      plaqTerm_trans]
    rfl
  rw [e1, e2, hpre _ (measurableSet_allBad h12 θ _), hpre _ (measurableSet_allBad h12 θ _)]
  exact hineq

end YangMillsMassGap.G6
