import YangMillsMassGap.G7_StrongCoupling

/-!
# G7 — Exact neighbour count on the torus: two links share at most one plaquette

On `(ℤ/L)⁴` with `L ≥ 3`, two distinct links lie in at most one common plaquette
(`sharedCard_le_one`). Hence the crude pair constant is `c(e,f) = k(e,f)(e^{4β} − 1)` with
`k ∈ {0, 1}`, and the row sums are `≤ 18 (e^{4β} − 1)` (each link lies in 6 plaquettes, each
with 3 other links). This gives the heat-bath gap `≥ 1 − 18(e^{4β} − 1)`, uniformly in `L ≥ 3`,
on the window `β ≤ ln(19/18)/4 ≈ 0.0135` (`torus_strong_coupling_gap_exact`), and `≥ 1/4` for
`β ≤ 1/100` (`torus_strong_coupling_gap_exact_explicit`).

The geometric core is a finite statement about integer offsets in `ℤ⁴`
(`finite_core`, checked by `decide +kernel`), transferred to `ZMod L` using that the relevant
coordinates lie in `{0, 1, 2}` and `L ≥ 3`.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G7

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C5

/-! ## Offsets of the four links of a plaquette -/

/-- Unit vector `e_μ` as a `0/1` vector. -/
def eVec (μ : Fin 4) : Fin 4 → ℕ := fun c => if c = μ then 1 else 0

/-- Base-point offset of the `i`-th link of the plaquette `(μ, ν)`:
`0 ↦ 0`, `1 ↦ e_μ`, `2 ↦ e_ν`, `3 ↦ 0`. -/
def lnkOff (μ ν i : Fin 4) : Fin 4 → ℕ :=
  if i.val = 1 then eVec μ else if i.val = 2 then eVec ν else fun _ => 0

/-- Direction of the `i`-th link of the plaquette `(μ, ν)`: `μ, ν, μ, ν`. -/
def lnkDir (μ ν i : Fin 4) : Fin 4 :=
  if i.val % 2 = 0 then μ else ν

theorem lnkOff_le_one (μ ν i c : Fin 4) : lnkOff μ ν i c ≤ 1 := by
  revert μ ν i c
  decide

/-- **Finite core** (in `ℤ⁴`): two distinct links lying in the plaquettes `(x, μ, ν)` and
`(x', μ', ν')`, with `x' = x + o_i − o'_k`, force `x = x'`, `μ = μ'`, `ν = ν'`. -/
theorem finite_core : ∀ μ ν μ' ν' i j k l : Fin 4, μ < ν → μ' < ν' →
    lnkDir μ ν i = lnkDir μ' ν' k → lnkDir μ ν j = lnkDir μ' ν' l →
    (∀ c, lnkOff μ ν i c + lnkOff μ' ν' l c = lnkOff μ ν j c + lnkOff μ' ν' k c) →
    ¬ ((∀ c, lnkOff μ ν i c = lnkOff μ ν j c) ∧ lnkDir μ ν i = lnkDir μ ν j) →
    (∀ c, lnkOff μ ν i c = lnkOff μ' ν' k c) ∧ μ = μ' ∧ ν = ν' := by
  decide +kernel

/-! ## Transfer to the torus -/

variable {L : ℕ} [NeZero L]

/-- The site `x + o` of the torus, for a `0/1`-offset `o`. -/
def siteOff (x : Torus4D L) (o : Fin 4 → ℕ) : Torus4D L :=
  x + fun c => ((o c : ℕ) : ZMod L)

theorem siteOff_zero (x : Torus4D L) : siteOff x (fun _ => 0) = x := by
  funext c
  simp [siteOff]

theorem siteOff_eVec (x : Torus4D L) (μ : Fin 4) :
    siteOff x (eVec μ) = Lattice4D.shift x μ := by
  funext c
  show x c + ((eVec μ c : ℕ) : ZMod L) = torusShift x μ c
  unfold torusShift eVec
  split_ifs <;> simp

theorem exists_offset_of_mem {p : Plaquette (Torus4D L)} {ℓ : Link (Torus4D L)}
    (h : ℓ ∈ plaqLinkSet p) :
    ∃ i : Fin 4, ℓ = ⟨siteOff p.site (lnkOff p.dir1 p.dir2 i), lnkDir p.dir1 p.dir2 i⟩ := by
  unfold plaqLinkSet at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h
  · refine ⟨0, ?_⟩
    have e1 : lnkOff p.dir1 p.dir2 0 = fun _ => 0 := by simp [lnkOff]
    have e2 : lnkDir p.dir1 p.dir2 0 = p.dir1 := by simp [lnkDir]
    rw [h, e1, e2, siteOff_zero]
  · refine ⟨1, ?_⟩
    have e1 : lnkOff p.dir1 p.dir2 1 = eVec p.dir1 := by simp [lnkOff]
    have e2 : lnkDir p.dir1 p.dir2 1 = p.dir2 := by simp [lnkDir]
    rw [h, e1, e2, siteOff_eVec]
  · refine ⟨2, ?_⟩
    have e1 : lnkOff p.dir1 p.dir2 2 = eVec p.dir2 := by
      unfold lnkOff
      rw [if_neg (by decide), if_pos (by decide)]
    have e2 : lnkDir p.dir1 p.dir2 2 = p.dir1 := by
      unfold lnkDir
      rw [if_pos (by decide)]
    rw [h, e1, e2, siteOff_eVec]
  · refine ⟨3, ?_⟩
    have e1 : lnkOff p.dir1 p.dir2 3 = fun _ => 0 := by
      unfold lnkOff
      rw [if_neg (by decide), if_neg (by decide)]
    have e2 : lnkDir p.dir1 p.dir2 3 = p.dir2 := by
      unfold lnkDir
      rw [if_neg (by decide)]
    rw [h, e1, e2, siteOff_zero]

omit [NeZero L] in
theorem natCast_inj_of_lt {a b : ℕ} (ha : a < L) (hb : b < L)
    (h : (a : ZMod L) = (b : ZMod L)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- **Two distinct links lie in at most one common plaquette** (`L ≥ 3`). -/
theorem plaq_eq_of_shared (hL : 3 ≤ L) {p q : Plaquette (Torus4D L)}
    {ℓ ℓ' : Link (Torus4D L)} (hne : ℓ ≠ ℓ')
    (hp : ℓ ∈ plaqLinkSet p) (hp' : ℓ' ∈ plaqLinkSet p)
    (hq : ℓ ∈ plaqLinkSet q) (hq' : ℓ' ∈ plaqLinkSet q) : p = q := by
  obtain ⟨i, hi⟩ := exists_offset_of_mem hp
  obtain ⟨j, hj⟩ := exists_offset_of_mem hp'
  obtain ⟨k, hk⟩ := exists_offset_of_mem hq
  obtain ⟨l, hl⟩ := exists_offset_of_mem hq'
  obtain ⟨x, μ, ν, hμν⟩ := p
  obtain ⟨x', μ', ν', hμν'⟩ := q
  simp only at hi hj hk hl
  have e1 := hi.symm.trans hk
  have e2 := hj.symm.trans hl
  rw [Link.mk.injEq] at e1 e2
  obtain ⟨s1, d1⟩ := e1
  obtain ⟨s2, d2⟩ := e2
  have hcoord : ∀ c, lnkOff μ ν i c + lnkOff μ' ν' l c = lnkOff μ ν j c + lnkOff μ' ν' k c := by
    intro c
    have a1 := congrFun s1 c
    have a2 := congrFun s2 c
    simp only [siteOff, Pi.add_apply] at a1 a2
    have hz : ((lnkOff μ ν i c + lnkOff μ' ν' l c : ℕ) : ZMod L) =
        ((lnkOff μ ν j c + lnkOff μ' ν' k c : ℕ) : ZMod L) := by
      push_cast
      linear_combination a1 - a2
    have b1 := lnkOff_le_one μ ν i c
    have b2 := lnkOff_le_one μ' ν' l c
    have b3 := lnkOff_le_one μ ν j c
    have b4 := lnkOff_le_one μ' ν' k c
    exact natCast_inj_of_lt (by omega) (by omega) hz
  have hnot : ¬ ((∀ c, lnkOff μ ν i c = lnkOff μ ν j c) ∧ lnkDir μ ν i = lnkDir μ ν j) := by
    rintro ⟨ho, hd⟩
    apply hne
    rw [hi, hj, hd, show lnkOff μ ν i = lnkOff μ ν j from funext ho]
  obtain ⟨ho, rfl, rfl⟩ := finite_core μ ν μ' ν' i j k l hμν hμν' d1 d2 hcoord hnot
  have hx : x = x' := by
    have h1 := s1
    rw [show lnkOff μ ν i = lnkOff μ ν k from funext ho] at h1
    simp only [siteOff] at h1
    exact add_right_cancel h1
  subst hx
  rfl

theorem sharedCard_le_one (hL : 3 ≤ L) {ℓ ℓ' : Link (Torus4D L)} (hne : ℓ ≠ ℓ') :
    sharedCard ℓ ℓ' ≤ 1 := by
  unfold sharedCard
  rw [Finset.card_le_one]
  intro p hp q hq
  simp only [plaqsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  exact plaq_eq_of_shared hL hne hp.1 hp.2 hq.1 hq.2

/-! ## Exact row sums and the gap -/

theorem pairConst_eq_of_le_one {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]
    (β : ℝ) {e f : Link Site} (h : sharedCard e f ≤ 1) :
    pairConst β e f = (sharedCard e f : ℝ) * (Real.exp (4 * β) - 1) := by
  unfold pairConst
  rcases (show sharedCard e f = 0 ∨ sharedCard e f = 1 by omega) with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    simp

/-- **Exact row sums**: `Σ_{f ≠ e} c(e,f) ≤ 18 (e^{4β} − 1)` on `(ℤ/L)⁴`, `L ≥ 3`. -/
theorem torus_row_sum_exact (hL : 3 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link (Torus4D L)) :
    ∑ ℓ' ∈ Finset.univ.erase ℓ, pairConst β ℓ ℓ' ≤ 18 * (Real.exp (4 * β) - 1) := by
  have hE : 0 ≤ Real.exp (4 * β) - 1 := by
    have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 4 * β)
    linarith
  have h2 : (plaqsAt ℓ).card ≤ 6 := card_plaqsAt_le ℓ
  have hk : ∑ ℓ' ∈ Finset.univ.erase ℓ, sharedCard ℓ ℓ' ≤ 18 := by
    calc ∑ ℓ' ∈ Finset.univ.erase ℓ, sharedCard ℓ ℓ'
        = ∑ ℓ' ∈ Finset.univ.erase ℓ, (sharedPlaqs ℓ ℓ').card := rfl
      _ ≤ 3 * (plaqsAt ℓ).card := sum_card_sharedPlaqs_le ℓ
      _ ≤ 18 := by omega
  have hk' : ((∑ ℓ' ∈ Finset.univ.erase ℓ, sharedCard ℓ ℓ' : ℕ) : ℝ) ≤ 18 := by
    exact_mod_cast hk
  calc ∑ ℓ' ∈ Finset.univ.erase ℓ, pairConst β ℓ ℓ'
      = ∑ ℓ' ∈ Finset.univ.erase ℓ, (sharedCard ℓ ℓ' : ℝ) * (Real.exp (4 * β) - 1) :=
        Finset.sum_congr rfl fun ℓ' hℓ' =>
          pairConst_eq_of_le_one β (sharedCard_le_one hL (Finset.ne_of_mem_erase hℓ').symm)
    _ = ((∑ ℓ' ∈ Finset.univ.erase ℓ, sharedCard ℓ ℓ' : ℕ) : ℝ) * (Real.exp (4 * β) - 1) := by
        rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ 18 * (Real.exp (4 * β) - 1) := mul_le_mul_of_nonneg_right hk' hE

/-- **Heat-bath gap `≥ 1 − 18(e^{4β} − 1)` on `(ℤ/L)⁴`, uniformly in `L ≥ 3`.** -/
theorem torus_strong_coupling_gap_exact (hL : 3 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (hS : 18 * (Real.exp (4 * β) - 1) ≤ 1)
    {f : Lp ℝ 2 (ymMeasure (Site := Torus4D L) β)}
    (hf : f ∈ closure (Set.range
      (Angle.heatbathOp Finset.univ (linkProj (Site := Torus4D L) β)))) :
    (1 - 18 * (Real.exp (4 * β) - 1)) * ‖f‖ ^ 2 ≤
      inner ℝ (Angle.heatbathOp Finset.univ (linkProj β) f) f :=
  strong_coupling_gap hβ _ hS (torus_row_sum_exact hL hβ) hf

/-- The window `18(e^{4β} − 1) ≤ 1` is exactly `β ≤ ln(19/18)/4`. -/
theorem exact_window {β : ℝ} (hβ1 : β ≤ Real.log (19 / 18) / 4) :
    18 * (Real.exp (4 * β) - 1) ≤ 1 := by
  have h : Real.exp (4 * β) ≤ 19 / 18 := by
    calc Real.exp (4 * β) ≤ Real.exp (Real.log (19 / 18)) := Real.exp_le_exp.2 (by linarith)
      _ = 19 / 18 := Real.exp_log (by norm_num)
  linarith

/-- **Explicit form**: for `0 ≤ β ≤ 1/100` and every `L ≥ 3`, the heat-bath gap is `≥ 1/4`. -/
theorem torus_strong_coupling_gap_exact_explicit (hL : 3 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β ≤ 1 / 100) {f : Lp ℝ 2 (ymMeasure (Site := Torus4D L) β)}
    (hf : f ∈ closure (Set.range
      (Angle.heatbathOp Finset.univ (linkProj (Site := Torus4D L) β)))) :
    (1 / 4) * ‖f‖ ^ 2 ≤ inner ℝ (Angle.heatbathOp Finset.univ (linkProj β) f) f := by
  have hpos := Real.exp_pos (1 / 25 : ℝ)
  have he : Real.exp (4 * β) ≤ Real.exp (1 / 25) := Real.exp_le_exp.2 (by linarith)
  have h1 := Real.add_one_le_exp (-(1 / 25 : ℝ))
  have h2 : Real.exp (1 / 25) * Real.exp (-(1 / 25)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_left h1 hpos.le
  rw [h2] at h3
  have hc : 18 * (Real.exp (4 * β) - 1) ≤ 3 / 4 := by linarith
  have h := torus_strong_coupling_gap_exact hL hβ (by linarith) hf
  have h' : (1 / 4 : ℝ) * ‖f‖ ^ 2 ≤ (1 - 18 * (Real.exp (4 * β) - 1)) * ‖f‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  exact h'.trans h

end YangMillsMassGap.G7
