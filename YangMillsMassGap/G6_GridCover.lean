import YangMillsMassGap.G6_ChessboardGeneral

/-!
# G6 (clusters of defects, step 1b): five grid offsets, minimality, and combining the grids

The chessboard cells have side 2; a grid is fixed by an offset `o ∈ {0,1}^4` (parity of the first
coordinate of each cell in each direction). A plaquette with directions `d1 < d2` and base `x`
lies inside a cell of the grid `o` iff `x_{d1}` and `x_{d2}` have the parities `o_{d1}`, `o_{d2}`
(in the other directions it occupies a single coordinate) (`Fits`).

* **Five offsets suffice** (`offsets5_covers`): the rows `0000, 0111, 1011, 1101, 1110` show all
  four parity combinations in every pair of coordinates; hence every plaquette fits one of the
  five grids (`exists_fits`).
* **Four do not** (`not_covers_four`): with four rows, every pair of columns must show the four
  combinations exactly once, so each column is balanced and two columns are neither equal nor
  complementary; the "partner of row 0" (the other row with the same value) then takes four
  distinct values in a set of three (pigeonhole).
* **Combining the grids** (`bad_pow_five_le`): splitting `S` into the five classes `S_r` (plaquettes
  fitting grid `r`), if `Φ(S_r) ≤ q^{|S_r|}` for every `r` and `0 ≤ q ≤ 1`, then
  `Φ(S)^5 ≤ q^{|S|}`. No Hölder inequality: `Φ(S) ≤ Φ(S_r)` for each `r` (monotonicity), and
  `Σ_r |S_r| ≥ |S|` (covering).

The single-grid estimate `Φ(S_r) ≤ q^{|S_r|}` is a hypothesis here; it is the iteration of the
reflection step, not yet formalized.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.G5C5

/-! ## Five offsets cover all parity pairs -/

/-- The offsets `0000, 0111, 1011, 1101, 1110` (row `r`, coordinate `i`). -/
def offsets5 (r : Fin 5) (i : Fin 4) : Bool := decide (r.val ≠ 0 ∧ r.val ≠ i.val + 1)

/-- A family of offsets covers all parity pairs: every pair of distinct coordinates shows the four
combinations of values. -/
def Covers {K : ℕ} (o : Fin K → Fin 4 → Bool) : Prop :=
  ∀ i j : Fin 4, i ≠ j → ∀ a b : Bool, ∃ r, o r i = a ∧ o r j = b

/-- **Five offsets suffice.** -/
theorem offsets5_covers : Covers offsets5 := by
  unfold Covers offsets5
  decide

/-! ## Four offsets do not suffice -/

/-- The "partner of row 0": the other row with the same value (for a balanced column). -/
def partnerIdx (u : Fin 4 → Bool) : Fin 3 :=
  if u 1 = u 0 then 0 else if u 2 = u 0 then 1 else 2

theorem partner_ne_aux : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
    (∀ x y : Bool, (a0 = x ∧ b0 = y) ∨ (a1 = x ∧ b1 = y) ∨ (a2 = x ∧ b2 = y) ∨
      (a3 = x ∧ b3 = y)) →
    (if a1 = a0 then (0 : Fin 3) else if a2 = a0 then 1 else 2) ≠
      (if b1 = b0 then (0 : Fin 3) else if b2 = b0 then 1 else 2) := by
  decide

/-- Two columns showing all four combinations in four rows have different partners. -/
theorem partnerIdx_ne {u v : Fin 4 → Bool} (h : ∀ a b : Bool, ∃ r, u r = a ∧ v r = b) :
    partnerIdx u ≠ partnerIdx v := by
  have h' : ∀ x y : Bool, (u 0 = x ∧ v 0 = y) ∨ (u 1 = x ∧ v 1 = y) ∨ (u 2 = x ∧ v 2 = y) ∨
      (u 3 = x ∧ v 3 = y) := by
    intro x y
    obtain ⟨r, hr⟩ := h x y
    fin_cases r
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (Or.inl hr))
    · exact Or.inr (Or.inr (Or.inr hr))
  exact partner_ne_aux _ _ _ _ _ _ _ _ h'

/-- **Four offsets never cover all parity pairs**, so five is minimal. -/
theorem not_covers_four (o : Fin 4 → Fin 4 → Bool) : ¬ Covers o := by
  intro hc
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin 4 => partnerIdx fun r => o r i) (by simp)
  exact partnerIdx_ne (u := fun r => o r i) (v := fun r => o r j) (hc i j hij) he

/-! ## Plaquettes and grids -/

variable {L : ℕ} [NeZero L]

/-- Parity of a coordinate (`L` even). -/
def parityB (t : ZMod L) : Bool := decide (t.val % 2 = 1)

/-- The plaquette `p` lies inside a cell of the grid with offset `o`. -/
def Fits (o : Fin 4 → Bool) (p : Plaquette (Torus4D L)) : Prop :=
  o p.dir1 = parityB (p.site p.dir1) ∧ o p.dir2 = parityB (p.site p.dir2)

instance (o : Fin 4 → Bool) : DecidablePred (Fits (L := L) o) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

omit [NeZero L] in
/-- **Every plaquette fits one of the five grids.** -/
theorem exists_fits (p : Plaquette (Torus4D L)) : ∃ r : Fin 5, Fits (offsets5 r) p := by
  obtain ⟨r, h1, h2⟩ := offsets5_covers p.dir1 p.dir2 (ne_of_lt p.h_lt)
    (parityB (p.site p.dir1)) (parityB (p.site p.dir2))
  exact ⟨r, h1, h2⟩

/-! ## Combining the five grids -/

theorem badOf_anti (θ : ℝ) {A B : Finset (Plaquette (Torus4D L))} (h : A ⊆ B) :
    badOf θ B ⊆ badOf θ A := by
  intro U hU
  simp only [badOf, Set.mem_iInter] at hU ⊢
  exact fun p hp => hU p (h hp)

/-- **Monotonicity of `Φ`**: enlarging the set of plaquettes required to be bad shrinks the
event, so `0 ≤ Φ(B) ≤ Φ(A)` whenever `A ⊆ B`. -/
theorem measureReal_badOf_anti {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ)
    {A B : Finset (Plaquette (Torus4D L))} (h : A ⊆ B) :
    0 ≤ (ymMeasure (Site := Torus4D L) β).real (badOf θ B) ∧
      (ymMeasure (Site := Torus4D L) β).real (badOf θ B) ≤
        (ymMeasure (Site := Torus4D L) β).real (badOf θ A) := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Torus4D L) hβ
  exact ⟨measureReal_nonneg, measureReal_mono (badOf_anti θ h)⟩

/-- **From one grid to all plaquettes.** If `Φ(S_r) ≤ q^{|S_r|}` for the five classes
`S_r = {p ∈ S : p fits grid r}` and `0 ≤ q ≤ 1`, then `Φ(S)^5 ≤ q^{|S|}`. -/
theorem bad_pow_five_le {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ) (S : Finset (Plaquette (Torus4D L)))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hgrid : ∀ r : Fin 5, (ymMeasure (Site := Torus4D L) β).real
      (badOf θ (S.filter (Fits (offsets5 r)))) ≤ q ^ (S.filter (Fits (offsets5 r))).card) :
    (ymMeasure (Site := Torus4D L) β).real (badOf θ S) ^ 5 ≤ q ^ S.card := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Torus4D L) hβ
  have h0 : 0 ≤ (ymMeasure (Site := Torus4D L) β).real (badOf θ S) := measureReal_nonneg
  have hle : ∀ r : Fin 5, (ymMeasure (Site := Torus4D L) β).real (badOf θ S) ≤
      q ^ (S.filter (Fits (offsets5 r))).card := fun r =>
    (measureReal_badOf_anti hβ θ (Finset.filter_subset _ S)).2.trans (hgrid r)
  have hcard : S.card ≤ ∑ r : Fin 5, (S.filter (Fits (offsets5 r))).card := by
    calc S.card ≤ (Finset.univ.biUnion fun r : Fin 5 => S.filter (Fits (offsets5 r))).card :=
          Finset.card_le_card fun p hp => by
            obtain ⟨r, hr⟩ := exists_fits p
            exact Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, Finset.mem_filter.2 ⟨hp, hr⟩⟩
      _ ≤ ∑ r : Fin 5, (S.filter (Fits (offsets5 r))).card := Finset.card_biUnion_le
  calc (ymMeasure (Site := Torus4D L) β).real (badOf θ S) ^ 5
      = ∏ _r : Fin 5, (ymMeasure (Site := Torus4D L) β).real (badOf θ S) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ r : Fin 5, q ^ (S.filter (Fits (offsets5 r))).card :=
        Finset.prod_le_prod (fun _ _ => h0) (fun r _ => hle r)
    _ = q ^ ∑ r : Fin 5, (S.filter (Fits (offsets5 r))).card := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ q ^ S.card := pow_le_pow_of_le_one hq0 hq1 hcard

end YangMillsMassGap.G6
