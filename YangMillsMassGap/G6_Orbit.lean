import YangMillsMassGap.G6_HalfPartition

/-!
# G6.3-C: compositions of reflections, copies of a cell, and the exact orbit count

Setting: the torus `(ℤ/L)^4`, `L = 2N`; the grid of side-2 cells with offset `0` (cell `α` has
coordinates `{2α_κ, 2α_κ + 1}` in each direction `κ`, `α_κ < N`); `δ_κ(p) = 1` if the plaquette
`p` extends in direction `κ`.

1. **Two reflections** (`reflPlaqAt_comp`, `reflPlaqAt_comm`): two reflections in the same
   direction compose to the translation by `2(c' − c) e_κ`; reflections in different directions
   commute.
2. **All levels: copying a cell to any cell** (`copy1`, `copy`). In direction `κ`, from slab `i` to
   slab `j`: the translation by `2(j − i)` (two reflections) if `i + j` is even, the reflection with
   offset `i + j + 1` if it is odd (`copy1_eq`). `copy α γ` does this in the four directions. It is
   injective (`copy_injective`), preserves the grid (`fits_copy`), and sends every plaquette of
   cell `α` to a plaquette of cell `γ` (`copy_inCell`), keeping the parity condition
   (`δ = 1 ⇒` even base) at every level.
3. **Exact orbit count** (`card_orbitOf`): for a set `T` of plaquettes of cell `α`, the copies of
   `T` in all `N^4` cells are pairwise disjoint (no collisions: a copy lies in its target cell, and
   the cell of a plaquette is unique, `slabPos_unique`), so
   `|Orb(T)| = N^4 · |T| = M · |T|` — equality, not an upper bound.

Scope: geometry only; no measure and no chessboard iteration here (that is G6.3-D).
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.G5C5

variable {L : ℕ} [NeZero L] {N : ℕ}

/-! ## 1. Two reflections -/

/-- Translation of plaquettes by `v`. -/
def transPlaqBy (v : Torus4D L) (p : Plaquette (Torus4D L)) : Plaquette (Torus4D L) :=
  ⟨p.site + v, p.dir1, p.dir2, p.h_lt⟩

omit [NeZero L] in
theorem rbase_rbase_comp (κ : Fin 4) (c c' : ZMod L) (d1 d2 : Fin 4) (x : Torus4D L) :
    rbase κ c' d1 d2 (rbase κ c d1 d2 x) = x + frameShift κ (2 * (c' - c)) := by
  funext ν
  rw [Pi.add_apply]
  by_cases hν : ν = κ
  · rw [hν, rbase_self, rbase_self, show frameShift κ (2 * (c' - c)) κ = 2 * (c' - c) from if_pos rfl]
    ring
  · rw [rbase_ne _ _ _ _ _ hν, rbase_ne _ _ _ _ _ hν,
      show frameShift κ (2 * (c' - c)) ν = 0 from if_neg hν, add_zero]

omit [NeZero L] in
/-- **Two reflections in the same direction compose to a translation by `2(c' − c) e_κ`.** -/
theorem reflPlaqAt_comp (κ : Fin 4) (c c' : ZMod L) (p : Plaquette (Torus4D L)) :
    reflPlaqAt κ c' (reflPlaqAt κ c p) = transPlaqBy (frameShift κ (2 * (c' - c))) p := by
  obtain ⟨x, d1, d2, h⟩ := p
  simp only [reflPlaqAt, transPlaqBy, rbase_rbase_comp]

omit [NeZero L] in
theorem rbase_comm {κ κ' : Fin 4} (h : κ ≠ κ') (c c' : ZMod L) (d1 d2 : Fin 4)
    (x : Torus4D L) :
    rbase κ c d1 d2 (rbase κ' c' d1 d2 x) = rbase κ' c' d1 d2 (rbase κ c d1 d2 x) := by
  funext ν
  by_cases h1 : ν = κ
  · rw [h1, rbase_self, rbase_ne _ _ _ _ _ h, rbase_ne _ _ _ _ _ h, rbase_self]
  · by_cases h2 : ν = κ'
    · rw [h2, rbase_self, rbase_ne _ _ _ _ _ (Ne.symm h), rbase_ne _ _ _ _ _ (Ne.symm h),
        rbase_self]
    · rw [rbase_ne _ _ _ _ _ h1, rbase_ne _ _ _ _ _ h2, rbase_ne _ _ _ _ _ h2,
        rbase_ne _ _ _ _ _ h1]

omit [NeZero L] in
/-- **Reflections in different directions commute.** -/
theorem reflPlaqAt_comm {κ κ' : Fin 4} (h : κ ≠ κ') (c c' : ZMod L) (p : Plaquette (Torus4D L)) :
    reflPlaqAt κ c (reflPlaqAt κ' c' p) = reflPlaqAt κ' c' (reflPlaqAt κ c p) := by
  obtain ⟨x, d1, d2, hd⟩ := p
  simp only [reflPlaqAt, rbase_comm h]

/-! ## 2. Copying a cell to any cell -/

/-- Position in direction `κ`: slab `i`, sub-position `s ∈ {0, 1}`, with `s = 0` if the plaquette
extends in direction `κ` (it then occupies the whole slab). -/
def SlabPos (κ : Fin 4) (i : ℕ) (p : Plaquette (Torus4D L)) : Prop :=
  ∃ s : ℕ, s ≤ 1 ∧ (p.site κ).val = 2 * i + s ∧ (dl κ p.dir1 p.dir2 = 1 → s = 0)

/-- The plaquette lies in cell `α`. -/
def InCell (α : Fin 4 → ℕ) (p : Plaquette (Torus4D L)) : Prop := ∀ κ, SlabPos κ (α κ) p

omit [NeZero L] in
/-- **The cell of a plaquette is unique.** -/
theorem slabPos_unique {κ : Fin 4} {i i' : ℕ} {p : Plaquette (Torus4D L)} (h : SlabPos κ i p)
    (h' : SlabPos κ i' p) : i = i' := by
  obtain ⟨s, hs, hv, _⟩ := h
  obtain ⟨s', hs', hv', _⟩ := h'
  omega

/-- Copy in direction `κ` from slab `i` to slab `j`. -/
def copy1 (κ : Fin 4) (i j : ℕ) (p : Plaquette (Torus4D L)) : Plaquette (Torus4D L) :=
  ⟨if (i + j) % 2 = 0 then rbase κ (j : ZMod L) p.dir1 p.dir2 (rbase κ (i : ZMod L) p.dir1 p.dir2 p.site)
    else rbase κ ((i + j + 1 : ℕ) : ZMod L) p.dir1 p.dir2 p.site, p.dir1, p.dir2, p.h_lt⟩

omit [NeZero L] in
/-- **`copy1` is a composition of reflections**: two (a translation) or one. -/
theorem copy1_eq (κ : Fin 4) (i j : ℕ) (p : Plaquette (Torus4D L)) :
    copy1 κ i j p = if (i + j) % 2 = 0 then reflPlaqAt κ (j : ZMod L) (reflPlaqAt κ (i : ZMod L) p)
      else reflPlaqAt κ ((i + j + 1 : ℕ) : ZMod L) p := by
  unfold copy1 reflPlaqAt
  split_ifs <;> rfl

omit [NeZero L] in
theorem copy1_injective (κ : Fin 4) (i j : ℕ) : Function.Injective (copy1 (L := L) κ i j) := by
  intro p q h
  rw [copy1_eq, copy1_eq] at h
  split_ifs at h
  · exact (reflPlaqAt_bijective κ _).injective ((reflPlaqAt_bijective κ _).injective h)
  · exact (reflPlaqAt_bijective κ _).injective h

/-- **`copy1` preserves the grid.** -/
theorem fits_copy1 (hL : 2 ∣ L) {o : Fin 4 → Bool} (κ : Fin 4) (i j : ℕ)
    (p : Plaquette (Torus4D L)) : Fits o (copy1 κ i j p) ↔ Fits o p := by
  rw [copy1_eq]
  split_ifs
  · rw [fits_reflPlaqAt hL, fits_reflPlaqAt hL]
  · rw [fits_reflPlaqAt hL]

omit [NeZero L] in
theorem copy1_site_ne {κ ν : Fin 4} (h : ν ≠ κ) (i j : ℕ) (p : Plaquette (Torus4D L)) :
    (copy1 κ i j p).site ν = p.site ν := by
  show (if (i + j) % 2 = 0 then
      rbase κ (j : ZMod L) p.dir1 p.dir2 (rbase κ (i : ZMod L) p.dir1 p.dir2 p.site)
      else rbase κ ((i + j + 1 : ℕ) : ZMod L) p.dir1 p.dir2 p.site) ν = p.site ν
  split_ifs
  · rw [rbase_ne _ _ _ _ _ h, rbase_ne _ _ _ _ _ h]
  · rw [rbase_ne _ _ _ _ _ h]

omit [NeZero L] in
/-- `copy1` in direction `κ` does not change the position in another direction. -/
theorem copy1_slab_other {κ κ' : Fin 4} (h : κ' ≠ κ) {i j i' : ℕ} {p : Plaquette (Torus4D L)}
    (hp : SlabPos κ' i' p) : SlabPos κ' i' (copy1 κ i j p) := by
  obtain ⟨s, hs1, hv, hpar⟩ := hp
  exact ⟨s, hs1, by rw [copy1_site_ne h]; exact hv, hpar⟩

/-- **`copy1` moves slab `i` to slab `j` in direction `κ`**, keeping the parity condition. -/
theorem copy1_slab (hLN : L = 2 * N) {κ : Fin 4} {i j : ℕ} (hj : j < N)
    {p : Plaquette (Torus4D L)} (hp : SlabPos κ i p) : SlabPos κ j (copy1 κ i j p) := by
  obtain ⟨s, hs1, hval, hpar⟩ := hp
  have ht : p.site κ = ((2 * i + s : ℕ) : ZMod L) := by rw [← hval, ZMod.natCast_zmod_val]
  have hd := dl_le_one κ p.dir1 p.dir2
  have hsd : s + dl κ p.dir1 p.dir2 ≤ 1 := by
    rcases Nat.lt_or_ge (dl κ p.dir1 p.dir2) 1 with h | h
    · omega
    · have := hpar (by omega)
      omega
  by_cases hij : (i + j) % 2 = 0
  · refine ⟨s, hs1, ?_, hpar⟩
    show ((if (i + j) % 2 = 0 then
        rbase κ (j : ZMod L) p.dir1 p.dir2 (rbase κ (i : ZMod L) p.dir1 p.dir2 p.site)
        else rbase κ ((i + j + 1 : ℕ) : ZMod L) p.dir1 p.dir2 p.site) κ).val = 2 * j + s
    rw [if_pos hij, rbase_self, rbase_self, ht]
    have e : 2 * (j : ZMod L) - 1 - (2 * (i : ZMod L) - 1 - ((2 * i + s : ℕ) : ZMod L) -
        ((dl κ p.dir1 p.dir2 : ℕ) : ZMod L)) - ((dl κ p.dir1 p.dir2 : ℕ) : ZMod L) =
        ((2 * j + s : ℕ) : ZMod L) := by
      push_cast
      ring
    rw [e, ZMod.val_natCast_of_lt (show 2 * j + s < L by omega)]
  · refine ⟨1 - s - dl κ p.dir1 p.dir2, by omega, ?_, ?_⟩
    · show ((if (i + j) % 2 = 0 then
          rbase κ (j : ZMod L) p.dir1 p.dir2 (rbase κ (i : ZMod L) p.dir1 p.dir2 p.site)
          else rbase κ ((i + j + 1 : ℕ) : ZMod L) p.dir1 p.dir2 p.site) κ).val =
        2 * j + (1 - s - dl κ p.dir1 p.dir2)
      rw [if_neg hij, rbase_self, ht]
      have er : ((2 * j + (1 - s - dl κ p.dir1 p.dir2) : ℕ) : ZMod L) =
          2 * (j : ZMod L) + 1 - (s : ZMod L) - ((dl κ p.dir1 p.dir2 : ℕ) : ZMod L) := by
        rw [Nat.cast_add, Nat.cast_sub (show dl κ p.dir1 p.dir2 ≤ 1 - s by omega),
          Nat.cast_sub (show s ≤ 1 by omega)]
        push_cast
        ring
      have e : 2 * ((i + j + 1 : ℕ) : ZMod L) - 1 - ((2 * i + s : ℕ) : ZMod L) -
          ((dl κ p.dir1 p.dir2 : ℕ) : ZMod L) =
          ((2 * j + (1 - s - dl κ p.dir1 p.dir2) : ℕ) : ZMod L) := by
        rw [er]
        push_cast
        ring
      rw [e, ZMod.val_natCast_of_lt (show 2 * j + (1 - s - dl κ p.dir1 p.dir2) < L by omega)]
    · intro hd1
      change dl κ p.dir1 p.dir2 = 1 at hd1
      show 1 - s - dl κ p.dir1 p.dir2 = 0
      omega

/-- Copy of cell `α` to cell `γ`, direction by direction. -/
def copy (α γ : Fin 4 → ℕ) (p : Plaquette (Torus4D L)) : Plaquette (Torus4D L) :=
  copy1 3 (α 3) (γ 3) (copy1 2 (α 2) (γ 2) (copy1 1 (α 1) (γ 1) (copy1 0 (α 0) (γ 0) p)))

omit [NeZero L] in
theorem copy_injective (α γ : Fin 4 → ℕ) : Function.Injective (copy (L := L) α γ) := by
  intro p q h
  unfold copy at h
  exact copy1_injective 0 _ _ (copy1_injective 1 _ _ (copy1_injective 2 _ _
    (copy1_injective 3 _ _ h)))

/-- **`copy` preserves the grid.** -/
theorem fits_copy (hL : 2 ∣ L) {o : Fin 4 → Bool} (α γ : Fin 4 → ℕ) (p : Plaquette (Torus4D L)) :
    Fits o (copy α γ p) ↔ Fits o p := by
  unfold copy
  rw [fits_copy1 hL, fits_copy1 hL, fits_copy1 hL, fits_copy1 hL]

/-- **`copy α γ` sends cell `α` to cell `γ`.** -/
theorem copy_inCell (hLN : L = 2 * N) {α γ : Fin 4 → ℕ} (hγ : ∀ κ, γ κ < N)
    {p : Plaquette (Torus4D L)} (hp : InCell α p) : InCell γ (copy α γ p) := by
  intro κ
  unfold copy
  fin_cases κ
  · exact copy1_slab_other (by decide) (copy1_slab_other (by decide)
      (copy1_slab_other (by decide) (copy1_slab hLN (hγ 0) (hp 0))))
  · exact copy1_slab_other (by decide) (copy1_slab_other (by decide)
      (copy1_slab hLN (hγ 1) (copy1_slab_other (by decide) (hp 1))))
  · exact copy1_slab_other (by decide) (copy1_slab hLN (hγ 2)
      (copy1_slab_other (by decide) (copy1_slab_other (by decide) (hp 2))))
  · exact copy1_slab hLN (hγ 3) (copy1_slab_other (by decide)
      (copy1_slab_other (by decide) (copy1_slab_other (by decide) (hp 3))))

/-! ## 3. The orbit and its exact cardinality -/

variable (N) in
/-- The copies of `T` (a set of plaquettes of cell `α`) in all `N^4` cells. -/
def orbitOf (α : Fin 4 → ℕ) (T : Finset (Plaquette (Torus4D L))) :
    Finset (Plaquette (Torus4D L)) :=
  (Finset.univ : Finset (Fin 4 → Fin N)).biUnion fun γ => T.image (copy α fun κ => (γ κ : ℕ))

/-- **Exact orbit count**: `|Orb(T)| = N^4 · |T|`. The copies in distinct cells are disjoint and
each copy map is injective. -/
theorem card_orbitOf (hLN : L = 2 * N) {α : Fin 4 → ℕ} {T : Finset (Plaquette (Torus4D L))}
    (hT : ∀ p ∈ T, InCell α p) : (orbitOf N α T).card = N ^ 4 * T.card := by
  unfold orbitOf
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun γ _ => Finset.card_image_of_injective T (copy_injective α _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      smul_eq_mul]
  · intro γ _ γ' _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨p', hp', he⟩ := Finset.mem_image.1 hq'
    apply hne
    funext κ
    have h1 := copy_inCell hLN (fun κ => (γ κ).isLt) (hT p hp) κ
    have h2 := copy_inCell hLN (fun κ => (γ' κ).isLt) (hT p' hp') κ
    rw [he] at h2
    exact Fin.ext (slabPos_unique h1 h2)

end YangMillsMassGap.G6
