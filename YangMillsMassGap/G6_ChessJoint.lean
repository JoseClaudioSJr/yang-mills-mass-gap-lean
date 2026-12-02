import YangMillsMassGap.G6_Chess1D

/-!
# G6.3-D (part 2): the joint chessboard inequality on one grid

Setting: the torus `(ℤ/L)^4`, `L = 2N`, `N` even, `N ≥ 2`; the grid of side-2 cells with offset
`0`; cells are indexed by `γ : Fin 4 → ZMod N`. `cellMap γ` is the copy of cell `0` to cell `γ`
from G6.3-C (`copy`): in each direction, a translation by `2γ_κ` if `γ_κ` is even, a reflection if
it is odd.

A *pattern* `g` assigns to every cell `γ` a template `g γ` (a set of plaquettes, of which only
those in cell `0` are used); its realization is `realize g = ⋃_γ cellMap γ (g γ)` and
`Φ(g) = μ_β(all plaquettes of realize g have plaqTerm ≥ θ)`.

1. **The reflection acts on cells** (`reflPlaqAt_cellMap`): the reflection `reflAt κ (2a)`
   (planes at cell boundaries) sends the copy in cell `γ` to the copy of the *same template* in
   the mirror cell `γ[κ ↦ 2a − 1 − γ_κ]`. The parities match because `N` is even.
2. **Halves** (`inHalf_cellMap`): copies in cells with `(γ_κ − a).val < N/2` lie in the positive
   half of `reflAt κ (2a)`.
3. **Physical Cauchy–Schwarz** (`phys_cs`): from `chess_step`,
   `Φ(g)² ≤ Φ(symP g) · Φ(symM g)` (keep one half of the cells, mirror it onto the other).
4. **One direction** (`chess_dir`): by the abstract one-dimensional chessboard (`chess1D`),
   `Φ(g)^N ≤ ∏_t Φ(g with γ_κ replaced by t)`.
5. **All four directions** (`chess_joint`):
   `Φ(g)^{N^4} ≤ ∏_{j : cells} Φ(const g_j)` — every factor on the right is the event that the
   whole orbit of the single template `g_j` is bad. No independence is assumed: the product comes
   only from iterating the reflections.

Scope: geometry and the reflection inequality; the probabilistic bound of each orbit and the
Peierls estimate are in `G6_Peierls`.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

open Finset

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.G5C5

variable {L : ℕ} [NeZero L] {N : ℕ}

/-! ## 1. Arithmetic -/

omit [NeZero L] in
/-- Doubling turns congruences mod `N` into congruences mod `L = 2N`. -/
theorem dbl_congr (hLN : L = 2 * N) {u v : ℕ} (h : (u : ZMod N) = (v : ZMod N)) :
    2 * (u : ZMod L) = 2 * (v : ZMod L) := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  have h2 : ((2 * u : ℕ) : ZMod L) = ((2 * v : ℕ) : ZMod L) := by
    rw [ZMod.natCast_eq_natCast_iff', hLN, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h2
  exact h2

variable [NeZero N]

omit [NeZero L] in
/-- The mirror slab `2a − 1 − t` has the opposite parity, and
`2·(2a − 1 − t) = 4a − 2 − 2t` in `ZMod L`. -/
theorem mirror_arith (hLN : L = 2 * N) (hN : N % 2 = 0) (a t : ZMod N) :
    ((2 * a - 1 - t).val + t.val) % 2 = 1 ∧
      2 * (((2 * a - 1 - t).val : ℕ) : ZMod L) =
        2 * (2 * ((a.val : ℕ) : ZMod L)) - 2 - 2 * ((t.val : ℕ) : ZMod L) := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hA : (((2 * a - 1 - t).val + t.val : ℕ) : ZMod N) = ((2 * a.val + (N - 1) : ℕ) : ZMod N) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hN1, Nat.cast_one,
      ZMod.natCast_zmod_val, ZMod.natCast_self]
    ring
  refine ⟨?_, ?_⟩
  · have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hA
    have hd : 2 ∣ N := Nat.dvd_of_mod_eq_zero hN
    have e1 := Nat.mod_mod_of_dvd ((2 * a - 1 - t).val + t.val) hd
    have e2 := Nat.mod_mod_of_dvd (2 * a.val + (N - 1)) hd
    rw [h] at e1
    generalize (2 * a.val + (N - 1)) % N = r at e1 e2
    omega
  · have h := dbl_congr (L := L) hLN hA
    have h2N := two_N_eq_zero (L := L) hLN
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hN1, Nat.cast_one] at h
    linear_combination h + h2N

/-! ## 2. Coordinates of copies -/

omit [NeZero L] [NeZero N] in
theorem plaq_ext {p q : Plaquette (Torus4D L)} (hs : p.site = q.site) (h1 : p.dir1 = q.dir1)
    (h2 : p.dir2 = q.dir2) : p = q := by
  obtain ⟨x, d1, d2, h⟩ := p
  obtain ⟨y, e1, e2, h'⟩ := q
  change x = y at hs
  change d1 = e1 at h1
  change d2 = e2 at h2
  subst hs h1 h2
  rfl

/-- The coordinate `κ` of `copy1 κ i j`, as a function of the old coordinate `x` and of `δ`. -/
def cform (i j : ℕ) (x δ : ZMod L) : ZMod L :=
  if (i + j) % 2 = 0 then 2 * (j : ZMod L) - 2 * (i : ZMod L) + x
  else 2 * ((i + j + 1 : ℕ) : ZMod L) - 1 - x - δ

omit [NeZero N] [NeZero L] in
theorem copy1_dir1 (κ : Fin 4) (i j : ℕ) (p : Plaquette (Torus4D L)) :
    (copy1 κ i j p).dir1 = p.dir1 := rfl

omit [NeZero N] [NeZero L] in
theorem copy1_dir2 (κ : Fin 4) (i j : ℕ) (p : Plaquette (Torus4D L)) :
    (copy1 κ i j p).dir2 = p.dir2 := rfl

omit [NeZero N] [NeZero L] in
theorem copy1_site_self (κ : Fin 4) (i j : ℕ) (p : Plaquette (Torus4D L)) :
    (copy1 κ i j p).site κ = cform i j (p.site κ) ((dl κ p.dir1 p.dir2 : ℕ) : ZMod L) := by
  show (if (i + j) % 2 = 0 then
      rbase κ (j : ZMod L) p.dir1 p.dir2 (rbase κ (i : ZMod L) p.dir1 p.dir2 p.site)
      else rbase κ ((i + j + 1 : ℕ) : ZMod L) p.dir1 p.dir2 p.site) κ = _
  unfold cform
  split_ifs
  · rw [rbase_self, rbase_self]
    ring
  · rw [rbase_self]

omit [NeZero N] [NeZero L] in
theorem copy1_site_apply (ν : Fin 4) (i j : ℕ) (p : Plaquette (Torus4D L)) (κ : Fin 4) :
    (copy1 ν i j p).site κ =
      if κ = ν then cform i j (p.site κ) ((dl κ p.dir1 p.dir2 : ℕ) : ZMod L) else p.site κ := by
  by_cases h : κ = ν
  · subst h
    rw [if_pos rfl]
    exact copy1_site_self κ i j p
  · rw [if_neg h]
    exact copy1_site_ne h i j p

omit [NeZero N] [NeZero L] in
theorem copy_dir1 (α γ : Fin 4 → ℕ) (p : Plaquette (Torus4D L)) : (copy α γ p).dir1 = p.dir1 :=
  rfl

omit [NeZero N] [NeZero L] in
theorem copy_dir2 (α γ : Fin 4 → ℕ) (p : Plaquette (Torus4D L)) : (copy α γ p).dir2 = p.dir2 :=
  rfl

omit [NeZero N] [NeZero L] in
/-- **Coordinate `κ` of a copy** only depends on the copy in direction `κ`. -/
theorem copy_site (α γ : Fin 4 → ℕ) (p : Plaquette (Torus4D L)) (κ : Fin 4) :
    (copy α γ p).site κ = cform (α κ) (γ κ) (p.site κ) ((dl κ p.dir1 p.dir2 : ℕ) : ZMod L) := by
  simp only [copy, copy1_site_apply, copy1_dir1, copy1_dir2]
  fin_cases κ <;> simp

/-! ## 3. Cells indexed by `ZMod N` -/

/-- Copy of cell `0` to the cell `γ`. -/
def cellMap (γ : Fin 4 → ZMod N) (p : Plaquette (Torus4D L)) : Plaquette (Torus4D L) :=
  copy (fun _ => 0) (fun κ => (γ κ).val) p

omit [NeZero L] [NeZero N] in
theorem cellMap_dir1 (γ : Fin 4 → ZMod N) (p : Plaquette (Torus4D L)) :
    (cellMap γ p).dir1 = p.dir1 := rfl

omit [NeZero L] [NeZero N] in
theorem cellMap_dir2 (γ : Fin 4 → ZMod N) (p : Plaquette (Torus4D L)) :
    (cellMap γ p).dir2 = p.dir2 := rfl

omit [NeZero N] [NeZero L] in
theorem cellMap_site (γ : Fin 4 → ZMod N) (p : Plaquette (Torus4D L)) (κ : Fin 4) :
    (cellMap γ p).site κ = cform 0 (γ κ).val (p.site κ) ((dl κ p.dir1 p.dir2 : ℕ) : ZMod L) :=
  copy_site _ _ p κ

/-- The mirror cell in direction `κ` for the reflection with planes at `2a` and `2a + N`. -/
def mirror (κ : Fin 4) (a : ZMod N) (γ : Fin 4 → ZMod N) : Fin 4 → ZMod N :=
  Function.update γ κ (2 * a - 1 - γ κ)

omit [NeZero N] in
theorem mirror_apply_self (κ : Fin 4) (a : ZMod N) (γ : Fin 4 → ZMod N) :
    mirror κ a γ κ = 2 * a - 1 - γ κ := by
  rw [mirror, Function.update_self]

omit [NeZero N] in
theorem mirror_mirror (κ : Fin 4) (a : ZMod N) (γ : Fin 4 → ZMod N) :
    mirror κ a (mirror κ a γ) = γ := by
  rw [mirror, mirror_apply_self, mirror, Function.update_idem, Chess1D.refl_refl,
    Function.update_eq_self]

omit [NeZero L] in
/-- **The reflection `reflAt κ (2a)` sends the copy in cell `γ` to the copy of the same template in
the mirror cell.** -/
theorem reflPlaqAt_cellMap (hLN : L = 2 * N) (hN : N % 2 = 0) (κ : Fin 4) (a : ZMod N)
    (γ : Fin 4 → ZMod N) (p : Plaquette (Torus4D L)) :
    reflPlaqAt κ ((2 * a.val : ℕ) : ZMod L) (cellMap γ p) = cellMap (mirror κ a γ) p := by
  obtain ⟨hpar, harith⟩ := mirror_arith (L := L) hLN hN a (γ κ)
  refine plaq_ext ?_ rfl rfl
  funext ν
  show rbase κ _ (cellMap γ p).dir1 (cellMap γ p).dir2 (cellMap γ p).site ν = _
  by_cases hν : ν = κ
  · subst hν
    rw [rbase_self, cellMap_dir1, cellMap_dir2, cellMap_site, cellMap_site, mirror_apply_self]
    unfold cform
    simp only [zero_add, Nat.cast_zero, mul_zero, sub_zero]
    split_ifs <;>
      first
        | omega
        | (simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one];
           linear_combination -harith)
  · rw [rbase_ne _ _ _ _ _ hν, cellMap_site, cellMap_site, mirror,
      Function.update_of_ne hν]

/-- A copy of a cell-`0` plaquette lies in the target cell. -/
theorem inCell_cellMap (hLN : L = 2 * N) (γ : Fin 4 → ZMod N) {q : Plaquette (Torus4D L)}
    (hq : InCell (fun _ => 0) q) : InCell (fun κ => (γ κ).val) (cellMap γ q) :=
  copy_inCell hLN (fun κ => ZMod.val_lt (γ κ)) hq

/-- **Copies in cells with `(γ_κ − a).val < N/2` lie in the positive half of `reflAt κ (2a)`.** -/
theorem inHalf_cellMap (hLN : L = 2 * N) (hN : N % 2 = 0) {κ : Fin 4} {a : ZMod N}
    {γ : Fin 4 → ZMod N} (hγ : (γ κ - a).val < N / 2) {q : Plaquette (Torus4D L)}
    (hq : InCell (fun _ => 0) q) :
    InHalf N κ ((2 * a.val : ℕ) : ZMod L) (cellMap γ q) := by
  obtain ⟨s, hs1, hval, hpar⟩ := inCell_cellMap hLN γ hq κ
  have hval' : ((cellMap γ q).site κ).val = 2 * (γ κ).val + s := hval
  have hpar' : dl κ q.dir1 q.dir2 = 1 → s = 0 := hpar
  rw [inHalf_iff hLN, cellMap_dir1, cellMap_dir2]
  have hx : (cellMap γ q).site κ = ((2 * (γ κ).val + s : ℕ) : ZMod L) := by
    rw [← hval', ZMod.natCast_zmod_val]
  have hcong : (((γ κ).val : ℕ) : ZMod N) = ((a.val + (γ κ - a).val : ℕ) : ZMod N) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have h2 := dbl_congr (L := L) hLN hcong
  have hsub : (cellMap γ q).site κ - ((2 * a.val : ℕ) : ZMod L) =
      ((2 * (γ κ - a).val + s : ℕ) : ZMod L) := by
    rw [hx]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h2 ⊢
    linear_combination h2
  rw [hsub, ZMod.val_natCast_of_lt (show 2 * (γ κ - a).val + s < L by omega)]
  have hd := dl_le_one κ q.dir1 q.dir2
  rcases Nat.lt_or_ge (dl κ q.dir1 q.dir2) 1 with h | h
  · omega
  · have := hpar' (by omega)
    omega

/-- **Every plaquette of the grid with offset `0` is the copy of a cell-`0` plaquette.** -/
theorem cellMap_surj (hLN : L = 2 * N) {p : Plaquette (Torus4D L)} (hp : Fits (fun _ => false) p) :
    ∃ γ : Fin 4 → ZMod N, ∃ q, InCell (fun _ => 0) q ∧ cellMap γ q = p := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set γ : Fin 4 → ZMod N := fun κ => (((p.site κ).val / 2 : ℕ) : ZMod N) with hγdef
  have hγv : ∀ κ, (γ κ).val = (p.site κ).val / 2 := fun κ => by
    have := ZMod.val_lt (p.site κ)
    exact ZMod.val_natCast_of_lt (by omega)
  have key : ∀ x : ZMod L, false = parityB x → x.val % 2 = 0 := by
    intro x hx
    unfold parityB at hx
    by_contra h
    have h1 : x.val % 2 = 1 := by omega
    rw [decide_eq_true h1] at hx
    exact Bool.false_ne_true hx
  have hpc : InCell (fun κ => (γ κ).val) p := by
    intro κ
    show SlabPos κ (γ κ).val p
    refine ⟨(p.site κ).val % 2, by omega, by rw [hγv]; omega, ?_⟩
    intro hd
    unfold dl at hd
    by_cases hκ : κ = p.dir1 ∨ κ = p.dir2
    · rcases hκ with h | h
      · rw [h]; exact key _ hp.1
      · rw [h]; exact key _ hp.2
    · rw [if_neg hκ] at hd
      exact absurd hd (by decide)
  refine ⟨γ, copy (fun κ => (γ κ).val) (fun _ => 0) p,
    copy_inCell hLN (fun _ => hN0) hpc, ?_⟩
  refine plaq_ext ?_ rfl rfl
  funext κ
  rw [cellMap_site, copy_dir1, copy_dir2, copy_site]
  unfold cform
  simp only [zero_add, add_zero, Nat.cast_zero, mul_zero, sub_zero]
  split_ifs <;> ring

/-! ## 4. Realizations of patterns and the physical Cauchy–Schwarz inequality -/

open Classical in
/-- The plaquettes of a template that lie in cell `0`. -/
def cell0 (T : Finset (Plaquette (Torus4D L))) : Finset (Plaquette (Torus4D L)) :=
  T.filter (InCell (fun _ => 0))

omit [NeZero N] [NeZero L] in
open Classical in
theorem mem_cell0 {T : Finset (Plaquette (Torus4D L))} {q : Plaquette (Torus4D L)} :
    q ∈ cell0 T ↔ q ∈ T ∧ InCell (fun _ => 0) q := by
  unfold cell0
  exact Finset.mem_filter

omit [NeZero L] [NeZero N] in
theorem cellMap_injective (γ : Fin 4 → ZMod N) : Function.Injective (cellMap (L := L) γ) :=
  copy_injective _ _

/-- The realization of a pattern: in each cell `γ`, the copy of (the cell-`0` part of) `g γ`. -/
def realize (g : (Fin 4 → ZMod N) → Finset (Plaquette (Torus4D L))) :
    Finset (Plaquette (Torus4D L)) :=
  Finset.univ.biUnion fun γ => (cell0 (g γ)).image (cellMap γ)

/-- The part of the realization in the cells satisfying `P`. -/
def blockU (P : (Fin 4 → ZMod N) → Prop) [DecidablePred P]
    (g : (Fin 4 → ZMod N) → Finset (Plaquette (Torus4D L))) : Finset (Plaquette (Torus4D L)) :=
  (Finset.univ.filter P).biUnion fun γ => (cell0 (g γ)).image (cellMap γ)

/-- `Φ(g)`: probability that every plaquette of the realization is bad. -/
def PhiF (β θ : ℝ) (g : (Fin 4 → ZMod N) → Finset (Plaquette (Torus4D L))) : ℝ :=
  (ymMeasure (Site := Torus4D L) β).real (badOf θ (realize g))

theorem PhiF_nonneg (β θ : ℝ) (g : (Fin 4 → ZMod N) → Finset (Plaquette (Torus4D L))) :
    0 ≤ PhiF β θ g :=
  measureReal_nonneg

omit [NeZero L] in
theorem realize_eq_union (P : (Fin 4 → ZMod N) → Prop) [DecidablePred P]
    (g : (Fin 4 → ZMod N) → Finset (Plaquette (Torus4D L))) :
    realize g = blockU P g ∪ blockU (fun γ => ¬ P γ) g := by
  ext p
  simp only [realize, blockU, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨γ, hγ⟩
    by_cases h : P γ
    · exact Or.inl ⟨γ, h, hγ⟩
    · exact Or.inr ⟨γ, h, hγ⟩
  · rintro (⟨γ, _, hγ⟩ | ⟨γ, _, hγ⟩)
    · exact ⟨γ, hγ⟩
    · exact ⟨γ, hγ⟩

omit [NeZero L] in
/-- **Symmetrized pattern = one block and its reflection.** If the mirror exchanges `P` and its
complement, keeping the cells of `P` and mirroring them realizes `B ∪ r(B)`, `B = blockU P g`. -/
theorem realize_sym (hLN : L = 2 * N) (hN : N % 2 = 0) (κ : Fin 4) (a : ZMod N)
    (P : (Fin 4 → ZMod N) → Prop) [DecidablePred P] (hP : ∀ γ, P (mirror κ a γ) ↔ ¬ P γ)
    (g : (Fin 4 → ZMod N) → Finset (Plaquette (Torus4D L))) :
    realize (fun γ => if P γ then g γ else g (mirror κ a γ)) =
      blockU P g ∪ (blockU P g).image (reflPlaqAt κ ((2 * a.val : ℕ) : ZMod L)) := by
  ext p
  simp only [realize, blockU, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_image, mem_cell0]
  constructor
  · rintro ⟨γ, q, ⟨hq, hc⟩, rfl⟩
    by_cases h : P γ
    · rw [if_pos h] at hq
      exact Or.inl ⟨γ, h, q, ⟨hq, hc⟩, rfl⟩
    · rw [if_neg h] at hq
      refine Or.inr ⟨cellMap (mirror κ a γ) q, ⟨mirror κ a γ, (hP γ).2 h, q, ⟨hq, hc⟩, rfl⟩, ?_⟩
      rw [reflPlaqAt_cellMap hLN hN, mirror_mirror]
  · rintro (⟨γ, h, q, ⟨hq, hc⟩, rfl⟩ | ⟨_, ⟨γ, h, q, ⟨hq, hc⟩, rfl⟩, rfl⟩)
    · exact ⟨γ, q, ⟨by rwa [if_pos h], hc⟩, rfl⟩
    · refine ⟨mirror κ a γ, q, ⟨?_, hc⟩, ?_⟩
      · rw [if_neg (fun h' => (hP γ).1 h' h), mirror_mirror]
        exact hq
      · rw [reflPlaqAt_cellMap hLN hN]

/-- **Physical reflection Cauchy–Schwarz on patterns** (from `chess_step`): for the reflection with
planes at the cell boundaries `2a` and `2a + N` in direction `κ`,
`Φ(g)² ≤ Φ(keep the half (γ_κ − a).val < N/2, mirror it) · Φ(keep the other half, mirror it)`. -/
theorem phys_cs (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ)
    (κ : Fin 4) (a : ZMod N) (g : (Fin 4 → ZMod N) → Finset (Plaquette (Torus4D L))) :
    PhiF β θ g ^ 2 ≤
      PhiF β θ (fun γ => if (γ κ - a).val < N / 2 then g γ else g (mirror κ a γ)) *
        PhiF β θ (fun γ => if (γ κ - a).val < N / 2 then g (mirror κ a γ) else g γ) := by
  have hP : ∀ γ : Fin 4 → ZMod N, ((mirror κ a γ) κ - a).val < N / 2 ↔ ¬ (γ κ - a).val < N / 2 :=
    fun γ => by
      rw [mirror_apply_self]
      exact Chess1D.refl_mem_iff hN a (γ κ)
  have hPn : ∀ γ : Fin 4 → ZMod N,
      ¬ ((mirror κ a γ) κ - a).val < N / 2 ↔ ¬ ¬ (γ κ - a).val < N / 2 :=
    fun γ => by rw [hP γ]
  have hU := realize_eq_union (fun γ : Fin 4 → ZMod N => (γ κ - a).val < N / 2) g
  have hS1 := realize_sym hLN hN κ a (fun γ : Fin 4 → ZMod N => (γ κ - a).val < N / 2) hP g
  have hS2 := realize_sym hLN hN κ a (fun γ : Fin 4 → ZMod N => ¬ (γ κ - a).val < N / 2) hPn g
  have eM : (fun γ => if (γ κ - a).val < N / 2 then g (mirror κ a γ) else g γ) =
      fun γ => if ¬ (γ κ - a).val < N / 2 then g γ else g (mirror κ a γ) := by
    funext γ
    by_cases h : (γ κ - a).val < N / 2
    · rw [if_pos h, if_neg (not_not.2 h)]
    · rw [if_neg h, if_pos h]
  unfold PhiF
  rw [eM, hU, hS1, hS2]
  refine chess_step hLN (by omega) hβ κ ((2 * a.val : ℕ) : ZMod L) θ ?_ ?_
  · intro p hp
    obtain ⟨γ, hγ, hp⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact inHalf_cellMap hLN hN (Finset.mem_filter.1 hγ).2 (mem_cell0.1 hq).2
  · intro p hp
    obtain ⟨γ, hγ, hp⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    rw [reflPlaqAt_cellMap hLN hN]
    exact inHalf_cellMap hLN hN ((hP γ).2 (Finset.mem_filter.1 hγ).2) (mem_cell0.1 hq).2

/-! ## 5. One direction -/

/-- **One-direction chessboard on patterns**: `Φ(g)^N ≤ ∏_t Φ(g with γ_κ replaced by t)`. -/
theorem chess_dir (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (θ : ℝ) (κ : Fin 4) (g : (Fin 4 → ZMod N) → Finset (Plaquette (Torus4D L))) :
    PhiF β θ g ^ N ≤ ∏ t : ZMod N, PhiF β θ (fun γ => g (Function.update γ κ t)) := by
  let Ψ : (ZMod N → (Fin 4 → ZMod N) → Finset (Plaquette (Torus4D L))) → ℝ :=
    fun h => PhiF β θ (fun γ => h (γ κ) (Function.update γ κ 0))
  have hcs : ∀ (a : ZMod N) (h : ZMod N → (Fin 4 → ZMod N) → Finset (Plaquette (Torus4D L))),
      Ψ h ^ 2 ≤ Ψ (Chess1D.symP a h) * Ψ (Chess1D.symM a h) := by
    intro a h
    have eP : Ψ (Chess1D.symP a h) = PhiF β θ (fun γ => if (γ κ - a).val < N / 2 then
        h (γ κ) (Function.update γ κ 0)
        else h ((mirror κ a γ) κ) (Function.update (mirror κ a γ) κ 0)) := by
      show PhiF β θ _ = PhiF β θ _
      congr 1
      funext γ
      simp only [Chess1D.symP, mirror, Function.update_self, Function.update_idem]
      all_goals (split_ifs <;> rfl)
    have eM : Ψ (Chess1D.symM a h) = PhiF β θ (fun γ => if (γ κ - a).val < N / 2 then
        h ((mirror κ a γ) κ) (Function.update (mirror κ a γ) κ 0)
        else h (γ κ) (Function.update γ κ 0)) := by
      show PhiF β θ _ = PhiF β θ _
      congr 1
      funext γ
      simp only [Chess1D.symM, mirror, Function.update_self, Function.update_idem]
      all_goals (split_ifs <;> rfl)
    rw [eP, eM]
    exact phys_cs hLN hN hN2 hβ θ κ a (fun γ => h (γ κ) (Function.update γ κ 0))
  have key := Chess1D.chess1D hN hN2 Ψ (fun _ => PhiF_nonneg _ _ _) hcs
    (fun t γ => g (Function.update γ κ t))
  have e1 : Ψ (fun t γ => g (Function.update γ κ t)) = PhiF β θ g := by
    show PhiF β θ _ = PhiF β θ _
    congr 1
    funext γ
    simp only [Function.update_idem, Function.update_eq_self]
  have e2 : ∀ t : ZMod N, Ψ (fun _ => (fun t γ => g (Function.update γ κ t)) t) =
      PhiF β θ (fun γ => g (Function.update γ κ t)) := by
    intro t
    show PhiF β θ _ = PhiF β θ _
    congr 1
    funext γ
    simp only [Function.update_idem]
  calc PhiF β θ g ^ N = Ψ (fun t γ => g (Function.update γ κ t)) ^ N := by rw [e1]
    _ ≤ ∏ j, Ψ (fun _ => (fun t γ => g (Function.update γ κ t)) j) := key
    _ = ∏ t : ZMod N, PhiF β θ (fun γ => g (Function.update γ κ t)) :=
        Finset.prod_congr rfl fun t _ => e2 t

/-! ## 6. All four directions -/

/-- Shift of the coordinate `κ` of a cell index by `t`. -/
def shiftEquiv (κ : Fin 4) (t : ZMod N) : (Fin 4 → ZMod N) ≃ (Fin 4 → ZMod N) where
  toFun j := Function.update j κ (t + j κ)
  invFun j := Function.update j κ (j κ - t)
  left_inv j := by
    simp only [Function.update_idem, Function.update_self]
    rw [show t + j κ - t = j κ by ring, Function.update_eq_self]
  right_inv j := by
    simp only [Function.update_idem, Function.update_self]
    rw [show t + (j κ - t) = j κ by ring, Function.update_eq_self]

/-- **Counting**: replacing one coordinate by every value counts every index `N` times. -/
theorem prod_prod_update (κ : Fin 4) (X : (Fin 4 → ZMod N) → ℝ) :
    ∏ j : Fin 4 → ZMod N, ∏ t : ZMod N, X (Function.update j κ t) = (∏ j, X j) ^ N := by
  have h1 : ∀ j : Fin 4 → ZMod N, ∏ t : ZMod N, X (Function.update j κ t) =
      ∏ t : ZMod N, X (Function.update j κ (t + j κ)) := fun j =>
    (Fintype.prod_equiv (Equiv.addRight (j κ)) (fun t => X (Function.update j κ (t + j κ)))
      (fun t => X (Function.update j κ t)) (fun t => rfl)).symm
  rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_comm]
  have h2 : ∀ t : ZMod N, ∏ j : Fin 4 → ZMod N, X (Function.update j κ (t + j κ)) = ∏ j, X j :=
    fun t => Fintype.prod_equiv (shiftEquiv κ t) (fun j => X (Function.update j κ (t + j κ))) X
      (fun j => rfl)
  rw [Finset.prod_congr rfl (fun t _ => h2 t), Finset.prod_const, Finset.card_univ, ZMod.card]

/-- Freeze the coordinates `< m` of the cell index to those of `j`. -/
def projC {X : Type*} (m : ℕ) (j : Fin 4 → ZMod N) (g : (Fin 4 → ZMod N) → X)
    (γ : Fin 4 → ZMod N) : X :=
  g (fun κ => if κ.val < m then j κ else γ κ)

omit [NeZero N] in
theorem step_proj {X : Type*} (m : ℕ) (hm : m < 4) (g : (Fin 4 → ZMod N) → X)
    (j : Fin 4 → ZMod N) (t : ZMod N) :
    (fun γ => projC m j g (Function.update γ ⟨m, hm⟩ t)) =
      projC (m + 1) (Function.update j ⟨m, hm⟩ t) g := by
  funext γ
  show g _ = g _
  congr 1
  funext ν
  by_cases h1 : ν.val < m
  · have hne : ν ≠ ⟨m, hm⟩ := by
      intro h
      rw [h] at h1
      simp at h1
    rw [if_pos h1, if_pos (show ν.val < m + 1 by omega), Function.update_of_ne hne]
  · by_cases h2 : ν = ⟨m, hm⟩
    · subst h2
      simp
    · have h3 : ¬ ν.val < m + 1 := fun h => h2 (Fin.ext (show ν.val = m by omega))
      rw [if_neg h1, if_neg h3, Function.update_of_ne h2]

/-- **Joint chessboard inequality on one grid**: for every pattern `g`,
`Φ(g)^{N^4} ≤ ∏_{j} Φ(const g_j)`, where `Φ(const T)` is the probability that the whole orbit of
the template `T` (its copies in all `N^4` cells) is bad. -/
theorem chess_joint (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (θ : ℝ) (g : (Fin 4 → ZMod N) → Finset (Plaquette (Torus4D L))) :
    PhiF β θ g ^ (N ^ 4) ≤ ∏ j : Fin 4 → ZMod N, PhiF β θ (fun _ : Fin 4 → ZMod N => g j) := by
  have hcard : Fintype.card (Fin 4 → ZMod N) = N ^ 4 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have claim : ∀ m, m ≤ 4 →
      PhiF β θ g ^ (N ^ 4) ≤ ∏ j : Fin 4 → ZMod N, PhiF β θ (projC m j g) := by
    intro m
    induction m with
    | zero =>
      intro _
      have e : ∀ j : Fin 4 → ZMod N, projC 0 j g = g := fun j => by
        funext γ
        simp [projC]
      simp only [e, Finset.prod_const, Finset.card_univ, hcard, le_refl]
    | succ m ih =>
      intro hm
      have hm' : m < 4 := by omega
      refine (ih (by omega)).trans ?_
      have h0 : ∀ j, 0 ≤ PhiF β θ (projC m j g) := fun j => PhiF_nonneg _ _ _
      have h0' : 0 ≤ ∏ j : Fin 4 → ZMod N, PhiF β θ (projC (m + 1) j g) :=
        Finset.prod_nonneg fun j _ => PhiF_nonneg _ _ _
      refine (pow_le_pow_iff_left₀ (Finset.prod_nonneg fun j _ => h0 j) h0'
        (NeZero.ne N)).1 ?_
      calc (∏ j : Fin 4 → ZMod N, PhiF β θ (projC m j g)) ^ N
          = ∏ j : Fin 4 → ZMod N, PhiF β θ (projC m j g) ^ N := (Finset.prod_pow _ _ _).symm
        _ ≤ ∏ j : Fin 4 → ZMod N, ∏ t : ZMod N,
              (fun j => PhiF β θ (projC (m + 1) j g)) (Function.update j ⟨m, hm'⟩ t) :=
            Finset.prod_le_prod (fun j _ => pow_nonneg (h0 j) _) fun j _ =>
              (chess_dir hLN hN hN2 hβ θ ⟨m, hm'⟩ (projC m j g)).trans (le_of_eq
                (Finset.prod_congr rfl fun t _ => congrArg (PhiF β θ) (step_proj m hm' g j t)))
        _ = (∏ j : Fin 4 → ZMod N, PhiF β θ (projC (m + 1) j g)) ^ N :=
            prod_prod_update ⟨m, hm'⟩ (fun j => PhiF β θ (projC (m + 1) j g))
  have h4 := claim 4 le_rfl
  have e : ∀ j : Fin 4 → ZMod N, projC 4 j g = fun _ => g j := fun j => by
    funext γ
    show g _ = g j
    congr 1
    funext κ
    exact if_pos κ.isLt
  simpa only [e] using h4

end YangMillsMassGap.G6
