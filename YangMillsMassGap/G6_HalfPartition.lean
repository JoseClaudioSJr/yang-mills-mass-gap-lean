import YangMillsMassGap.G6_GridCover

/-!
# G6.3-A and G6.3-B: partition of grid plaquettes by a reflection plane; the reflection on them

Setting: the torus `(ℤ/L)^4`, `L = 2N`; the reflection `reflAt κ c` (planes at `x_κ = c − ½` and
`c + N − ½`), its action `reflPlaqAt κ c` on plaquettes, and the halves
`H₊ = InHalf N κ c` (links with both endpoints at `κ`-coordinate in `{c, …, c+N−1}`) and
`H₋ = InHalf N κ (c + (N : ZMod L))` (the complementary positions). `δ = 1` if the plaquette extends in
direction `κ` (`κ ∈ {d1, d2}`), else `0`.

* **Membership in a half from the base** (`inHalf_iff`): `p ∈ H_c ⟺ (x_κ − c).val + δ < N`.
* **G6.3-A, partition** (`halves_disjoint`, `halves_cover`): no plaquette is in both halves; and,
  if `N` is even and, when `δ = 1`, `x_κ − c` is even, every plaquette is in one of them. The
  parity hypothesis is what excludes plaquettes lying across a plane; it holds for plaquettes of
  a grid whose cell boundaries are the planes (`par_of_fits`).
* **G6.3-B, the reflection on plaquettes**:
  - it is a bijection (an involution, `reflPlaqAt_bijective`) and maps grid plaquettes to grid
    plaquettes (`fits_reflPlaqAt`);
  - it exchanges the halves (`inHalf_reflPlaqAt`, `inHalf_reflPlaqAt'`);
  - it has no fixed plaquette in a half (`reflPlaqAt_ne`);
  - **exact doubling** (`card_union_reflect`): if all plaquettes of `S` are in `H₊`, then
    `|S ∪ r S| = 2|S|` — nothing lost, nothing counted twice.

The orbit count `|Orb(S_α)| = M|S_α|` follows by iterating the doubling; that iteration is G6.3-C.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.G5C5

variable {L : ℕ} [NeZero L] {N : ℕ}

/-! ## Arithmetic on one coordinate -/

theorem zval_add_one {t : ZMod L} (h : t.val + 1 < L) : (t + 1).val = t.val + 1 := by
  have e : t + 1 = ((t.val + 1 : ℕ) : ZMod L) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast_of_lt h]

theorem shift_sub_val {x : Torus4D L} {κ d : Fin 4} {c : ZMod L} (h : (x κ - c).val + 1 < L) :
    ((Lattice4D.shift x d) κ - c).val = (x κ - c).val + (if κ = d then 1 else 0) := by
  show (x κ + (if κ = d then 1 else 0) - c).val = _
  split_ifs
  · rw [show x κ + 1 - c = (x κ - c) + 1 by ring, zval_add_one h]
  · rw [add_zero, add_zero]

/-- `(t − (c + (N : ZMod L))).val` in terms of `s = (t − c).val`. -/
theorem val_sub_add_N (hLN : L = 2 * N) (t c : ZMod L) :
    (t - (c + (N : ZMod L))).val = if (t - c).val < N then (t - c).val + N else (t - c).val - N := by
  have hs := ZMod.val_lt (t - c)
  have hsc : (((t - c).val : ℕ) : ZMod L) = t - c := ZMod.natCast_zmod_val _
  split_ifs with h
  · have e : t - (c + (N : ZMod L)) = (((t - c).val + N : ℕ) : ZMod L) := by
      push_cast
      rw [hsc]
      linear_combination (-1 : ZMod L) * two_N_eq_zero hLN
    rw [e, ZMod.val_natCast_of_lt (show (t - c).val + N < L by omega)]
  · have e : t - (c + (N : ZMod L)) = (((t - c).val - N : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (show N ≤ (t - c).val by omega), hsc]
      ring
    rw [e, ZMod.val_natCast_of_lt (show (t - c).val - N < L by omega)]

omit [NeZero L] in
theorem posAt_of_val {κ : Fin 4} {c : ZMod L} {ℓ : Link (Torus4D L)} {s : ℕ}
    (hs : (ℓ.site κ - c).val = s) (h : s + (if ℓ.dir = κ then 1 else 0) < N) :
    posAt N κ c ℓ := by
  unfold posAt
  rw [hs]
  split_ifs at h ⊢ <;> omega

/-! ## Membership in a half, from the base of the plaquette -/

/-- **`p ∈ H_c ⟺ (x_κ − c).val + δ < N`.** -/
theorem inHalf_iff (hLN : L = 2 * N) (κ : Fin 4) (c : ZMod L) (p : Plaquette (Torus4D L)) :
    InHalf N κ c p ↔ (p.site κ - c).val + dl κ p.dir1 p.dir2 < N := by
  obtain ⟨x, d1, d2, h12⟩ := p
  show InHalf N κ c ⟨x, d1, d2, h12⟩ ↔ (x κ - c).val + dl κ d1 d2 < N
  obtain ⟨b1, b2, b3, b4⟩ := dl_bounds (κ := κ) h12.ne
  constructor
  · intro h
    have l1 := h ⟨x, d1⟩ (by simp [plaqLinkSet])
    have l2 := h ⟨x, d2⟩ (by simp [plaqLinkSet])
    change (if d1 = κ then (x κ - c).val + 1 < N else (x κ - c).val < N) at l1
    change (if d2 = κ then (x κ - c).val + 1 < N else (x κ - c).val < N) at l2
    unfold dl
    by_cases h1 : κ = d1
    · rw [if_pos h1.symm] at l1
      rw [if_pos (Or.inl h1)]
      exact l1
    · by_cases h2 : κ = d2
      · rw [if_pos h2.symm] at l2
        rw [if_pos (Or.inr h2)]
        exact l2
      · rw [if_neg (Ne.symm h1)] at l1
        rw [if_neg (not_or.2 ⟨h1, h2⟩), add_zero]
        exact l1
  · intro h ℓ hℓ
    have hd := dl_le_one κ d1 d2
    have hL1 : (x κ - c).val + 1 < L := by omega
    simp only [plaqLinkSet, Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl | rfl | rfl
    · exact posAt_of_val (s := (x κ - c).val) rfl
        (show (x κ - c).val + (if d1 = κ then 1 else 0) < N by omega)
    · exact posAt_of_val (shift_sub_val hL1)
        (show (x κ - c).val + (if κ = d1 then 1 else 0) + (if d2 = κ then 1 else 0) < N by
          omega)
    · exact posAt_of_val (shift_sub_val hL1)
        (show (x κ - c).val + (if κ = d2 then 1 else 0) + (if d1 = κ then 1 else 0) < N by
          omega)
    · exact posAt_of_val (s := (x κ - c).val) rfl
        (show (x κ - c).val + (if d2 = κ then 1 else 0) < N by omega)

/-! ## G6.3-A: partition by a plane -/

/-- **No plaquette lies in both halves.** -/
theorem halves_disjoint (hLN : L = 2 * N) (κ : Fin 4) (c : ZMod L) (p : Plaquette (Torus4D L)) :
    ¬ (InHalf N κ c p ∧ InHalf N κ (c + (N : ZMod L)) p) := by
  rintro ⟨h1, h2⟩
  rw [inHalf_iff hLN] at h1 h2
  rw [val_sub_add_N hLN] at h2
  split_ifs at h2 <;> omega

/-- **Every plaquette lies in one of the two halves**, provided `N` is even and, when the plaquette
extends in direction `κ`, `x_κ − c` is even (no plaquette across a plane). -/
theorem halves_cover (hLN : L = 2 * N) (hN2 : N % 2 = 0) (κ : Fin 4) (c : ZMod L)
    (p : Plaquette (Torus4D L))
    (hpar : dl κ p.dir1 p.dir2 = 1 → (p.site κ - c).val % 2 = 0) :
    InHalf N κ c p ∨ InHalf N κ (c + (N : ZMod L)) p := by
  rw [inHalf_iff hLN, inHalf_iff hLN, val_sub_add_N hLN]
  have hs := ZMod.val_lt (p.site κ - c)
  have hd := dl_le_one κ p.dir1 p.dir2
  rcases Nat.lt_or_ge (dl κ p.dir1 p.dir2) 1 with h0 | h1
  · split_ifs with h
    · left
      omega
    · right
      omega
  · have he := hpar (by omega)
    split_ifs with h
    · left
      omega
    · right
      omega

/-! ## Parities -/

/-- Parity as the image in `ZMod 2`. -/
theorem val_mod_two_eq_iff (hL : 2 ∣ L) (a b : ZMod L) :
    a.val % 2 = b.val % 2 ↔ ZMod.castHom hL (ZMod 2) a = ZMod.castHom hL (ZMod 2) b := by
  rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.cast_eq_val,
    ZMod.natCast_eq_natCast_iff']

omit [NeZero L] in
theorem parityB_eq_iff (a b : ZMod L) : parityB a = parityB b ↔ a.val % 2 = b.val % 2 := by
  unfold parityB
  rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b.val with hb | hb <;> simp [ha, hb]

/-- Equal parities give an even difference. -/
theorem val_sub_even (hL : 2 ∣ L) {a b : ZMod L} (h : parityB a = parityB b) :
    (a - b).val % 2 = 0 := by
  have hab := (val_mod_two_eq_iff hL a b).1 ((parityB_eq_iff a b).1 h)
  have h0 : (a - b).val % 2 = (0 : ZMod L).val % 2 := by
    rw [val_mod_two_eq_iff hL, map_sub, hab, sub_self, map_zero]
  simpa using h0

/-- **For a plaquette of the grid with offset `o`, and planes at cell boundaries
(`c ≡ o_κ mod 2`), the parity hypothesis of `halves_cover` holds.** -/
theorem par_of_fits (hL : 2 ∣ L) {o : Fin 4 → Bool} {p : Plaquette (Torus4D L)} (hp : Fits o p)
    {κ : Fin 4} {c : ZMod L} (hc : parityB c = o κ) :
    dl κ p.dir1 p.dir2 = 1 → (p.site κ - c).val % 2 = 0 := by
  intro hd
  unfold dl at hd
  have hκ : κ = p.dir1 ∨ κ = p.dir2 := by
    by_contra h
    rw [if_neg h] at hd
    exact absurd hd (by decide)
  rcases hκ with h | h
  · rw [h] at hc ⊢
    exact val_sub_even hL (hp.1.symm.trans hc.symm)
  · rw [h] at hc ⊢
    exact val_sub_even hL (hp.2.symm.trans hc.symm)

/-! ## G6.3-B: the reflection on plaquettes -/

omit [NeZero L] in
/-- **The reflection of plaquettes is a bijection.** -/
theorem reflPlaqAt_bijective (κ : Fin 4) (c : ZMod L) : Function.Bijective (reflPlaqAt κ c) :=
  (show Function.Involutive (reflPlaqAt (L := L) κ c) from reflPlaqAt_reflPlaqAt κ c).bijective

/-- **The reflection maps plaquettes of a grid to plaquettes of the same grid.** -/
theorem fits_reflPlaqAt (hL : 2 ∣ L) {o : Fin 4 → Bool} (κ : Fin 4) (c : ZMod L)
    (p : Plaquette (Torus4D L)) : Fits o (reflPlaqAt κ c p) ↔ Fits o p := by
  have key : ∀ d : Fin 4, (d = p.dir1 ∨ d = p.dir2) →
      parityB (rbase κ c p.dir1 p.dir2 p.site d) = parityB (p.site d) := by
    intro d hd
    by_cases hdk : d = κ
    · rw [hdk] at hd ⊢
      have hδ : dl κ p.dir1 p.dir2 = 1 := by
        unfold dl
        rw [if_pos (hd.imp (fun h => h) (fun h => h))]
      rw [parityB_eq_iff, val_mod_two_eq_iff hL, rbase_self, hδ, Nat.cast_one, map_sub, map_sub,
        map_sub, map_mul, map_one]
      have h2 : (ZMod.castHom hL (ZMod 2)) 2 = 0 := by
        rw [map_ofNat]
        decide
      have h2' : (2 : ZMod 2) = 0 := by decide
      rw [h2]
      linear_combination (-(1 + (ZMod.castHom hL (ZMod 2)) (p.site κ))) * h2'
    · rw [rbase_ne _ _ _ _ _ hdk]
  unfold Fits
  show (o p.dir1 = parityB (rbase κ c p.dir1 p.dir2 p.site p.dir1) ∧
      o p.dir2 = parityB (rbase κ c p.dir1 p.dir2 p.site p.dir2)) ↔
    (o p.dir1 = parityB (p.site p.dir1) ∧ o p.dir2 = parityB (p.site p.dir2))
  rw [key p.dir1 (Or.inl rfl), key p.dir2 (Or.inr rfl)]

/-- **The reflection maps the half `H_c` into the other half `H_{c+N}`.** -/
theorem inHalf_reflPlaqAt (hLN : L = 2 * N) {κ : Fin 4} {c : ZMod L} {p : Plaquette (Torus4D L)}
    (h : InHalf N κ c p) : InHalf N κ (c + (N : ZMod L)) (reflPlaqAt κ c p) := by
  rw [inHalf_iff hLN] at h ⊢
  show ((rbase κ c p.dir1 p.dir2 p.site) κ - (c + (N : ZMod L))).val + dl κ p.dir1 p.dir2 < N
  rw [rbase_self]
  have hsc : (((p.site κ - c).val : ℕ) : ZMod L) = p.site κ - c := ZMod.natCast_zmod_val _
  have hd := dl_le_one κ p.dir1 p.dir2
  have e : 2 * c - 1 - p.site κ - ((dl κ p.dir1 p.dir2 : ℕ) : ZMod L) - (c + (N : ZMod L)) =
      ((N - 1 - dl κ p.dir1 p.dir2 - (p.site κ - c).val : ℕ) : ZMod L) := by
    rw [Nat.cast_sub (show (p.site κ - c).val ≤ N - 1 - dl κ p.dir1 p.dir2 by omega),
      Nat.cast_sub (show dl κ p.dir1 p.dir2 ≤ N - 1 by omega),
      Nat.cast_sub (show 1 ≤ N by omega), hsc]
    push_cast
    linear_combination (-1 : ZMod L) * two_N_eq_zero hLN
  rw [e, ZMod.val_natCast_of_lt (show N - 1 - dl κ p.dir1 p.dir2 - (p.site κ - c).val < L by
    omega)]
  omega

omit [NeZero L] in
theorem rbase_add_N (hLN : L = 2 * N) (κ : Fin 4) (c : ZMod L) (d1 d2 : Fin 4) :
    rbase κ (c + (N : ZMod L)) d1 d2 = rbase κ c d1 d2 := by
  funext x ν
  by_cases hν : ν = κ
  · subst hν
    rw [rbase_self, rbase_self]
    linear_combination two_N_eq_zero hLN
  · rw [rbase_ne _ _ _ _ _ hν, rbase_ne _ _ _ _ _ hν]

/-- **The reflection maps the half `H_{c+N}` into `H_c`.** -/
theorem inHalf_reflPlaqAt' (hLN : L = 2 * N) {κ : Fin 4} {c : ZMod L}
    {p : Plaquette (Torus4D L)} (h : InHalf N κ (c + (N : ZMod L)) p) : InHalf N κ c (reflPlaqAt κ c p) := by
  have h' := inHalf_reflPlaqAt hLN h
  have hc : c + (N : ZMod L) + (N : ZMod L) = c := by
    linear_combination two_N_eq_zero hLN
  rw [hc] at h'
  have hr : reflPlaqAt κ (c + (N : ZMod L)) p = reflPlaqAt κ c p := by
    unfold reflPlaqAt
    rw [rbase_add_N hLN]
  rwa [hr] at h'

/-- **No plaquette of a half is fixed by the reflection.** -/
theorem reflPlaqAt_ne (hLN : L = 2 * N) {κ : Fin 4} {c : ZMod L} {p : Plaquette (Torus4D L)}
    (h : InHalf N κ c p) : reflPlaqAt κ c p ≠ p := by
  intro he
  have h2 := inHalf_reflPlaqAt hLN h
  rw [he] at h2
  exact halves_disjoint hLN κ c p ⟨h, h2⟩

/-- **Exact doubling**: if every plaquette of `S` is in `H_c`, then `|S ∪ r S| = 2|S|`. -/
theorem card_union_reflect (hLN : L = 2 * N) {κ : Fin 4} {c : ZMod L}
    {S : Finset (Plaquette (Torus4D L))} (hS : ∀ p ∈ S, InHalf N κ c p) :
    (S ∪ S.image (reflPlaqAt κ c)).card = 2 * S.card := by
  have hdisj : Disjoint S (S.image (reflPlaqAt κ c)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp'
    exact halves_disjoint hLN κ c _ ⟨hS _ hp, inHalf_reflPlaqAt hLN (hS q hq)⟩
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (reflPlaqAt_bijective κ c).injective]
  ring

end YangMillsMassGap.G6
