import YangMillsMassGap.G5B_Wilson

/-!
# G5-C1 (A–C): time reflection on the torus and the decomposition of the Wilson action

Torus `(ZMod L)^4` with `L = 2N`, `N ≥ 1`. Coordinate `0` is time.

**C1-A, reflection of sites.** `trefl x` replaces the time `t` by `−1 − t`; spatial
coordinates are kept (`trefl_trefl`: involution). The reflection planes lie *between*
lattice sites: between times `−1 ≡ L − 1` and `0`, and between `N − 1` and `N`.
On times, `val (−1 − t) = L − 1 − val t` (`val_neg_one_sub`), so it exchanges
`Λ₊ = {val t < N}` and `Λ₋ = {val t ≥ N}`.

**C1-B, reflection of links and configurations.**
* A spatial link `⟨x, k⟩`, `k ≠ 0`, goes to `⟨θx, k⟩`, same orientation.
* A temporal link `⟨x, 0⟩` (from `x` to `x + e₀`) goes to the link from `θx` to
  `θ(x + e₀) = θx − e₀`, i.e. to the positively oriented link `⟨θ(x + e₀), 0⟩` traversed
  backwards.
* Hence `(ΘU)_ℓ = U_{θℓ}` for spatial `ℓ` and `(ΘU)_ℓ = (U_{θℓ})⁻¹` for temporal `ℓ`
  (`reflConfig`); `reflLink`, `reflPlaq`, `reflConfig` are involutions.
* Holonomies: for a spatial plaquette `U^{Θ}_{θp} = U_p`; for a temporal plaquette
  `U^{Θ}_{θp} = a⁻¹ U_p⁻¹ a` with `a = U_{⟨x,0⟩}` (`hol_refl_spatial`, `hol_refl_temporal`).
  In both cases `plaqTerm (ΘU) (θp) = plaqTerm U p` (`plaqTerm_refl`), using
  `Re tr V⁻¹ = Re tr V` on SU(2).

`half_swap`, `site_half_swap`: `t < N ↔ θt ≥ N`, i.e. `θ` exchanges the half-lattices of
sites.

**C1-C, decomposition.** Every plaquette is in exactly one class (`plaq_classes`):
* `IsPos`: all four vertices in `Λ₊` (spatial at time `< N`; temporal with times
  `t, t+1 < N`);
* `IsNeg`: all four vertices in `Λ₋`;
* `IsBdry`: temporal plaquettes crossing a reflection plane (`t + 1 = N` or `t + 1 = L`).

Then `Σ_p = Σ_{Pos} + Σ_{Neg} + Σ_{Bdry}` (`plaqSum_decomp`), `θ` exchanges `Pos` and
`Neg` and preserves `Bdry` (`isNeg_iff_isPos_refl`, `isBdry_refl`), and
**`S₋(U) = S₊(ΘU)`** (`sumNeg_eq_sumPos_refl`).

Not yet: locality of `S₊` (dependence only on links in `Λ₊`), the form of the boundary
terms, positivity (C1-D, C1-E).
-/

set_option autoImplicit false

open YangMillsMassGap.G5A YangMillsMassGap.G5B

noncomputable section

namespace YangMillsMassGap.G5C

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier


variable {L : ℕ} [NeZero L]

/-! ## Arithmetic of the time coordinate -/

theorem val_neg_one_sub (t : ZMod L) : (-1 - t).val = L - 1 - t.val := by
  have ht := ZMod.val_lt t
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have h : (-1 - t : ZMod L) = ((L - 1 - t.val : ℕ) : ZMod L) := by
    rw [Nat.cast_sub (by omega : t.val ≤ L - 1), Nat.cast_sub hL, ZMod.natCast_self,
      ZMod.natCast_zmod_val, Nat.cast_one]
    ring
  rw [h, ZMod.val_natCast_of_lt (by omega)]

theorem val_add_one (t : ZMod L) (hL : 2 ≤ L) :
    (t + 1).val = if t.val + 1 < L then t.val + 1 else 0 := by
  have ht := ZMod.val_lt t
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < L)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show t.val + 1 = L by omega, Nat.mod_self]

/-! ## C1-A: reflection of sites -/

/-- `θ`: time `t ↦ −1 − t`, space unchanged. -/
def trefl (x : Torus4D L) : Torus4D L := fun ν => if ν = 0 then -1 - x ν else x ν

theorem shift_torus (x : Torus4D L) (μ : Fin 4) : Lattice4D.shift x μ = torusShift x μ := rfl

omit [NeZero L] in
theorem trefl_trefl (x : Torus4D L) : trefl (trefl x) = x := by
  funext ν
  by_cases h : ν = 0 <;> simp [trefl, h]

omit [NeZero L] in
theorem trefl_time (x : Torus4D L) : trefl x 0 = -1 - x 0 := by simp [trefl]

omit [NeZero L] in
/-- `θ` commutes with spatial shifts. -/
theorem trefl_shift (x : Torus4D L) {k : Fin 4} (hk : k ≠ 0) :
    trefl (torusShift x k) = torusShift (trefl x) k := by
  funext ν
  by_cases h : ν = 0
  · subst h
    simp [trefl, torusShift, hk.symm]
  · simp [trefl, torusShift, h]

omit [NeZero L] in
theorem trefl_shift_trefl (x : Torus4D L) {k : Fin 4} (hk : k ≠ 0) :
    trefl (torusShift (trefl x) k) = torusShift x k := by
  rw [trefl_shift _ hk, trefl_trefl]

omit [NeZero L] in
/-- `θ(x + e₀) + e₀ = θx`. -/
theorem shift0_trefl_shift0 (x : Torus4D L) :
    torusShift (trefl (torusShift x 0)) 0 = trefl x := by
  funext ν
  by_cases h : ν = 0
  · subst h
    simp [trefl, torusShift]
    ring
  · simp [trefl, torusShift, h]

theorem torusShift_comm (x : Torus4D L) (μ ν : Fin 4) :
    torusShift (torusShift x μ) ν = torusShift (torusShift x ν) μ :=
  Lattice4D.shift_comm x μ ν

/-! ## C1-B: reflection of links, plaquettes and configurations -/

/-- Reflected link: `⟨x,k⟩ ↦ ⟨θx,k⟩` (spatial), `⟨x,0⟩ ↦ ⟨θ(x+e₀),0⟩` (temporal). -/
def reflLink (ℓ : Link (Torus4D L)) : Link (Torus4D L) :=
  if ℓ.dir = 0 then ⟨trefl (torusShift ℓ.site 0), 0⟩ else ⟨trefl ℓ.site, ℓ.dir⟩

omit [NeZero L] in
theorem reflLink_dir (ℓ : Link (Torus4D L)) : (reflLink ℓ).dir = ℓ.dir := by
  unfold reflLink
  split_ifs with h
  · exact h.symm
  · rfl

omit [NeZero L] in
theorem reflLink_reflLink (ℓ : Link (Torus4D L)) : reflLink (reflLink ℓ) = ℓ := by
  obtain ⟨x, μ⟩ := ℓ
  by_cases h : μ = 0
  · subst h
    simp [reflLink, shift0_trefl_shift0, trefl_trefl]
  · simp [reflLink, h, trefl_trefl]

/-- **Reflected configuration**: `(ΘU)_ℓ = U_{θℓ}` (spatial), `(U_{θℓ})⁻¹` (temporal). -/
def reflConfig (U : GaugeConfig G (Torus4D L)) : GaugeConfig G (Torus4D L) :=
  fun ℓ => if ℓ.dir = 0 then (U (reflLink ℓ))⁻¹ else U (reflLink ℓ)

omit [NeZero L] in
theorem reflConfig_reflConfig (U : GaugeConfig G (Torus4D L)) :
    reflConfig (reflConfig U) = U := by
  funext ℓ
  by_cases h : ℓ.dir = 0
  · simp [reflConfig, h, reflLink_dir, reflLink_reflLink]
  · simp [reflConfig, h, reflLink_dir, reflLink_reflLink]

/-- Reflected plaquette. -/
def reflPlaq (p : Plaquette (Torus4D L)) : Plaquette (Torus4D L) :=
  if p.dir1 = 0 then ⟨trefl (torusShift p.site 0), p.dir1, p.dir2, p.h_lt⟩
  else ⟨trefl p.site, p.dir1, p.dir2, p.h_lt⟩

omit [NeZero L] in
theorem reflPlaq_dir1 (p : Plaquette (Torus4D L)) : (reflPlaq p).dir1 = p.dir1 := by
  unfold reflPlaq
  split_ifs <;> rfl

omit [NeZero L] in
theorem reflPlaq_reflPlaq (p : Plaquette (Torus4D L)) : reflPlaq (reflPlaq p) = p := by
  obtain ⟨x, μ, ν, h⟩ := p
  by_cases h0 : μ = 0
  · subst h0
    simp [reflPlaq, shift0_trefl_shift0, trefl_trefl]
  · simp [reflPlaq, h0, trefl_trefl]

/-- Spatial plaquette: the reflected holonomy equals the original one. -/
theorem hol_refl_spatial (U : GaugeConfig G (Torus4D L)) (p : Plaquette (Torus4D L))
    (h0 : p.dir1 ≠ 0) :
    plaquetteHolonomy (reflConfig U) (reflPlaq p) = plaquetteHolonomy U p := by
  obtain ⟨x, μ, ν, hμν⟩ := p
  have hν : ν ≠ 0 := fun h => by
    subst h
    exact absurd hμν (Fin.not_lt_zero μ)
  simp only at h0
  simp [plaquetteHolonomy, reflPlaq, reflConfig, reflLink, h0, hν, shift_torus,
    trefl_shift_trefl, trefl_trefl]

/-- Temporal plaquette: the reflected holonomy is `a⁻¹ U_p⁻¹ a`, `a = U_{⟨x,0⟩}`. -/
theorem hol_refl_temporal (U : GaugeConfig G (Torus4D L)) (p : Plaquette (Torus4D L))
    (h0 : p.dir1 = 0) :
    plaquetteHolonomy (reflConfig U) (reflPlaq p) =
      (U ⟨p.site, 0⟩)⁻¹ * (plaquetteHolonomy U p)⁻¹ * U ⟨p.site, 0⟩ := by
  obtain ⟨x, μ, k, hμk⟩ := p
  simp only at h0
  subst h0
  have hk : k ≠ 0 := (Fin.pos_iff_ne_zero.1 hμk)
  have e1 : trefl (torusShift (torusShift (trefl (torusShift x 0)) k) 0) = torusShift x k := by
    rw [torusShift_comm, shift0_trefl_shift0, trefl_shift_trefl _ hk]
  simp [plaquetteHolonomy, reflPlaq, reflConfig, reflLink, hk, shift_torus,
    shift0_trefl_shift0, trefl_trefl, e1]
  group

theorem coe_inv_SU2 (V : SU2) :
    ((V⁻¹ : SU2) : Matrix (Fin d) (Fin d) ℂ) = star (V : Matrix (Fin d) (Fin d) ℂ) := rfl

theorem re_trace_inv (V : SU2) :
    (Matrix.trace ((V⁻¹ : SU2) : Matrix (Fin d) (Fin d) ℂ)).re =
      (Matrix.trace (V : Matrix (Fin d) (Fin d) ℂ)).re := by
  rw [coe_inv_SU2, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def,
    Complex.conj_re]

theorem trace_conj (a V : SU2) :
    Matrix.trace ((a⁻¹ * V * a : SU2) : Matrix (Fin d) (Fin d) ℂ) =
      Matrix.trace (V : Matrix (Fin d) (Fin d) ℂ) := by
  simp only [Submonoid.coe_mul]
  rw [Matrix.trace_mul_cycle]
  have h : (a : Matrix (Fin d) (Fin d) ℂ) * ((a⁻¹ : SU2) : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel]
    rfl
  rw [h, Matrix.one_mul]

/-- **`plaqTerm (ΘU) (θp) = plaqTerm U p`** for every plaquette. -/
theorem plaqTerm_refl (U : GaugeConfig G (Torus4D L)) (p : Plaquette (Torus4D L)) :
    plaqTerm (reflConfig U) (reflPlaq p) = plaqTerm U p := by
  unfold plaqTerm
  by_cases h0 : p.dir1 = 0
  · rw [hol_refl_temporal U p h0, trace_conj, re_trace_inv]
  · rw [hol_refl_spatial U p h0]

/-! ## C1-C: positive, negative and boundary plaquettes -/

variable (N : ℕ)

/-- All four vertices in `Λ₊ = {val t < N}`. -/
def IsPos (p : Plaquette (Torus4D L)) : Prop :=
  if p.dir1 = 0 then (p.site 0).val + 1 < N else (p.site 0).val < N

/-- All four vertices in `Λ₋ = {val t ≥ N}`. -/
def IsNeg (p : Plaquette (Torus4D L)) : Prop :=
  if p.dir1 = 0 then N ≤ (p.site 0).val ∧ (p.site 0).val + 1 < L else N ≤ (p.site 0).val

/-- Temporal plaquettes crossing a reflection plane. -/
def IsBdry (p : Plaquette (Torus4D L)) : Prop :=
  if p.dir1 = 0 then (p.site 0).val + 1 = N ∨ (p.site 0).val + 1 = L else False

instance (p : Plaquette (Torus4D L)) : Decidable (IsPos N p) := by unfold IsPos; infer_instance
instance (p : Plaquette (Torus4D L)) : Decidable (IsNeg N p) := by unfold IsNeg; infer_instance
instance (p : Plaquette (Torus4D L)) : Decidable (IsBdry N p) := by unfold IsBdry; infer_instance

variable {N}

/-- **Every plaquette is in exactly one class.** -/
theorem plaq_classes (hLN : L = 2 * N) (p : Plaquette (Torus4D L)) :
    (IsPos N p ∧ ¬IsNeg N p ∧ ¬IsBdry N p) ∨ (¬IsPos N p ∧ IsNeg N p ∧ ¬IsBdry N p) ∨
      (¬IsPos N p ∧ ¬IsNeg N p ∧ IsBdry N p) := by
  have hv := ZMod.val_lt (p.site 0)
  by_cases h0 : p.dir1 = 0
  · simp only [IsPos, IsNeg, IsBdry, if_pos h0]
    omega
  · simp only [IsPos, IsNeg, IsBdry, if_neg h0, not_false_eq_true, and_true, and_false,
      or_false]
    omega

theorem time_reflPlaq_spatial (p : Plaquette (Torus4D L)) (h0 : p.dir1 ≠ 0) :
    ((reflPlaq p).site 0).val = L - 1 - (p.site 0).val := by
  simp [reflPlaq, h0, trefl, val_neg_one_sub]

theorem time_reflPlaq_temporal (hL : 2 ≤ L) (p : Plaquette (Torus4D L)) (h0 : p.dir1 = 0) :
    ((reflPlaq p).site 0).val =
      L - 1 - (if (p.site 0).val + 1 < L then (p.site 0).val + 1 else 0) := by
  have h : (reflPlaq p).site 0 = -1 - (p.site 0 + 1) := by simp [reflPlaq, h0, trefl, torusShift]
  rw [h, val_neg_one_sub, val_add_one _ hL]

/-- **Exchange of the half-lattices** (`L = 2N`): `t < N ↔ θt ≥ N`. -/
theorem half_swap (hLN : L = 2 * N) (t : ZMod L) : t.val < N ↔ N ≤ (-1 - t).val := by
  have := ZMod.val_lt t
  rw [val_neg_one_sub]
  omega

/-- On sites: `x ∈ Λ₊ ↔ θx ∈ Λ₋`. -/
theorem site_half_swap (hLN : L = 2 * N) (x : Torus4D L) :
    (x 0).val < N ↔ N ≤ (trefl x 0).val := by
  rw [trefl_time]
  exact half_swap hLN (x 0)

/-- `θ` exchanges `Λ₋` and `Λ₊` plaquettes. -/
theorem isNeg_iff_isPos_refl (hLN : L = 2 * N) (hN : 1 ≤ N) (p : Plaquette (Torus4D L)) :
    IsNeg N p ↔ IsPos N (reflPlaq p) := by
  have hv := ZMod.val_lt (p.site 0)
  unfold IsNeg IsPos
  rw [reflPlaq_dir1]
  by_cases h0 : p.dir1 = 0
  · rw [if_pos h0, if_pos h0, time_reflPlaq_temporal (by omega) p h0]
    split_ifs <;> omega
  · rw [if_neg h0, if_neg h0, time_reflPlaq_spatial p h0]
    omega

theorem isPos_iff_isNeg_refl (hLN : L = 2 * N) (hN : 1 ≤ N) (p : Plaquette (Torus4D L)) :
    IsPos N p ↔ IsNeg N (reflPlaq p) := by
  rw [isNeg_iff_isPos_refl hLN hN, reflPlaq_reflPlaq]

/-- `θ` preserves the boundary plaquettes. -/
theorem isBdry_refl (hLN : L = 2 * N) (hN : 1 ≤ N) (p : Plaquette (Torus4D L)) :
    IsBdry N (reflPlaq p) ↔ IsBdry N p := by
  have hv := ZMod.val_lt (p.site 0)
  unfold IsBdry
  rw [reflPlaq_dir1]
  by_cases h0 : p.dir1 = 0
  · rw [if_pos h0, if_pos h0, time_reflPlaq_temporal (by omega) p h0]
    split_ifs <;> omega
  · simp [h0]

/-- **Exact decomposition** `Σ_p = Σ_{Pos} + Σ_{Neg} + Σ_{Bdry}`. -/
theorem plaqSum_decomp (hLN : L = 2 * N) (f : Plaquette (Torus4D L) → ℝ) :
    ∑ p, f p = (∑ p ∈ Finset.univ.filter (IsPos N), f p) +
      (∑ p ∈ Finset.univ.filter (IsNeg N), f p) + ∑ p ∈ Finset.univ.filter (IsBdry N), f p := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IsPos N), add_assoc]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun p => ¬IsPos N p) (IsNeg N),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
    rcases plaq_classes hLN p with h | h | h <;> tauto
  · refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
    rcases plaq_classes hLN p with h | h | h <;> tauto

/-- **`S₋(U) = S₊(ΘU)`**: the negative part of the plaquette sum is the positive part of the
reflected configuration. -/
theorem sumNeg_eq_sumPos_refl (hLN : L = 2 * N) (hN : 1 ≤ N) (U : GaugeConfig G (Torus4D L)) :
    ∑ p ∈ Finset.univ.filter (IsNeg N), plaqTerm U p =
      ∑ p ∈ Finset.univ.filter (IsPos N), plaqTerm (reflConfig U) p := by
  refine Finset.sum_nbij' reflPlaq reflPlaq ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (isNeg_iff_isPos_refl hLN hN p).1 hp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (isPos_iff_isNeg_refl hLN hN p).1 hp
  · intro p _
    exact reflPlaq_reflPlaq p
  · intro p _
    exact reflPlaq_reflPlaq p
  · intro p _
    exact (plaqTerm_refl U p).symm

end YangMillsMassGap.G5C
