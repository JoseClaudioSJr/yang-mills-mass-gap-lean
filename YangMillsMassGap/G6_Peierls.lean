import YangMillsMassGap.G6_ChessJoint
import YangMillsMassGap.G6_ChessboardBound

/-!
# G6.3-D (part 3) and G6.4: the Peierls bound

Setting: the torus `(ℤ/L)^4`, `L = 2N`, `N` even, `N ≥ 2`; the SU(2) Wilson measure `μ_β`,
`β ≥ 0`; `θ = ε²/4` (so `plaqTerm ≥ θ` ⟺ `‖U_p − 1‖²_F ≥ ε²`); `v = ν₁(B_ρ)`, `ρ > 0` with
`384ρ² ≤ ε²/8`; and

  `q = e^{−βε²/8} / v^{64}`  (`qP`).

1. **Normalization of an orbit** (`card_realize_const`, `orbit_bound`). The orbit of a template `T`
   (its copies in all `M = N^4` cells) has exactly `M·|T|` plaquettes. By `ym_many_bad_le`, whose
   denominator `ν(G_ρ) = v^{|E|}` restricts **all** `|E| = 64M` links, and `|P| = 96M`,
   `Φ(Orb T) ≤ (e^{−βθ|T|} e^{384βρ²} / v^{64})^M`: the factor `v^{−64M}` becomes `v^{−64}` after
   the `M`-th root, once per orbit, not once per reflection.
2. **One cell** (`orbit_le_q`): `Φ(Orb T) ≤ (q^{|T|})^M`; for `T = ∅` the factor is `1`
   (`Φ(∅) ≤ 1`, no `v^{−64}`); for `|T| ≥ 1`, `e^{−βε²|T|/4} e^{384βρ²} ≤ e^{−βε²|T|/8}` and
   `v^{−64} ≤ v^{−64|T|}`.
3. **One grid** (`peierls_grid0`, `peierls_grid`): for every set `S` of plaquettes of one of the
   five grids, `Φ(S) ≤ q^{|S|}`. Proof: write `S` as a pattern (`cellMap_surj`), apply the joint
   chessboard inequality `Φ^{M} ≤ ∏_cells Φ(Orb)` (`chess_joint`), bound each orbit by 2., take the
   `M`-th root. Other grids are reduced to offset `0` by a translation (`measureReal_badOf_trans`).
4. **All plaquettes (G6.4)** (`peierls_global`): if `q ≤ 1`, `Φ(S)^5 ≤ q^{|S|}`, i.e.
   `Φ(S) ≤ (q^{1/5})^{|S|}` (`bad_pow_five_le`).
5. **When is `q < 1`** (`qP_lt_one`): `β ε² > 512 log(1/v)`.

**No constant depends on `L`.** Scope: a Peierls (large-field) bound on finite tori; not decay
of correlations, not a spectral gap, not the continuum limit.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

open Finset

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.G5C5

variable {L : ℕ} [NeZero L] {N : ℕ} [NeZero N]

/-- The Peierls constant `q = e^{−βε²/8} / ν₁(B_ρ)^{64}`. -/
def qP (β ε ρ : ℝ) : ℝ := Real.exp (-(β * (ε ^ 2 / 8))) / haarSU2.real (linkBall ρ) ^ 64

theorem qP_nonneg (β ε : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) : 0 ≤ qP β ε ρ :=
  div_nonneg (Real.exp_pos _).le (pow_pos (haarSU2_real_linkBall_pos' hρ0) _).le

/-- **`q < 1` as soon as `β ε² > 512 log(1/ν₁(B_ρ))`.** -/
theorem qP_lt_one {β ε ρ : ℝ} (hρ0 : 0 < ρ)
    (h : 512 * Real.log (1 / haarSU2.real (linkBall ρ)) < β * ε ^ 2) : qP β ε ρ < 1 := by
  have hv := haarSU2_real_linkBall_pos' hρ0
  set v := haarSU2.real (linkBall ρ) with hvdef
  unfold qP
  rw [← hvdef, div_lt_one₀ (pow_pos hv 64)]
  have e : Real.exp (64 * Real.log v) = v ^ 64 := by
    rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hv]
  rw [← e, Real.exp_lt_exp]
  rw [one_div, Real.log_inv] at h
  linarith

/-! ## 1. The orbit of a template -/

/-- **Exact orbit count**: the realization of a constant pattern has `N^4 · |T ∩ cell 0|`
plaquettes. -/
theorem card_realize_const (hLN : L = 2 * N) (T : Finset (Plaquette (Torus4D L))) :
    (realize (fun _ : Fin 4 → ZMod N => T)).card = N ^ 4 * (cell0 T).card := by
  unfold realize
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun γ _ => Finset.card_image_of_injective (cell0 T)
        (cellMap_injective γ), Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, smul_eq_mul]
  · intro γ _ γ' _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨p', hp', he⟩ := Finset.mem_image.1 hq'
    apply hne
    funext κ
    have h1 := inCell_cellMap hLN γ (mem_cell0.1 hp).2 κ
    have h2 := inCell_cellMap hLN γ' (mem_cell0.1 hp').2 κ
    rw [he] at h2
    exact ZMod.val_injective N (slabPos_unique h1 h2)

theorem PhiF_le_one {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ)
    (g : (Fin 4 → ZMod N) → Finset (Plaquette (Torus4D L))) : PhiF β θ g ≤ 1 := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Torus4D L) hβ
  exact measureReal_le_one

/-- **Bound for one orbit, with the normalization of all `64M` links**:
`Φ(Orb T) ≤ (e^{−βθ|T|} e^{384βρ²} / ν₁(B_ρ)^{64})^{N^4}`. -/
theorem orbit_bound (hLN : L = 2 * N) {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (T : Finset (Plaquette (Torus4D L))) :
    PhiF β θ (fun _ : Fin 4 → ZMod N => T) ≤
      (Real.exp (-(β * ((cell0 T).card * θ))) * Real.exp (384 * β * ρ ^ 2) /
        haarSU2.real (linkBall ρ) ^ 64) ^ (N ^ 4) := by
  have hmany := ym_many_bad_le hβ (realize (fun _ : Fin 4 → ZMod N => T)) id
    (Set.injOn_id _) θ hρ0
  have hG : (haarConfig (Site := Torus4D L)).real (goodSet ρ) =
      haarSU2.real (linkBall ρ) ^ (64 * N ^ 4) := by
    rw [measureReal_def, haarConfig_goodSet, ENNReal.toReal_pow, card_link_torus hLN,
      ← measureReal_def]
  rw [card_realize_const hLN T, card_plaquette_torus hLN, hG] at hmany
  have hpow : Real.exp (-(β * (((N ^ 4 * (cell0 T).card : ℕ) : ℝ) * θ))) *
        Real.exp (β * (((96 * N ^ 4 : ℕ) : ℝ) * (4 * ρ ^ 2))) /
        haarSU2.real (linkBall ρ) ^ (64 * N ^ 4) =
      (Real.exp (-(β * ((cell0 T).card * θ))) * Real.exp (384 * β * ρ ^ 2) /
        haarSU2.real (linkBall ρ) ^ 64) ^ (N ^ 4) := by
    rw [div_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← pow_mul]
    congr 2
    · congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring
  rw [hpow] at hmany
  exact hmany

/-- The elementary inequality behind one occupied cell:
`e^{−βnε²/4} e^{384βρ²} / v^{64} ≤ (e^{−βε²/8} / v^{64})^n` for `n ≥ 1`, `0 < v ≤ 1`. -/
theorem cell_base_le {β ε ρ v : ℝ} (hβ : 0 ≤ β) (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8) (hv0 : 0 < v)
    (hv1 : v ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(β * (n * (ε ^ 2 / 4)))) * Real.exp (384 * β * ρ ^ 2) / v ^ 64 ≤
      (Real.exp (-(β * (ε ^ 2 / 8))) / v ^ 64) ^ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_pow, ← Real.exp_nat_mul, ← pow_mul, ← Real.exp_add]
  have hexp : Real.exp (-(β * (n * (ε ^ 2 / 4))) + 384 * β * ρ ^ 2) ≤
      Real.exp (n * -(β * (ε ^ 2 / 8))) := by
    rw [Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hρ hβ,
      mul_le_mul_of_nonneg_left hn1 (mul_nonneg hβ (sq_nonneg ε))]
  have hvp : v ^ (64 * n) ≤ v ^ 64 := pow_le_pow_of_le_one hv0.le hv1 (by omega)
  calc Real.exp (-(β * (n * (ε ^ 2 / 4))) + 384 * β * ρ ^ 2) / v ^ 64
      ≤ Real.exp (n * -(β * (ε ^ 2 / 8))) / v ^ 64 :=
        div_le_div_of_nonneg_right hexp (pow_pos hv0 _).le
    _ ≤ Real.exp (n * -(β * (ε ^ 2 / 8))) / v ^ (64 * n) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos hv0 _) hvp

/-- **One cell**: `Φ(Orb T) ≤ (q^{|T|})^{N^4}`. An empty cell contributes the factor `1`. -/
theorem orbit_le_q (hLN : L = 2 * N) {β : ℝ} (hβ : 0 ≤ β) {ε ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8) (T : Finset (Plaquette (Torus4D L))) :
    PhiF β (ε ^ 2 / 4) (fun _ : Fin 4 → ZMod N => T) ≤ (qP β ε ρ ^ (cell0 T).card) ^ (N ^ 4) := by
  rcases Nat.eq_zero_or_pos (cell0 T).card with h | h
  · rw [h, pow_zero, one_pow]
    exact PhiF_le_one hβ _ _
  · have hv0 := haarSU2_real_linkBall_pos' hρ0
    have hv1 : haarSU2.real (linkBall ρ) ≤ 1 := measureReal_le_one
    refine (orbit_bound hLN hβ (ε ^ 2 / 4) hρ0 T).trans ?_
    refine pow_le_pow_left₀ ?_ ?_ _
    · exact div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (pow_pos hv0 _).le
    · exact cell_base_le hβ hρ hv0 hv1 h

/-! ## 2. One grid -/

/-- **Peierls bound on the grid with offset `0`**: for every set `S` of plaquettes of the grid,
`μ_β(all plaquettes of S have ‖U_p − 1‖²_F ≥ ε²) ≤ q^{|S|}`, `q = e^{−βε²/8}/ν₁(B_ρ)^{64}`. -/
theorem peierls_grid0 (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8) (S : Finset (Plaquette (Torus4D L)))
    (hS : ∀ p ∈ S, Fits (fun _ => false) p) :
    (ymMeasure (Site := Torus4D L) β).real (badOf (ε ^ 2 / 4) S) ≤ qP β ε ρ ^ S.card := by
  classical
  haveI := isProbabilityMeasure_ymMeasure (Site := Torus4D L) hβ
  have hq0 := qP_nonneg β ε hρ0
  by_cases hq1 : 1 ≤ qP β ε ρ
  · exact measureReal_le_one.trans (one_le_pow₀ hq1)
  have hq1' : qP β ε ρ ≤ 1 := (not_le.1 hq1).le
  -- `S` as a pattern
  let g : (Fin 4 → ZMod N) → Finset (Plaquette (Torus4D L)) :=
    fun γ => Finset.univ.filter (fun q => InCell (fun _ => 0) q ∧ cellMap γ q ∈ S)
  have hsub : realize g ⊆ S := by
    intro p hp
    obtain ⟨γ, -, hp⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact ((Finset.mem_filter.1 (mem_cell0.1 hq).1).2).2
  have hsup : S ⊆ realize g := by
    intro p hp
    obtain ⟨γ, q, hq, rfl⟩ := cellMap_surj (N := N) hLN (hS p hp)
    exact Finset.mem_biUnion.2 ⟨γ, Finset.mem_univ _, Finset.mem_image.2
      ⟨q, mem_cell0.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hq, hp⟩, hq⟩, rfl⟩⟩
  have hcardS : S.card ≤ ∑ γ : Fin 4 → ZMod N, (cell0 (g γ)).card :=
    calc S.card ≤ (realize g).card := Finset.card_le_card hsup
      _ ≤ ∑ γ : Fin 4 → ZMod N, ((cell0 (g γ)).image (cellMap γ)).card := Finset.card_biUnion_le
      _ ≤ ∑ γ : Fin 4 → ZMod N, (cell0 (g γ)).card :=
          Finset.sum_le_sum fun γ _ => Finset.card_image_le
  have hmono : (ymMeasure (Site := Torus4D L) β).real (badOf (ε ^ 2 / 4) S) ≤
      PhiF β (ε ^ 2 / 4) g := (measureReal_badOf_anti hβ _ hsub).2
  have hjoint := chess_joint hLN hN hN2 hβ (ε ^ 2 / 4) g
  have hcells : ∏ j : Fin 4 → ZMod N, PhiF β (ε ^ 2 / 4) (fun _ : Fin 4 → ZMod N => g j) ≤
      ∏ j : Fin 4 → ZMod N, (qP β ε ρ ^ (cell0 (g j)).card) ^ (N ^ 4) :=
    Finset.prod_le_prod (fun j _ => PhiF_nonneg _ _ _) fun j _ =>
      orbit_le_q hLN hβ hρ0 hρ (g j)
  have hprod : ∏ j : Fin 4 → ZMod N, (qP β ε ρ ^ (cell0 (g j)).card) ^ (N ^ 4) =
      (qP β ε ρ ^ ∑ j : Fin 4 → ZMod N, (cell0 (g j)).card) ^ (N ^ 4) := by
    rw [Finset.prod_pow, Finset.prod_pow_eq_pow_sum]
  have hfin : qP β ε ρ ^ ∑ j : Fin 4 → ZMod N, (cell0 (g j)).card ≤ qP β ε ρ ^ S.card :=
    pow_le_pow_of_le_one hq0 hq1' hcardS
  have h1 : PhiF β (ε ^ 2 / 4) g ≤ qP β ε ρ ^ S.card := by
    refine (pow_le_pow_iff_left₀ (PhiF_nonneg _ _ _) (pow_nonneg hq0 _)
      (pow_ne_zero 4 (NeZero.ne N))).1 ?_
    calc PhiF β (ε ^ 2 / 4) g ^ (N ^ 4)
        ≤ ∏ j : Fin 4 → ZMod N, PhiF β (ε ^ 2 / 4) (fun _ : Fin 4 → ZMod N => g j) := hjoint
      _ ≤ ∏ j : Fin 4 → ZMod N, (qP β ε ρ ^ (cell0 (g j)).card) ^ (N ^ 4) := hcells
      _ = (qP β ε ρ ^ ∑ j : Fin 4 → ZMod N, (cell0 (g j)).card) ^ (N ^ 4) := hprod
      _ ≤ (qP β ε ρ ^ S.card) ^ (N ^ 4) := pow_le_pow_left₀ (pow_nonneg hq0 _) hfin _
  exact hmono.trans h1

/-! ## 3. The other grids, by translation -/

/-- **Translation invariance of `Φ`.** -/
theorem measureReal_badOf_trans {β : ℝ} (θ : ℝ) (a : Torus4D L)
    (S : Finset (Plaquette (Torus4D L))) :
    (ymMeasure (Site := Torus4D L) β).real (badOf θ (S.image (transPlaq a))) =
      (ymMeasure (Site := Torus4D L) β).real (badOf θ S) := by
  have hset : badOf θ (S.image (transPlaq a)) = transConfig a ⁻¹' badOf θ S := by
    ext U
    simp only [badOf, Set.mem_preimage, Set.mem_iInter, Set.mem_setOf_eq, Finset.mem_image]
    constructor
    · intro h p hp
      rw [plaqTerm_trans]
      exact h _ ⟨p, hp, rfl⟩
    · rintro h _ ⟨p, hp, rfl⟩
      rw [← plaqTerm_trans]
      exact h p hp
  rw [hset, measureReal_def, measureReal_def,
    ← Measure.map_apply (measurable_transConfig a) (measurableSet_badOf θ S), ymMeasure_trans]

omit [NeZero N] [NeZero L] in
theorem transPlaq_injective (a : Torus4D L) : Function.Injective (transPlaq a) :=
  (transPlaqEquiv a).injective

omit [NeZero N] in
theorem even_add_one (hL : 2 ∣ L) {x : ZMod L} (hx : x.val % 2 = 1) : (x + 1).val % 2 = 0 := by
  have h0 : ∀ y : ZMod L, y.val % 2 = 0 ↔ ZMod.castHom hL (ZMod 2) y = 0 := fun y => by
    have := val_mod_two_eq_iff hL y 0
    rwa [ZMod.val_zero, Nat.zero_mod, map_zero] at this
  rw [h0, map_add, map_one]
  have hx' : ZMod.castHom hL (ZMod 2) x ≠ 0 := fun h => by
    rw [← h0] at h
    omega
  generalize ZMod.castHom hL (ZMod 2) x = y at hx' ⊢
  revert y
  decide

/-- The shift taking the grid with offset `o` to the grid with offset `0`. -/
def offVec (o : Fin 4 → Bool) : Torus4D L := fun κ => if o κ then 1 else 0

omit [NeZero N] in
theorem fits_trans (hL : 2 ∣ L) {o : Fin 4 → Bool} {p : Plaquette (Torus4D L)} (hp : Fits o p) :
    Fits (fun _ => false) (transPlaq (offVec o) p) := by
  have pf : ∀ y : ZMod L, y.val % 2 = 0 → false = parityB y := fun y hy => by
    unfold parityB
    rw [decide_eq_false (show ¬ y.val % 2 = 1 by omega)]
  have pt : ∀ y : ZMod L, true = parityB y → y.val % 2 = 1 := fun y hy => by
    unfold parityB at hy
    by_contra h
    rw [decide_eq_false h] at hy
    exact Bool.false_ne_true hy.symm
  have key : ∀ d : Fin 4, o d = parityB (p.site d) →
      false = parityB (p.site d + offVec o d) := by
    intro d hd
    by_cases ho : o d = true
    · have h1 : offVec (L := L) o d = 1 := by simp [offVec, ho]
      rw [h1]
      exact pf _ (even_add_one hL (pt _ (by rw [← ho]; exact hd)))
    · have h0 : offVec (L := L) o d = 0 := by simp [offVec, ho]
      rw [h0, add_zero, ← hd]
      rw [Bool.not_eq_true] at ho
      exact ho.symm
  exact ⟨key _ hp.1, key _ hp.2⟩

/-- **Peierls bound on any one of the five grids** (G6.3-D). For every grid offset `o` and every
set `S` of plaquettes of that grid, `Φ(S) ≤ q^{|S|}`. -/
theorem peierls_grid (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8) (o : Fin 4 → Bool)
    (S : Finset (Plaquette (Torus4D L))) (hS : ∀ p ∈ S, Fits o p) :
    (ymMeasure (Site := Torus4D L) β).real (badOf (ε ^ 2 / 4) S) ≤ qP β ε ρ ^ S.card := by
  have hL : 2 ∣ L := ⟨N, hLN⟩
  rw [← measureReal_badOf_trans (ε ^ 2 / 4) (offVec o) S,
    ← Finset.card_image_of_injective S (transPlaq_injective (offVec o))]
  refine peierls_grid0 hLN hN hN2 hβ hρ0 hρ _ ?_
  intro p hp
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
  exact fits_trans hL (hS p' hp')

/-! ## 4. G6.4: all plaquettes -/

/-- **Global Peierls bound (G6.4).** On the torus `(ℤ/L)^4`, `L = 2N`, `N` even, `N ≥ 2`, for
`β ≥ 0`, `ρ > 0` with `384ρ² ≤ ε²/8` and `q = e^{−βε²/8}/ν₁(B_ρ)^{64} ≤ 1`, every finite set `S` of
plaquettes satisfies
`μ_β(‖U_p − 1‖²_F ≥ ε² for all p ∈ S)^5 ≤ q^{|S|}`, i.e. the probability is `≤ (q^{1/5})^{|S|}`.
No constant depends on `L`. -/
theorem peierls_global (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8) (hq1 : qP β ε ρ ≤ 1)
    (S : Finset (Plaquette (Torus4D L))) :
    (ymMeasure (Site := Torus4D L) β).real (badOf (ε ^ 2 / 4) S) ^ 5 ≤ qP β ε ρ ^ S.card :=
  bad_pow_five_le hβ (ε ^ 2 / 4) S (qP_nonneg β ε hρ0) hq1 fun r =>
    peierls_grid hLN hN hN2 hβ hρ0 hρ (offsets5 r) _ fun _ hp => (Finset.mem_filter.1 hp).2

/-- **The same, with the explicit coupling condition** `β ε² > 512 log(1/ν₁(B_ρ))` (then `q < 1`). -/
theorem peierls_global_of_beta (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ}
    (hβ : 0 ≤ β) {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8)
    (hbeta : 512 * Real.log (1 / haarSU2.real (linkBall ρ)) < β * ε ^ 2)
    (S : Finset (Plaquette (Torus4D L))) :
    (ymMeasure (Site := Torus4D L) β).real (badOf (ε ^ 2 / 4) S) ^ 5 ≤ qP β ε ρ ^ S.card :=
  peierls_global hLN hN hN2 hβ hρ0 hρ (qP_lt_one hρ0 hbeta).le S

end YangMillsMassGap.G6
