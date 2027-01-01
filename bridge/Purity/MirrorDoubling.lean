import E7SYL

/-!
# Mirror doubling: from a seed `≤ 0.15` to the original seed, without the purity theorem

The external "mirror" doubling law of Edwin Boston III is **not** proved here and is **not** an
axiom. It enters only as the explicit hypothesis `MirrorLaw g`.

Source of the law: repository `edwinboston1-svg/Clay-Complete-Yang-Mills-III`, commit
`38022b0cbc0512a31159b898cacdfb0f23f3ad51a53c369e66a3f443544522c1`, module
`Aperanton.MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D`, theorems `defect_double_mirrors`
and `wilson_box_under_the_mirrors`: for every compact group, every representation and every
`β ≥ 0`, if the rectangular defect `2 log Z(L,2L,2L,2L) − log Z(2L,2L,2L,2L)` is below `31/200`,
then the defect at `2L` is at most `32/5` times its square. Alejandro Rivero pointed this route out
(issue 1 of `SYLforge/yang-mills-spectral-tests`, 1 January 2027).

`MirrorLawAt g β` is that law read in the bridge's own defects `seed0 … seed3` (E8_Machine) of the
free energy `Fw g β`: if the four defects at scale `L` are `≤ δ`, with `0 ≤ δ < 31/200`, then at
scale `2L` they are `≤ (32/5)·δ²`. Passing from the source statement to this one uses three facts
that are checked on paper only, not formalized here:
* the defect is nonnegative, so `seed_i(L) ≤ δ` gives `seed_i(L)² ≤ δ²`;
* the four defects are equal, by the symmetry of the torus under permutations of the axes;
* the two Wilson weights differ by a constant per plaquette, which cancels in the defect, and by
  the normalization of `β` (the source uses `exp(β · Re χ(U))`), which is immaterial because both
  statements hold for every positive coupling.

What is proved here (no `sorry`, no new axiom):
* `iterate`: under the law, a seed `≤ (5/32)·x` at scale `L`, with `0 ≤ x ≤ 24/25`, gives a seed
  `≤ (5/32)·x^(2^k)` at scale `2^k·L`;
* `pregain`: a seed `≤ 3/20` at scale `b ≥ 1` gives a seed `≤ 0.008` at scale `128 b`;
* `seedData_of_mirror`: mirror seed data (`δ ≤ 3/20`, `b₀ ≥ 1`) give an original `SeedData`
  (`δ' = 0.008`, `b₀' = 128 b₀`, `ℓ' = 128 ℓ`) for the same family;
* `seedG_of_mirror`, `bridge_of_mirror`: composition with the bridge `HB114.bridge_of_realizes`,
  which is used unchanged; the gaps hold at `gapTarget (128·ℓ)`.

The purity theorem of SYLforge is not used on this route. Nothing here proves an instance of the
seed, and no existing module is modified.
-/

set_option autoImplicit false

noncomputable section

namespace MirrorDoubling

open YangMills YangMills.Wilson YangMillsMassGap YangMillsMassGap.SeedPublic
  YangMillsMassGap.PublicBridge

/-! ## The external hypothesis (explicit `Prop`, not an axiom) -/

/-- The mirror doubling law at coupling `β`, read in the bridge defects. -/
def MirrorLawAt (g : GaugeGroup) (β : ℝ) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ δ : ℝ, 0 ≤ δ → δ < 31 / 200 → SeedAt g β L δ →
    SeedAt g β (2 * L) (32 / 5 * δ ^ 2)

/-- The mirror doubling law for every positive coupling. -/
def MirrorLaw (g : GaugeGroup) : Prop := ∀ β : ℝ, 0 < β → MirrorLawAt g β

variable {g : GaugeGroup}

/-! ## Iterating the law -/

/-- In the unit `5/32` every doubling squares the bound. -/
theorem iterate {β : ℝ} (h : MirrorLawAt g β) {L : ℕ} (hL : 0 < L) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 24 / 25) (hs : SeedAt g β L (5 / 32 * x)) :
    ∀ k : ℕ, SeedAt g β (2 ^ k * L) (5 / 32 * x ^ 2 ^ k) := by
  intro k
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    have hp0 : 0 ≤ x ^ 2 ^ k := pow_nonneg hx0 _
    have hp1 : x ^ 2 ^ k ≤ x :=
      pow_le_of_le_one hx0 (hx1.trans (by norm_num)) (pow_ne_zero k two_ne_zero)
    have hpos : 0 < 2 ^ k * L := Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero k two_ne_zero)) hL
    have h2 := h (2 ^ k * L) hpos (5 / 32 * x ^ 2 ^ k) (by positivity) (by linarith) ih
    have hL' : 2 ^ (k + 1) * L = 2 * (2 ^ k * L) := by rw [pow_succ]; ring
    have hx' : 5 / 32 * x ^ 2 ^ (k + 1) = 32 / 5 * (5 / 32 * x ^ 2 ^ k) ^ 2 := by
      rw [pow_succ, pow_mul]; ring
    rw [hL', hx']
    exact h2

private theorem final_bound : (5 : ℝ) / 32 * (24 / 25) ^ 2 ^ 7 ≤ 0.008 := by
  have h2 : ((24 : ℝ) / 25) ^ 2 ≤ 0.9216 := by norm_num
  have h4 : ((24 : ℝ) / 25) ^ 4 ≤ 0.8494 := by
    calc ((24 : ℝ) / 25) ^ 4 = (((24 : ℝ) / 25) ^ 2) ^ 2 := by ring
      _ ≤ 0.9216 ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ ≤ 0.8494 := by norm_num
  have h8 : ((24 : ℝ) / 25) ^ 8 ≤ 0.7215 := by
    calc ((24 : ℝ) / 25) ^ 8 = (((24 : ℝ) / 25) ^ 4) ^ 2 := by ring
      _ ≤ 0.8494 ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      _ ≤ 0.7215 := by norm_num
  have h16 : ((24 : ℝ) / 25) ^ 16 ≤ 0.5206 := by
    calc ((24 : ℝ) / 25) ^ 16 = (((24 : ℝ) / 25) ^ 8) ^ 2 := by ring
      _ ≤ 0.7215 ^ 2 := pow_le_pow_left₀ (by positivity) h8 2
      _ ≤ 0.5206 := by norm_num
  have h32 : ((24 : ℝ) / 25) ^ 32 ≤ 0.2711 := by
    calc ((24 : ℝ) / 25) ^ 32 = (((24 : ℝ) / 25) ^ 16) ^ 2 := by ring
      _ ≤ 0.5206 ^ 2 := pow_le_pow_left₀ (by positivity) h16 2
      _ ≤ 0.2711 := by norm_num
  have h64 : ((24 : ℝ) / 25) ^ 64 ≤ 0.0735 := by
    calc ((24 : ℝ) / 25) ^ 64 = (((24 : ℝ) / 25) ^ 32) ^ 2 := by ring
      _ ≤ 0.2711 ^ 2 := pow_le_pow_left₀ (by positivity) h32 2
      _ ≤ 0.0735 := by norm_num
  have h128 : ((24 : ℝ) / 25) ^ 128 ≤ 0.0055 := by
    calc ((24 : ℝ) / 25) ^ 128 = (((24 : ℝ) / 25) ^ 64) ^ 2 := by ring
      _ ≤ 0.0735 ^ 2 := pow_le_pow_left₀ (by positivity) h64 2
      _ ≤ 0.0055 := by norm_num
  have e : (2 : ℕ) ^ 7 = 128 := by norm_num
  rw [e]
  linarith

/-- Pre-gain by mirrors: from `≤ 3/20` at `b ≥ 1` to `≤ 0.008` at `128 b`. -/
theorem pregain {β : ℝ} (h : MirrorLawAt g β) {b : ℕ} (hb : 1 ≤ b) {δ : ℝ} (hδ : δ ≤ 3 / 20)
    (hs : SeedAt g β b δ) : SeedAt g β (128 * b) 0.008 := by
  have hs' : SeedAt g β b (5 / 32 * (24 / 25)) :=
    E7SYL.seedAt_mono (hδ.trans (by norm_num)) hs
  have h7 := iterate h (by omega : 0 < b) (by norm_num) le_rfl hs' 7
  have e : 2 ^ 7 * b = 128 * b := by norm_num
  rw [e] at h7
  exact E7SYL.seedAt_mono final_bound h7

/-! ## Mirror seed data ⇒ original `SeedData` -/

/-- Mirror seed: as `SeedData`, with `δ ≤ 3/20` and `b₀ ≥ 1`. -/
structure MirrorSeedData (C : WilsonFamily g) where
  δ : ℝ
  ell : ℝ
  Pi : Set ℕ
  N0 : ℕ → ℕ
  b0 : ℕ → ℕ → ℕ
  δ_pos : 0 < δ
  δ_le : δ ≤ 3 / 20
  ell_pos : 0 < ell
  infinite : Pi.Infinite
  seed : ∀ p ∈ Pi, ∀ N, N0 p ≤ N →
    1 ≤ b0 N p ∧ SeedAt g (C.beta N p) (b0 N p) δ ∧ C.mesh N * b0 N p ≤ ell

/-- Under the mirror law at the couplings of the family, a mirror seed gives the original seed of
the bridge, with `δ' = 0.008`, `b₀' = 128 b₀`, `ℓ' = 128 ℓ`. -/
def seedData_of_mirror {C : WilsonFamily g} (hM : ∀ N p, MirrorLawAt g (C.beta N p))
    (R : MirrorSeedData C) : SeedData C where
  δ := 0.008
  ell := 128 * R.ell
  Pi := R.Pi
  N0 := R.N0
  b0 := fun N p => 128 * R.b0 N p
  δ_pos := by norm_num
  δ_le := le_rfl
  ell_pos := by have := R.ell_pos; positivity
  infinite := R.infinite
  seed := by
    intro p hp N hN
    obtain ⟨hb, hs, hm⟩ := R.seed p hp N hN
    refine ⟨by omega, pregain (hM N p) hb R.δ_le hs, ?_⟩
    push_cast
    nlinarith

@[simp] theorem seedData_of_mirror_ell {C : WilsonFamily g}
    (hM : ∀ N p, MirrorLawAt g (C.beta N p)) (R : MirrorSeedData C) :
    (seedData_of_mirror hM R).ell = 128 * R.ell := rfl

/-! ## Interface with the bridge -/

/-- Mirror `𝐒(G)`: some public witness realizes the construction and has mirror seed data. -/
def MirrorSeedG (g : GaugeGroup) : Prop :=
  ∃ (run : Construction g) (B : Maxwell.Reference g), run.Realizes B ∧
    Nonempty (MirrorSeedData run.family)

theorem seedG_of_mirror (hM : MirrorLaw g) (h : MirrorSeedG g) : SeedG g := by
  obtain ⟨run, B, hR, ⟨R⟩⟩ := h
  exact ⟨run, B, hR, ⟨seedData_of_mirror (fun N p => hM _ (beta_pos hR.1 N p)) R⟩⟩

open MeasureTheory Filter Topology YangMills.Hierarchy MassGapBridge MassGapBridge.Public in
/-- **Mirror law + mirror seed (`δ ≤ 3/20`, `b₀ ≥ 1`) + bridge, scale `128·ℓ`.** For a realized
construction with mirror seed data at physical scale `ℓ`, the public continuum limit along
suitable volumes has the energy and mass gaps at `gapTarget (128·ℓ)`. -/
theorem bridge_of_mirror (hM : MirrorLaw g) {run : Construction g} {B : Maxwell.Reference g}
    (hR : run.Realizes B) (R : MirrorSeedData run.family) :
    ∃ (p : ℕ → ℕ) (hp : StrictMono p) (lattice : WilsonData B run.family)
      (values : PeriodPointTable run.family)
      (_ : ContinuumLimit lattice values (p ∘ (run.refine p hp).indices)
        (run.refine p hp).hierarchy),
      0 < gapTarget (128 * R.ell) ∧
      HasEnergyGapAt (run.refine p hp).hierarchy.theory (gapTarget (128 * R.ell)) ∧
      HasMassGapAt (run.refine p hp).hierarchy.theory (gapTarget (128 * R.ell)) :=
  HB114.bridge_of_realizes hR (seedData_of_mirror (fun N p => hM _ (beta_pos hR.1 N p)) R)

end MirrorDoubling
