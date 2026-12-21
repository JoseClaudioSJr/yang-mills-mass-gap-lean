import YangMillsMassGap.SeedPublic
import HB114Faithful
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# E7-SYL: pre-gain stage before the E8 machine

The external theorem "purity" of the SYLforge one-box paper (papers/one-box.tex, SYLforge,
12/12/2026) is **not** proved here and is **not** an axiom. It enters only as the explicit
hypothesis `SylPurity g` (row `L ≥ 256`) or `SylPurity64 g` (row `L ≥ 64`). Credit: SYLforge.

`SylPurityAt g β` is the SYLforge conclusion already read in the bridge's own defects
`seed0 … seed3` (E8_Machine) of the free energy `Fw g β`: if the four defects at scale `L` are
`≤ 0.058`, then at every scale `S ≥ L` they are `≤ 2·exp(−0.01·S/L)`. Reading `r_S ≤ e^{−0.01 S/L}`
as a bound on the defects uses `seed_i(S) ≤ 2 log(1+r_S) ≤ 2 r_S` (paper, SYL01_COMPATIBILIDADE.md,
steps 1–3).

What is proved here (no `sorry`, no new axiom):
* `seedData_of_relaxed`: a relaxed seed (`δ ≤ 0.058`, `b₀ ≥ 256`) gives an original `SeedData`
  (`δ' = 0.008`, `b₀' = 560 b₀`, `ℓ' = 560 ℓ`) for the same family;
* `seedG_of_relaxed`, `bridge_of_relaxed`: composition with the frozen bridge
  `HB114.bridge_of_SeedG`, which is used unchanged;
* the same for the row `L ≥ 64` (`δ ≤ 0.055`, `b₀ ≥ 64`, factor `190`).

No frozen file is modified: this module only imports `SeedPublic` and `HB114Faithful`.
-/

set_option autoImplicit false

noncomputable section

namespace E7SYL

open YangMills YangMills.Wilson YangMillsMassGap.SeedPublic

/-! ## The external hypothesis (explicit `Prop`, not an axiom) -/

/-- SYL-ONEBOX, row `L ≥ 256`, at coupling `β`, read in the bridge defects. -/
def SylPurityAt (g : GaugeGroup) (β : ℝ) : Prop :=
  ∀ L : ℕ, 256 ≤ L → SeedAt g β L 0.058 →
    ∀ S : ℕ, L ≤ S → SeedAt g β S (2 * Real.exp (-((S : ℝ) / (100 * L))))

/-- SYL-ONEBOX, row `L ≥ 256`, for every positive coupling. -/
def SylPurity (g : GaugeGroup) : Prop := ∀ β : ℝ, 0 < β → SylPurityAt g β

/-- SYL-ONEBOX, row `L ≥ 64` (`a_L ≤ 0.055`, `m = 0.03/L`), at coupling `β`. -/
def SylPurity64At (g : GaugeGroup) (β : ℝ) : Prop :=
  ∀ L : ℕ, 64 ≤ L → SeedAt g β L 0.055 →
    ∀ S : ℕ, L ≤ S → SeedAt g β S (2 * Real.exp (-(3 * (S : ℝ) / (100 * L))))

/-- SYL-ONEBOX, row `L ≥ 64`, for every positive coupling. -/
def SylPurity64 (g : GaugeGroup) : Prop := ∀ β : ℝ, 0 < β → SylPurity64At g β

/-! ## Relaxed seeds -/

variable {g : GaugeGroup}

/-- Relaxed seed, row `L ≥ 256`: as `SeedData`, with `δ ≤ 0.058` and `b₀ ≥ 256`. -/
structure RelaxedSeedData (C : WilsonFamily g) where
  δ : ℝ
  ell : ℝ
  Pi : Set ℕ
  N0 : ℕ → ℕ
  b0 : ℕ → ℕ → ℕ
  δ_pos : 0 < δ
  δ_le : δ ≤ 0.058
  ell_pos : 0 < ell
  infinite : Pi.Infinite
  seed : ∀ p ∈ Pi, ∀ N, N0 p ≤ N →
    256 ≤ b0 N p ∧ SeedAt g (C.beta N p) (b0 N p) δ ∧ C.mesh N * b0 N p ≤ ell

/-- Relaxed seed, row `L ≥ 64`: as `SeedData`, with `δ ≤ 0.055` and `b₀ ≥ 64`. -/
structure RelaxedSeedData64 (C : WilsonFamily g) where
  δ : ℝ
  ell : ℝ
  Pi : Set ℕ
  N0 : ℕ → ℕ
  b0 : ℕ → ℕ → ℕ
  δ_pos : 0 < δ
  δ_le : δ ≤ 0.055
  ell_pos : 0 < ell
  infinite : Pi.Infinite
  seed : ∀ p ∈ Pi, ∀ N, N0 p ≤ N →
    64 ≤ b0 N p ∧ SeedAt g (C.beta N p) (b0 N p) δ ∧ C.mesh N * b0 N p ≤ ell

/-! ## Elementary lemmas -/

theorem seedAt_mono {β : ℝ} {b : ℕ} {δ δ' : ℝ} (h : δ ≤ δ') (hs : SeedAt g β b δ) :
    SeedAt g β b δ' :=
  ⟨hs.1.trans h, hs.2.1.trans h, hs.2.2.1.trans h, hs.2.2.2.trans h⟩

/-- `exp 5.6 ≥ 250`. -/
theorem exp_ge_250 : (250 : ℝ) ≤ Real.exp 5.6 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.6 by norm_num)
  have h5 : (2.7182818283 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h1.le 5
  have he : Real.exp 5.6 = Real.exp 1 ^ 5 * Real.exp 0.6 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [he]
  have hp : (0 : ℝ) ≤ Real.exp 1 ^ 5 := by positivity
  nlinarith

/-- If `x ≥ 5.6` then `2·exp(−x) ≤ 0.008`. -/
theorem two_exp_neg_le {x : ℝ} (hx : 5.6 ≤ x) : 2 * Real.exp (-x) ≤ 0.008 := by
  have h1 : Real.exp (-x) ≤ Real.exp (-5.6) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-5.6) = (Real.exp 5.6)⁻¹ := Real.exp_neg _
  have h3 := exp_ge_250
  have h4 : (Real.exp 5.6)⁻¹ ≤ (250 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
  have : (250 : ℝ)⁻¹ = 0.004 := by norm_num
  linarith

/-- Pre-gain, row `L ≥ 256`: from `≤ 0.058` at `b ≥ 256` to `≤ 0.008` at `560 b`. -/
theorem pregain {β : ℝ} (hS : SylPurityAt g β) {b : ℕ} (hb : 256 ≤ b) {δ : ℝ}
    (hδ : δ ≤ 0.058) (hs : SeedAt g β b δ) : SeedAt g β (560 * b) 0.008 := by
  have hpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h := hS b hb (seedAt_mono hδ hs) (560 * b) (by omega)
  have hx : ((560 * b : ℕ) : ℝ) / (100 * b) = 5.6 := by
    push_cast; field_simp; norm_num
  rw [hx] at h
  exact seedAt_mono (two_exp_neg_le le_rfl) h

/-- Pre-gain, row `L ≥ 64`: from `≤ 0.055` at `b ≥ 64` to `≤ 0.008` at `190 b`. -/
theorem pregain64 {β : ℝ} (hS : SylPurity64At g β) {b : ℕ} (hb : 64 ≤ b) {δ : ℝ}
    (hδ : δ ≤ 0.055) (hs : SeedAt g β b δ) : SeedAt g β (190 * b) 0.008 := by
  have hpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h := hS b hb (seedAt_mono hδ hs) (190 * b) (by omega)
  have hx : 3 * ((190 * b : ℕ) : ℝ) / (100 * b) = 5.7 := by
    push_cast; field_simp; norm_num
  rw [hx] at h
  exact seedAt_mono (two_exp_neg_le (by norm_num)) h

/-! ## Relaxed seed ⇒ original `SeedData` -/

/-- **E7-SYL (row `L ≥ 256`).** Under SYL-ONEBOX at the couplings of the family, a relaxed seed
gives the original seed of the bridge, with `δ' = 0.008`, `b₀' = 560 b₀`, `ℓ' = 560 ℓ`. -/
def seedData_of_relaxed {C : WilsonFamily g} (hS : ∀ N p, SylPurityAt g (C.beta N p))
    (R : RelaxedSeedData C) : SeedData C where
  δ := 0.008
  ell := 560 * R.ell
  Pi := R.Pi
  N0 := R.N0
  b0 := fun N p => 560 * R.b0 N p
  δ_pos := by norm_num
  δ_le := le_rfl
  ell_pos := by have := R.ell_pos; positivity
  infinite := R.infinite
  seed := by
    intro p hp N hN
    obtain ⟨hb, hs, hm⟩ := R.seed p hp N hN
    refine ⟨by omega, pregain (hS N p) hb R.δ_le hs, ?_⟩
    push_cast
    nlinarith

/-- **E7-SYL (row `L ≥ 64`).** Same, with `b₀' = 190 b₀`, `ℓ' = 190 ℓ`. -/
def seedData_of_relaxed64 {C : WilsonFamily g} (hS : ∀ N p, SylPurity64At g (C.beta N p))
    (R : RelaxedSeedData64 C) : SeedData C where
  δ := 0.008
  ell := 190 * R.ell
  Pi := R.Pi
  N0 := R.N0
  b0 := fun N p => 190 * R.b0 N p
  δ_pos := by norm_num
  δ_le := le_rfl
  ell_pos := by have := R.ell_pos; positivity
  infinite := R.infinite
  seed := by
    intro p hp N hN
    obtain ⟨hb, hs, hm⟩ := R.seed p hp N hN
    refine ⟨by omega, pregain64 (hS N p) hb R.δ_le hs, ?_⟩
    push_cast
    nlinarith

/-! ## Interface with the frozen bridge -/

/-- Relaxed `𝐒(G)`, row `L ≥ 256`. -/
def RelaxedSeedG (g : GaugeGroup) : Prop :=
  ∃ (run : Construction g) (B : Maxwell.Reference g), run.Realizes B ∧
    Nonempty (RelaxedSeedData run.family)

/-- Relaxed `𝐒(G)`, row `L ≥ 64`. -/
def RelaxedSeedG64 (g : GaugeGroup) : Prop :=
  ∃ (run : Construction g) (B : Maxwell.Reference g), run.Realizes B ∧
    Nonempty (RelaxedSeedData64 run.family)

theorem seedG_of_relaxed (hS : SylPurity g) (h : RelaxedSeedG g) : SeedG g := by
  obtain ⟨run, B, hR, ⟨R⟩⟩ := h
  exact ⟨run, B, hR, ⟨seedData_of_relaxed (fun N p => hS _ (beta_pos hR.1 N p)) R⟩⟩

theorem seedG_of_relaxed64 (hS : SylPurity64 g) (h : RelaxedSeedG64 g) : SeedG g := by
  obtain ⟨run, B, hR, ⟨R⟩⟩ := h
  exact ⟨run, B, hR, ⟨seedData_of_relaxed64 (fun N p => hS _ (beta_pos hR.1 N p)) R⟩⟩

open MeasureTheory Filter Topology YangMills.Hierarchy MassGapBridge MassGapBridge.Public
  YangMillsMassGap.PublicBridge in
/-- **E7-SYL + frozen bridge (row `L ≥ 256`).** SYL-ONEBOX and a relaxed seed give the public
continuum limit with a positive energy gap and mass gap (`HB114.bridge_of_SeedG`, unchanged). -/
theorem bridge_of_relaxed (hS : SylPurity g) (h : RelaxedSeedG g) :
    ∃ (run : Construction g) (B : Maxwell.Reference g) (_ : run.Realizes B)
      (S : SeedData run.family) (p : ℕ → ℕ) (hp : StrictMono p)
      (lattice : WilsonData B run.family) (values : PeriodPointTable run.family)
      (_ : ContinuumLimit lattice values (p ∘ (run.refine p hp).indices)
        (run.refine p hp).hierarchy),
      0 < MassGapBridge.gapTarget S.ell ∧
      HasEnergyGapAt (run.refine p hp).hierarchy.theory (MassGapBridge.gapTarget S.ell) ∧
      HasMassGapAt (run.refine p hp).hierarchy.theory (MassGapBridge.gapTarget S.ell) :=
  HB114.bridge_of_SeedG (seedG_of_relaxed hS h)

open MeasureTheory Filter Topology YangMills.Hierarchy MassGapBridge MassGapBridge.Public
  YangMillsMassGap.PublicBridge in
/-- **E7-SYL + frozen bridge (row `L ≥ 64`).** -/
theorem bridge_of_relaxed64 (hS : SylPurity64 g) (h : RelaxedSeedG64 g) :
    ∃ (run : Construction g) (B : Maxwell.Reference g) (_ : run.Realizes B)
      (S : SeedData run.family) (p : ℕ → ℕ) (hp : StrictMono p)
      (lattice : WilsonData B run.family) (values : PeriodPointTable run.family)
      (_ : ContinuumLimit lattice values (p ∘ (run.refine p hp).indices)
        (run.refine p hp).hierarchy),
      0 < MassGapBridge.gapTarget S.ell ∧
      HasEnergyGapAt (run.refine p hp).hierarchy.theory (MassGapBridge.gapTarget S.ell) ∧
      HasMassGapAt (run.refine p hp).hierarchy.theory (MassGapBridge.gapTarget S.ell) :=
  HB114.bridge_of_SeedG (seedG_of_relaxed64 hS h)

end E7SYL
