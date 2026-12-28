import SylWilson64

/-!
# Sharper scale factors for the relaxed seed: `204` and `68`

`E7SYL` passes from the relaxed seed (`≤ 0.058` at `b ≥ 256`, or `≤ 0.055` at `b ≥ 64`) to the
original seed (`≤ 0.008`) at scale `560 b` (resp. `190 b`). It reads the purity theorem only through
its stated decay rate `2·exp(−0.01·S/L)`.

This module uses the invariant of the purity proof itself (`Syl.Inv`, `Syl.R64.Inv`): at scale `S`
the defect is at most `φ(exp(−(a·S/L + c + c/S)))`, with `(a, c) = (0.01, 3.4835)` or
`(0.03, 3.479)`. Keeping the constant `c` gives `a·S/L + c ≥ 5.519` as soon as `S ≥ 204 L`
(resp. `S ≥ 68 L`), and `φ(exp(−5.519)) ≤ 0.008`.

* `all_larger204`, `all_larger68`: the seed `≤ 0.008` at every `S ≥ 204 L` (resp. `S ≥ 68 L`).
* `seedData204`, `seedData68`: the original `SeedData`, with `b₀' = 204 b₀`, `ℓ' = 204 ℓ`
  (resp. `68`).
* `seedG204`, `seedG68`: relaxed `𝐒(G)` ⇒ `𝐒(G)`.
* `bridge204`, `bridge68`: composition with the bridge `HB114.bridge_of_realizes` (unchanged), with
  the scale explicit: the gaps hold at `gapTarget (204·ℓ)` (resp. `gapTarget (68·ℓ)`).

Nothing here proves an instance of the seed. No existing module is modified; `E7SYL` and
`SylWilson.bridge_of_relaxed_proved` keep the factors `560` and `190`.

Credit: SYLforge (`papers/one-box.tex`, commit 6235f22) for the purity theorem and the invariant
of its proof, which this module uses.
-/

set_option autoImplicit false

noncomputable section

namespace PuritySharp

open YangMills YangMills.Wilson YangMillsMassGap YangMillsMassGap.SeedPublic
  YangMillsMassGap.PublicBridge SylWilson

private theorem exp_lower : (249.2 : ℝ) ≤ Real.exp 5.519 := by
  have ha := Real.exp_one_gt_d9
  have hb := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.519) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  have he : Real.exp 5.519 = Real.exp 1 ^ 5 * Real.exp 0.519 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [he]
  calc
    (249.2 : ℝ) ≤ 2.7182818283 ^ 5 * 1.6795 := by norm_num
    _ ≤ Real.exp 1 ^ 5 * Real.exp 0.519 := by
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) ha.le 5)
        (by linarith) (by norm_num) (by positivity)

private theorem threshold {x : ℝ} (hx : 5.519 ≤ x) :
    Syl.phi (Real.exp (-x)) ≤ 0.008 := by
  have he := exp_lower.trans (Real.exp_le_exp.mpr hx)
  have hr : Real.exp (-x) ≤ (249.2 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) he
  refine (Syl.phi_mono (Real.exp_pos _).le hr (by norm_num)).trans ?_
  let r : ℝ := (249.2 : ℝ)⁻¹
  have hlog : Syl.phi r = Real.log ((1+r)^2 / (1+r^2)) := by
    have h1 : (1 + r)^2 ≠ 0 := by unfold r; norm_num
    have h2 : 1 + r^2 ≠ 0 := by unfold r; norm_num
    rw [Real.log_div h1 h2, Real.log_pow]
    unfold Syl.phi
    norm_num
  change Syl.phi r ≤ _
  rw [hlog]
  apply (Real.log_le_iff_le_exp (by unfold r; norm_num)).2
  have hq := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.008) 3
  apply le_trans _ hq
  unfold r
  norm_num [Finset.sum_range_succ, Nat.factorial]

variable {g : GaugeGroup}

theorem all_larger204 {β : ℝ} (hβ : 0 < β) {L S : ℕ} (hL : 256 ≤ L)
    (hs : SeedAt g β L 0.058) (hS : 204 * L ≤ S) : SeedAt g β S 0.008 := by
  have hZ := symSpec (toUGroup g) hβ.le
  have h0 := hs.1
  rw [seed0_eq] at h0
  have hi : ∀ n : ℕ, L ≤ n → Syl.Inv (Zw (toUGroup g) β) L n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact Syl.inv_base hZ hL h0
    | succ n hn ih => exact Syl.inv_step hZ (by omega) hn (by omega) ih
  have h := hi S (by omega) (2*S) (2*S) (2*S)
    (by omega) le_rfl (by omega) le_rfl (by omega) le_rfl
  have hLp : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hSL : (204 : ℝ) * L ≤ S := by exact_mod_cast hS
  have harg : 5.519 ≤ (0.01 / (L : ℝ)) * S + Syl.cc + Syl.cc / S := by
    have ht : (0.01 : ℝ) * 204 ≤ (0.01 / (L : ℝ)) * S := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLp]
      linarith
    have hc : 0 ≤ Syl.cc / (S : ℝ) := div_nonneg Syl.cc_pos.le (by positivity)
    unfold Syl.cc at hc ⊢
    linarith
  have hp : Syl.A4 (Zw (toUGroup g) β) S (2*S) (2*S) (2*S) ≤ 0.008 :=
    h.trans (threshold harg)
  have e0 := seed0_eq (toUGroup g) β S
  refine ⟨?_, ?_, ?_, ?_⟩
  · show E8.seed0 (Fw g β) S ≤ _
    rw [e0]; exact hp
  · show E8.seed1 (Fw g β) S ≤ _
    rw [seed1_eq _ hβ.le, e0]; exact hp
  · show E8.seed2 (Fw g β) S ≤ _
    rw [seed2_eq _ hβ.le, e0]; exact hp
  · show E8.seed3 (Fw g β) S ≤ _
    rw [seed3_eq _ hβ.le, e0]; exact hp

def seedData204 {C : WilsonFamily g} (hβ : ∀ N p, 0 < C.beta N p)
    (R : E7SYL.RelaxedSeedData C) : SeedData C where
  δ := 0.008
  ell := 204 * R.ell
  Pi := R.Pi
  N0 := R.N0
  b0 := fun N p => 204 * R.b0 N p
  δ_pos := by norm_num
  δ_le := le_rfl
  ell_pos := by have := R.ell_pos; positivity
  infinite := R.infinite
  seed := by
    intro p hp N hN
    obtain ⟨hb, hs, hm⟩ := R.seed p hp N hN
    refine ⟨by omega, all_larger204 (hβ N p) hb (E7SYL.seedAt_mono R.δ_le hs) le_rfl, ?_⟩
    push_cast
    nlinarith

theorem seedG204 (h : E7SYL.RelaxedSeedG g) : SeedG g := by
  obtain ⟨run, B, hR, ⟨R⟩⟩ := h
  exact ⟨run, B, hR, ⟨seedData204 (fun N p => beta_pos hR.1 N p) R⟩⟩

theorem all_larger68 {β : ℝ} (hβ : 0 < β) {L S : ℕ} (hL : 64 ≤ L)
    (hs : SeedAt g β L 0.055) (hS : 68 * L ≤ S) : SeedAt g β S 0.008 := by
  have hZ := symSpec (toUGroup g) hβ.le
  have h0 := hs.1
  rw [seed0_eq] at h0
  have hi : ∀ n : ℕ, L ≤ n → Syl.R64.Inv (Zw (toUGroup g) β) L n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact Syl.R64.inv_base hZ hL h0
    | succ n hn ih => exact Syl.R64.inv_step hZ (by omega) hn (by omega) ih
  have h := hi S (by omega) (2*S) (2*S) (2*S)
    (by omega) le_rfl (by omega) le_rfl (by omega) le_rfl
  have hLp : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hSL : (68 : ℝ) * L ≤ S := by exact_mod_cast hS
  have harg : 5.519 ≤ (0.03 / (L : ℝ)) * S + Syl.R64.cc + Syl.R64.cc / S := by
    have ht : (0.03 : ℝ) * 68 ≤ (0.03 / (L : ℝ)) * S := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLp]
      linarith
    have hc : 0 ≤ Syl.R64.cc / (S : ℝ) := div_nonneg Syl.R64.cc_pos.le (by positivity)
    unfold Syl.R64.cc at hc ⊢
    linarith
  have hp : Syl.A4 (Zw (toUGroup g) β) S (2*S) (2*S) (2*S) ≤ 0.008 :=
    h.trans (threshold harg)
  have e0 := seed0_eq (toUGroup g) β S
  refine ⟨?_, ?_, ?_, ?_⟩
  · show E8.seed0 (Fw g β) S ≤ _
    rw [e0]; exact hp
  · show E8.seed1 (Fw g β) S ≤ _
    rw [seed1_eq _ hβ.le, e0]; exact hp
  · show E8.seed2 (Fw g β) S ≤ _
    rw [seed2_eq _ hβ.le, e0]; exact hp
  · show E8.seed3 (Fw g β) S ≤ _
    rw [seed3_eq _ hβ.le, e0]; exact hp

def seedData68 {C : WilsonFamily g} (hβ : ∀ N p, 0 < C.beta N p)
    (R : E7SYL.RelaxedSeedData64 C) : SeedData C where
  δ := 0.008
  ell := 68 * R.ell
  Pi := R.Pi
  N0 := R.N0
  b0 := fun N p => 68 * R.b0 N p
  δ_pos := by norm_num
  δ_le := le_rfl
  ell_pos := by have := R.ell_pos; positivity
  infinite := R.infinite
  seed := by
    intro p hp N hN
    obtain ⟨hb, hs, hm⟩ := R.seed p hp N hN
    refine ⟨by omega, all_larger68 (hβ N p) hb (E7SYL.seedAt_mono R.δ_le hs) le_rfl, ?_⟩
    push_cast
    nlinarith

theorem seedG68 (h : E7SYL.RelaxedSeedG64 g) : SeedG g := by
  obtain ⟨run, B, hR, ⟨R⟩⟩ := h
  exact ⟨run, B, hR, ⟨seedData68 (fun N p => beta_pos hR.1 N p) R⟩⟩

/-! ## Composition with the bridge, with the scale explicit -/

@[simp] theorem seedData204_ell {C : WilsonFamily g} (hβ : ∀ N p, 0 < C.beta N p)
    (R : E7SYL.RelaxedSeedData C) : (seedData204 hβ R).ell = 204 * R.ell := rfl

@[simp] theorem seedData68_ell {C : WilsonFamily g} (hβ : ∀ N p, 0 < C.beta N p)
    (R : E7SYL.RelaxedSeedData64 C) : (seedData68 hβ R).ell = 68 * R.ell := rfl

open MeasureTheory Filter Topology YangMills.Hierarchy MassGapBridge MassGapBridge.Public in
/-- **Relaxed seed (`δ ≤ 0.058`, `b₀ ≥ 256`) + bridge, scale `204·ℓ`.** For a realized construction
with relaxed seed data at physical scale `ℓ`, the public continuum limit along suitable volumes has
the energy and mass gaps at `gapTarget (204·ℓ)`. -/
theorem bridge204 {run : Construction g} {B : Maxwell.Reference g} (hR : run.Realizes B)
    (R : E7SYL.RelaxedSeedData run.family) :
    ∃ (p : ℕ → ℕ) (hp : StrictMono p) (lattice : WilsonData B run.family)
      (values : PeriodPointTable run.family)
      (_ : ContinuumLimit lattice values (p ∘ (run.refine p hp).indices)
        (run.refine p hp).hierarchy),
      0 < gapTarget (204 * R.ell) ∧
      HasEnergyGapAt (run.refine p hp).hierarchy.theory (gapTarget (204 * R.ell)) ∧
      HasMassGapAt (run.refine p hp).hierarchy.theory (gapTarget (204 * R.ell)) :=
  HB114.bridge_of_realizes hR (seedData204 (fun N p => beta_pos hR.1 N p) R)

open MeasureTheory Filter Topology YangMills.Hierarchy MassGapBridge MassGapBridge.Public in
/-- **Relaxed seed (`δ ≤ 0.055`, `b₀ ≥ 64`) + bridge, scale `68·ℓ`.** -/
theorem bridge68 {run : Construction g} {B : Maxwell.Reference g} (hR : run.Realizes B)
    (R : E7SYL.RelaxedSeedData64 run.family) :
    ∃ (p : ℕ → ℕ) (hp : StrictMono p) (lattice : WilsonData B run.family)
      (values : PeriodPointTable run.family)
      (_ : ContinuumLimit lattice values (p ∘ (run.refine p hp).indices)
        (run.refine p hp).hierarchy),
      0 < gapTarget (68 * R.ell) ∧
      HasEnergyGapAt (run.refine p hp).hierarchy.theory (gapTarget (68 * R.ell)) ∧
      HasMassGapAt (run.refine p hp).hierarchy.theory (gapTarget (68 * R.ell)) :=
  HB114.bridge_of_realizes hR (seedData68 (fun N p => beta_pos hR.1 N p) R)

end PuritySharp
