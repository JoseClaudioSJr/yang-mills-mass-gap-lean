import SEM13BPressure
import DobTrajectory

/-!
# Checks on the pressure target `SEM13B.PressureG`

Consistency checks on the target of `SEM13BPressure`, and what the public contract gives about the
couplings of a realized construction. Written during a check of that module on 2026-12-27.

* `paper_iff`: an independent transcription of the target (`PaperTarget`) is equivalent to
  `PressureG`.
* `drop256`: the clause `256 ≤ K d_N` of the target is redundant.
* `pressure_iff_seedAt_gen`: `L⁴ (P_R − P_C) ≤ δ/16 ↔ SeedAt g β L δ`, for every `δ`.
* `pressure_decay`: if the target bound holds at `(β, L)`, `L ≥ 256`, then
  `S⁴ (P_R − P_C)(S) ≤ exp(−S/(100 L)) / 8` for every `S ≥ L`. So the threshold `0.003625` is not
  sharp: it gives `0.0005` at every `S ≥ 560 L`.
* `pressure_dob`: the pointwise bound holds for `0 ≤ β ≤ 1/100`, `L = 512` (off the trajectory).
* `beta_le_log`, `beta_ge_log`, `beta_window`: on a realized construction,
  `(2 c₁ − ε) log d_N ≤ β_{N,p} ≤ (2 c₁ + ε) log (K d_N)` for all large `N`, uniformly in the period
  and in `K`, with `c₁ = wilsonOneLoop B`. Only the ratio `β / log d_N` is controlled by the
  contract; the next term of `β_{N,p}` has no exported bound.
* `pressure_of_limsup`: a sufficient criterion with a strict `limsup`.

Nothing here proves that `PressureG` holds.

Credit: SYLforge (`papers/one-box.tex`, commit 6235f22) for the purity theorem
(`SylWilson.sylPurityAt`), which `pressure_decay` uses.
-/

set_option autoImplicit false

noncomputable section

namespace SEM13B

open YangMills YangMills.Wilson YangMillsMassGap YangMillsMassGap.SeedPublic
  YangMillsMassGap.PublicBridge Filter

variable {g : GaugeGroup}

/-- Per-site pressure of the short torus `L × (2L)³`. -/
def PR (g : GaugeGroup) (β : ℝ) (L : ℕ) : ℝ :=
  Real.log (R5.ZqG (toUGroup g) β ![L, 2 * L, 2 * L, 2 * L]) / (8 * (L : ℝ) ^ 4)

/-- Per-site pressure of the doubled torus `(2L)⁴`. -/
def PC (g : GaugeGroup) (β : ℝ) (L : ℕ) : ℝ :=
  Real.log (R5.ZqG (toUGroup g) β ![2 * L, 2 * L, 2 * L, 2 * L]) / (16 * (L : ℝ) ^ 4)

/-- `pressureDiff` written with the logarithms of the partition function. -/
theorem pressureDiff_log (g : GaugeGroup) (β : ℝ) (L : ℕ) :
    pressureDiff g β L = PR g β L - PC g β L := rfl

/-- The pressure form of the seed for an arbitrary threshold `δ`. -/
theorem pressure_iff_seedAt_gen {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 0 < L) (δ : ℝ) :
    (L : ℝ) ^ 4 * pressureDiff g β L ≤ δ / 16 ↔ SeedAt g β L δ := by
  have he := pressure_identity g β hL
  constructor
  · intro h
    have h0 : E8.seed0 (Fw g β) L ≤ δ := by rw [← he]; linarith
    refine ⟨h0, ?_, ?_, ?_⟩
    · rw [SylWilson.seed1_eq (toUGroup g) hβ L]; exact h0
    · rw [SylWilson.seed2_eq (toUGroup g) hβ L]; exact h0
    · rw [SylWilson.seed3_eq (toUGroup g) hβ L]; exact h0
  · intro h
    have h0 : E8.seed0 (Fw g β) L ≤ δ := h.1
    rw [← he] at h0; linarith

/-- The form `L⁴ (P_R − P_C) ≤ 0.003625` and the form used in `PressureG`, at one point. -/
theorem paper_form (g : GaugeGroup) (β : ℝ) {L : ℕ} (hL : 0 < L) :
    (L : ℝ) ^ 4 * (PR g β L - PC g β L) ≤ 0.003625 ↔
      pressureDiff g β L ≤ 0.003625 / (L : ℝ) ^ 4 := by
  have hd : 0 < (L : ℝ) ^ 4 := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  rw [le_div_iff₀ hd, pressureDiff_log, mul_comm]

/-- The pressure target written out independently of `PressureG`: the cutoff threshold `N₀` is
existential for each period, the bound is `L⁴ (P_R − P_C) ≤ 0.003625`, and the pressures are
written with `log Z`. -/
def PaperTarget (g : GaugeGroup) : Prop :=
  ∃ (run : Construction g) (B : Maxwell.Reference g), run.Realizes B ∧
    ∃ K : ℕ, 0 < K ∧ ∃ P : Set ℕ, P.Infinite ∧ ∀ p ∈ P, ∃ N0 : ℕ, ∀ N, N0 ≤ N →
      256 ≤ K * (run.family.denominator N).val ∧
      ((K * (run.family.denominator N).val : ℕ) : ℝ) ^ 4 *
        (PR g (run.family.beta N p) (K * (run.family.denominator N).val) -
          PC g (run.family.beta N p) (K * (run.family.denominator N).val)) ≤ 0.003625

/-- The independent transcription and `PressureG` are the same statement. -/
theorem paper_iff : PaperTarget g ↔ PressureG g := by
  constructor
  · rintro ⟨run, B, hr, K, hK, P, hP, h⟩
    choose! N0 hN0 using h
    refine ⟨run, B, hr, K, P, N0, hK, hP, ?_⟩
    intro p hp N hN
    have h := hN0 p hp N hN
    have hL := lt_of_lt_of_le (by decide : 0 < (256 : ℕ)) h.1
    exact ⟨h.1, (paper_form g _ hL).mp h.2⟩
  · rintro ⟨run, B, hr, K, P, start, hK, hP, hs⟩
    refine ⟨run, B, hr, K, hK, P, hP, fun p hp => ⟨start p, fun N hN => ?_⟩⟩
    have h := hs p hp N hN
    have hL := lt_of_lt_of_le (by decide : 0 < (256 : ℕ)) h.1
    exact ⟨h.1, (paper_form g _ hL).mpr h.2⟩

theorem succ_le_denominator (C : WilsonFamily g) (N : ℕ) : N + 1 ≤ (C.denominator N).val := by
  induction N with
  | zero => exact (C.denominator 0).pos
  | succ n ih =>
    have hs : (C.denominator n).val < (C.denominator (n + 1)).val :=
      C.denominatorStrict (Nat.lt_succ_self n)
    omega

/-- The pressure target without the minimum-size clause `256 ≤ K d_N`. -/
def PressureG' (g : GaugeGroup) : Prop :=
  ∃ (run : Construction g) (B : Maxwell.Reference g), run.Realizes B ∧
    ∃ (K : ℕ) (P : Set ℕ) (start : ℕ → ℕ), 0 < K ∧ P.Infinite ∧
      ∀ p ∈ P, ∀ N, start p ≤ N →
        pressureDiff g (run.family.beta N p) (K * (run.family.denominator N).val) ≤
          0.003625 / ((K * (run.family.denominator N).val : ℕ) : ℝ) ^ 4

/-- The clause `256 ≤ K d_N` is redundant: the denominators are strictly increasing, so it holds
for all large cutoffs. -/
theorem drop256 : PressureG' g ↔ PressureG g := by
  constructor
  · rintro ⟨run, B, hr, K, P, start, hK, hP, hs⟩
    refine ⟨run, B, hr, K, P, fun p => max (start p) 256, hK, hP, ?_⟩
    intro p hp N hN
    have h1 : start p ≤ N := le_trans (le_max_left _ _) hN
    have h2 : 256 ≤ N := le_trans (le_max_right _ _) hN
    have h3 := succ_le_denominator run.family N
    have h4 : (run.family.denominator N).val ≤ K * (run.family.denominator N).val :=
      Nat.le_mul_of_pos_left _ hK
    exact ⟨by omega, hs p hp N h1⟩
  · rintro ⟨run, B, hr, K, P, start, hK, hP, hs⟩
    exact ⟨run, B, hr, K, P, start, hK, hP, fun p hp N hN => (hs p hp N hN).2⟩

/-- **Necessary consequence of the target.** If the pressure bound holds at `(β, L)` with
`L ≥ 256`, then by the purity theorem `S⁴ (P_R − P_C)(S) ≤ exp(−S/(100 L)) / 8` for every
`S ≥ L`. -/
theorem pressure_decay {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 256 ≤ L)
    (h : (L : ℝ) ^ 4 * pressureDiff g β L ≤ 0.003625) (S : ℕ) (hS : L ≤ S) :
    (S : ℝ) ^ 4 * pressureDiff g β S ≤ Real.exp (-((S : ℝ) / (100 * L))) / 8 := by
  have hs : SeedAt g β L 0.058 :=
    (pressure_iff_seedAt_gen hβ.le (by omega) 0.058).mp (by norm_num; linarith)
  have h2 := SylWilson.sylPurityAt g hβ L hL hs S hS
  have h3 := (pressure_iff_seedAt_gen hβ.le (by omega : 0 < S) _).mpr h2
  linarith

/-- The pointwise pressure bound holds at very strong coupling (`0 ≤ β ≤ 1/100`, `L = 512`), by
`Dob`. This is not on the continuum trajectory (`Dob.Trajectory.beta_unbounded`). -/
theorem pressure_dob (g : GaugeGroup) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 100) :
    ((512 : ℕ) : ℝ) ^ 4 * pressureDiff g β 512 ≤ 0.0005 := by
  have h := (pressure_iff_seedAt_gen hβ (by decide : 0 < 512) 0.008).mpr
    (Dob.Trajectory.dob_seedAt g hβ hβ1)
  linarith

/-- Upper bound for the couplings of a realized construction, uniform in the period `p` and in
`K`: `β_{N,p} ≤ (2 c₁ + ε) log (K d_N)` for all large `N`, with `c₁ = wilsonOneLoop B`. -/
theorem beta_le_log {run : Construction g} {B : Maxwell.Reference g} (h : run.Realizes B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → ∀ p, ∀ K : ℕ, 0 < K →
      run.family.beta N p ≤ (2 * wilsonOneLoop B + ε) *
        Real.log ((K * (run.family.denominator N).val : ℕ) : ℝ) := by
  obtain ⟨hT, lattice, values, -, -⟩ := h
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (lattice.running ε hε)
  have hc : 0 < wilsonOneLoop B := lattice.positive
  refine ⟨max N1 1, fun N hN p K hK => ?_⟩
  have hd2 : 2 ≤ (run.family.denominator N).val := by
    have := succ_le_denominator run.family N
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    omega
  have hdR : (2 : ℝ) ≤ ((run.family.denominator N).val : ℝ) := by exact_mod_cast hd2
  have hlogpos : 0 < Real.log ((run.family.denominator N).val : ℝ) := Real.log_pos (by linarith)
  have hb := hN1 N (le_trans (le_max_left _ _) hN) p
  have hm : (run.family.mesh N)⁻¹ = ((run.family.denominator N).val : ℝ) := by
    unfold WilsonFamily.mesh; rw [inv_inv]
  rw [hm] at hb
  have h1 : run.family.beta N p / Real.log ((run.family.denominator N).val : ℝ) <
      2 * wilsonOneLoop B + ε := by linarith [(abs_lt.1 hb).2]
  have h2 := (div_lt_iff₀ hlogpos).1 h1
  have hKd : ((run.family.denominator N).val : ℝ) ≤
      ((K * (run.family.denominator N).val : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left _ hK
  have hmono := Real.log_le_log (by linarith : (0 : ℝ) < ((run.family.denominator N).val : ℝ)) hKd
  have hcoef : 0 ≤ 2 * wilsonOneLoop B + ε := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hmono hcoef]

/-- Lower bound for the couplings of a realized construction, uniform in the period `p`:
`(2 c₁ − ε) log d_N ≤ β_{N,p}` for all large `N`. -/
theorem beta_ge_log {run : Construction g} {B : Maxwell.Reference g} (h : run.Realizes B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → ∀ p,
      (2 * wilsonOneLoop B - ε) * Real.log ((run.family.denominator N).val : ℝ) ≤
        run.family.beta N p := by
  obtain ⟨hT, lattice, values, -, -⟩ := h
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (lattice.running ε hε)
  refine ⟨max N1 1, fun N hN p => ?_⟩
  have hd2 : 2 ≤ (run.family.denominator N).val := by
    have := succ_le_denominator run.family N
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    omega
  have hdR : (2 : ℝ) ≤ ((run.family.denominator N).val : ℝ) := by exact_mod_cast hd2
  have hlogpos : 0 < Real.log ((run.family.denominator N).val : ℝ) := Real.log_pos (by linarith)
  have hb := hN1 N (le_trans (le_max_left _ _) hN) p
  have hm : (run.family.mesh N)⁻¹ = ((run.family.denominator N).val : ℝ) := by
    unfold WilsonFamily.mesh; rw [inv_inv]
  rw [hm] at hb
  have h1 : 2 * wilsonOneLoop B - ε <
      run.family.beta N p / Real.log ((run.family.denominator N).val : ℝ) := by
    linarith [(abs_lt.1 hb).1]
  exact ((lt_div_iff₀ hlogpos).1 h1).le

/-- If `2 c₁ < 0.4`, then `0 < β_{N,p} ≤ 0.4 log (K d_N)` for all large `N`, every period and every
`K ≥ 1`. -/
theorem beta_window {run : Construction g} {B : Maxwell.Reference g} (h : run.Realizes B)
    (hc : 2 * wilsonOneLoop B < 0.4) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → ∀ p, ∀ K : ℕ, 0 < K →
      0 < run.family.beta N p ∧
      run.family.beta N p ≤ 0.4 * Real.log ((K * (run.family.denominator N).val : ℕ) : ℝ) := by
  obtain ⟨N0, hN0⟩ := beta_le_log h (ε := 0.4 - 2 * wilsonOneLoop B) (by linarith)
  refine ⟨N0, fun N hN p K hK => ⟨beta_pos h.1 N p, ?_⟩⟩
  have := hN0 N hN p K hK
  have e : 2 * wilsonOneLoop B + (0.4 - 2 * wilsonOneLoop B) = 0.4 := by ring
  rwa [e] at this

/-- A sufficient criterion with a strict `limsup`, for one `K`. The hypothesis `hb` (boundedness
from above) is needed: the real-valued `limsup` of Mathlib is a junk value for a sequence that is
not bounded above. -/
theorem pressure_of_limsup {run : Construction g} {B : Maxwell.Reference g} (hr : run.Realizes B)
    {K : ℕ} (hK : 0 < K) {P : Set ℕ} (hP : P.Infinite)
    (hb : ∀ p ∈ P, IsBoundedUnder (· ≤ ·) atTop fun N : ℕ =>
      ((K * (run.family.denominator N).val : ℕ) : ℝ) ^ 4 *
        pressureDiff g (run.family.beta N p) (K * (run.family.denominator N).val))
    (hl : ∀ p ∈ P, limsup (fun N : ℕ =>
      ((K * (run.family.denominator N).val : ℕ) : ℝ) ^ 4 *
        pressureDiff g (run.family.beta N p) (K * (run.family.denominator N).val)) atTop
          < 0.003625) :
    PressureG g := by
  have hev : ∀ p ∈ P, ∃ N0 : ℕ, ∀ N, N0 ≤ N →
      ((K * (run.family.denominator N).val : ℕ) : ℝ) ^ 4 *
        pressureDiff g (run.family.beta N p) (K * (run.family.denominator N).val)
          < 0.003625 := fun p hp =>
    eventually_atTop.1 (eventually_lt_of_limsup_lt (hl p hp) (hb p hp))
  choose! N0 hN0 using hev
  refine drop256.mp ⟨run, B, hr, K, P, N0, hK, hP, fun p hp N hN => ?_⟩
  have hLpos : 0 < K * (run.family.denominator N).val :=
    Nat.mul_pos hK (run.family.denominator N).pos
  have hd : 0 < ((K * (run.family.denominator N).val : ℕ) : ℝ) ^ 4 := by
    have : (0 : ℝ) < ((K * (run.family.denominator N).val : ℕ) : ℝ) := by exact_mod_cast hLpos
    positivity
  rw [le_div_iff₀ hd, mul_comm]
  exact (hN0 p hp N hN).le

end SEM13B
