import SylWilson

/-!
# The relaxed seed at a fixed physical box, in pressure form

Row `L ≥ 256` (`δ ≤ 0.058`) of the relaxed seed, restated with one lattice length `L = K · d_N` for a
single integer `K ≥ 1` chosen before the period and the cutoff, where `d_N` is the denominator of
the mesh (`a_N = 1/d_N`), so that `a_N L = K`.

* `fixed_iff_relaxed`: `FixedG g ↔ E7SYL.RelaxedSeedG g`. From the fixed box to the relaxed seed
  take `ℓ = K`. Conversely take any integer `K > 560 ℓ`; then `K d_N ≥ 560 b` and the purity theorem
  (`SylWilson.sylPurity`) gives the defects `≤ 2·exp(−5.6) < 0.008` at `K d_N`.
* `pressure_identity`: with the per-site pressures `P_R = F(L,2L,2L,2L)/(8L⁴)` and
  `P_C = F(2L,2L,2L,2L)/(16L⁴)`, the rectangular defect is `16 L⁴ (P_R − P_C)`.
* `pressure_iff_relaxed`: `PressureG g ↔ E7SYL.RelaxedSeedG g`, where `PressureG` asks for
  `P_R − P_C ≤ 0.003625 / L⁴` (`0.003625 = 0.058/16`) at `L = K d_N ≥ 256`, for all periods in an
  infinite set and all large cutoffs.
* `bridge_of_pressure`: composition with `SylWilson.bridge_of_relaxed_proved`.

These are equivalent forms of the open hypothesis. Nothing here proves that `PressureG`, `FixedG`
or the relaxed seed holds.

Credit: SYLforge (`papers/one-box.tex`, commit 6235f22) for the purity theorem
(`SylWilson.sylPurity`), which `fixed_iff_relaxed` uses.
-/

set_option autoImplicit false
noncomputable section

namespace SEM13B

open YangMills YangMills.Wilson YangMillsMassGap.SeedPublic

variable {g : GaugeGroup}

/-- K is fixed before the period and cutoff. Its lattice length is K times
the denominator. The minimum size is part of the eventual condition. -/
structure FixedData (C : WilsonFamily g) where
  K : ℕ
  Kpos : 0 < K
  Pi : Set ℕ
  infinite : Pi.Infinite
  N0 : ℕ → ℕ
  seed : ∀ p ∈ Pi, ∀ N, N0 p ≤ N →
    256 ≤ K * (C.denominator N).val ∧
    SeedAt g (C.beta N p) (K * (C.denominator N).val) 0.058

theorem mesh_scale (C : WilsonFamily g) (N K : ℕ) :
    C.mesh N * ((K * (C.denominator N).val : ℕ) : ℝ) = (K : ℝ) := by
  have hd : (0 : ℝ) < ((C.denominator N).val : ℝ) := by
    exact_mod_cast (C.denominator N).pos
  unfold WilsonFamily.mesh
  rw [Nat.cast_mul]
  field_simp

/-- Same proof as E7SYL.pregain, with an arbitrary integer S ≥ 560 b. -/
theorem all_larger {β : ℝ} (hβ : 0 < β) {b S : ℕ} (hb : 256 ≤ b)
    (hs : SeedAt g β b 0.058) (hS : 560 * b ≤ S) :
    SeedAt g β S 0.008 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h₁ : (560 : ℝ) * b ≤ (S : ℝ) := by exact_mod_cast hS
  have h₂ : (5.6 : ℝ) ≤ (S : ℝ) / (100 * b) := by
    apply (le_div_iff₀ (show (0 : ℝ) < 100 * b by positivity)).2
    linarith
  have h := SylWilson.sylPurity g β hβ b hb hs S (by omega)
  exact E7SYL.seedAt_mono (E7SYL.two_exp_neg_le h₂) h

def toRelaxed {C : WilsonFamily g} (F : FixedData C) :
    E7SYL.RelaxedSeedData C where
  δ := 0.058
  ell := F.K
  Pi := F.Pi
  N0 := F.N0
  b0 := fun N _ => F.K * (C.denominator N).val
  δ_pos := by norm_num
  δ_le := le_rfl
  ell_pos := by exact_mod_cast F.Kpos
  infinite := F.infinite
  seed := by
    intro p hp N hN
    obtain ⟨hb, hs⟩ := F.seed p hp N hN
    exact ⟨hb, hs, (mesh_scale C N F.K).le⟩

/-- The construction, period set and cutoff thresholds are preserved. -/
theorem fixed_of_relaxed {C : WilsonFamily g} (hβ : ∀ N p, 0 < C.beta N p)
    (R : E7SYL.RelaxedSeedData C) : Nonempty (FixedData C) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (560 * R.ell)
  have hKreal : (0 : ℝ) < K := lt_trans
    (mul_pos (by norm_num : (0 : ℝ) < 560) R.ell_pos) hK
  have hKpos : 0 < K := by exact_mod_cast hKreal
  refine ⟨⟨K, hKpos, R.Pi, R.infinite, R.N0, ?_⟩⟩
  intro p hp N hN
  obtain ⟨hb, hs, hm⟩ := R.seed p hp N hN
  have hd : (0 : ℝ) < ((C.denominator N).val : ℝ) := by
    exact_mod_cast (C.denominator N).pos
  have hdiv : (R.b0 N p : ℝ) / ((C.denominator N).val : ℝ) ≤ R.ell := by
    rw [div_eq_mul_inv, mul_comm]
    exact hm
  have hmul := (div_le_iff₀ hd).mp hdiv
  have hsize : 560 * R.b0 N p ≤ K * (C.denominator N).val := by
    have hu := mul_le_mul_of_nonneg_right hK.le hd.le
    have hr : (560 : ℝ) * R.b0 N p ≤ (K : ℝ) * (C.denominator N).val := by
      calc
        _ ≤ 560 * (R.ell * ((C.denominator N).val : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = 560 * R.ell * ((C.denominator N).val : ℝ) := (mul_assoc _ _ _).symm
        _ ≤ _ := hu
    exact_mod_cast hr
  have h058 : SeedAt g (C.beta N p) (R.b0 N p) 0.058 :=
    E7SYL.seedAt_mono R.δ_le hs
  exact ⟨by omega, E7SYL.seedAt_mono (by norm_num : (0.008 : ℝ) ≤ 0.058)
    (all_larger (hβ N p) hb h058 hsize)⟩

def FixedG (g : GaugeGroup) : Prop :=
  ∃ (run : Construction g) (B : Maxwell.Reference g), run.Realizes B ∧
    Nonempty (FixedData run.family)

theorem fixed_iff_relaxed : FixedG g ↔ E7SYL.RelaxedSeedG g := by
  constructor
  · rintro ⟨run, B, hR, ⟨F⟩⟩
    exact ⟨run, B, hR, ⟨toRelaxed F⟩⟩
  · rintro ⟨run, B, hR, ⟨R⟩⟩
    exact ⟨run, B, hR, fixed_of_relaxed (fun N p => beta_pos hR.1 N p) R⟩

open YangMillsMassGap YangMillsMassGap.PublicBridge

/-- Per-site pressure on the short torus minus that on the doubled torus. -/
def pressureDiff (g : GaugeGroup) (β : ℝ) (L : ℕ) : ℝ :=
  Fw g β L (2*L) (2*L) (2*L) / (8 * (L : ℝ)^4) -
  Fw g β (2*L) (2*L) (2*L) (2*L) / (16 * (L : ℝ)^4)

theorem pressure_identity (g : GaugeGroup) (β : ℝ) {L : ℕ} (hL : 0 < L) :
    pressureDiff g β L * (16 * (L : ℝ)^4) = E8.seed0 (Fw g β) L := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  unfold pressureDiff E8.seed0
  field_simp
  ring

theorem pressure_iff_seedAt {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 0 < L) :
    pressureDiff g β L ≤ 0.003625 / (L : ℝ)^4 ↔ SeedAt g β L 0.058 := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  have hd : 0 < (L : ℝ)^4 := by positivity
  have he := pressure_identity g β hL
  rw [le_div_iff₀ hd]
  constructor
  · intro h
    have h0 : E8.seed0 (Fw g β) L ≤ 0.058 := by
      rw [← he, mul_left_comm (pressureDiff g β L) 16]
      linarith only [h]
    refine ⟨h0, ?_, ?_, ?_⟩
    · rw [SylWilson.seed1_eq (toUGroup g) hβ L]; exact h0
    · rw [SylWilson.seed2_eq (toUGroup g) hβ L]; exact h0
    · rw [SylWilson.seed3_eq (toUGroup g) hβ L]; exact h0
  · intro h
    have h0 : E8.seed0 (Fw g β) L ≤ 0.058 := h.1
    rw [← he, mul_left_comm (pressureDiff g β L) 16] at h0
    linarith only [h0]

/-- Open pressure target. The same K works for all selected periods. -/
def PressureG (g : GaugeGroup) : Prop :=
  ∃ (run : Construction g) (B : Maxwell.Reference g), run.Realizes B ∧
    ∃ (K : ℕ) (P : Set ℕ) (start : ℕ → ℕ), 0 < K ∧ P.Infinite ∧
      ∀ p ∈ P, ∀ N, start p ≤ N →
        let L := K * (run.family.denominator N).val
        256 ≤ L ∧ pressureDiff g (run.family.beta N p) L ≤ 0.003625 / (L : ℝ)^4

theorem pressure_iff_fixed : PressureG g ↔ FixedG g := by
  constructor
  · rintro ⟨run, B, hr, K, P, start, hk, hi, hs⟩
    refine ⟨run, B, hr, ⟨⟨K, hk, P, hi, start, ?_⟩⟩⟩
    intro p hp N hN
    have h := hs p hp N hN
    have hL := lt_of_lt_of_le (by decide : 0 < (256 : ℕ)) h.1
    exact ⟨h.1, (pressure_iff_seedAt (beta_pos hr.1 N p).le hL).mp h.2⟩
  · rintro ⟨run, B, hr, ⟨F⟩⟩
    refine ⟨run, B, hr, F.K, F.Pi, F.N0, F.Kpos, F.infinite, ?_⟩
    intro p hp N hN
    have h := F.seed p hp N hN
    have hL := lt_of_lt_of_le (by decide : 0 < (256 : ℕ)) h.1
    exact ⟨h.1, (pressure_iff_seedAt (beta_pos hr.1 N p).le hL).mpr h.2⟩

theorem pressure_iff_relaxed : PressureG g ↔ E7SYL.RelaxedSeedG g :=
  pressure_iff_fixed.trans fixed_iff_relaxed

open MeasureTheory Filter Topology YangMills.Hierarchy MassGapBridge MassGapBridge.Public in
theorem bridge_of_pressure (h : PressureG g) :
    ∃ (run : Construction g) (B : Maxwell.Reference g) (_ : run.Realizes B)
      (S : SeedData run.family) (p : ℕ → ℕ) (hp : StrictMono p)
      (lattice : WilsonData B run.family) (values : PeriodPointTable run.family)
      (_ : ContinuumLimit lattice values (p ∘ (run.refine p hp).indices)
        (run.refine p hp).hierarchy),
      0 < MassGapBridge.gapTarget S.ell ∧
      HasEnergyGapAt (run.refine p hp).hierarchy.theory (MassGapBridge.gapTarget S.ell) ∧
      HasMassGapAt (run.refine p hp).hierarchy.theory (MassGapBridge.gapTarget S.ell) :=
  SylWilson.bridge_of_relaxed_proved (pressure_iff_relaxed.mp h)

end SEM13B
end
