import DobSeed
import SylWilson

/-!
# `Dob` and the public trajectory

Two interface facts found in the second reading of `Dob` and `Purity` (2026-12-27).

* `dob_seedAt`: the strong-coupling bound gives the full predicate `SeedAt` used by the bridge
  (all four rectangular defects) at `L = 512`, `δ = 0.008`, for `0 ≤ β ≤ 1/100`. The modules
  `DobSeed` and `DobPure3` state only the first defect; the other three are equal to it by the
  axis symmetry (`SylWilson.seed1_eq`, `seed2_eq`, `seed3_eq`).
* `beta_unbounded`: on every realized construction the couplings `β_{N,p}` tend to infinity,
  uniformly in `p`. This follows from the upstream definitions alone: `WilsonTrajectory.bare`
  puts `β_{N,p}` above half of `reference + 2 c₁ log (denominator N)`, `WilsonData.positive` says
  `c₁ > 0`, and the denominators are strictly increasing.
* `dob_window_finite`, `no_dob_seedData`: hence `β_{N,p} ≤ 1/100` fails for all large `N`, and no
  `SeedData` of a realized construction has all its couplings in the range covered by `Dob`.

So `Dob` cannot supply the seed required by the bridge. Nothing here is about the seed on the
continuum trajectory, which stays open.
-/

set_option autoImplicit false

open YangMills YangMills.Wilson YangMillsMassGap YangMillsMassGap.SeedPublic
  YangMillsMassGap.PublicBridge

namespace Dob.Trajectory

/-- The full seed predicate of the bridge at `L = 512`, `δ = 0.008`, for `0 ≤ β ≤ 1/100`. -/
theorem dob_seedAt (g : GaugeGroup) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 100) :
    SeedAt g β 512 0.008 := by
  have h : E8.seed0 (Fw g β) 512 ≤ 8 / 1000 :=
    (le_abs_self _).trans (Dob.Seed.seed0_strong (G := toUGroup g) hβ hβ1)
  have h0 : E8.seed0 (Fw g β) 512 ≤ 0.008 := h.trans (by norm_num)
  refine ⟨h0, ?_, ?_, ?_⟩
  · show E8.seed1 (Fw g β) 512 ≤ _
    rw [SylWilson.seed1_eq _ hβ]; exact h0
  · show E8.seed2 (Fw g β) 512 ≤ _
    rw [SylWilson.seed2_eq _ hβ]; exact h0
  · show E8.seed3 (Fw g β) 512 ≤ _
    rw [SylWilson.seed3_eq _ hβ]; exact h0

/-- On a realized construction the couplings exceed any bound for all large `N`, uniformly in `p`. -/
theorem beta_unbounded {g : GaugeGroup} {run : Construction g} {B : Maxwell.Reference g}
    (h : run.Realizes B) (M : ℝ) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → ∀ p, M < run.family.beta N p := by
  obtain ⟨hT, lattice, values, -, -⟩ := h
  obtain ⟨r, hr, -, hI⟩ := hT.bare
  have hc : 0 < wilsonOneLoop B := lattice.positive
  have hden : ∀ N : ℕ, N + 1 ≤ (run.family.denominator N).val := by
    intro N
    induction N with
    | zero => exact (run.family.denominator 0).pos
    | succ n ih =>
      have hs : (run.family.denominator n).val < (run.family.denominator (n + 1)).val :=
        run.family.denominatorStrict (Nat.lt_succ_self n)
      omega
  obtain ⟨N0, hN0⟩ := exists_nat_gt (Real.exp (M / wilsonOneLoop B))
  refine ⟨N0, fun N hN p => ?_⟩
  have hlow := (hI N p).1
  unfold wilsonBareCenter at hlow
  have hd : (N0 : ℝ) ≤ ((run.family.denominator N).val : ℝ) := by
    have := hden N
    exact_mod_cast (by omega : N0 ≤ (run.family.denominator N).val)
  have h1 : Real.exp (M / wilsonOneLoop B) < ((run.family.denominator N).val : ℝ) :=
    lt_of_lt_of_le hN0 hd
  have hlog : M / wilsonOneLoop B < Real.log ((run.family.denominator N).val : ℝ) := by
    calc M / wilsonOneLoop B = Real.log (Real.exp (M / wilsonOneLoop B)) := (Real.log_exp _).symm
      _ < Real.log ((run.family.denominator N).val : ℝ) := Real.log_lt_log (Real.exp_pos _) h1
  have hM : M < Real.log ((run.family.denominator N).val : ℝ) * wilsonOneLoop B := by
    rwa [div_lt_iff₀ hc] at hlog
  linarith

/-- The range `β ≤ 1/100` covered by `Dob` is left for all large `N`. -/
theorem dob_window_finite {g : GaugeGroup} {run : Construction g} {B : Maxwell.Reference g}
    (h : run.Realizes B) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → ∀ p, ¬ run.family.beta N p ≤ 1 / 100 := by
  obtain ⟨N0, hN0⟩ := beta_unbounded h (1 / 100)
  exact ⟨N0, fun N hN p hle => absurd (hN0 N hN p) (not_lt.2 hle)⟩

/-- No `SeedData` of a realized construction has all its couplings in the range of `Dob`. -/
theorem no_dob_seedData {g : GaugeGroup} {run : Construction g} {B : Maxwell.Reference g}
    (h : run.Realizes B) (S : SeedData run.family) :
    ¬ ∀ p ∈ S.Pi, ∀ N, S.N0 p ≤ N → run.family.beta N p ≤ 1 / 100 := by
  intro hall
  obtain ⟨N0, hN0⟩ := dob_window_finite h
  obtain ⟨p, hp⟩ := S.infinite.nonempty
  exact hN0 (max N0 (S.N0 p)) (le_max_left _ _) p
    (hall p hp (max N0 (S.N0 p)) (le_max_right _ _))

end Dob.Trajectory
