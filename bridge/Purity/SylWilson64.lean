import SylInd64
import SylWilson

/-!
# SYL-ONEBOX, linha `L ≥ 64` (`a_L ≤ 0.055`, `m = 0.03/L`), provado para Wilson

Crédito: SYLforge (one-box.tex, commit 6235f22). Mesmas observações de `SylWilson`. Resultado:
`E7SYL.SylPurity64 g` deixa de ser hipótese; `bridge_of_relaxed64_proved` compõe com
`E7SYL.bridge_of_relaxed64` (inalterado).
-/

set_option autoImplicit false

noncomputable section

namespace SylWilson

open YangMills YangMills.Wilson YangMillsMassGap YangMillsMassGap.SeedPublic
  YangMillsMassGap.PublicBridge

/-- **SYL-ONEBOX, linha `L ≥ 64`, provado** para todo grupo de gauge e todo `β > 0`. -/
theorem sylPurity64At (g : GaugeGroup) {β : ℝ} (hβ : 0 < β) : E7SYL.SylPurity64At g β := by
  intro L hL hseed S hS
  have h0 := hseed.1
  rw [seed0_eq] at h0
  have hP := Syl.R64.purity_abstract (symSpec (toUGroup g) hβ.le) hL h0 S hS
  have e0 := seed0_eq (toUGroup g) β S
  refine ⟨?_, ?_, ?_, ?_⟩
  · show E8.seed0 (Fw g β) S ≤ _
    rw [e0]; exact hP
  · show E8.seed1 (Fw g β) S ≤ _
    rw [seed1_eq _ hβ.le, e0]; exact hP
  · show E8.seed2 (Fw g β) S ≤ _
    rw [seed2_eq _ hβ.le, e0]; exact hP
  · show E8.seed3 (Fw g β) S ≤ _
    rw [seed3_eq _ hβ.le, e0]; exact hP

theorem sylPurity64 (g : GaugeGroup) : E7SYL.SylPurity64 g := fun _ hβ => sylPurity64At g hβ

open MeasureTheory Filter Topology YangMills.Hierarchy MassGapBridge MassGapBridge.Public in
/-- **Semente relaxada (`δ ≤ 0.055`, `b₀ ≥ 64`) + ponte congelada**, sem a hipótese SYL. -/
theorem bridge_of_relaxed64_proved {g : GaugeGroup} (h : E7SYL.RelaxedSeedG64 g) :
    ∃ (run : Construction g) (B : Maxwell.Reference g) (_ : run.Realizes B)
      (S : SeedData run.family) (p : ℕ → ℕ) (hp : StrictMono p)
      (lattice : WilsonData B run.family) (values : PeriodPointTable run.family)
      (_ : ContinuumLimit lattice values (p ∘ (run.refine p hp).indices)
        (run.refine p hp).hierarchy),
      0 < MassGapBridge.gapTarget S.ell ∧
      HasEnergyGapAt (run.refine p hp).hierarchy.theory (MassGapBridge.gapTarget S.ell) ∧
      HasMassGapAt (run.refine p hp).hierarchy.theory (MassGapBridge.gapTarget S.ell) :=
  E7SYL.bridge_of_relaxed64 (sylPurity64 g) h

end SylWilson
