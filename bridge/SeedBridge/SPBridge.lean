import SPPoints
import HB114Faithful

/-! # Single phase, step 5: the bridge with a single phase

Both theorems are CONDITIONAL on the seed, which is open. They give a refinement of the volumes
(chosen by `lemma_P`) whose limit has a single phase; nothing is claimed for every refinement.

Credit: the variance-between-phases mechanism is from D. Bhattacharjee et al., 4Y-M, version of
13 Nov 2026, Section 7, Theorems E and F. See `docs/RELATED_WORK.md`. -/

set_option autoImplicit false
noncomputable section

namespace SPhase

open MeasureTheory Filter Topology YangMills YangMills.Wilson YangMills.Hierarchy MassGapBridge
  YangMillsMassGap MassGapBridge.Tube MassGapBridge.Euclid ScratchR4 ScratchR4E R4C R4H R4P R4V
  R4F R4G R4D R4Final R4Min HB08 HB092 HB097 HB114 Set
open scoped InnerProductSpace

/-- **From a realized construction with seed data**: a refinement whose continuum limit has the
energy and mass gaps, the vacuum as the only low-energy state, clustering, and a single phase. -/
theorem singlePhase_of_realizes {g : GaugeGroup} {run : Construction g} {B : Maxwell.Reference g}
    (hR : run.Realizes B) (S : SeedPublic.SeedData run.family) :
    ∃ (p : ℕ → ℕ) (hp : StrictMono p) (lattice : WilsonData B run.family)
      (values : PeriodPointTable run.family)
      (_ : ContinuumLimit lattice values (p ∘ (run.refine p hp).indices)
        (run.refine p hp).hierarchy),
      0 < gapTarget S.ell ∧
      HasEnergyGapAt (run.refine p hp).hierarchy.theory (gapTarget S.ell) ∧
      HasMassGapAt (run.refine p hp).hierarchy.theory (gapTarget S.ell) ∧
      LowEnergyIsVacuum (run.refine p hp).hierarchy.theory (gapTarget S.ell) ∧
      SinglePhase.Clusters lattice (run.refine p hp).hierarchy ∧
      Subsingleton (run.refine p hp).hierarchy.Character ∧
      (run.refine p hp).hierarchy.phaseMeasure =
        Measure.dirac (run.refine p hp).hierarchy.selected := by
  obtain ⟨p, hp, hpS, lattice, values, L⟩ := SeedPublic.lemma_P hR S
  have hgap := bridge_seedData hR.1 S (fun k => hpS _) L
  haveI hsub := subsingleton_of_seedData hR.1 S (fun k => hpS _) L
  exact ⟨p, hp, lattice, values, L, gapTarget_pos S.ell_pos, hgap.1, hgap.2,
    SinglePhase.lowEnergyIsVacuum L.reconstruction hgap.1,
    clusters_of_seedData hR.1 S (fun k => hpS _) L, hsub,
    SinglePhase.phaseMeasure_eq_dirac L.reconstruction⟩

/-- **From 𝐒(G)**: the same conclusions, with no other hypothesis than `SeedG g`. -/
theorem singlePhase_of_SeedG {g : GaugeGroup} (h : SeedPublic.SeedG g) :
    ∃ (run : Construction g) (B : Maxwell.Reference g) (_ : run.Realizes B)
      (S : SeedPublic.SeedData run.family) (p : ℕ → ℕ) (hp : StrictMono p)
      (lattice : WilsonData B run.family) (values : PeriodPointTable run.family)
      (_ : ContinuumLimit lattice values (p ∘ (run.refine p hp).indices)
        (run.refine p hp).hierarchy),
      0 < gapTarget S.ell ∧
      HasEnergyGapAt (run.refine p hp).hierarchy.theory (gapTarget S.ell) ∧
      HasMassGapAt (run.refine p hp).hierarchy.theory (gapTarget S.ell) ∧
      LowEnergyIsVacuum (run.refine p hp).hierarchy.theory (gapTarget S.ell) ∧
      SinglePhase.Clusters lattice (run.refine p hp).hierarchy ∧
      Subsingleton (run.refine p hp).hierarchy.Character ∧
      (run.refine p hp).hierarchy.phaseMeasure =
        Measure.dirac (run.refine p hp).hierarchy.selected := by
  obtain ⟨run, B, hR, ⟨S⟩⟩ := h
  obtain ⟨p, hp, lattice, values, L, hr⟩ := singlePhase_of_realizes hR S
  exact ⟨run, B, hR, S, p, hp, lattice, values, L, hr⟩

end SPhase
