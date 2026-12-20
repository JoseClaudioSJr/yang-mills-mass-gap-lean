import SPPoints

/-! # Clustering of several different words

`Clusters` concerns one word against its own adjoint. `Law.trains` covers any finite family of
words, each taken directly or as its adjoint, with cluster `j` shifted by `j * n` in time.
With a single phase the limit is the product of the individual expectations.

Limits: separations are integer multiples of the time axis only, and no decay rate is stated.
The extension was suggested by two external AI reviews of the single-phase proof. -/

set_option autoImplicit false
noncomputable section

namespace SinglePhase
open YangMills YangMills.Wilson YangMills.Wilson.ObservablePhases Filter MeasureTheory Set
open scoped Topology BigOperators

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

/-- Every finite family of separated words factorizes along integer time trains. -/
def MultiClusters (D : WilsonData B C) (T : Hierarchy C) : Prop :=
  ∀ (k : ℕ) (w : Fin k → SeparatedWord C) (adjoint : Fin k → Bool),
    Tendsto (fun n : ℕ => read T none (train D w adjoint n)) atTop
      (𝓝 (∏ j, if adjoint j then star (read T none (w j).val) else read T none (w j).val))

theorem multiClusters_of_subsingleton {D : WilsonData B C} {T : Hierarchy C}
    (hR : T.Reconstructed) (hL : Law D T) [Subsingleton T.Character] : MultiClusters D T := by
  intro k w adjoint
  have hsig : ∀ j, signature T T.selected (w j) = read T none (w j).val := fun j => by
    have h : ∫ χ, signature T χ (w j) ∂T.phaseMeasure = read T none (w j).val :=
      hR.mixture _ _ (word_separated (w j))
    rwa [phaseMeasure_eq_dirac hR, integral_dirac] at h
  have h := hL.trains k w adjoint
  rw [phaseMeasure_eq_dirac hR, integral_dirac] at h
  simpa only [hsig] using h

/-- The former statement is the case `k = 2`, one word and its adjoint. -/
theorem MultiClusters.clusters {D : WilsonData B C} {T : Hierarchy C} (h : MultiClusters D T) :
    Clusters D T := fun w => by
  simpa [Fin.prod_univ_two] using h 2 ![w, w] ![true, false]

/-- Two different words. -/
theorem MultiClusters.pair {D : WilsonData B C} {T : Hierarchy C} (h : MultiClusters D T)
    (v w : SeparatedWord C) :
    Tendsto (fun n : ℕ => read T none (train D ![v, w] ![false, false] n)) atTop
      (𝓝 (read T none v.val * read T none w.val)) := by
  simpa [Fin.prod_univ_two] using h 2 ![v, w] ![false, false]

end SinglePhase

namespace SPhase
open YangMills YangMills.Wilson YangMillsMassGap

/-- **Seed ⇒ factorization of every finite family of words** along integer time trains. -/
theorem multiClusters_of_seedData {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
    {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}
    (hT : WilsonTrajectory B C) (Sd : SeedPublic.SeedData C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) : SinglePhase.MultiClusters lattice T := by
  haveI := subsingleton_of_seedData hT Sd hvolS L
  exact SinglePhase.multiClusters_of_subsingleton L.reconstruction L.phaseCorrelations

end SPhase
