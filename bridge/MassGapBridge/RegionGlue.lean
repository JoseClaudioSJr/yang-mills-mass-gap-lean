import MassGapBridge.Contract
import YangMillsMassGap.Equivalence
import YangMillsMassGap.Decay

/-!
# Region glue: corridor gaps versus contract gaps

The corridor (`YangMillsMassGap.Gap`) states its gaps with the regions

* `energyLowRegion Δ = {p ≠ 0, p⁰ < Δ}`,
* `massLowRegion Δ = {p ≠ 0, p² < Δ²}`,

while the contract (`MassGapBridge.Contract`, §4) uses

* `lowEnergyRegion Δ = {0 < q⁰ < Δ}`,
* `lowMassRegion Δ = {q ∈ V̄₊, q ≠ 0, q² < Δ²}`.

The contract regions are subsets of the corridor regions, so a corridor gap
implies the contract gap by monotonicity of the projection-valued measure
(no axiom of the theory is needed). Conversely, under the spectrum condition
of `W0` the two formulations are equivalent: the points the corridor regions
add lie outside the forward cone, where every spectral projection vanishes.

Nothing here proves that any theory has a gap; it only translates between the
two formulations (inventory §6.1).
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.RegionGlue

open YangMills MeasureTheory Set YangMillsMassGap

/-! ## 1. Set-level comparisons -/

theorem measurableSet_lowEnergyRegion (Δ : ℝ) : MeasurableSet (lowEnergyRegion Δ) :=
  (measurableSet_lt measurable_const continuous_time.measurable).inter
    (measurableSet_lt continuous_time.measurable measurable_const)

theorem measurableSet_lowMassRegion (Δ : ℝ) : MeasurableSet (lowMassRegion Δ) :=
  measurableSet_forwardCone.inter ((measurableSet_singleton (0 : Spacetime)).compl.inter
    (measurableSet_lt continuous_minkowskiSquare.measurable measurable_const))

/-- `lowMassRegion Δ ⊆ massLowRegion Δ`. -/
theorem lowMassRegion_subset (Δ : ℝ) : lowMassRegion Δ ⊆ massLowRegion Δ :=
  fun _ hq => hq.2

/-- A point with positive energy is nonzero. -/
theorem ne_zero_of_time_pos {q : Spacetime} (hq : 0 < time q) : q ≠ 0 := by
  rintro rfl
  simp [time] at hq

/-- `lowEnergyRegion Δ ⊆ energyLowRegion Δ`. -/
theorem lowEnergyRegion_subset (Δ : ℝ) : lowEnergyRegion Δ ⊆ energyLowRegion Δ :=
  fun _ hq => ⟨ne_zero_of_time_pos hq.1, hq.2⟩

/-- `massLowRegion Δ ⊆ lowMassRegion Δ ∪ V̄₊ᶜ`. -/
theorem massLowRegion_subset (Δ : ℝ) :
    massLowRegion Δ ⊆ lowMassRegion Δ ∪ forwardConeᶜ := by
  intro q hq
  by_cases hc : q ∈ forwardCone
  · exact Or.inl ⟨hc, hq⟩
  · exact Or.inr hc

/-- A point of the forward cone with `q⁰ ≤ 0` is zero. -/
theorem eq_zero_of_cone_time_nonpos {q : Spacetime} (hc : q ∈ forwardCone)
    (ht : time q ≤ 0) : q = 0 := by
  have hc' : ‖spatial q‖ ≤ time q := hc
  have hn : 0 ≤ ‖spatial q‖ := norm_nonneg _
  have h0 : time q = 0 := le_antisymm ht (hn.trans hc')
  have hs : spatial q = 0 := norm_eq_zero.1 (le_antisymm (by linarith) hn)
  exact spacetime_ext (by rw [h0]; simp [time]) (by rw [hs]; ext j; simp [spatial])

/-- `energyLowRegion Δ ⊆ lowEnergyRegion Δ ∪ V̄₊ᶜ`. -/
theorem energyLowRegion_subset_low (Δ : ℝ) :
    energyLowRegion Δ ⊆ lowEnergyRegion Δ ∪ forwardConeᶜ := by
  rintro q ⟨hq0, hqt⟩
  by_cases hc : q ∈ forwardCone
  · refine Or.inl ⟨?_, hqt⟩
    by_contra hle
    exact hq0 (eq_zero_of_cone_time_nonpos hc (not_lt.1 hle))
  · exact Or.inr hc

/-! ## 2. Projection monotonicity -/

variable {H : HilbertSpace}

/-- If `P(B) = 0` and `A ⊆ B` (both measurable) then `P(A) = 0`. -/
theorem projection_eq_zero_of_subset (E : EnergyMomentumMeasure H) {A B : Set Spacetime}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (h : E.projection B = 0) : E.projection A = 0 := by
  rw [Spectral.projection_eq_zero_iff _ hA]
  intro ψ
  exact measure_mono_null hAB ((Spectral.projection_eq_zero_iff _ hB).1 h ψ)

/-- If `P(B) = P(C) = 0` and `A ⊆ B ∪ C` then `P(A) = 0`. -/
theorem projection_eq_zero_of_subset_union (E : EnergyMomentumMeasure H)
    {A B C : Set Spacetime} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hABC : A ⊆ B ∪ C)
    (hB0 : E.projection B = 0) (hC0 : E.projection C = 0) : E.projection A = 0 := by
  rw [Spectral.projection_eq_zero_iff _ hA]
  intro ψ
  exact measure_mono_null hABC (measure_union_null
    ((Spectral.projection_eq_zero_iff _ hB).1 hB0 ψ)
    ((Spectral.projection_eq_zero_iff _ hC).1 hC0 ψ))

/-! ## 3. Gap translations -/

variable {Labels : FieldLabels} {T : WightmanTheory H Labels}

/-- Corridor mass gap ⇒ contract mass gap (no axiom used). -/
theorem MassGap.hasMassGapAt {Δ : ℝ} (h : MassGap T Δ) : HasMassGapAt T Δ :=
  ⟨h.1, projection_eq_zero_of_subset _ (measurableSet_lowMassRegion Δ)
    (measurableSet_massLowRegion Δ) (lowMassRegion_subset Δ) h.2⟩

/-- Corridor energy gap ⇒ contract energy gap (no axiom used). -/
theorem EnergyGap.hasEnergyGapAt {Δ : ℝ} (h : EnergyGap T Δ) : HasEnergyGapAt T Δ :=
  ⟨h.1, projection_eq_zero_of_subset _ (measurableSet_lowEnergyRegion Δ)
    (measurableSet_energyLowRegion Δ) (lowEnergyRegion_subset Δ) h.2⟩

/-- Under `W0`, contract mass gap ⇒ corridor mass gap. -/
theorem HasMassGapAt.massGap (hT : T.W0) {Δ : ℝ} (h : HasMassGapAt T Δ) : MassGap T Δ :=
  ⟨h.1, projection_eq_zero_of_subset_union _ (measurableSet_massLowRegion Δ)
    (measurableSet_lowMassRegion Δ) measurableSet_forwardCone.compl
    (massLowRegion_subset Δ) h.2 hT.positiveEnergy⟩

/-- Under `W0`, contract energy gap ⇒ corridor energy gap. -/
theorem HasEnergyGapAt.energyGap (hT : T.W0) {Δ : ℝ} (h : HasEnergyGapAt T Δ) :
    EnergyGap T Δ :=
  ⟨h.1, projection_eq_zero_of_subset_union _ (measurableSet_energyLowRegion Δ)
    (measurableSet_lowEnergyRegion Δ) measurableSet_forwardCone.compl
    (energyLowRegion_subset_low Δ) h.2 hT.positiveEnergy⟩

theorem hasMassGapAt_iff_massGap (hT : T.W0) (Δ : ℝ) : HasMassGapAt T Δ ↔ MassGap T Δ :=
  ⟨HasMassGapAt.massGap hT, MassGap.hasMassGapAt⟩

theorem hasEnergyGapAt_iff_energyGap (hT : T.W0) (Δ : ℝ) :
    HasEnergyGapAt T Δ ↔ EnergyGap T Δ :=
  ⟨HasEnergyGapAt.energyGap hT, EnergyGap.hasEnergyGapAt⟩

/-- Under `W0`, the contract energy and mass gaps are equivalent (via the
corridor's boost argument, `energyGap_iff_massGap`). -/
theorem hasEnergyGapAt_iff_hasMassGapAt (hT : T.W0) (Δ : ℝ) :
    HasEnergyGapAt T Δ ↔ HasMassGapAt T Δ := by
  rw [hasEnergyGapAt_iff_energyGap hT, hasMassGapAt_iff_massGap hT]
  exact energyGap_iff_massGap hT Δ

/-! ## 4. Decay criterion in the contract formulation

The corridor's `energyGap_of_decay` (heat-form decay at rate `Δ` on a family
whose closed span contains `Ω^⊥`) gives the contract's energy and mass gaps.
The density hypothesis is kept explicit (inventory caveat §6.2). -/

/-- Heat decay on a set dense in `Ω^⊥` ⇒ `HasEnergyGapAt ∧ HasMassGapAt`. -/
theorem hasGapsAt_of_decay (hT : T.Axioms) {Δ : ℝ} (hΔ : 0 < Δ) (S : Set H.carrier)
    (hdense : ∀ φ : H.carrier, inner ℂ T.fields.vacuum.1 φ = 0 →
      φ ∈ closure (Submodule.span ℂ S : Set H.carrier))
    (hdecay : ∀ φ ∈ S, ∃ A : ℝ, ∀ t : ℝ, 0 ≤ t → heat T φ t ≤ A * Real.exp (-(Δ * t))) :
    HasEnergyGapAt T Δ ∧ HasMassGapAt T Δ := by
  have hE := energyGap_of_decay hT hΔ S hdense hdecay
  exact ⟨EnergyGap.hasEnergyGapAt hE, MassGap.hasMassGapAt (YangMillsMassGap.EnergyGap.massGap hT.w0 hE)⟩

/-- Same, at the quantitative target `gapTarget ℓStar`. -/
theorem hasMassGapAt_gapTarget_of_decay (hT : T.Axioms) {ℓStar : ℝ}
    (hℓ : 0 < ℓStar) (S : Set H.carrier)
    (hdense : ∀ φ : H.carrier, inner ℂ T.fields.vacuum.1 φ = 0 →
      φ ∈ closure (Submodule.span ℂ S : Set H.carrier))
    (hdecay : ∀ φ ∈ S, ∃ A : ℝ, ∀ t : ℝ, 0 ≤ t →
      heat T φ t ≤ A * Real.exp (-(gapTarget ℓStar * t))) :
    HasMassGapAt T (gapTarget ℓStar) :=
  (hasGapsAt_of_decay hT (gapTarget_pos hℓ) S hdense hdecay).2

end MassGapBridge.RegionGlue
