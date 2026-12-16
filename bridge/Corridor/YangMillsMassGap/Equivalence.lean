import YangMillsMassGap.Covariance
import YangMillsMassGap.Boost

/-!
# Energy gap ⇔ mass gap

For a public `WightmanTheory` satisfying W0, the Jaffe–Witten energy gap and
the Lorentz-invariant mass gap are equivalent.

`EnergyGap → MassGap` (support argument): let `μ = μ_ψ`. Outside the forward
cone `μ` vanishes (spectrum condition) and outside its support it vanishes by
definition of the support. A point `p` of the support inside the cone with
`p ≠ 0, p² < Δ²` is moved by a boost `B` into the open region
`{q ≠ 0, q⁰ < Δ}`; by covariance `B_* μ = μ_{U(g) ψ}`, which is null on that
region by the energy gap, while `p` in the support forces `μ(B⁻¹(region)) > 0`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap

open YangMills MeasureTheory Measure Set

variable {H : HilbertSpace} {Labels : FieldLabels} {T : WightmanTheory H Labels}

theorem isOpen_energyLowRegion (Δ : ℝ) : IsOpen (energyLowRegion Δ) :=
  (isClosed_singleton (x := (0 : Spacetime))).isOpen_compl.inter
    (isOpen_lt continuous_time continuous_const)

/-- **Energy gap implies mass gap**, from W0 alone. -/
theorem EnergyGap.massGap (hT : T.W0) {Δ : ℝ} (h : EnergyGap T Δ) : MassGap T Δ := by
  refine ⟨h.1, ?_⟩
  rw [Spectral.projection_eq_zero_iff _ (measurableSet_massLowRegion Δ)]
  intro ψ
  have hC := (Spectral.projection_eq_zero_iff _ measurableSet_forwardCone.compl).1
    hT.positiveEnergy ψ
  refine measure_mono_null ?_
    (measure_union_null hC (measure_compl_support (μ := T.energyMomentum.diagonal ψ)))
  intro p hp
  by_contra hcon
  simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hcon
  obtain ⟨hpc, hps⟩ := hcon
  obtain ⟨e, he, t, hlow⟩ := exists_boost_time_lt h.1 hpc hp.2
  obtain ⟨g, hg⟩ : ∃ g, T.poincare.coordinates g = (boostLorentz he (-t), 0) :=
    ⟨_, T.poincare.coordinates.apply_symm_apply _⟩
  have hL : lorentzInv T g = boostL e t := by
    unfold lorentzInv
    rw [hg]
    show boostL e (-(-t)) = boostL e t
    rw [neg_neg]
  have hzero := (Spectral.projection_eq_zero_iff _ (measurableSet_energyLowRegion Δ)).1 h.2
    (T.poincare.onStates g ψ)
  rw [diagonal_onStates hT g ψ, hL, boost_adjoint,
    Measure.map_apply (boostL e t).continuous.measurable (measurableSet_energyLowRegion Δ)]
    at hzero
  have hmem : p ∈ boostL e t ⁻¹' energyLowRegion Δ := ⟨boost_ne_zero he t hp.1, hlow⟩
  have hpos := (Measure.mem_support_iff_forall p).1 hps _
    (((isOpen_energyLowRegion Δ).preimage (boostL e t).continuous).mem_nhds hmem)
  exact hpos.ne' hzero

/-- **Energy gap ⇔ mass gap** for theories satisfying W0. -/
theorem energyGap_iff_massGap (hT : T.W0) (Δ : ℝ) : EnergyGap T Δ ↔ MassGap T Δ :=
  ⟨EnergyGap.massGap hT, MassGap.energyGap hT⟩

/-- The target stated in `Gap.lean` holds. -/
theorem energyGapToMassGap : EnergyGapToMassGap :=
  fun _ _ _ _ hT => EnergyGap.massGap hT.w0

end YangMillsMassGap
