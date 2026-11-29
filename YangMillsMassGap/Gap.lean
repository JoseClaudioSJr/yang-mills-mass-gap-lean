import YangMillsMassGap.Spectral

/-!
# Energy gap and mass gap for a public `WightmanTheory`

Two ways to say that the vacuum is isolated in the joint energy–momentum
spectrum:

* `EnergyGap T Δ`: no nonzero spectral point has energy `p⁰ < Δ`
  (Jaffe–Witten: the Hamiltonian has no spectrum in `(0, Δ)`).
* `MassGap T Δ`: no nonzero spectral point has `p² < Δ²`
  (Lorentz-invariant form: spectrum in `{0} ∪ {p² ≥ Δ²}`).

`MassGap.energyGap` proves `MassGap → EnergyGap` from the spectrum condition
alone. The converse needs Lorentz covariance of the spectral measure; it is
recorded as the proposition `EnergyGapToMassGap` and is not yet proved.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap

open YangMills MeasureTheory Set

/-! ## Regions of momentum space -/

/-- Nonzero momenta with energy below `Δ`. -/
def energyLowRegion (Δ : ℝ) : Set Spacetime := {p | p ≠ 0 ∧ time p < Δ}

/-- Nonzero momenta with Minkowski square below `Δ²`. -/
def massLowRegion (Δ : ℝ) : Set Spacetime := {p | p ≠ 0 ∧ minkowskiSquare p < Δ ^ 2}

theorem continuous_time : Continuous time := by
  unfold time
  first
  | fun_prop
  | exact (EuclideanSpace.proj timeAxis).continuous
  | exact PiLp.continuous_apply 2 _ timeAxis

theorem continuous_spatial : Continuous spatial := by
  unfold spatial
  first
  | fun_prop
  | exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc)

theorem continuous_minkowskiSquare : Continuous minkowskiSquare := by
  unfold minkowskiSquare
  exact (continuous_time.pow 2).sub (continuous_spatial.norm.pow 2)

theorem measurableSet_energyLowRegion (Δ : ℝ) : MeasurableSet (energyLowRegion Δ) :=
  (measurableSet_singleton (0 : Spacetime)).compl.inter
    (measurableSet_lt continuous_time.measurable measurable_const)

theorem measurableSet_massLowRegion (Δ : ℝ) : MeasurableSet (massLowRegion Δ) :=
  (measurableSet_singleton (0 : Spacetime)).compl.inter
    (measurableSet_lt continuous_minkowskiSquare.measurable measurable_const)

theorem isClosed_forwardCone : IsClosed forwardCone :=
  isClosed_le continuous_spatial.norm continuous_time

theorem measurableSet_forwardCone : MeasurableSet forwardCone :=
  isClosed_forwardCone.measurableSet

/-- Inside the forward cone, energy below `Δ` forces Minkowski square below `Δ²`. -/
theorem energyLowRegion_subset (Δ : ℝ) :
    energyLowRegion Δ ⊆ massLowRegion Δ ∪ forwardConeᶜ := by
  rintro p ⟨hp0, hpt⟩
  by_cases hc : p ∈ forwardCone
  · left
    refine ⟨hp0, ?_⟩
    have hc' : ‖spatial p‖ ≤ time p := hc
    have hn : 0 ≤ ‖spatial p‖ := norm_nonneg _
    unfold minkowskiSquare
    nlinarith
  · exact Or.inr hc

/-! ## The two gaps -/

variable {H : HilbertSpace} {Labels : FieldLabels}

/-- Energy gap `Δ`: the Hamiltonian has no spectrum in `(0, Δ)` on any
momentum sector, i.e. `P({p ≠ 0, p⁰ < Δ}) = 0`. -/
def EnergyGap (T : WightmanTheory H Labels) (Δ : ℝ) : Prop :=
  0 < Δ ∧ T.energyMomentum.projection (energyLowRegion Δ) = 0

/-- Mass gap `Δ`: the joint spectrum lies in `{0} ∪ {p² ≥ Δ²}`, i.e.
`P({p ≠ 0, p² < Δ²}) = 0`. -/
def MassGap (T : WightmanTheory H Labels) (Δ : ℝ) : Prop :=
  0 < Δ ∧ T.energyMomentum.projection (massLowRegion Δ) = 0

/-- **Mass gap implies energy gap**, using only the spectrum condition of W0. -/
theorem MassGap.energyGap {T : WightmanTheory H Labels} (hT : T.W0) {Δ : ℝ}
    (h : MassGap T Δ) : EnergyGap T Δ := by
  refine ⟨h.1, ?_⟩
  rw [Spectral.projection_eq_zero_iff _ (measurableSet_energyLowRegion Δ)]
  intro ψ
  have hM := (Spectral.projection_eq_zero_iff _ (measurableSet_massLowRegion Δ)).1 h.2 ψ
  have hC := (Spectral.projection_eq_zero_iff _ measurableSet_forwardCone.compl).1
    hT.positiveEnergy ψ
  exact measure_mono_null (energyLowRegion_subset Δ) (measure_union_null hM hC)

/-- **Open target.** The converse direction, for theories satisfying the
public Wightman axioms. Its proof needs Lorentz covariance of the diagonal
spectral measures, derived from the public Poincaré action (the internal
analogue is `YM.Boundary.Action.placed` in the OpenAI construction), plus a
countable family of boosts covering `massLowRegion Δ`. Stated as a `Prop`,
not as a theorem, so the repository contains no `sorry`. -/
def EnergyGapToMassGap : Prop :=
  ∀ (H : HilbertSpace) (Labels : FieldLabels) (T : WightmanTheory H Labels) (Δ : ℝ),
    T.Axioms → EnergyGap T Δ → MassGap T Δ

end YangMillsMassGap
