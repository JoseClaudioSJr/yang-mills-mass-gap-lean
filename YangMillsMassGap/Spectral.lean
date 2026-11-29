import PublicTheory

/-!
# Projection-valued measures in the public API

Elementary facts about `YangMills.EnergyMomentumMeasure` (the joint
energy–momentum spectral measure of a public `WightmanTheory`): the diagonal
measure of a state computes `‖P(A) ψ‖²`, so a spectral projection vanishes
exactly when every diagonal measure gives its region zero mass.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap

open YangMills MeasureTheory Set

variable {H : HilbertSpace}

namespace Spectral

variable (E : EnergyMomentumMeasure H)

/-- Spectral projections are idempotent. -/
theorem projection_idem {A : Set Spacetime} (hA : MeasurableSet A) :
    (E.projection A).comp (E.projection A) = E.projection A := by
  rw [E.intersection hA hA, Set.inter_self]

/-- `⟨ψ, P(A) ψ⟩ = ‖P(A) ψ‖²`. -/
theorem inner_projection_self {A : Set Spacetime} (hA : MeasurableSet A)
    (ψ : H.carrier) :
    inner ℂ ψ (E.projection A ψ) = ((‖E.projection A ψ‖ ^ 2 : ℝ) : ℂ) := by
  calc inner ℂ ψ (E.projection A ψ)
      = inner ℂ ψ (E.projection A (E.projection A ψ)) := by
        rw [← ContinuousLinearMap.comp_apply, projection_idem E hA]
    _ = inner ℂ ((E.projection A).adjoint ψ) (E.projection A ψ) := by
        rw [ContinuousLinearMap.adjoint_inner_left]
    _ = inner ℂ (E.projection A ψ) (E.projection A ψ) := by
        rw [E.selfAdjoint hA]
    _ = ((‖E.projection A ψ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast

/-- The diagonal measure of `ψ` gives `A` the mass `‖P(A) ψ‖²`. -/
theorem diagonal_real_eq {A : Set Spacetime} (hA : MeasurableSet A)
    (ψ : H.carrier) :
    (E.diagonal ψ).real A = ‖E.projection A ψ‖ ^ 2 := by
  have h := E.diagonalIdentity hA ψ
  rw [inner_projection_self E hA ψ] at h
  exact_mod_cast h

/-- A spectral projection vanishes iff every diagonal measure is null on its
region. -/
theorem projection_eq_zero_iff {A : Set Spacetime} (hA : MeasurableSet A) :
    E.projection A = 0 ↔ ∀ ψ : H.carrier, E.diagonal ψ A = 0 := by
  constructor
  · intro h ψ
    have hψ := diagonal_real_eq E hA ψ
    rw [h, ContinuousLinearMap.zero_apply, norm_zero] at hψ
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (by simpa using hψ)
  · intro h
    refine ContinuousLinearMap.ext fun ψ => ?_
    have hψ := diagonal_real_eq E hA ψ
    rw [measureReal_def, h ψ, ENNReal.toReal_zero] at hψ
    have h2 : ‖E.projection A ψ‖ ^ 2 = 0 := hψ.symm
    have h3 : ‖E.projection A ψ‖ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
    simpa using h3

end Spectral

end YangMillsMassGap
