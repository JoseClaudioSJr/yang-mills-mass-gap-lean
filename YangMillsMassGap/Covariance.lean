import YangMillsMassGap.Spectral

/-!
# Poincaré covariance of the spectral measure, from the public axioms

For a public `WightmanTheory` with the spectral representation of W0, and a
symmetry `g` with coordinates `(Λ, a)`, the diagonal spectral measure of
`U(g) ψ` is the image of that of `ψ` under `(Λ⁻¹)†`, the Euclidean adjoint of
`Λ⁻¹` (momenta pair with positions through the Euclidean inner product in
`spectralRepresentation`):

  `μ_{U(g) ψ} = ((Λ⁻¹)†)_* μ_ψ`.

The internal OpenAI construction proves the analogous statement for its own
structure (`YM.Boundary.Action.placed`); this file re-derives it from the
public fields only: `spectralRepresentation`, `translationCompatibility`,
`PoincareAction.composition`, `unitary`, `productCoordinates` and
`translationCoordinates`.

Proof: in the Poincaré group `t(z) · g = g · t(Λ⁻¹ z)` (checked on
coordinates), so `⟨Uψ, T(z) Uψ⟩ = ⟨ψ, T(Λ⁻¹ z) ψ⟩`; both sides of the claim
then have the same characteristic function.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap

open YangMills MeasureTheory Set

variable {H : HilbertSpace} {Labels : FieldLabels} {T : WightmanTheory H Labels}

/-- `Λ (Λ⁻¹ z) = z` for the Lorentz part of a symmetry. -/
theorem lorentz_apply_inv_apply (g : T.poincare.Symmetry) (z : Spacetime) :
    ((T.poincare.coordinates g).1.val : Spacetime →L[ℝ] Spacetime)
      (((T.poincare.coordinates g).1.val⁻¹ : (Spacetime →L[ℝ] Spacetime)ˣ) z) = z := by
  rw [← ContinuousLinearMap.mul_apply, Units.mul_inv, ContinuousLinearMap.one_apply]

/-- In the symmetry group, `t(z) · g = g · t(Λ⁻¹ z)`. -/
theorem translation_mul_eq_mul_translation (g : T.poincare.Symmetry) (z : Spacetime) :
    T.poincare.pureTranslation z * g =
      g * T.poincare.pureTranslation
        (((T.poincare.coordinates g).1.val⁻¹ : (Spacetime →L[ℝ] Spacetime)ˣ) z) := by
  apply T.poincare.coordinates.injective
  obtain ⟨h1, h2⟩ := T.poincare.productCoordinates (T.poincare.pureTranslation z) g
  obtain ⟨h3, h4⟩ := T.poincare.productCoordinates g
    (T.poincare.pureTranslation
      (((T.poincare.coordinates g).1.val⁻¹ : (Spacetime →L[ℝ] Spacetime)ˣ) z))
  obtain ⟨t1, t2⟩ := T.poincare.translationCoordinates z
  obtain ⟨t3, t4⟩ := T.poincare.translationCoordinates
    (((T.poincare.coordinates g).1.val⁻¹ : (Spacetime →L[ℝ] Spacetime)ˣ) z)
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [h1, h3, t1, t3, one_mul, mul_one]
  · rw [h2, h4, t1, t2, t4, Units.val_one, ContinuousLinearMap.one_apply,
      lorentz_apply_inv_apply, add_comm]

/-- `U(t(z)) U(g) ψ = U(g) U(t(Λ⁻¹ z)) ψ`. -/
theorem onStates_translation_comm (g : T.poincare.Symmetry) (z : Spacetime)
    (ψ : H.carrier) :
    T.poincare.onStates (T.poincare.pureTranslation z) (T.poincare.onStates g ψ) =
      T.poincare.onStates g (T.poincare.onStates (T.poincare.pureTranslation
        (((T.poincare.coordinates g).1.val⁻¹ : (Spacetime →L[ℝ] Spacetime)ˣ) z)) ψ) := by
  rw [← ContinuousLinearMap.comp_apply, ← T.poincare.composition,
    translation_mul_eq_mul_translation, T.poincare.composition,
    ContinuousLinearMap.comp_apply]

/-- `⟨U(g) ψ, T(z) U(g) ψ⟩ = ⟨ψ, T(Λ⁻¹ z) ψ⟩`. -/
theorem inner_translation_onStates (g : T.poincare.Symmetry) (z : Spacetime)
    (ψ : H.carrier) :
    inner ℂ (T.poincare.onStates g ψ)
        (T.translations.operator z (T.poincare.onStates g ψ)) =
      inner ℂ ψ (T.translations.operator
        (((T.poincare.coordinates g).1.val⁻¹ : (Spacetime →L[ℝ] Spacetime)ˣ) z) ψ) := by
  rw [← T.translationCompatibility, ← T.translationCompatibility,
    onStates_translation_comm]
  let V : H.carrier →ₗᵢ[ℂ] H.carrier :=
    ⟨(T.poincare.onStates g).toLinearMap, T.poincare.unitary g⟩
  exact V.inner_map_map _ _

/-- **Poincaré covariance of the diagonal spectral measures**, from the public
axioms: `μ_{U(g) ψ} = ((Λ⁻¹)†)_* μ_ψ`. -/
theorem diagonal_onStates (hT : T.W0) (g : T.poincare.Symmetry) (ψ : H.carrier) :
    T.energyMomentum.diagonal (T.poincare.onStates g ψ) =
      (T.energyMomentum.diagonal ψ).map (ContinuousLinearMap.adjoint
        ((((T.poincare.coordinates g).1.val⁻¹ : (Spacetime →L[ℝ] Spacetime)ˣ) :
          Spacetime →L[ℝ] Spacetime))) := by
  apply Measure.ext_of_charFun
  funext z
  have hR : charFun ((T.energyMomentum.diagonal ψ).map (ContinuousLinearMap.adjoint
        ((((T.poincare.coordinates g).1.val⁻¹ : (Spacetime →L[ℝ] Spacetime)ˣ) :
          Spacetime →L[ℝ] Spacetime)))) z =
      charFun (T.energyMomentum.diagonal ψ)
        (((T.poincare.coordinates g).1.val⁻¹ : (Spacetime →L[ℝ] Spacetime)ˣ) z) := by
    rw [charFun_apply, charFun_apply,
      integral_map (ContinuousLinearMap.continuous _).aemeasurable]
    · simp only [ContinuousLinearMap.adjoint_inner_left]
    · exact (show Continuous fun y : Spacetime => Complex.exp (↑(inner ℝ y z) * Complex.I) by
        fun_prop).aestronglyMeasurable
  rw [hR, hT.spectralRepresentation, hT.spectralRepresentation, inner_translation_onStates]

end YangMillsMassGap
