import Mathlib

/-!
# Law of total covariance and the RG transfer of clustering

For a probability measure `μ`, a sub-σ-algebra `m` (the coarse variables of a
renormalization-group step) and `X, Y ∈ L²(μ)`, with `X_G = μ[X | m]`:

  `Cov(X, Y) = Cov(X_G, Y_G) + ∫ C_G(X, Y) dμ`,  `C_G(X, Y) = μ[XY | m] − X_G · Y_G`.

Consequently an infrared estimate on the coarse covariance and an integrated
ultraviolet estimate on the conditional covariance combine to clustering of the
original measure, at rate `min m₁ m₂` (`abs_cov_le_of_RG_bounds`).

Caveat for applications: `X_G` and `Y_G` are no longer local observables in
general, so the infrared hypothesis concerns these coarse-grained (possibly
nonlocal) functions; locality of the conditional kernel is what makes `d(X, Y)`
meaningful for them.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.RG

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Covariance under `μ`. -/
def cov (μ : @Measure Ω m₀) (X Y : Ω → ℝ) : ℝ :=
  ∫ ω, X ω * Y ω ∂μ - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)

/-- Conditional covariance `μ[XY | m] − μ[X | m] · μ[Y | m]`. -/
def condCov (m : MeasurableSpace Ω) (μ : @Measure Ω m₀) (X Y : Ω → ℝ) : Ω → ℝ :=
  fun ω => (μ[(fun ω => X ω * Y ω) | m]) ω - (μ[X | m]) ω * (μ[Y | m]) ω

/-- **Law of total covariance** in `L²`. -/
theorem cov_eq_cov_condExp_add_integral_condCov [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov μ X Y = cov μ (μ[X | m]) (μ[Y | m]) + ∫ ω, condCov m μ X Y ω ∂μ := by
  have hXG : MemLp (μ[X | m]) 2 μ := hX.condExp (by norm_num)
  have hYG : MemLp (μ[Y | m]) 2 μ := hY.condExp (by norm_num)
  have hG : Integrable (fun ω => (μ[X | m]) ω * (μ[Y | m]) ω) μ := hXG.integrable_mul hYG
  have h1 : ∫ ω, condCov m μ X Y ω ∂μ =
      ∫ ω, X ω * Y ω ∂μ - ∫ ω, (μ[X | m]) ω * (μ[Y | m]) ω ∂μ := by
    simp only [condCov]
    rw [integral_sub integrable_condExp hG, integral_condExp hm]
  have h2 : cov μ (μ[X | m]) (μ[Y | m]) =
      ∫ ω, (μ[X | m]) ω * (μ[Y | m]) ω ∂μ - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) := by
    unfold cov
    rw [integral_condExp hm, integral_condExp hm]
  rw [h1, h2]
  unfold cov
  ring

/-- **RG transfer of clustering.** An infrared bound on the coarse covariance and
an integrated ultraviolet bound on the conditional covariance give clustering of
the original measure at rate `min m₁ m₂`. -/
theorem abs_cov_le_of_RG_bounds [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {C₁ C₂ m₁ m₂ d : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hd : 0 ≤ d)
    (hIR : |cov μ (μ[X | m]) (μ[Y | m])| ≤ C₁ * Real.exp (-(m₁ * d)))
    (hUV : ∫ ω, |condCov m μ X Y ω| ∂μ ≤ C₂ * Real.exp (-(m₂ * d))) :
    |cov μ X Y| ≤ (C₁ + C₂) * Real.exp (-(min m₁ m₂ * d)) := by
  rw [cov_eq_cov_condExp_add_integral_condCov hm hX hY]
  have e1 : Real.exp (-(m₁ * d)) ≤ Real.exp (-(min m₁ m₂ * d)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left m₁ m₂) hd))
  have e2 : Real.exp (-(m₂ * d)) ≤ Real.exp (-(min m₁ m₂ * d)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right m₁ m₂) hd))
  have h1 : |cov μ (μ[X | m]) (μ[Y | m])| ≤ C₁ * Real.exp (-(min m₁ m₂ * d)) :=
    hIR.trans (mul_le_mul_of_nonneg_left e1 hC₁)
  have h2 : |∫ ω, condCov m μ X Y ω ∂μ| ≤ C₂ * Real.exp (-(min m₁ m₂ * d)) :=
    (abs_integral_le_integral_abs).trans (hUV.trans (mul_le_mul_of_nonneg_left e2 hC₂))
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  rw [abs_le, add_mul]
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

end YangMillsMassGap.RG
