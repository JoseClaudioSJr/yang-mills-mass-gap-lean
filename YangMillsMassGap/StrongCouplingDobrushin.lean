import YangMillsMassGap.DobrushinInfluence

/-!
# Strong coupling: uniform small-beta Dobrushin criterion

This file formalizes a volume-independent deterministic criterion. If the total
local influence in each row is bounded by D * (exp (2*M*beta) - 1), and
interacting blocks are at distance at most R, then sufficiently small beta
implies a weighted Dobrushin condition. The existing comparison theorem then
gives exponential decay from a localized perturbation.

Important: the Wilson-model estimates that establish the row bound, finite
range, and the Dobrushin comparison recurrence are not proved here. Thus this
file is a reusable criterion, not yet a proof of strong-coupling decay for
four-dimensional SU(2) Yang-Mills.
-/

set_option autoImplicit false
noncomputable section

namespace YangMillsMassGap.StrongCoupling

/-- An explicit small-coupling threshold. -/
def betaThreshold (D M alpha R : Real) : Real :=
  Real.log (1 + 1 / (2 * D * Real.exp (alpha * R))) / (2 * M)

/-- Below the threshold, the weighted local activity is at most `1/(2D)`. -/
theorem activity_bound_of_small_beta {D M alpha R beta : Real}
    (hD : 0 < D) (hM : 0 < M)
    (hsmall : beta ≤ betaThreshold D M alpha R) :
    (Real.exp (2 * M * beta) - 1) * Real.exp (alpha * R) ≤ 1 / (2 * D) := by
  unfold betaThreshold at hsmall
  have hden : 0 < 2 * M := by positivity
  have harg : 0 < 1 + 1 / (2 * D * Real.exp (alpha * R)) := by positivity
  have hmul : 2 * M * beta ≤
      Real.log (1 + 1 / (2 * D * Real.exp (alpha * R))) := by
    apply (le_div_iff₀ hden).mp at hsmall
    nlinarith
  have hexp : Real.exp (2 * M * beta) ≤
      1 + 1 / (2 * D * Real.exp (alpha * R)) := by
    calc
      Real.exp (2 * M * beta) ≤
          Real.exp (Real.log (1 + 1 / (2 * D * Real.exp (alpha * R)))) :
            Real.exp_le_exp.mpr hmul
      _ = 1 + 1 / (2 * D * Real.exp (alpha * R)) := Real.exp_log harg
  have hact : Real.exp (2 * M * beta) - 1 ≤
      1 / (2 * D * Real.exp (alpha * R)) := by linarith
  have hprod := mul_le_mul_of_nonneg_right hact (Real.exp_pos (alpha * R)).le
  have hcancel : (1 / (2 * D * Real.exp (alpha * R))) * Real.exp (alpha * R) =
      1 / (2 * D) := by
    field_simp
  calc
    (Real.exp (2 * M * beta) - 1) * Real.exp (alpha * R)
        ≤ 1 / (2 * D * Real.exp (alpha * R)) * Real.exp (alpha * R) := hprod
    _ = 1 / (2 * D) := hcancel

/-- Uniform local row and range bounds imply the weighted Dobrushin condition.
The finite type may vary with volume; the constants D, M, alpha and R do not. -/
theorem weighted_row_bound_of_small_beta {I : Type*} [Fintype I]
    (d : I → I → Real) (c : I → I → Real)
    {D M alpha R beta : Real} (hD : 0 < D) (hM : 0 < M)
    (halpha : 0 ≤ alpha) (hsmall : beta ≤ betaThreshold D M alpha R)
    (hc : ∀ x y, 0 ≤ c x y)
    (hrow : ∀ x, (∑ y, c x y) ≤ D * (Real.exp (2 * M * beta) - 1))
    (hrange : ∀ x y, c x y = 0 ∨ d x y ≤ R) :
    ∀ x, ∑ y, c x y * Real.exp (alpha * d x y) ≤ 1 / 2 := by
  have hactivity := activity_bound_of_small_beta hD hM hsmall
  intro x
  have hterm : ∀ y, c x y * Real.exp (alpha * d x y) ≤
      c x y * Real.exp (alpha * R) := by
    intro y
    rcases hrange x y with hzero | hdist
    · simp [hzero]
    · have hexp : Real.exp (alpha * d x y) ≤ Real.exp (alpha * R) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist halpha)
      exact mul_le_mul_of_nonneg_left hexp (hc x y)
  calc
    ∑ y, c x y * Real.exp (alpha * d x y)
        ≤ ∑ y, c x y * Real.exp (alpha * R) :=
          Finset.sum_le_sum fun y _ => hterm y
    _ = (∑ y, c x y) * Real.exp (alpha * R) := by rw [← Finset.sum_mul]
    _ ≤ D * (Real.exp (2 * M * beta) - 1) * Real.exp (alpha * R) :=
      mul_le_mul_of_nonneg_right (hrow x) (Real.exp_pos _).le
    _ ≤ 1 / 2 := by
      calc
        D * (Real.exp (2 * M * beta) - 1) * Real.exp (alpha * R)
            = D * ((Real.exp (2 * M * beta) - 1) * Real.exp (alpha * R)) := by ring
        _ ≤ D * (1 / (2 * D)) := mul_le_mul_of_nonneg_left hactivity hD.le
        _ = 1 / 2 := by field_simp

/-- Localized perturbations decay exponentially with a volume-independent
prefactor, provided the standard Dobrushin comparison recurrence holds. -/
theorem decay_of_localized_perturbation {I : Type*} [Fintype I] [Nonempty I]
    (d : I → I → Real)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hd0 : ∀ x, d x x = 0)
    (c : I → I → Real)
    {D M alpha R beta : Real} (hD : 0 < D) (hM : 0 < M)
    (halpha : 0 ≤ alpha) (hsmall : beta ≤ betaThreshold D M alpha R)
    (hc : ∀ x y, 0 ≤ c x y)
    (hrow : ∀ x, (∑ y, c x y) ≤ D * (Real.exp (2 * M * beta) - 1))
    (hrange : ∀ x y, c x y = 0 ∨ d x y ≤ R)
    (delta b : I → Real) (hdelta : ∀ x, 0 ≤ delta x)
    (hrec : ∀ x, delta x ≤ ∑ y, c x y * delta y + b x)
    (x0 : I) (hb0 : ∀ y, y ≠ x0 → b y = 0) (hbx : 0 ≤ b x0) :
    ∀ x, delta x ≤ 2 * b x0 * Real.exp (-(alpha * d x x0)) := by
  have hrowWeighted := weighted_row_bound_of_small_beta d c hD hM halpha hsmall
    hc hrow hrange
  have hDob : ∀ x, ∑ y, c x y * Real.exp (alpha * d x y) ≤ 1 - (1 / 2 : Real) := by
    intro x
    simpa using hrowWeighted x
  have hdec := Dobrushin.decay_of_influence d htri hd0 c hc halpha
    (by norm_num : (0 : Real) < 1 / 2) hDob delta b hdelta hrec x0 hb0 hbx
  intro x
  calc
    delta x ≤ b x0 / (1 / 2) * Real.exp (-(alpha * d x x0)) := hdec x
    _ = 2 * b x0 * Real.exp (-(alpha * d x x0)) := by ring

end YangMillsMassGap.StrongCoupling