import MassGapBridge.OSHolo

/-!
# Phase 2.6, Mission A (part 3a): bump kernels and bumped letters

Tools for passing from sharp-time OS vectors to time-smeared ones:

* `σ n`: the normalized smooth bump of radius `1/(n+1)` on `ℝ` (`ContDiffBump.normed`):
  nonnegative, total integral `1`, vanishing outside `(-1/(n+1), 1/(n+1))`;
* `bK n τ t = ∏ j, σ n (τ j - t j)`: the product kernel on `Fin m → ℝ`, integral `1`;
* `tendsto_integral_mul_bK`: approximate identity, `∫ W t · bK n τ t dt → W τ` for continuous
  bounded `W`;
* `bumpT n t h = σ n (time · - t) · h`: a letter multiplied by a time bump (Schwartz, via
  `SchwartzMap.smulLeftCLM`), and `bumpWord n t u` letter by letter.

Seed-independent and purely analytic.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set Real YangMills YangMills.Hierarchy
  YangMillsMassGap MassGapBridge.Tube
open scoped ContDiff

/-! ## A. The bump kernel -/

section Kernel

/-- The bump of radius `1/(n+1)` centred at `0`. -/
def bumpN (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (2 * (n + 1))
  rOut := 1 / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < n + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) h]
    linarith

/-- The normalized bump `σ n`. -/
def σb (n : ℕ) : ℝ → ℝ := (bumpN n).normed volume

theorem σb_nonneg (n : ℕ) (r : ℝ) : 0 ≤ σb n r := (bumpN n).nonneg_normed r

theorem integral_σb (n : ℕ) : ∫ r, σb n r = 1 := (bumpN n).integral_normed

theorem continuous_σb (n : ℕ) : Continuous (σb n) := (bumpN n).continuous_normed

theorem integrable_σb (n : ℕ) : Integrable (σb n) := (bumpN n).integrable_normed

theorem contDiff_σb (n : ℕ) : ContDiff ℝ ∞ (σb n) := (bumpN n).contDiff_normed

theorem hasCompactSupport_σb (n : ℕ) : HasCompactSupport (σb n) :=
  (bumpN n).hasCompactSupport_normed

theorem σb_eq_zero (n : ℕ) {r : ℝ} (h : 1 / ((n : ℝ) + 1) ≤ |r|) : σb n r = 0 := by
  have hs := (bumpN n).support_normed_eq (μ := volume)
  have : r ∉ Function.support (σb n) := by
    rw [σb, hs, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
    exact h
  simpa [Function.mem_support] using this

/-- The product kernel on `Fin m → ℝ`. -/
def bK (n : ℕ) {m : ℕ} (τ t : Fin m → ℝ) : ℝ := ∏ j, σb n (τ j - t j)

theorem bK_nonneg (n : ℕ) {m : ℕ} (τ t : Fin m → ℝ) : 0 ≤ bK n τ t :=
  Finset.prod_nonneg fun j _ => σb_nonneg n _

theorem continuous_bK (n : ℕ) {m : ℕ} :
    Continuous fun p : (Fin m → ℝ) × (Fin m → ℝ) => bK n p.1 p.2 := by
  unfold bK
  refine continuous_finsetProd _ fun j _ => (continuous_σb n).comp ?_
  fun_prop

theorem integrable_bK (n : ℕ) {m : ℕ} (τ : Fin m → ℝ) : Integrable (bK n τ) := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin m => (volume : Measure ℝ))
    (f := fun j r => σb n (τ j - r)) fun j => (integrable_σb n).comp_sub_left (τ j)
  exact h

theorem integral_bK (n : ℕ) {m : ℕ} (τ : Fin m → ℝ) : ∫ t, bK n τ t = 1 := by
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin m => (volume : Measure ℝ))
    (fun j r => σb n (τ j - r))
  rw [← volume_pi] at h
  simp only [bK]
  rw [h]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [integral_sub_left_eq_self (σb n) volume (τ j), integral_σb]

theorem bK_eq_zero_of (n : ℕ) {m : ℕ} {τ t : Fin m → ℝ} (j : Fin m)
    (h : 1 / ((n : ℝ) + 1) ≤ |τ j - t j|) : bK n τ t = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ j) (σb_eq_zero n h)

/-- **Approximate identity on `Fin m → ℝ`.** -/
theorem tendsto_integral_mul_bK {m : ℕ} {W : (Fin m → ℝ) → ℂ} (hW : Continuous W) {B : ℝ}
    (hB : ∀ t, ‖W t‖ ≤ B) (τ : Fin m → ℝ) :
    Tendsto (fun n : ℕ => ∫ t, W t * (bK n τ t : ℂ)) atTop (𝓝 (W τ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 hW τ (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn => ?_⟩
  have hKc : Continuous (bK n τ) :=
    (continuous_bK n).comp (continuous_const.prodMk continuous_id)
  have hint : Integrable (fun t => W t * (bK n τ t : ℂ)) := by
    refine Integrable.mono' ((integrable_bK n τ).const_mul B) ?_ (Eventually.of_forall fun t => ?_)
    · exact (hW.mul (continuous_ofReal.comp hKc)).aestronglyMeasurable
    · rw [norm_mul, norm_real, Real.norm_of_nonneg (bK_nonneg n τ t)]
      exact mul_le_mul_of_nonneg_right (hB t) (bK_nonneg n τ t)
  have hintK : Integrable (fun t => W τ * (bK n τ t : ℂ)) :=
    ((integrable_bK n τ).ofReal).const_mul _
  have e : W τ = ∫ t, W τ * (bK n τ t : ℂ) := by
    rw [integral_const_mul, integral_complex_ofReal, integral_bK, ofReal_one, mul_one]
  rw [dist_eq_norm]
  conv_lhs => rw [e, ← integral_sub hint hintK]
  have hbound : ∀ t, ‖W t * (bK n τ t : ℂ) - W τ * (bK n τ t : ℂ)‖ ≤ ε / 2 * bK n τ t := by
    intro t
    rw [← sub_mul, norm_mul, norm_real, Real.norm_of_nonneg (bK_nonneg n τ t)]
    by_cases hK : bK n τ t = 0
    · rw [hK]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (bK_nonneg n τ t)
      have hclose : dist t τ < δ := by
        rw [dist_pi_lt_iff hδ]
        intro j
        by_contra hj
        push_neg at hj
        apply hK
        refine bK_eq_zero_of n j ?_
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          gcongr
        rw [Real.dist_eq, abs_sub_comm] at hj
        linarith
      exact (le_of_lt (by simpa [dist_eq_norm] using hcont t hclose))
  calc ‖∫ t, (W t * (bK n τ t : ℂ) - W τ * (bK n τ t : ℂ))‖
      ≤ ∫ t, ε / 2 * bK n τ t :=
        norm_integral_le_of_norm_le ((integrable_bK n τ).const_mul _)
          (Eventually.of_forall hbound)
    _ = ε / 2 := by rw [integral_const_mul, integral_bK, mul_one]
    _ < ε := half_lt_self hε

/-- Products over `Fin N` of terms that are trivial below `m`. -/
theorem prod_ite_ge {N m l : ℕ} (h : N = m + l) (G : ℕ → ℂ) :
    ∏ p : Fin N, (if m ≤ (p : ℕ) then G p else 1) = ∏ j : Fin l, G (m + j) := by
  subst h
  rw [Fin.prod_univ_add]
  have h1 : ∏ i : Fin m, (if m ≤ ((Fin.castAdd l i : Fin (m + l)) : ℕ) then
      G (Fin.castAdd l i : Fin (m + l)) else 1) = 1 :=
    Finset.prod_eq_one fun i _ => by simp [Fin.coe_castAdd, Nat.not_le.2 i.isLt]
  rw [h1, one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Fin.coe_natAdd]

end Kernel

/-! ## B. Bumped letters -/

section Letters

/-- The time bump around `t`, as a multiplier on spacetime. -/
def bmult (n : ℕ) (t : ℝ) : Spacetime → ℂ := fun y => ((σb n (time y - t) : ℝ) : ℂ)

theorem hasTemperateGrowth_bmult (n : ℕ) (t : ℝ) : (bmult n t).HasTemperateGrowth := by
  have h1 : (fun r : ℝ => ((σb n (r - t) : ℝ) : ℂ)).HasTemperateGrowth := by
    refine HasCompactSupport.hasTemperateGrowth ?_ ?_
    · have hc := ((hasCompactSupport_σb n).comp_homeomorph (Homeomorph.subRight t)).comp_left
        (g := Complex.ofReal) (by simp)
      exact hc
    · exact ofRealCLM.contDiff.comp ((contDiff_σb n).comp (contDiff_id.sub contDiff_const))
  have h2 : (fun y : Spacetime => time y).HasTemperateGrowth := by
    have : (fun y : Spacetime => time y) = ⇑(EuclideanSpace.proj timeAxis : Spacetime →L[ℝ] ℝ) := by
      funext y; rfl
    rw [this]
    exact ContinuousLinearMap.hasTemperateGrowth _
  exact h1.comp h2

/-- A letter multiplied by the time bump around `t`. -/
def bumpT (n : ℕ) (t : ℝ) (h : TestFunction) : TestFunction :=
  SchwartzMap.smulLeftCLM ℂ (bmult n t) h

theorem bumpT_apply (n : ℕ) (t : ℝ) (h : TestFunction) (y : Spacetime) :
    bumpT n t h y = ((σb n (time y - t) : ℝ) : ℂ) * h y := by
  rw [bumpT, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bmult n t)]
  rfl

variable {Labels : FieldLabels}

/-- Letter-by-letter bumped word. -/
def bumpWord (n : ℕ) : (ℕ → ℝ) → List (Labels.carrier × TestFunction) →
    List (Labels.carrier × TestFunction)
  | _, [] => []
  | t, a :: u => (a.1, bumpT n (t 0) a.2) :: bumpWord n (fun i => t (i + 1)) u

@[simp] theorem length_bumpWord (n : ℕ) (t : ℕ → ℝ) (u : List (Labels.carrier × TestFunction)) :
    (bumpWord n t u).length = u.length := by
  induction u generalizing t with
  | nil => rfl
  | cons a u ih => simp [bumpWord, ih]

theorem getElem_bumpWord (n : ℕ) (t : ℕ → ℝ) (u : List (Labels.carrier × TestFunction)) (i : ℕ)
    (hi : i < (bumpWord n t u).length) :
    (bumpWord n t u)[i] =
      ((u[i]'(by simpa using hi)).1, bumpT n (t i) (u[i]'(by simpa using hi)).2) := by
  induction u generalizing t i with
  | nil => simp at hi
  | cons a u ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [bumpWord, List.getElem_cons_succ]
      exact ih (fun i => t (i + 1)) i (by simpa using hi)

end Letters

end MassGapBridge.Euclid
