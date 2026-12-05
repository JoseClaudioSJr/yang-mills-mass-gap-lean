import YangMillsMassGap.G5C5_SingleLink

/-!
# G7 — Single-link conditional expectations commute for links without a common plaquette

For the finite-volume SU(2) Wilson measure, `linkExp β ℓ` (G5-C5.1) is the conditional
expectation given all links other than `ℓ` (`dlr_mul`). If two distinct links `e`, `f` share no
plaquette, the local energy at `e` does not see `U_f` and vice versa, so the two single-link
updates commute:

* `localEnergy_update_of_noShared`, `Zloc_update_of_noShared`: locality of the local energy and
  of the local partition function;
* `linkExp_comm`: `linkExp β e (linkExp β f F) = linkExp β f (linkExp β e F)` for bounded
  measurable `F` (Fubini on `SU(2) × SU(2)`).

This is the function-level input for the angle constant `c_ef = 0` of non-neighbouring pairs in
the angle criterion (`Angle.inner_sub_nonneg_of_comm`). The bridge from `linkExp` to the `L²`
projection `Gibbs.condProj` is not formalized here.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G7

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C5

variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]

/-- The links `e` and `f` share no plaquette (as seen from `e`). -/
def NoSharedPlaq (e f : Link Site) : Prop :=
  ∀ p : Plaquette Site, e ∈ plaqLinkSet p → f ∉ plaqLinkSet p

/-- The local energy at `e` does not depend on the value on a link `f` sharing no plaquette
with `e`. -/
theorem localEnergy_update_of_noShared {e f : Link Site} (hef : e ≠ f)
    (hns : NoSharedPlaq e f) (β : ℝ) (U : GaugeConfig Site) (h g : SU2) :
    localEnergy β e (Function.update U f h) g = localEnergy β e U g := by
  unfold localEnergy
  refine congrArg (fun t => β * t) (Finset.sum_congr rfl fun p hp => ?_)
  have he : e ∈ plaqLinkSet p := by
    simp only [plaqsAt, Finset.mem_filter] at hp
    exact hp.2
  rw [Function.update_comm (Ne.symm hef) h g U]
  exact plaqTerm_update_of_not_mem (hns p he) _ h

theorem Zloc_update_of_noShared {e f : Link Site} (hef : e ≠ f) (hns : NoSharedPlaq e f)
    (β : ℝ) (U : GaugeConfig Site) (h : SU2) :
    Zloc β e (Function.update U f h) = Zloc β e U := by
  unfold Zloc
  simp only [localEnergy_update_of_noShared hef hns]

/-- **Commutation of single-link conditional expectations** for two distinct links that share
no plaquette. -/
theorem linkExp_comm {β : ℝ} (hβ : 0 ≤ β) {e f : Link Site} (hef : e ≠ f)
    (hns : NoSharedPlaq e f) (hns' : NoSharedPlaq f e)
    {F : GaugeConfig Site → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ V, |F V| ≤ C)
    (U : GaugeConfig Site) :
    linkExp β e (linkExp β f F) U = linkExp β f (linkExp β e F) U := by
  set Φ : SU2 → SU2 → ℝ := fun g h =>
    Real.exp (-localEnergy β e U g) * Real.exp (-localEnergy β f U h) *
      F (Function.update (Function.update U e g) f h) with hΦ
  -- left side as a double integral
  have hL : linkExp β e (linkExp β f F) U
      = (∫ g, ∫ h, Φ g h ∂haarSU2 ∂haarSU2) / (Zloc β e U * Zloc β f U) := by
    have hin : ∀ g, Real.exp (-localEnergy β e U g) * linkExp β f F (Function.update U e g)
        = (∫ h, Φ g h ∂haarSU2) / Zloc β f U := by
      intro g
      simp only [linkExp, linkNum, localEnergy_update_of_noShared (Ne.symm hef) hns',
        Zloc_update_of_noShared (Ne.symm hef) hns', hΦ]
      rw [← mul_div_assoc, ← integral_const_mul]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun h => by ring)
    rw [linkExp, linkNum, integral_congr_ae (ae_of_all _ hin), integral_div, div_div,
      mul_comm (Zloc β f U)]
  -- right side as a double integral (in the other order)
  have hR : linkExp β f (linkExp β e F) U
      = (∫ h, ∫ g, Φ g h ∂haarSU2 ∂haarSU2) / (Zloc β e U * Zloc β f U) := by
    have hin : ∀ h, Real.exp (-localEnergy β f U h) * linkExp β e F (Function.update U f h)
        = (∫ g, Φ g h ∂haarSU2) / Zloc β e U := by
      intro h
      simp only [linkExp, linkNum, localEnergy_update_of_noShared hef hns,
        Zloc_update_of_noShared hef hns, hΦ, Function.update_comm (Ne.symm hef)]
      rw [← mul_div_assoc, ← integral_const_mul]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun g => by ring)
    rw [linkExp, linkNum, integral_congr_ae (ae_of_all _ hin), integral_div, div_div]
  -- Fubini
  have hmeas : Measurable fun q : SU2 × SU2 => Φ q.1 q.2 :=
    (((Real.measurable_exp.comp (measurable_localEnergy_left β e U).neg).comp
        measurable_fst).mul
      ((Real.measurable_exp.comp (measurable_localEnergy_left β f U).neg).comp
        measurable_snd)).mul
      (hF.comp ((measurable_update_link f).comp
        (((measurable_update U).comp measurable_fst).prodMk measurable_snd)))
  have hint : Integrable (Function.uncurry Φ) (haarSU2.prod haarSU2) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q => ?_)
    show ‖Φ q.1 q.2‖ ≤ C
    simp only [hΦ]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)]
    have h1 := exp_neg_localEnergy_le_one hβ e U q.1
    have h2 := exp_neg_localEnergy_le_one hβ f U q.2
    have h3 := hC (Function.update (Function.update U e q.1) f q.2)
    have h6 := (Real.exp_pos (-localEnergy β f U q.2)).le
    calc Real.exp (-localEnergy β e U q.1) * Real.exp (-localEnergy β f U q.2) *
          |F (Function.update (Function.update U e q.1) f q.2)| ≤ 1 * 1 * C :=
          mul_le_mul (mul_le_mul h1 h2 h6 zero_le_one) h3 (abs_nonneg _) (by norm_num)
      _ = C := by ring
  rw [hL, hR, integral_integral_swap hint]

end YangMillsMassGap.G7
