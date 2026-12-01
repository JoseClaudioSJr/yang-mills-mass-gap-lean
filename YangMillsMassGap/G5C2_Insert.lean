import YangMillsMassGap.G5C2_Gap

/-!
# G5-C2 (part 6a): expectations of slice observables as cyclic kernel integrals

**Theorem** (`ym_integral_prod_slices`). For `β ≥ 0` and bounded measurable real observables
`F_t` of the time slices `V_t`, `t ∈ ℤ/L`,

  `E_β[Π_t F_t(V_t)] = Z_β⁻¹ ∫ Π_t F_t(V_t) K_β(V_t, V_{t+1}) Π_t dV_t`,   `V_L = V_0`,

where `E_β` is the expectation under the finite-volume SU(2) Wilson measure `ymMeasure β`. This is
the integral form of `E_β[Π_t F_t] = tr(F_0 T F_1 T ⋯ F_{L−1} T) / tr(T^L)`, with `F_t` acting by
multiplication. The general statement (`ym_integral_slices`) allows any bounded measurable
function `G` of all the slices `(V_t)_t`; `integral_insert_cyclic` is the unnormalized identity
`∫ G(V(U)) e^{−S_β(U)} dU = ∫ G(V) Π_t K_β(V_t, V_{t+1}) dV`, proved like `partition_eq_cyclic`
(slices, the measure-preserving map `U ↦ (V, W)`, Fubini, and integration of the temporal links).

Limitations: observables depend only on the spatial links of slices (temporal links are integrated
out); `T^L` and traces are not formalized as operators (only the integral identity); finite `L`.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C

noncomputable section

namespace YangMillsMassGap.G5C2

variable {L : ℕ} [NeZero L]

theorem abs_sliceWeight_le_one {β : ℝ} (hβ : 0 ≤ β)
    (z : (ZMod L → SConfig L) × (ZMod L → TConfig L)) : |sliceWeight β z| ≤ 1 := by
  unfold sliceWeight
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (Finset.sum_nonneg fun t _ =>
    add_nonneg (sAction_nonneg _) (tAction_nonneg _ _ _))))

/-- **Insertion of a slice observable**: `∫ G(V(U)) e^{−S_β(U)} dU = ∫ G(V) Π_t K_β(V_t, V_{t+1}) dV`
for bounded measurable `G`. -/
theorem integral_insert_cyclic {β : ℝ} (hβ : 0 ≤ β) (G : (ZMod L → SConfig L) → ℝ)
    (hG : Measurable G) {C : ℝ} (hC : ∀ V, |G V| ≤ C) :
    ∫ U, G (sliceV U) * boltz β U ∂(haarConfig (Site := Torus4D L)) =
      ∫ V, G V * ∏ t : ZMod L, kernel β (V t) (V (t + 1))
        ∂(Measure.pi fun _ : ZMod L => sHaar (L := L)) := by
  have hgm : Measurable fun z : (ZMod L → SConfig L) × (ZMod L → TConfig L) =>
      G z.1 * sliceWeight β z :=
    (hG.comp measurable_fst).mul (continuous_sliceWeight β).measurable
  have hint : Integrable (fun z : (ZMod L → SConfig L) × (ZMod L → TConfig L) =>
      G z.1 * sliceWeight β z)
      ((Measure.pi fun _ : ZMod L => sHaar (L := L)).prod
        (Measure.pi fun _ : ZMod L => tHaar (L := L))) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable C (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sliceWeight_le_one hβ z)).trans (hC z.1)
  have h := integral_map (μ := haarConfig (Site := Torus4D L)) measurable_slices.aemeasurable
    hgm.aestronglyMeasurable
  rw [haarConfig_map_slices] at h
  have hinner : ∀ V : ZMod L → SConfig L,
      ∫ W, G V * sliceWeight β (V, W) ∂(Measure.pi fun _ : ZMod L => tHaar (L := L)) =
        G V * ∏ t, kernel β (V t) (V (t + 1)) := fun V => by
    rw [integral_const_mul, integral_sliceWeight]
  calc ∫ U, G (sliceV U) * boltz β U ∂(haarConfig (Site := Torus4D L))
      = ∫ U, G (slices U).1 * sliceWeight β (slices U) ∂(haarConfig (Site := Torus4D L)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun U => by
          show G (sliceV U) * boltz β U = G (slices U).1 * sliceWeight β (slices U)
          rw [boltz_eq_sliceWeight]
          rfl)
    _ = ∫ z, G z.1 * sliceWeight β z ∂((Measure.pi fun _ : ZMod L => sHaar (L := L)).prod
          (Measure.pi fun _ : ZMod L => tHaar (L := L))) := h.symm
    _ = ∫ V, ∫ W, G V * sliceWeight β (V, W) ∂(Measure.pi fun _ : ZMod L => tHaar (L := L))
          ∂(Measure.pi fun _ : ZMod L => sHaar (L := L)) := integral_prod _ hint
    _ = ∫ V, G V * ∏ t : ZMod L, kernel β (V t) (V (t + 1))
          ∂(Measure.pi fun _ : ZMod L => sHaar (L := L)) :=
        integral_congr_ae (Filter.Eventually.of_forall hinner)

/-- **Expectation of a slice observable** under the Wilson measure:
`E_β[G(V)] = Z_β⁻¹ ∫ G(V) Π_t K_β(V_t, V_{t+1}) dV`. -/
theorem ym_integral_slices {β : ℝ} (hβ : 0 ≤ β) (G : (ZMod L → SConfig L) → ℝ)
    (hG : Measurable G) {C : ℝ} (hC : ∀ V, |G V| ≤ C) :
    ∫ U, G (sliceV U) ∂(ymMeasure (Site := Torus4D L) β) =
      (partition (Site := Torus4D L) β)⁻¹ *
        ∫ V, G V * ∏ t : ZMod L, kernel β (V t) (V (t + 1))
          ∂(Measure.pi fun _ : ZMod L => sHaar (L := L)) := by
  have hw : Measurable fun U : GaugeConfig (Torus4D L) => ENNReal.ofReal (boltz β U) :=
    ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable
  rw [ymMeasure, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hw
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_insert_cyclic hβ G hG hC, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (partition_pos (Site := Torus4D L) hβ).le, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have hb : 0 ≤ boltz β U := (Real.exp_pos _).le
  show (ENNReal.ofReal (boltz β U)).toReal • G (sliceV U) = G (sliceV U) * boltz β U
  rw [ENNReal.toReal_ofReal hb, smul_eq_mul, mul_comm]

/-- **Correlations of observables at fixed times** (integral form of
`E_β[Π_t F_t] = tr(F_0 T ⋯ F_{L−1} T) / Z_β`). -/
theorem ym_integral_prod_slices {β : ℝ} (hβ : 0 ≤ β) (F : ZMod L → SConfig L → ℝ)
    (hF : ∀ t, Measurable (F t)) {C : ℝ} (hC : ∀ t V, |F t V| ≤ C) :
    ∫ U, ∏ t : ZMod L, F t (sliceV U t) ∂(ymMeasure (Site := Torus4D L) β) =
      (partition (Site := Torus4D L) β)⁻¹ *
        ∫ V, ∏ t : ZMod L, (F t (V t) * kernel β (V t) (V (t + 1)))
          ∂(Measure.pi fun _ : ZMod L => sHaar (L := L)) := by
  have hG : Measurable fun V : ZMod L → SConfig L => ∏ t : ZMod L, F t (V t) :=
    Finset.measurable_prod _ fun t _ => (hF t).comp (measurable_pi_apply t)
  have hGC : ∀ V : ZMod L → SConfig L, |∏ t : ZMod L, F t (V t)| ≤ ∏ _t : ZMod L, C := by
    intro V
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun t _ => abs_nonneg _) fun t _ => hC t (V t)
  have h := ym_integral_slices hβ (fun V : ZMod L → SConfig L => ∏ t : ZMod L, F t (V t)) hG hGC
  rw [h]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  exact (Finset.prod_mul_distrib).symm

end YangMillsMassGap.G5C2
