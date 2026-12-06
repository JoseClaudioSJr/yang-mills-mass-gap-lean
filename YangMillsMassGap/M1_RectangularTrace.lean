import YangMillsMassGap.G5C2_Partition

/-!
# M1.5 — Geometry-independent cyclic integral

A finite periodic time direction with a fixed spatial configuration space and a
fixed space of temporal links. No assumption that spatial and temporal extents
coincide. The factorization below is only the Fubini/cyclic step of the Wilson
trace identity; it does NOT identify the integral with an operator trace or
prove the rectangular Wilson link reindexing.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace YangMillsMassGap.M1

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The one-step kernel, after integration of temporal links. -/
def rectKernel (ν : Measure Y) (m : X → ℝ) (B : X → X → Y → ℝ)
    (u v : X) : ℝ :=
  (m u * m v) * ∫ w, B u v w ∂ν

variable {n : ℕ} [NeZero n]

/-- Split Boltzmann weight on periodic slices. The spatial weight is m². -/
def rectWeight (m : X → ℝ) (B : X → X → Y → ℝ)
    (V : ZMod n → X) (W : ZMod n → Y) : ℝ :=
  (∏ t, m (V t))^2 * ∏ t, B (V t) (V (t+1)) (W t)

/-- The half-weight of every slice occurs twice around the periodic cycle. -/
theorem rect_prod_kernel (ν : Measure Y) (m : X → ℝ)
    (B : X → X → Y → ℝ) (V : ZMod n → X) :
    (∏ t, rectKernel ν m B (V t) (V (t+1))) =
      (∏ t, m (V t))^2 * ∏ t, ∫ w, B (V t) (V (t+1)) w ∂ν := by
  unfold rectKernel
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hshift : (∏ t : ZMod n, m (V (t+1))) = ∏ t, m (V t) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun t => rfl
  rw [hshift, pow_two]

/-- Integrate each temporal link configuration independently. -/
theorem rect_integral_temporal (ν : Measure Y) [IsProbabilityMeasure ν]
    (m : X → ℝ) (B : X → X → Y → ℝ) (V : ZMod n → X) :
    (∫ W, rectWeight m B V W ∂(Measure.pi fun _ : ZMod n => ν)) =
      ∏ t, rectKernel ν m B (V t) (V (t+1)) := by
  unfold rectWeight
  rw [integral_const_mul,
    integral_fintype_prod_eq_prod (fun t w => B (V t) (V (t+1)) w),
    rect_prod_kernel]

/-- Fubini step of the rectangular transfer identity. The original Wilson
configuration must separately be identified with these split variables. -/
theorem rect_partition_cycle (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (m : X → ℝ) (B : X → X → Y → ℝ)
    (hint : Integrable (fun z : (ZMod n → X) × (ZMod n → Y) =>
      rectWeight m B z.1 z.2)
      ((Measure.pi fun _ : ZMod n => μ).prod (Measure.pi fun _ : ZMod n => ν))) :
    (∫ z, rectWeight m B z.1 z.2
      ∂((Measure.pi fun _ : ZMod n => μ).prod (Measure.pi fun _ : ZMod n => ν))) =
    ∫ V, ∏ t, rectKernel ν m B (V t) (V (t+1))
      ∂(Measure.pi fun _ : ZMod n => μ) := by
  rw [integral_prod _ hint]
  exact integral_congr_ae
    (Filter.Eventually.of_forall (rect_integral_temporal ν m B))

end YangMillsMassGap.M1

#print axioms YangMillsMassGap.M1.rect_partition_cycle
