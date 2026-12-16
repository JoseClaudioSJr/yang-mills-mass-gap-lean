import YangMillsMassGap.G5B_ProductHaar

/-!
# G5-B4: Wilson action, partition function and the finite-volume SU(2) Yang–Mills measure

Setting: a finite lattice `Site` with commuting shifts (e.g. the torus `(ZMod L)^4`); the
plaquettes are **all** canonical plaquettes `Plaquette Site` (a finite type, `6 · #sites`
of them, G5-B2); `|P| = Fintype.card (Plaquette Site)`. The coupling is `β ≥ 0` wherever a
bound needs it (hypothesis `hβ`).

* `plaqTerm U p = 1 − (1/d) Re tr U_p ∈ [0, 2]` (`plaqTerm_nonneg`, `plaqTerm_le_two`), from
  `|Re tr V| ≤ 2` for `V ∈ SU(2)` (entries of a unitary matrix have modulus `≤ 1`);
* `wilsonAction β U = β Σ_p plaqTerm U p`, with `0 ≤ S_β ≤ 2β|P|`, continuous, and gauge
  invariant (`wilsonAction_gauge`, from `trace_gauge_invariant`, G5-A);
* `Z_β = ∫ e^{−S_β} d(haar product)` satisfies **`e^{−2β|P|} ≤ Z_β ≤ 1`**
  (`partition_bounds`), because the product Haar measure is a probability (G5-B3);
* `ymMeasure β = Z_β⁻¹ · e^{−S_β} · haarConfig` is a probability measure
  (`isProbabilityMeasure_ymMeasure`) and **the weighted measure itself is gauge invariant**
  (`ymMeasure_gauge_invariant`): gauge invariance of the weight plus gauge invariance of
  the product Haar measure (G5-B3); expectations are gauge invariant
  (`integral_ymMeasure_gaugeAction`).

Scope: one finite lattice, one `β`. No infinite-volume limit, no continuum limit, no
reflection positivity, no transfer matrix, nothing about a mass gap.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G5B

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "haarConfig" => YangMillsMassGap.G5B.haarConfigG G


open YangMillsMassGap.G5A

/-- `Matrix` is a `def`, so the second countability of `Fin d → Fin d → ℂ` is not found
through it; it is needed for the Borel structure of the product `Link → G`. -/
instance : SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℂ))

/-- The gauge group is second countable (as a subspace of matrices). -/
instance : SecondCountableTopology SU2 :=
  inferInstanceAs (SecondCountableTopology
    (G.carrier : Set (Matrix (Fin d) (Fin d) ℂ)))

/-! ## `|Re tr V| ≤ d` on the gauge group -/

theorem re_trace_bounds (V : SU2) :
    -(d : ℝ) ≤ (Matrix.trace (V : Matrix (Fin d) (Fin d) ℂ)).re ∧
      (Matrix.trace (V : Matrix (Fin d) (Fin d) ℂ)).re ≤ d := by
  have hV : (V : Matrix (Fin d) (Fin d) ℂ) ∈ Matrix.unitaryGroup (Fin d) ℂ := G.le_unitary V.2
  have hb : |(Matrix.trace (V : Matrix (Fin d) (Fin d) ℂ)).re| ≤ d := by
    calc |(Matrix.trace (V : Matrix (Fin d) (Fin d) ℂ)).re|
        ≤ ‖Matrix.trace (V : Matrix (Fin d) (Fin d) ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖∑ i, (V : Matrix (Fin d) (Fin d) ℂ) i i‖ := rfl
      _ ≤ ∑ i, ‖(V : Matrix (Fin d) (Fin d) ℂ) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hV i i
      _ = d := by simp
  exact abs_le.1 hb

/-- `|Re tr V| / d ≤ 1` (also for `d = 0`, where both sides vanish). -/
theorem abs_re_trace_div_le (V : SU2) :
    |(Matrix.trace (V : Matrix (Fin d) (Fin d) ℂ)).re / d| ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
    rw [abs_div, abs_of_pos hd', div_le_one hd']
    exact abs_le.2 (re_trace_bounds V)

variable {Site : Type*} [Lattice4D Site] [Fintype Site]

/-! ## Plaquette terms and the Wilson action -/

omit [Fintype Site] in
theorem continuous_holonomy (p : Plaquette Site) :
    Continuous fun U : GaugeConfig G Site => plaquetteHolonomy U p := by
  simp only [plaquetteHolonomy]
  fun_prop

/-- `1 − (1/d) Re tr U_p` (for SU(2), `d = 2`: `1 − ½ Re tr U_p`). -/
def plaqTerm (U : GaugeConfig G Site) (p : Plaquette Site) : ℝ :=
  1 - (Matrix.trace ((plaquetteHolonomy U p : SU2) : Matrix (Fin d) (Fin d) ℂ)).re / d

omit [Fintype Site] in
theorem plaqTerm_nonneg (U : GaugeConfig G Site) (p : Plaquette Site) : 0 ≤ plaqTerm U p := by
  have := (abs_le.1 (abs_re_trace_div_le (plaquetteHolonomy U p))).2
  unfold plaqTerm
  linarith

omit [Fintype Site] in
theorem plaqTerm_le_two (U : GaugeConfig G Site) (p : Plaquette Site) : plaqTerm U p ≤ 2 := by
  have := (abs_le.1 (abs_re_trace_div_le (plaquetteHolonomy U p))).1
  unfold plaqTerm
  linarith

omit [Fintype Site] in
theorem continuous_plaqTerm (p : Plaquette Site) :
    Continuous fun U : GaugeConfig G Site => plaqTerm U p :=
  continuous_const.sub ((Complex.continuous_re.comp
    ((continuous_subtype_val.comp (continuous_holonomy p)).matrix_trace)).div_const (d : ℝ))

omit [Fintype Site] in
theorem plaqTerm_gauge (g : GaugeTransformation G Site) (U : GaugeConfig G Site)
    (p : Plaquette Site) : plaqTerm (gaugeAction g U) p = plaqTerm U p := by
  unfold plaqTerm
  rw [trace_gauge_invariant]

/-- **Wilson action** `S_β(U) = β Σ_p (1 − (1/d) Re tr U_p)`, over all plaquettes. -/
def wilsonAction (β : ℝ) (U : GaugeConfig G Site) : ℝ := β * ∑ p : Plaquette Site, plaqTerm U p

theorem wilsonAction_nonneg {β : ℝ} (hβ : 0 ≤ β) (U : GaugeConfig G Site) :
    0 ≤ wilsonAction β U :=
  mul_nonneg hβ (Finset.sum_nonneg fun p _ => plaqTerm_nonneg U p)

theorem wilsonAction_le {β : ℝ} (hβ : 0 ≤ β) (U : GaugeConfig G Site) :
    wilsonAction β U ≤ 2 * β * Fintype.card (Plaquette Site) := by
  have hs : ∑ p : Plaquette Site, plaqTerm U p ≤ ∑ _p : Plaquette Site, (2 : ℝ) :=
    Finset.sum_le_sum fun p _ => plaqTerm_le_two U p
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold wilsonAction
  nlinarith

theorem continuous_wilsonAction (β : ℝ) :
    Continuous fun U : GaugeConfig G Site => wilsonAction β U :=
  continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_plaqTerm p)

/-- **Gauge invariance of the Wilson action.** -/
theorem wilsonAction_gauge (β : ℝ) (g : GaugeTransformation G Site) (U : GaugeConfig G Site) :
    wilsonAction β (gaugeAction g U) = wilsonAction β U := by
  unfold wilsonAction
  simp only [plaqTerm_gauge]

/-! ## Boltzmann weight and partition function -/

/-- Boltzmann weight `e^{−S_β}`. -/
def boltz (β : ℝ) (U : GaugeConfig G Site) : ℝ := Real.exp (-wilsonAction β U)

theorem continuous_boltz (β : ℝ) : Continuous fun U : GaugeConfig G Site => boltz β U :=
  Real.continuous_exp.comp (continuous_wilsonAction β).neg

theorem boltz_le_one {β : ℝ} (hβ : 0 ≤ β) (U : GaugeConfig G Site) : boltz β U ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (wilsonAction_nonneg hβ U))

theorem boltz_ge {β : ℝ} (hβ : 0 ≤ β) (U : GaugeConfig G Site) :
    Real.exp (-(2 * β * Fintype.card (Plaquette Site))) ≤ boltz β U :=
  Real.exp_le_exp.2 (neg_le_neg (wilsonAction_le hβ U))

theorem boltz_gauge (β : ℝ) (g : GaugeTransformation G Site) (U : GaugeConfig G Site) :
    boltz β (gaugeAction g U) = boltz β U := by
  unfold boltz
  rw [wilsonAction_gauge]

theorem integrable_boltz {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (boltz β) ((YangMillsMassGap.G5B.haarConfigG G (Site := Site))) :=
  Integrable.of_bound (continuous_boltz β).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs, boltz, abs_of_pos (Real.exp_pos _)]
      exact boltz_le_one hβ U)

variable (G) in
/-- **Partition function** `Z_β = ∫ e^{−S_β} d(haar product)`. -/
def partitionG (β : ℝ) : ℝ := ∫ U, boltz β U ∂((YangMillsMassGap.G5B.haarConfigG G (Site := Site)))

local notation "partition" => partitionG G

/-- **`e^{−2β|P|} ≤ Z_β ≤ 1`**. -/
theorem partition_bounds {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-(2 * β * Fintype.card (Plaquette Site))) ≤ (partitionG G (Site := Site)) β ∧
      (partitionG G (Site := Site)) β ≤ 1 := by
  constructor
  · calc Real.exp (-(2 * β * Fintype.card (Plaquette Site)))
        = ∫ _U, Real.exp (-(2 * β * Fintype.card (Plaquette Site)))
            ∂((YangMillsMassGap.G5B.haarConfigG G (Site := Site))) := by simp
      _ ≤ partition β :=
        integral_mono (integrable_const _) (integrable_boltz hβ) fun U => boltz_ge hβ U
  · calc (partitionG G (Site := Site)) β ≤ ∫ _U, (1 : ℝ) ∂((YangMillsMassGap.G5B.haarConfigG G (Site := Site))) :=
          integral_mono (integrable_boltz hβ) (integrable_const _) fun U => boltz_le_one hβ U
      _ = 1 := by simp

theorem partition_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < (partitionG G (Site := Site)) β :=
  (Real.exp_pos _).trans_le (partition_bounds hβ).1

/-! ## The finite-volume Yang–Mills measure -/

variable (G) in
/-- **Finite-volume SU(2) Yang–Mills measure** `Z_β⁻¹ e^{−S_β} · haarConfig`. -/
def ymMeasureG (β : ℝ) : Measure (GaugeConfig G Site) :=
  (ENNReal.ofReal ((partitionG G (Site := Site)) β))⁻¹ •
    ((YangMillsMassGap.G5B.haarConfigG G (Site := Site))).withDensity fun U => ENNReal.ofReal (boltz β U)

local notation "ymMeasure" => ymMeasureG G

theorem isProbabilityMeasure_ymMeasure {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure ((ymMeasureG G (Site := Site)) β) := by
  constructor
  have hZ : ENNReal.ofReal ((partitionG G (Site := Site)) β) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (partition_pos hβ)).ne'
  rw [ymMeasureG, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_boltz hβ)
      (Filter.Eventually.of_forall fun U => (Real.exp_pos _).le)]
  exact ENNReal.inv_mul_cancel hZ ENNReal.ofReal_ne_top

/-- **Gauge invariance of the finite-volume Yang–Mills measure.** -/
theorem ymMeasure_gauge_invariant (β : ℝ) (g : GaugeTransformation G Site) :
    ((ymMeasureG G (Site := Site)) β).map (gaugeAction g) = ymMeasure β := by
  have hT := measurable_gaugeAction (Site := Site) g
  have hw : Measurable fun U : GaugeConfig G Site => ENNReal.ofReal (boltz β U) :=
    ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable
  ext s hs
  rw [Measure.map_apply hT hs]
  simp only [ymMeasureG, Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ (hT hs), withDensity_apply _ hs]
  congr 1
  calc ∫⁻ U in gaugeAction g ⁻¹' s, ENNReal.ofReal (boltz β U) ∂haarConfig
      = ∫⁻ U in gaugeAction g ⁻¹' s, ENNReal.ofReal (boltz β (gaugeAction g U))
          ∂haarConfig := by simp_rw [boltz_gauge]
    _ = ∫⁻ V in s, ENNReal.ofReal (boltz β V) ∂(((YangMillsMassGap.G5B.haarConfigG G (Site := Site))).map
          (gaugeAction g)) := (setLIntegral_map hs hw hT).symm
    _ = ∫⁻ V in s, ENNReal.ofReal (boltz β V) ∂haarConfig := by
          rw [haarConfig_gauge_invariant]

/-- Expectations under the Yang–Mills measure are gauge invariant. -/
theorem integral_ymMeasure_gaugeAction (β : ℝ) (g : GaugeTransformation G Site)
    (F : GaugeConfig G Site → ℝ) (hF : AEStronglyMeasurable F ((ymMeasureG G (Site := Site)) β)) :
    ∫ U, F (gaugeAction g U) ∂ymMeasure β = ∫ U, F U ∂((ymMeasureG G (Site := Site)) β) := by
  have hF' : AEStronglyMeasurable F (((ymMeasureG G (Site := Site)) β).map (gaugeAction g)) := by
    rwa [ymMeasure_gauge_invariant]
  rw [← integral_map (measurable_gaugeAction g).aemeasurable hF', ymMeasure_gauge_invariant]

end YangMillsMassGap.G5B
