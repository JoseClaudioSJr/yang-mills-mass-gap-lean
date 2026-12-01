import YangMillsMassGap.G6_GaugeFix
import YangMillsMassGap.G5C5_SingleLink

/-!
# G6.2 (finite-volume concentration): large plaquettes are exponentially rare at large `β`

Setting: any finite lattice with commuting shifts (e.g. the torus `(ℤ/L)^4`), the SU(2) Wilson
measure `μ_β = Z_β⁻¹ e^{−S_β} ν` of G5-B (`ν` = product Haar measure, `ymMeasure`), with
`S_β = β Σ_p (1 − ½ Re tr U_p) = (β/4) Σ_p ‖U_p − 1‖²_F` (G6.1a).

* `norm_prod4_sub_one_le`: for unitary `X_i`, `‖X₁X₂X₃X₄ − 1‖_F ≤ Σ ‖X_i − 1‖_F` (telescoping
  plus unitary invariance). Hence a plaquette whose four links have deviation `≤ ρ` has
  `1 − ½ Re tr U_p ≤ 4ρ²` (`plaqTerm_le_of_links`).
* Events: `badSet ε` = some plaquette has `‖U_p − 1‖²_F ≥ ε²`; `goodSet ρ` = every link has
  `‖U_ℓ − 1‖²_F < ρ²` (a product of open Haar-balls `linkBall ρ`).
* **Concentration** (`ym_bad_le`): if `ρ > 0` and `4 |P| ρ² ≤ ε²/8` (`|P|` = number of
  plaquettes), then
  `μ_β(badSet ε) ≤ e^{−β ε²/8} / ν(goodSet ρ)`, and `ν(goodSet ρ) = ν₁(linkBall ρ)^{|E|} > 0`
  (`haarConfig_goodSet`, `haarConfig_goodSet_pos`), `|E|` = number of links.
  On `badSet ε`, `S_β ≥ β ε²/4`; on `goodSet ρ`, `S_β ≤ β ε²/8`; so
  `μ_β(bad) ≤ e^{−βε²/4} / (e^{−βε²/8} ν(good))`. No union bound is needed: one large plaquette
  already forces `S_β ≥ β ε²/4`.

**Limits.** The constant `1/ν(goodSet ρ) = ν₁(linkBall ρ)^{−|E|}` is astronomically bad in the
volume: `ρ ~ ε/√|P|` shrinks and the exponent `|E|` grows with the lattice. This is a finite-volume
statement with no uniformity in the volume or across scales; it is about the full finite-lattice
measure (all plaquettes), not about the law of a block inside a larger lattice.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B MeasureTheory
open scoped Matrix

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-! ## Telescoping bound for products of unitary matrices -/

theorem norm_unitary_mul {W : M2} (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (X : M2) :
    ‖W * X‖ = ‖X‖ := by
  have hWs : star W ∈ Matrix.unitaryGroup (Fin 2) ℂ := Unitary.star_mem hW
  have := norm_star_mul_of_unitary hWs X
  rwa [star_star] at this

/-- `‖X₁X₂X₃X₄ − 1‖_F ≤ Σ ‖X_i − 1‖_F` for unitary `X_i`. -/
theorem norm_prod4_sub_one_le {X₁ X₂ X₃ X₄ : M2} (h1 : X₁ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (h2 : X₂ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (h3 : X₃ ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖X₁ * X₂ * X₃ * X₄ - 1‖ ≤ ‖X₁ - 1‖ + ‖X₂ - 1‖ + ‖X₃ - 1‖ + ‖X₄ - 1‖ := by
  have h12 : X₁ * X₂ ∈ Matrix.unitaryGroup (Fin 2) ℂ := Submonoid.mul_mem _ h1 h2
  have h123 : X₁ * X₂ * X₃ ∈ Matrix.unitaryGroup (Fin 2) ℂ := Submonoid.mul_mem _ h12 h3
  have hdec : X₁ * X₂ * X₃ * X₄ - 1 = X₁ * X₂ * X₃ * (X₄ - 1) + X₁ * X₂ * (X₃ - 1) +
      X₁ * (X₂ - 1) + (X₁ - 1) := by
    noncomm_ring
  rw [hdec]
  have e1 := norm_add_le (X₁ * X₂ * X₃ * (X₄ - 1) + X₁ * X₂ * (X₃ - 1) + X₁ * (X₂ - 1))
    (X₁ - 1)
  have e2 := norm_add_le (X₁ * X₂ * X₃ * (X₄ - 1) + X₁ * X₂ * (X₃ - 1)) (X₁ * (X₂ - 1))
  have e3 := norm_add_le (X₁ * X₂ * X₃ * (X₄ - 1)) (X₁ * X₂ * (X₃ - 1))
  rw [norm_unitary_mul h123] at e3
  rw [norm_unitary_mul h12] at e3
  rw [norm_unitary_mul h1] at e2
  linarith

/-- A plaquette whose links have deviation `≤ ρ` has `1 − ½ Re tr U_p ≤ 4ρ²`. -/
theorem plaqTerm_le_of_links {Site : Type*} [Lattice4D Site] (U : GaugeConfig Site)
    (p : Plaquette Site) {ρ : ℝ} (hρ : ∀ ℓ, ‖((U ℓ : SU2) : M2) - 1‖ ≤ ρ) :
    plaqTerm U p ≤ 4 * ρ ^ 2 := by
  have hcoe : ((plaquetteHolonomy U p : SU2) : M2) =
      ((U ⟨p.site, p.dir1⟩ : SU2) : M2) *
        ((U ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ : SU2) : M2) *
        star (U ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ : SU2).1 *
        star (U ⟨p.site, p.dir2⟩ : SU2).1 := rfl
  have hn : ‖((plaquetteHolonomy U p : SU2) : M2) - 1‖ ≤ 4 * ρ := by
    rw [hcoe]
    refine (norm_prod4_sub_one_le (SU2_unitary _) (SU2_unitary _)
      (Unitary.star_mem (SU2_unitary _))).trans ?_
    rw [norm_star_sub_one, norm_star_sub_one]
    linarith [hρ ⟨p.site, p.dir1⟩, hρ ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩,
      hρ ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩, hρ ⟨p.site, p.dir2⟩]
  rw [plaqTerm_eq_fro2, fro2_eq_norm_sq]
  have h0 := norm_nonneg (((plaquetteHolonomy U p : SU2) : M2) - 1)
  nlinarith

/-! ## The events -/

theorem continuous_fro2 : Continuous (fro2 : M2 → ℝ) := by
  unfold fro2
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    Complex.continuous_normSq.comp (continuous_id.matrix_elem i j)

/-- Haar-ball around `1` in SU(2): `‖V − 1‖²_F < ρ²`. -/
def linkBall (ρ : ℝ) : Set SU2 := {V | fro2 ((V : M2) - 1) < ρ ^ 2}

theorem isOpen_linkBall (ρ : ℝ) : IsOpen (linkBall ρ) :=
  isOpen_lt (continuous_fro2.comp (continuous_subtype_val.sub continuous_const))
    continuous_const

theorem one_mem_linkBall {ρ : ℝ} (hρ : 0 < ρ) : (1 : SU2) ∈ linkBall ρ := by
  show fro2 (((1 : SU2) : M2) - 1) < ρ ^ 2
  have : ((1 : SU2) : M2) - 1 = 0 := by simp
  rw [this, fro2_eq_norm_sq, norm_zero, zero_pow two_ne_zero]
  exact pow_pos hρ 2

theorem haarSU2_linkBall_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < haarSU2 (linkBall ρ) :=
  (isOpen_linkBall ρ).measure_pos haarSU2 ⟨1, one_mem_linkBall hρ⟩

variable {Site : Type*} [Lattice4D Site] [Fintype Site]

/-- Some plaquette has `‖U_p − 1‖²_F ≥ ε²`. -/
def badSet (ε : ℝ) : Set (GaugeConfig Site) :=
  ⋃ p : Plaquette Site, {U | ε ^ 2 ≤ fro2 (((plaquetteHolonomy U p : SU2) : M2) - 1)}

/-- Every link has `‖U_ℓ − 1‖²_F < ρ²`. -/
def goodSet (ρ : ℝ) : Set (GaugeConfig Site) := Set.univ.pi fun _ : Link Site => linkBall ρ

theorem measurableSet_badSet (ε : ℝ) :
    MeasurableSet (badSet (Site := Site) ε) :=
  MeasurableSet.iUnion fun p => measurableSet_le measurable_const
    (continuous_fro2.comp ((continuous_subtype_val.comp (continuous_holonomy p)).sub
      continuous_const)).measurable

omit [Lattice4D Site] in
theorem measurableSet_goodSet (ρ : ℝ) : MeasurableSet (goodSet (Site := Site) ρ) :=
  MeasurableSet.univ_pi fun _ => (isOpen_linkBall ρ).measurableSet

omit [Lattice4D Site] in
/-- `ν(goodSet ρ) = ν₁(linkBall ρ)^{|E|}`. -/
theorem haarConfig_goodSet (ρ : ℝ) :
    haarConfig (goodSet (Site := Site) ρ) = haarSU2 (linkBall ρ) ^ Fintype.card (Link Site) := by
  rw [goodSet, haarConfig, Measure.pi_pi, Finset.prod_const, Finset.card_univ]

omit [Lattice4D Site] in
theorem haarConfig_goodSet_pos {ρ : ℝ} (hρ : 0 < ρ) :
    0 < (haarConfig (Site := Site)).real (goodSet ρ) := by
  rw [measureReal_def, haarConfig_goodSet, ENNReal.toReal_pow]
  exact pow_pos (ENNReal.toReal_pos (haarSU2_linkBall_pos hρ).ne'
    (measure_ne_top haarSU2 _)) _

/-! ## Concentration -/

theorem wilsonAction_ge_of_bad {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} {U : GaugeConfig Site}
    (hU : U ∈ badSet ε) : β * (ε ^ 2 / 4) ≤ wilsonAction β U := by
  obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hU
  have hp2 : ε ^ 2 ≤ fro2 (((plaquetteHolonomy U p : SU2) : M2) - 1) := hp
  have hp' : ε ^ 2 / 4 ≤ plaqTerm U p := by
    rw [plaqTerm_eq_fro2]
    linarith
  have hsum : plaqTerm U p ≤ ∑ q : Plaquette Site, plaqTerm U q :=
    Finset.single_le_sum (fun q _ => plaqTerm_nonneg U q) (Finset.mem_univ p)
  unfold wilsonAction
  exact mul_le_mul_of_nonneg_left (hp'.trans hsum) hβ

theorem wilsonAction_le_of_good {β : ℝ} (hβ : 0 ≤ β) {ε ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : 4 * Fintype.card (Plaquette Site) * ρ ^ 2 ≤ ε ^ 2 / 8) {U : GaugeConfig Site}
    (hU : U ∈ goodSet ρ) : wilsonAction β U ≤ β * (ε ^ 2 / 8) := by
  have hl : ∀ ℓ, ‖((U ℓ : SU2) : M2) - 1‖ ≤ ρ := fun ℓ => by
    have h := (Set.mem_univ_pi.1 hU) ℓ
    change fro2 (((U ℓ : SU2) : M2) - 1) < ρ ^ 2 at h
    rw [fro2_eq_norm_sq] at h
    exact (lt_of_pow_lt_pow_left₀ 2 hρ0.le h).le
  have hsum : ∑ q : Plaquette Site, plaqTerm U q ≤ Fintype.card (Plaquette Site) * (4 * ρ ^ 2) := by
    calc ∑ q : Plaquette Site, plaqTerm U q ≤ ∑ _q : Plaquette Site, 4 * ρ ^ 2 :=
          Finset.sum_le_sum fun q _ => plaqTerm_le_of_links U q hl
      _ = Fintype.card (Plaquette Site) * (4 * ρ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold wilsonAction
  exact mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) hβ

/-- **Concentration of the plaquettes at large `β`** (finite volume):
`μ_β(some ‖U_p − 1‖_F ≥ ε) ≤ e^{−β ε²/8} / ν(goodSet ρ)` whenever `ρ > 0` and
`4 |P| ρ² ≤ ε²/8`. -/
theorem ym_bad_le {β : ℝ} (hβ : 0 ≤ β) {ε ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : 4 * Fintype.card (Plaquette Site) * ρ ^ 2 ≤ ε ^ 2 / 8) :
    (ymMeasure (Site := Site) β).real (badSet (Site := Site) ε) ≤
      Real.exp (-(β * (ε ^ 2 / 8))) / (haarConfig (Site := Site)).real (goodSet ρ) := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Site) hβ
  have hBm := measurableSet_badSet (Site := Site) ε
  have hGm := measurableSet_goodSet (Site := Site) ρ
  have hνA := haarConfig_goodSet_pos (Site := Site) hρ0
  set Z := partition (Site := Site) β with hZdef
  have hZ0 : 0 < Z := partition_pos hβ
  set e8 := Real.exp (-(β * (ε ^ 2 / 8))) with he8
  have he4 : Real.exp (-(β * (ε ^ 2 / 4))) = e8 * e8 := by
    rw [he8, ← Real.exp_add]
    ring_nf
  have hmw : Measurable fun U : GaugeConfig Site => boltz β U := (continuous_boltz β).measurable
  -- numerator: on the bad set the weight is at most `e^{−βε²/4}`
  have hX : ∫ U, (badSet (Site := Site) ε).indicator (fun _ => (1 : ℝ)) U * boltz β U ∂(haarConfig (Site := Site)) ≤
      Real.exp (-(β * (ε ^ 2 / 4))) := by
    have hint : Integrable (fun U => (badSet (Site := Site) ε).indicator (fun _ => (1 : ℝ)) U * boltz β U)
        (haarConfig (Site := Site)) :=
      Integrable.of_bound ((measurable_const.indicator hBm).mul hmw).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun U => by
          rw [Real.norm_eq_abs, abs_mul]
          have hb : |boltz β U| ≤ 1 := by
            rw [abs_of_pos (show (0 : ℝ) < boltz β U from Real.exp_pos _)]
            exact boltz_le_one hβ U
          have hi : |(badSet (Site := Site) ε).indicator (fun _ => (1 : ℝ)) U| ≤ 1 := by
            by_cases h : U ∈ badSet ε <;> simp [h]
          nlinarith [abs_nonneg ((badSet (Site := Site) ε).indicator (fun _ => (1 : ℝ)) U),
            abs_nonneg (boltz β U)])
    calc ∫ U, (badSet (Site := Site) ε).indicator (fun _ => (1 : ℝ)) U * boltz β U ∂(haarConfig (Site := Site))
        ≤ ∫ _U, Real.exp (-(β * (ε ^ 2 / 4))) ∂(haarConfig (Site := Site)) :=
          integral_mono hint (integrable_const _) fun U => by
            by_cases h : U ∈ badSet ε
            · rw [Set.indicator_of_mem h, one_mul]
              exact Real.exp_le_exp.2 (neg_le_neg (wilsonAction_ge_of_bad hβ h))
            · rw [Set.indicator_of_notMem h, zero_mul]
              exact (Real.exp_pos _).le
      _ = Real.exp (-(β * (ε ^ 2 / 4))) := by simp
  -- denominator: on the good set the weight is at least `e^{−βε²/8}`
  have hZ : (haarConfig (Site := Site)).real (goodSet ρ) * e8 ≤ Z := by
    rw [← smul_eq_mul, ← integral_indicator_const e8 hGm, hZdef, partition]
    exact integral_mono ((integrable_const e8).indicator hGm) (integrable_boltz hβ) fun U => by
      by_cases h : U ∈ goodSet ρ
      · rw [Set.indicator_of_mem h]
        exact Real.exp_le_exp.2 (neg_le_neg (wilsonAction_le_of_good hβ hρ0 hρ h))
      · rw [Set.indicator_of_notMem h]
        exact (Real.exp_pos _).le
  -- assemble
  have hμ : (ymMeasure (Site := Site) β).real (badSet (Site := Site) ε) =
      Z⁻¹ * ∫ U, (badSet (Site := Site) ε).indicator (fun _ => (1 : ℝ)) U * boltz β U ∂(haarConfig (Site := Site)) := by
    rw [← integral_indicator_one hBm, hZdef]
    exact G5C5.integral_ymMeasure_eq hβ _
  rw [hμ, le_div_iff₀ hνA]
  have he80 : 0 < e8 := Real.exp_pos _
  calc Z⁻¹ * (∫ U, (badSet (Site := Site) ε).indicator (fun _ => (1 : ℝ)) U * boltz β U ∂(haarConfig (Site := Site))) *
        (haarConfig (Site := Site)).real (goodSet ρ)
      ≤ Z⁻¹ * (e8 * e8) * (haarConfig (Site := Site)).real (goodSet ρ) := by
        rw [← he4]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (inv_nonneg.2 hZ0.le))
          hνA.le
    _ = Z⁻¹ * e8 * ((haarConfig (Site := Site)).real (goodSet ρ) * e8) := by ring
    _ ≤ Z⁻¹ * e8 * Z := mul_le_mul_of_nonneg_left hZ (mul_nonneg (inv_nonneg.2 hZ0.le) he80.le)
    _ = e8 := by
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hZ0.ne', one_mul]

end YangMillsMassGap.G6
