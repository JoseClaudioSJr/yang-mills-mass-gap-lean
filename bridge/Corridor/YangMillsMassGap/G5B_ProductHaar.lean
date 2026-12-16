import YangMillsMassGap.G5B_SU2Haar
import YangMillsMassGap.G5B_Lattice

/-!
# G5-B3: the product Haar measure on lattice gauge configurations, and gauge invariance

For a finite lattice `Site` with commuting shifts (e.g. the torus `(ZMod L)^4`, G5-B2),
a configuration assigns `U_ℓ ∈ SU(2)` to each of the finitely many links.

* `haarConfig = ⊗_ℓ haarSU2`: independent Haar-distributed links (`Measure.pi`); a
  probability measure.
* `haarSU2_map_mul_mul`: `u ↦ a u b` preserves `haarSU2` (left and right invariance, G5-B1).
* **Gauge invariance** (`haarConfig_gauge_invariant`): for every local gauge transformation
  `g`, `U ↦ U^g`, `U^g_{x,μ} = g_x U_{x,μ} g_{x+μ}⁻¹`, preserves `haarConfig`. The action
  is coordinatewise, link by link, so the image of the product is the product of the images
  (`Measure.pi_map_pi`), each of which is `haarSU2`.
* `integral_gaugeAction`: expectations of integrable observables are unchanged by gauge
  transformations.

This is the measure **without interaction**: no Wilson action, no Boltzmann weight. It is not
the Yang–Mills measure.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G5B

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "haarSU2" => YangMillsMassGap.G5B.haarG G


open YangMillsMassGap.G5A

variable {Site : Type*} [Lattice4D Site] [Fintype Site]

variable (G) in
/-- **Product Haar measure** on configurations: independent Haar links. -/
def haarConfigG : Measure (GaugeConfig G Site) := Measure.pi fun _ : Link Site => haarSU2

local notation "haarConfig" => haarConfigG G

instance : IsProbabilityMeasure ((haarConfigG G (Site := Site))) := by
  unfold haarConfigG
  infer_instance

/-- `u ↦ a u b` preserves the Haar measure. -/
theorem haarSU2_map_mul_mul (a b : SU2) : (haarSU2).map (fun u => a * u * b) = haarSU2 := by
  have h1 : Measurable (fun u : SU2 => a * u) := (continuous_const.mul continuous_id).measurable
  have h2 : Measurable (fun u : SU2 => u * b) := (continuous_mul_const b).measurable
  have h : (fun u : SU2 => a * u * b) = (fun u => u * b) ∘ (fun u => a * u) := rfl
  rw [h, ← Measure.map_map h2 h1, haarSU2_map_mul_left, haarSU2_map_mul_right]

omit [Fintype Site] in
theorem measurable_gaugeAction (g : GaugeTransformation G Site) :
    Measurable (gaugeAction g : GaugeConfig G Site → GaugeConfig G Site) :=
  measurable_pi_lambda _ fun ℓ =>
    ((continuous_const.mul continuous_id).mul continuous_const).measurable.comp
      (measurable_pi_apply ℓ)

/-- **Gauge invariance of the product Haar measure.** -/
theorem haarConfig_gauge_invariant (g : GaugeTransformation G Site) :
    ((haarConfigG G (Site := Site))).map (gaugeAction g) = haarConfig := by
  have hf : ∀ ℓ : Link Site, AEMeasurable
      (fun u : SU2 => g ℓ.site * u * (g (Lattice4D.shift ℓ.site ℓ.dir))⁻¹) haarSU2 :=
    fun ℓ => ((continuous_const.mul continuous_id).mul continuous_const).measurable.aemeasurable
  have hact : (gaugeAction g : GaugeConfig G Site → GaugeConfig G Site) =
      fun U ℓ => (fun u : SU2 => g ℓ.site * u * (g (Lattice4D.shift ℓ.site ℓ.dir))⁻¹) (U ℓ) :=
    rfl
  unfold haarConfigG
  rw [hact, Measure.pi_map_pi hf]
  congr 1
  funext ℓ
  exact haarSU2_map_mul_mul _ _

/-- **Expectations are gauge invariant**: `∫ F(U^g) dμ = ∫ F(U) dμ`. -/
theorem integral_gaugeAction (g : GaugeTransformation G Site) (F : GaugeConfig G Site → ℝ)
    (hF : AEStronglyMeasurable F ((haarConfigG G (Site := Site)))) :
    ∫ U, F (gaugeAction g U) ∂haarConfig = ∫ U, F U ∂((haarConfigG G (Site := Site))) := by
  have hF' : AEStronglyMeasurable F (((haarConfigG G (Site := Site))).map (gaugeAction g)) := by
    rwa [haarConfig_gauge_invariant]
  rw [← integral_map (measurable_gaugeAction g).aemeasurable hF', haarConfig_gauge_invariant]

end YangMillsMassGap.G5B
