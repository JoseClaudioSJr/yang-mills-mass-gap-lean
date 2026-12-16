import YangMillsMassGap.R5_Wilson
import YangMills.WilsonLattice

/-!
# Bridge with the public Wilson lattice (c1bb5a55): obligations O-G9, O-G10, O-G11

The public statement library (`YangMills.WilsonLattice`, 04/11 construction at
`c1bb5a5566b2bad9d593980d470439f815895317`, vendored verbatim in
`third_party/OpenAI-YM-20261104`) defines, for a public `g : GaugeGroup` (a closed subgroup
`g.image` of `U(n+1)`), the periodic cubic lattice `Site l = Axis → ZMod l`, the plaquette
`U(x,i) U(x+i,j) U(x+j,i)⁻¹ U(x,j)⁻¹`, the energy `Σ (1 − Re tr / (n+1))` and the Wilson law
with prior `Measure.pi (fun _ => C.haar)` for a `WilsonFamily` `C`.

* `toUGroup g : UGroup (g.n + 1)`: the public gauge group as a project gauge group, and
  `imageEquiv g : g.image ≃* (toUGroup g).carrier`, a homeomorphism.
* **O-G10** `map_haar`: the public Haar measure `C.haar` is carried to the project Haar
  measure (uniqueness of the Haar probability measure).
* **O-G9** `wilsonEnergy_eq`: the public energy of `V` equals the project plaquette sum of the
  transported configuration on the cubic torus `QTorus (fun _ => l)`.
* **O-G11** `public_normalizer_eq_Zq`: the normalizer of the public Wilson law,
  `∫ exp(−β E) d(C.haar)^⊗`, equals the project partition function `Zq β (l, l, l, l)`. The
  defects of the seed are differences of `log Zq`, so they are the same numbers for the public
  family on cubic boxes.

No hypothesis on `g` (simplicity etc.) is used.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace YangMillsMassGap.PublicBridge

open YangMillsMassGap.G5A YangMillsMassGap.G5B

variable (g : YangMills.GaugeGroup)

/-- The public gauge group as a closed, star-closed submonoid of `U(n+1)`. -/
def toUGroup : UGroup (g.n + 1) where
  carrier := g.image.toSubmonoid.map (Matrix.unitaryGroup (Fin (g.n + 1)) ℂ).subtype
  le_unitary := by
    rintro _ ⟨u, -, rfl⟩
    exact u.2
  star_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u⁻¹, g.image.inv_mem hu, rfl⟩
  isClosed' := by
    have hU : IsClosed ((Matrix.unitaryGroup (Fin (g.n + 1)) ℂ :
        Set (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ))) := isClosed_unitary
    rw [Submonoid.coe_map]
    exact hU.isClosedEmbedding_subtypeVal.isClosedMap _ g.imageClosed

/-- `g.image ≃* (toUGroup g).carrier`. -/
def imageEquiv : g.image ≃* (toUGroup g).carrier where
  toFun u := ⟨((u : YangMills.UnitaryRepresentation g.n) :
      Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ), ⟨u.1, u.2, rfl⟩⟩
  invFun A := ⟨⟨A.1, (toUGroup g).le_unitary A.2⟩, by
    obtain ⟨u, hu, h⟩ := A.2
    have : u = ⟨A.1, (toUGroup g).le_unitary A.2⟩ := Subtype.ext h
    exact this ▸ hu⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem continuous_imageEquiv : Continuous (imageEquiv g) :=
  ((continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

theorem continuous_imageEquiv_symm : Continuous (imageEquiv g).symm :=
  ((continuous_subtype_val).subtype_mk _).subtype_mk _

/-- `imageEquiv` as a measurable equivalence (both sides carry the Borel σ-algebra). -/
def imageMEquiv : g.image ≃ᵐ (toUGroup g).carrier :=
  (Homeomorph.mk (imageEquiv g).toEquiv (continuous_imageEquiv g)
    (continuous_imageEquiv_symm g)).toMeasurableEquiv

/-- **O-G10.** The public Haar probability measure is carried to the project Haar measure. -/
theorem map_haar (C : YangMills.WilsonFamily g) :
    C.haar.map (imageEquiv g) = haarG (toUGroup g) := by
  haveI := C.probability
  haveI := C.invariantHaar
  haveI : IsHaarMeasure (C.haar.map (imageEquiv g)) :=
    (imageEquiv g).isHaarMeasure_map C.haar (continuous_imageEquiv g)
      (continuous_imageEquiv_symm g)
  haveI : IsProbabilityMeasure (C.haar.map (imageEquiv g)) :=
    Measure.isProbabilityMeasure_map (continuous_imageEquiv g).measurable.aemeasurable
  exact eq_haarSU2 (G := toUGroup g) _

theorem measurePreserving_imageMEquiv (C : YangMills.WilsonFamily g) :
    MeasurePreserving (imageMEquiv g) C.haar (haarG (toUGroup g)) :=
  ⟨(imageMEquiv g).measurable, map_haar g C⟩

/-! ## O-G9: configurations and energy on the cubic torus -/

variable (l : ℕ+)

/-- The project cubic torus with side `l`, the same type as the public `Site l`. -/
abbrev QT := YangMillsMassGap.R5.QTorus (fun _ : Fin 4 => l.val)

/-- Public configurations `≃ᵐ` project configurations on the cubic torus. -/
def configE : YangMills.Configuration g l ≃ᵐ GaugeConfig (toUGroup g) (QT l) :=
  MeasurableEquiv.arrowCongr' (linkEquiv (QT l)).symm (imageMEquiv g)

theorem configE_apply (V : YangMills.Configuration g l) (x : QT l) (μ : Fin 4) :
    configE g l V ⟨x, μ⟩ = imageEquiv g (V (x, μ)) := rfl

theorem measurePreserving_configE (C : YangMills.WilsonFamily g) :
    MeasurePreserving (configE g l)
      (Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar)
      (haarConfigG (toUGroup g) (Site := QT l)) :=
  measurePreserving_arrowCongr' (fun _ => C.haar) (fun _ => haarG (toUGroup g)) _ _
    (fun _ => measurePreserving_imageMEquiv g C)

theorem shift_eq (x : QT l) (i : Fin 4) :
    Lattice4D.shift x i = x + Pi.single i 1 := by
  rw [YangMillsMassGap.R5.shift_qtorus]
  funext ν
  simp [YangMillsMassGap.R5.qshift, Pi.single_apply]

/-- **O-G9.** The public Wilson energy is the project plaquette sum of the transported
configuration (same plaquettes, same orientation, same normalization `1/(n+1)`). -/
theorem wilsonEnergy_eq (V : YangMills.Configuration g l) :
    YangMills.wilsonEnergy V = ∑ p : Plaquette (QT l), plaqTerm (configE g l V) p := by
  rw [← (plaqEquiv (QT l)).symm.sum_comp]
  unfold YangMills.wilsonEnergy
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := q
  have hhol : plaquetteHolonomy (configE g l V) ((plaqEquiv (QT l)).symm (x, ⟨(i, j), hij⟩)) =
      imageEquiv g (YangMills.plaquette V x i j) := by
    simp only [plaquetteHolonomy, plaqEquiv, Equiv.coe_fn_symm_mk, configE_apply, shift_eq,
      YangMills.plaquette, map_mul, map_inv, mul_assoc]
  unfold plaqTerm
  rw [hhol]
  rfl

/-! ## O-G11: the public normalizer is the project partition function -/

/-- **O-G11.** The normalizer of the public Wilson law on the cubic box of side `l`,
`∫ exp(−β E) d(C.haar)^⊗`, is the project partition function `Zq β (l, l, l, l)` of the
transported gauge group. -/
theorem public_normalizer_eq_Zq (C : YangMills.WilsonFamily g) (β : ℝ) :
    ∫ V, Real.exp (-β * YangMills.wilsonEnergy V)
        ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) =
      YangMillsMassGap.R5.ZqG (toUGroup g) β (fun _ => l.val) := by
  haveI : ∀ μ : Fin 4, NeZero ((fun _ : Fin 4 => l.val) μ) := fun _ => ⟨l.ne_zero⟩
  rw [YangMillsMassGap.R5.Zq_eq (G := toUGroup g), partitionG,
    ← (measurePreserving_configE g l C).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  show Real.exp (-β * YangMills.wilsonEnergy V) = boltz β (configE g l V)
  rw [boltz, wilsonAction, wilsonEnergy_eq, neg_mul]

/-! ## O-G12: Lemma R′ for every public gauge group -/

/-- **O-G12.** Lemma R′ with only the seed as hypothesis, for the Wilson action of any public
`g : GaugeGroup` (no simplicity used). On cubic boxes `Zq` is the normalizer of the public Wilson
law (`public_normalizer_eq_Zq`). -/
theorem lema_R_prime_seed_public (g : YangMills.GaugeGroup) {β : ℝ} (hβ : 0 ≤ β) {b₀ n : ℕ} (hb₀ : 2 ≤ b₀)
    (hn : 2 * b₀ ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.008)
    (h0 : YangMillsMassGap.E8.seed0 (YangMillsMassGap.R5.FwG (toUGroup g) β) b₀ ≤ δ) (h1 : YangMillsMassGap.E8.seed1 (YangMillsMassGap.R5.FwG (toUGroup g) β) b₀ ≤ δ) (h2 : YangMillsMassGap.E8.seed2 (YangMillsMassGap.R5.FwG (toUGroup g) β) b₀ ≤ δ)
    (h3 : YangMillsMassGap.E8.seed3 (YangMillsMassGap.R5.FwG (toUGroup g) β) b₀ ≤ δ) :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
      (∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (YangMillsMassGap.R5.ZqG (toUGroup g) β ![t, n, n, n])) ∧
      (∀ j, j ≠ j0 → (μ j / μ j0) ^ b₀ ≤ 78 * δ) ∧
      ∃ k : ℕ, 1 ≤ k ∧ 2 ^ k * b₀ ≤ n ∧ n < 2 * (2 ^ k * b₀) ∧
        ∀ t, 2 ^ k * b₀ ≤ t →
          YangMillsMassGap.RPrime.X (YangMillsMassGap.R5.exRatio μ j0) t ≤ (1 / 39) * Real.exp (-(-Real.log (78 * δ)) * t / b₀) :=
  YangMillsMassGap.R5.lema_R_prime_wilson_seed (G := toUGroup g) hβ hb₀ hn hδ0 hδ h0 h1 h2 h3

end YangMillsMassGap.PublicBridge
