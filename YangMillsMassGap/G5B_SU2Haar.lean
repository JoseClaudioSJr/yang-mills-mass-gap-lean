import Mathlib
import YangMillsMassGap.G5A_SU2

/-!
# G5-B1: SU(2) as a compact topological group, and its normalized Haar measure

`SU2 = Matrix.specialUnitaryGroup (Fin 2) ℂ` (G5-A) carries the subspace topology of
`Matrix (Fin 2) (Fin 2) ℂ` (entrywise topology).

* `IsTopologicalGroup SU2`: multiplication is matrix multiplication and inversion is the
  conjugate transpose (`U⁻¹ = star U`), both continuous on matrices.
* `isCompact_SU2`, `CompactSpace SU2`: SU(2) is closed (`U Uᴴ = 1`, `det U = 1`) and every
  entry of a unitary matrix has modulus `≤ 1` (`entry_norm_bound_of_unitary`), so it is a
  closed subset of the compact box `∏ closedBall 0 1`.
* Borel σ-algebra; `haarSU2 = haarMeasure ⊤`, normalized so that `haarSU2 univ = 1`
  (`haarSU2_univ`, `IsProbabilityMeasure`).
* Invariance: left (`haarSU2_map_mul_left`, from Mathlib's Haar measure), right
  (`haarSU2_map_mul_right`) and under inversion (`haarSU2_inv`). Right and inversion
  invariance are proved here from uniqueness of Haar measures on a compact group
  (`isMulInvariant_eq_smul_of_compactSpace`) and the normalization, not assumed.

**Scope: the Haar measure of one link.** No product measure over the lattice, no Wilson
action and no Yang–Mills measure yet.
-/

set_option autoImplicit false

open MeasureTheory Measure Topology

noncomputable section

namespace YangMillsMassGap.G5B

open Matrix YangMillsMassGap.G5A

/-- Coercion to matrices. -/
theorem continuous_coe_SU2 : Continuous fun U : SU2 => (U : Matrix (Fin 2) (Fin 2) ℂ) :=
  continuous_subtype_val

/-- **SU(2) is a topological group.** -/
instance : IsTopologicalGroup SU2 where
  continuous_mul := continuous_induced_rng.2
    ((continuous_coe_SU2.comp continuous_fst).mul (continuous_coe_SU2.comp continuous_snd))
  continuous_inv := continuous_induced_rng.2 (continuous_star.comp continuous_coe_SU2)

theorem isClosed_SU2 :
    IsClosed (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hU : IsClosed {A : Matrix (Fin 2) (Fin 2) ℂ | A * star A = 1} :=
    isClosed_eq (continuous_id.mul continuous_star) continuous_const
  have hD : IsClosed {A : Matrix (Fin 2) (Fin 2) ℂ | A.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have h : (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      {A | A * star A = 1} ∩ {A | A.det = 1} := by
    ext A
    simp [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  rw [h]
  exact hU.inter hD

/-- **SU(2) is compact**: closed, with entries of modulus `≤ 1`. -/
theorem isCompact_SU2 :
    IsCompact (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 2 =>
      Set.pi Set.univ fun _ : Fin 2 => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hbox.of_isClosed_subset isClosed_SU2 ?_
  intro A hA i _ j _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary ((mem_specialUnitaryGroup_iff.1 hA).1) i j

instance : CompactSpace SU2 := isCompact_iff_compactSpace.mp isCompact_SU2

/-- Borel σ-algebra on SU(2). -/
instance : MeasurableSpace SU2 := borel SU2

instance : BorelSpace SU2 := ⟨rfl⟩

/-- **Normalized Haar measure on SU(2).** -/
def haarSU2 : Measure SU2 := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts SU2)

instance : IsHaarMeasure haarSU2 := by
  unfold haarSU2
  infer_instance

theorem haarSU2_univ : haarSU2 Set.univ = 1 := by
  have h := haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts SU2))
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h

instance : IsProbabilityMeasure haarSU2 := ⟨haarSU2_univ⟩

/-- Left invariance `(g · )_* haar = haar`. -/
theorem haarSU2_map_mul_left (g : SU2) : haarSU2.map (g * ·) = haarSU2 :=
  map_mul_left_eq_self haarSU2 g

/-- A left-invariant probability measure on SU(2) is `haarSU2` (uniqueness on a compact
group plus normalization). -/
theorem eq_haarSU2 (ν : Measure SU2) [IsMulLeftInvariant ν] [IsProbabilityMeasure ν] :
    ν = haarSU2 := by
  have h := isMulInvariant_eq_smul_of_compactSpace ν haarSU2
  have h1 := congrArg (fun ρ : Measure SU2 => ρ Set.univ) h
  simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
  have hc : haarScalarFactor ν haarSU2 = 1 := by exact_mod_cast h1.symm
  rw [hc, one_smul] at h
  exact h

/-- **Right invariance** `( · g)_* haar = haar`. -/
theorem haarSU2_map_mul_right (g : SU2) : haarSU2.map (· * g) = haarSU2 := by
  have hm : Measurable (· * g : SU2 → SU2) := (continuous_mul_const g).measurable
  haveI : IsProbabilityMeasure (haarSU2.map (· * g)) :=
    isProbabilityMeasure_map hm.aemeasurable
  exact eq_haarSU2 _

instance : IsMulRightInvariant haarSU2 := ⟨haarSU2_map_mul_right⟩

/-- **Inversion invariance** `haar.inv = haar`. -/
theorem haarSU2_inv : haarSU2.inv = haarSU2 := by
  haveI : IsProbabilityMeasure haarSU2.inv := by
    rw [Measure.inv]
    exact isProbabilityMeasure_map measurable_inv.aemeasurable
  exact eq_haarSU2 _

instance : IsInvInvariant haarSU2 := ⟨haarSU2_inv⟩

end YangMillsMassGap.G5B
