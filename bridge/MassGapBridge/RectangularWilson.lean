import MassGapBridge.Contract
import YangMillsMassGap.PublicBridge
import YangMillsMassGap.SeedPublic

/-!
# MassGapBridge.RectangularWilson — Phase 2.0 consolidation (Block 1 + glue)

This module connects the Phase 1 contract to the already-compiled internal corridor
(`Corridor/`, verbatim copies, see `Corridor/PROVENANCE.txt`).

* `partition_eq_Zq`: the contract partition function on any rectangular box equals the
  corridor partition function `Zq` of the transported group `toUGroup g` (rectangular
  generalisation of the cubic bridge `PublicBridge.public_normalizer_eq_Zq`).
* `partition_perm` (**axis-permutation symmetry**) and `rectDefect_time`: the axis-0 seed
  defect of the contract equals the defect with the short side along the upstream time axis.
* `rectDefect_eq_seed0..3`: the contract defect equals each of the four corridor directional
  seed defects.
* `seedDataOf`, `seed_of_rectangularSeedAt`: the contract seed `RectangularSeedAt C ℓ`
  implies the corridor seed `SeedPublic.Seed C`, with `δ = 8/1000` and `ℓ_* = ℓ`.
* `lattice_gap_of_seed`: consequently the corridor theorem `SeedPublic.lattice_gap`
  (uniform lattice gap at rate `gapTarget ℓ` in physical units, and the thermal bound
  `X ≤ e^{-gapTarget ℓ · P_p}/39`) holds under the **contract** seed.

This is a lattice statement only. It does not prove `ConditionalBridge`.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge

open MeasureTheory MeasureTheory.Measure Filter
open YangMills YangMills.Wilson
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.PublicBridge

/-! ## 1. Rectangular boxes are corridor tori -/

/-- The side vector as natural numbers. -/
abbrev sides (s : Axis → ℕ+) : Fin 4 → ℕ := fun i => (s i).val

/-- The corridor rectangular torus with the same sides (definitionally the contract sites). -/
abbrev RT (s : Axis → ℕ+) := YangMillsMassGap.R5.QTorus (sides s)

variable (g : GaugeGroup) (s : Axis → ℕ+)

/-- Contract configurations `≃ᵐ` corridor configurations of the transported group. -/
def rconfigE : RectangularConfiguration g s ≃ᵐ GaugeConfig (toUGroup g) (RT s) :=
  MeasurableEquiv.arrowCongr' (linkEquiv (RT s)).symm (imageMEquiv g)

theorem rconfigE_apply (V : RectangularConfiguration g s) (x : RT s) (μ : Fin 4) :
    rconfigE g s V ⟨x, μ⟩ = imageEquiv g (V (x, μ)) := rfl

/-- Haar reindexing: the product of `C.haar` is carried to the corridor product Haar measure. -/
theorem measurePreserving_rconfigE (C : WilsonFamily g) :
    MeasurePreserving (rconfigE g s) (productHaar s C.haar)
      (haarConfigG (toUGroup g) (Site := RT s)) :=
  measurePreserving_arrowCongr' (fun _ => C.haar) (fun _ => haarG (toUGroup g)) _ _
    (fun _ => measurePreserving_imageMEquiv g C)

theorem rshift_eq (x : RT s) (i : Fin 4) : Lattice4D.shift x i = x + step s i := by
  rw [YangMillsMassGap.R5.shift_qtorus]
  funext ν
  simp only [YangMillsMassGap.R5.qshift, step, Pi.add_apply]
  congr 1
  rcases eq_or_ne ν i with rfl | h
  · simp
  · simp [h]

/-- The contract energy is the corridor plaquette sum (same plaquettes, orientation and
normalisation). -/
theorem rectEnergy_eq (V : RectangularConfiguration g s) :
    rectEnergy V = ∑ p : Plaquette (RT s), plaqTerm (rconfigE g s V) p := by
  rw [← (plaqEquiv (RT s)).symm.sum_comp]
  unfold rectEnergy
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := q
  have hhol : plaquetteHolonomy (rconfigE g s V) ((plaqEquiv (RT s)).symm (x, ⟨(i, j), hij⟩)) =
      imageEquiv g (rectPlaquette V x i j) := by
    simp only [plaquetteHolonomy, plaqEquiv, Equiv.coe_fn_symm_mk, rconfigE_apply, rshift_eq,
      rectPlaquette, map_mul, map_inv, mul_assoc]
  unfold plaqTerm
  rw [hhol]
  rfl

/-- **The contract partition function is the corridor `Zq`** on every rectangular box. -/
theorem partition_eq_Zq (C : WilsonFamily g) (β : ℝ) :
    partition g C.haar β s = YangMillsMassGap.R5.ZqG (toUGroup g) β (sides s) := by
  haveI : ∀ μ : Fin 4, NeZero (sides s μ) := fun μ => ⟨(s μ).ne_zero⟩
  unfold partition
  rw [YangMillsMassGap.R5.Zq_eq (G := toUGroup g), partitionG,
    ← (measurePreserving_rconfigE g s C).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  show Real.exp (-β * rectEnergy V) = boltz β (rconfigE g s V)
  rw [boltz, wilsonAction, rectEnergy_eq, neg_mul]

/-! ## 2. Axis-permutation symmetry -/

/-- **Axis-permutation symmetry** of the concrete partition function. -/
theorem partition_perm (C : WilsonFamily g) (β : ℝ) (π : Equiv.Perm Axis) :
    partition g C.haar β (s ∘ π) = partition g C.haar β s := by
  rw [partition_eq_Zq, partition_eq_Zq]
  exact YangMillsMassGap.R5.Zq_perm (G := toUGroup g) β (sides s) π

/-- The seed box with the short side along the upstream time axis `timeAxis = 3`. -/
def seedBoxTime (L : ℕ+) : Axis → ℕ+ := Function.update (cube (2 * L)) timeAxis L

theorem seedBox_eq_comp (L : ℕ+) : seedBox L = seedBoxTime L ∘ Equiv.swap 0 timeAxis := by
  funext i
  fin_cases i <;> simp [seedBox, seedBoxTime, cube, Function.update, Equiv.swap_apply_def] <;> decide

/-- The axis-0 seed defect of the contract equals the time-axis seed defect. -/
theorem rectDefect_time (C : WilsonFamily g) (N p : ℕ) (L : ℕ+) :
    concreteRectangularDefect C N p L =
      2 * freeEnergy g C.haar (C.beta N p) (seedBoxTime L) -
        freeEnergy g C.haar (C.beta N p) (cube (2 * L)) := by
  unfold concreteRectangularDefect rectDefect freeEnergy
  rw [seedBox_eq_comp, partition_perm]

/-! ## 3. The contract seed implies the corridor seed -/

theorem sides_seedBox (L : ℕ+) :
    sides (seedBox L) = ![(L : ℕ), 2 * (L : ℕ), 2 * (L : ℕ), 2 * (L : ℕ)] := by
  funext i
  fin_cases i <;> simp [sides, seedBox, cube, Function.update]

theorem sides_cube (L : ℕ+) : sides (cube L) = ![(L : ℕ), L, L, L] := by
  funext i
  fin_cases i <;> simp [sides, cube]

local notation "Fw" => YangMillsMassGap.SeedPublic.Fw

theorem rectDefect_eq_seed0 (C : WilsonFamily g) (N p : ℕ) (L : ℕ+) :
    concreteRectangularDefect C N p L =
      YangMillsMassGap.E8.seed0 (Fw g (C.beta N p)) L := by
  unfold concreteRectangularDefect rectDefect freeEnergy YangMillsMassGap.E8.seed0
    YangMillsMassGap.SeedPublic.Fw YangMillsMassGap.R5.FwG
  rw [partition_eq_Zq, partition_eq_Zq, sides_seedBox, sides_cube]
  norm_num

theorem rectDefect_eq_seed1 (C : WilsonFamily g) (N p : ℕ) (L : ℕ+) :
    concreteRectangularDefect C N p L =
      YangMillsMassGap.E8.seed1 (Fw g (C.beta N p)) L := by
  rw [rectDefect_eq_seed0]
  unfold YangMillsMassGap.E8.seed0 YangMillsMassGap.E8.seed1 YangMillsMassGap.SeedPublic.Fw
  rw [YangMillsMassGap.R5.Fw_swap1 (G := toUGroup g) (C.beta N p) (2 * (L : ℕ)) (L : ℕ)]

theorem rectDefect_eq_seed2 (C : WilsonFamily g) (N p : ℕ) (L : ℕ+) :
    concreteRectangularDefect C N p L =
      YangMillsMassGap.E8.seed2 (Fw g (C.beta N p)) L := by
  rw [rectDefect_eq_seed0]
  unfold YangMillsMassGap.E8.seed0 YangMillsMassGap.E8.seed2 YangMillsMassGap.SeedPublic.Fw
  rw [YangMillsMassGap.R5.Fw_swap2 (G := toUGroup g) (C.beta N p) (2 * (L : ℕ)) (2 * (L : ℕ)) (L : ℕ) (2 * (L : ℕ))]

theorem rectDefect_eq_seed3 (C : WilsonFamily g) (N p : ℕ) (L : ℕ+) :
    concreteRectangularDefect C N p L =
      YangMillsMassGap.E8.seed3 (Fw g (C.beta N p)) L := by
  rw [rectDefect_eq_seed0]
  unfold YangMillsMassGap.E8.seed0 YangMillsMassGap.E8.seed3 YangMillsMassGap.SeedPublic.Fw
  rw [YangMillsMassGap.R5.Fw_swap3 (G := toUGroup g) (C.beta N p) (2 * (L : ℕ)) (2 * (L : ℕ)) (2 * (L : ℕ)) (L : ℕ)]

/-- One concrete defect bound gives the corridor's four directional seed bounds. -/
theorem seedAt_of_defect {C : WilsonFamily g} {N p : ℕ} {L : ℕ+} {δ : ℝ}
    (h : concreteRectangularDefect C N p L ≤ δ) :
    YangMillsMassGap.SeedPublic.SeedAt g (C.beta N p) L δ :=
  ⟨(rectDefect_eq_seed0 g C N p L) ▸ h, (rectDefect_eq_seed1 g C N p L) ▸ h,
    (rectDefect_eq_seed2 g C N p L) ▸ h, (rectDefect_eq_seed3 g C N p L) ▸ h⟩

variable {g}

/-- The corridor seed data built from the contract seed: `δ = 8/1000`, `ℓ_* = ℓ`,
`Π = [P₀, ∞)`, `b₀(N,p) = L₀ N`. -/
def seedDataOf (C : WilsonFamily g) {ℓ : ℝ} (hℓ : 0 < ℓ) (h : RectangularSeedAt C ℓ) :
    YangMillsMassGap.SeedPublic.SeedData C := by
  classical
  let L₀ := h.choose
  have hL := h.choose_spec
  have hev := Filter.eventually_atTop.1 hL.2.2
  let P0 := hev.choose
  have hP0 := hev.choose_spec
  exact
    { δ := 8 / 1000
      ell := ℓ
      Pi := Set.Ici P0
      N0 := fun p => if hp : P0 ≤ p then (Filter.eventually_atTop.1 (hP0 p hp)).choose else 0
      b0 := fun N _ => (L₀ N : ℕ)
      δ_pos := by norm_num
      δ_le := by norm_num
      ell_pos := hℓ
      infinite := Set.Ici_infinite P0
      seed := by
        intro p hp N hN
        have hp' : P0 ≤ p := hp
        simp only [dif_pos hp'] at hN
        refine ⟨hL.1 N, seedAt_of_defect g ?_, hL.2.1 N⟩
        exact (Filter.eventually_atTop.1 (hP0 p hp')).choose_spec N hN }

@[simp] theorem seedDataOf_δ (C : WilsonFamily g) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : RectangularSeedAt C ℓ) : (seedDataOf C hℓ h).δ = 8 / 1000 := rfl

@[simp] theorem seedDataOf_ell (C : WilsonFamily g) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : RectangularSeedAt C ℓ) : (seedDataOf C hℓ h).ell = ℓ := rfl

/-- **The contract seed implies the corridor seed.** -/
theorem seed_of_rectangularSeedAt (C : WilsonFamily g) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : RectangularSeedAt C ℓ) : YangMillsMassGap.SeedPublic.Seed C :=
  ⟨seedDataOf C hℓ h⟩

/-- **Uniform lattice gap under the contract seed**, at rate `gapTarget ℓ` in physical
units. Eventually in `p` (with `2ℓ ≤ P_p`) and then eventually in `N`, the transfer
spectrum `μ` of the public cubic torus satisfies `μ_j/μ_{j0} ≤ exp(-a_N · gapTarget ℓ)` for
`j ≠ j0`, and the excited trace satisfies `X ≤ exp(-gapTarget ℓ · P_p)/39`.
(Lattice statement; the continuum bridge is not claimed.) -/
theorem lattice_gap_of_seed {B : Maxwell.Reference g} {C : WilsonFamily g}
    (hT : WilsonTrajectory B C) {ℓ : ℝ} (hℓ : 0 < ℓ) (h : RectangularSeedAt C ℓ) :
    ∀ᶠ p in atTop, 2 * ℓ ≤ (C.period p).val → ∀ᶠ N in atTop,
      ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
        HasSum (fun i => μ i ^ YangMillsMassGap.SeedPublic.side C N p)
          (∫ V, Real.exp (-C.beta N p * wilsonEnergy V)
            ∂(Measure.pi fun _ : Site (C.period p * C.denominator N) × Axis => C.haar)) ∧
        (∀ j, j ≠ j0 → μ j / μ j0 ≤ Real.exp (-(C.mesh N * gapTarget ℓ))) ∧
        YangMillsMassGap.RPrime.X (YangMillsMassGap.R5.exRatio μ j0)
            (YangMillsMassGap.SeedPublic.side C N p) ≤
          (1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val)) := by
  classical
  set S := seedDataOf C hℓ h with hS
  have hev := Filter.eventually_atTop.1 (h.choose_spec.2.2)
  filter_upwards [Filter.eventually_ge_atTop hev.choose] with p hp hper
  have hpS : p ∈ S.Pi := hp
  have hper' : 2 * S.ell ≤ (C.period p).val := hper
  filter_upwards [Filter.eventually_ge_atTop (S.N0 p)] with N hN
  exact YangMillsMassGap.SeedPublic.lattice_gap hT S hpS hper' hN

end MassGapBridge
