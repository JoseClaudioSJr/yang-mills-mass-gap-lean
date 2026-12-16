import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic

/-!
# G5-A: finite-lattice SU(2) gauge kinematics

This module defines SU(2)-valued link configurations, local gauge transformations,
plaquette holonomies, and proves gauge covariance of plaquette holonomy and
gauge invariance of its trace.

The algebraic interface is parametrized by a lattice with commuting shifts.
A concrete finite four-dimensional periodic lattice is given by `(ZMod L)^4`
for `[NeZero L]`. No Haar measure, Wilson action, or infinite-volume limit is
constructed here.
-/

set_option autoImplicit false

namespace YangMillsMassGap.G5A

/-- A gauge group given in a fixed unitary matrix representation: a closed submonoid of
`d × d` complex matrices, contained in the unitary group and closed under `star`. This is the
data used from the public `GaugeGroup` (`image ≤ unitaryGroup (Fin (n+1)) ℂ`, `imageClosed`).
SU(2) is the case `d = 2`, `carrier = specialUnitaryGroup`. -/
structure UGroup (d : ℕ) where
  carrier : Submonoid (Matrix (Fin d) (Fin d) ℂ)
  le_unitary : carrier ≤ Matrix.unitaryGroup (Fin d) ℂ
  star_mem' : ∀ {A : Matrix (Fin d) (Fin d) ℂ}, A ∈ carrier → star A ∈ carrier
  isClosed' : IsClosed (carrier : Set (Matrix (Fin d) (Fin d) ℂ))

namespace UGroup

variable {d : ℕ} (G : UGroup d)

theorem star_mul_self (A : G.carrier) : star (A : Matrix (Fin d) (Fin d) ℂ) * A = 1 :=
  (Matrix.mem_unitaryGroup_iff'.1 (G.le_unitary A.2))

theorem mul_star_self (A : G.carrier) : (A : Matrix (Fin d) (Fin d) ℂ) * star (A : Matrix (Fin d) (Fin d) ℂ) = 1 :=
  (Matrix.mem_unitaryGroup_iff.1 (G.le_unitary A.2))

/-- The group structure: the inverse is the conjugate transpose. -/
instance instGroup : Group G.carrier :=
  { (inferInstance : Monoid G.carrier) with
    inv := fun A => ⟨star (A : Matrix (Fin d) (Fin d) ℂ), G.star_mem' A.2⟩
    inv_mul_cancel := fun A => Subtype.ext (G.star_mul_self A) }

theorem coe_inv (A : G.carrier) :
    ((A⁻¹ : G.carrier) : Matrix (Fin d) (Fin d) ℂ) = star (A : Matrix (Fin d) (Fin d) ℂ) := rfl

-- gen:keep-begin
/-- SU(2) as a `UGroup 2`. -/
def su2 : UGroup 2 where
  carrier := Matrix.specialUnitaryGroup (Fin 2) ℂ
  le_unitary := fun _ h => (Matrix.mem_specialUnitaryGroup_iff.1 h).1
  star_mem' := fun {A} h => by
    obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.1 h
    refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff] at hu ⊢
      rw [star_star]
      exact Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_unitaryGroup_iff.2 hu)
    · rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hd, star_one]
  isClosed' := by
    have : ((Matrix.specialUnitaryGroup (Fin 2) ℂ : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)) :
        Set (Matrix (Fin 2) (Fin 2) ℂ)) =
        {A | star A * A = 1} ∩ {A | Matrix.det A = 1} := by
      ext A
      simp [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    rw [this]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const)

-- gen:keep-end

end UGroup

variable {d : ℕ} {G : UGroup d}

/-- Local name for the gauge group (kept as `SU2` to minimise changes downstream). -/
local notation "SU2" => G.carrier

/-- Interface for a four-dimensional lattice with commuting unit shifts. -/
class Lattice4D (Site : Type*) where
  shift : Site → Fin 4 → Site
  shift_comm : ∀ (x : Site) (μ ν : Fin 4),
    shift (shift x μ) ν = shift (shift x ν) μ

section ConcreteTorus

/-- The finite four-dimensional torus `(ZMod L)^4`. -/
abbrev Torus4D (L : ℕ) := Fin 4 → ZMod L

/-- Unit shift in direction `μ` on the finite torus. -/
def torusShift {L : ℕ} (x : Torus4D L) (μ : Fin 4) : Torus4D L :=
  fun ν => x ν + if ν = μ then 1 else 0

/-- The periodic four-dimensional torus is a lattice with commuting shifts. -/
instance instLattice4DTorus (L : ℕ) [NeZero L] : Lattice4D (Torus4D L) where
  shift := torusShift
  shift_comm x μ ν := by
    funext α
    simp only [torusShift]
    ac_rfl

end ConcreteTorus

section Kinematics

variable {Site : Type*} [Lattice4D Site]

/-- Positively oriented link, represented by its base site and direction. -/
structure Link (Site : Type*) where
  site : Site
  dir : Fin 4
deriving DecidableEq

/-- Canonically oriented plaquette, with `dir1 < dir2`. -/
structure Plaquette (Site : Type*) where
  site : Site
  dir1 : Fin 4
  dir2 : Fin 4
  h_lt : dir1 < dir2
deriving DecidableEq

/-- A gauge configuration assigns an SU(2) matrix to every oriented link. -/
abbrev GaugeConfig (G : UGroup d) (Site : Type*) := Link Site → G.carrier

/-- A local gauge transformation assigns an SU(2) matrix to every site. -/
abbrev GaugeTransformation (G : UGroup d) (Site : Type*) := Site → G.carrier

/-- The identity gauge transformation. -/
def gaugeOne : GaugeTransformation G Site :=
  fun _ => 1

/-- Pointwise composition of gauge transformations. -/
def gaugeComp (g₁ g₂ : GaugeTransformation G Site) : GaugeTransformation G Site :=
  fun x => g₁ x * g₂ x

/-- Local gauge action:
`U_{x,μ}^g = g_x U_{x,μ} g_{x+e_μ}^{-1}`. -/
def gaugeAction (g : GaugeTransformation G Site) (U : GaugeConfig G Site) :
    GaugeConfig G Site :=
  fun ℓ => g ℓ.site * U ℓ * (g (Lattice4D.shift ℓ.site ℓ.dir))⁻¹

/-- The identity gauge transformation leaves every link configuration unchanged. -/
theorem gaugeAction_one (U : GaugeConfig G Site) :
    gaugeAction (gaugeOne (Site := Site)) U = U := by
  funext ℓ
  simp [gaugeAction, gaugeOne]

/-- The gauge action is a left action: it respects pointwise composition. -/
theorem gaugeAction_comp (g₁ g₂ : GaugeTransformation G Site) (U : GaugeConfig G Site) :
    gaugeAction g₁ (gaugeAction g₂ U) =
      gaugeAction (gaugeComp g₁ g₂) U := by
  funext ℓ
  simp only [gaugeAction, gaugeComp]
  group

/-- Ordered holonomy around an oriented plaquette. -/
def plaquetteHolonomy (U : GaugeConfig G Site) (p : Plaquette Site) : SU2 :=
  let x := p.site
  let μ := p.dir1
  let ν := p.dir2
  let xμ := Lattice4D.shift x μ
  let xν := Lattice4D.shift x ν
  U ⟨x, μ⟩ * U ⟨xμ, ν⟩ *
    (U ⟨xν, μ⟩)⁻¹ * (U ⟨x, ν⟩)⁻¹

/-- Plaquette holonomy transforms by conjugation at its base point. -/
theorem plaquette_gauge_covariant (g : GaugeTransformation G Site)
    (U : GaugeConfig G Site) (p : Plaquette Site) :
    plaquetteHolonomy (gaugeAction g U) p =
      g p.site * plaquetteHolonomy U p * (g p.site)⁻¹ := by
  simp only [plaquetteHolonomy, gaugeAction]
  rw [Lattice4D.shift_comm p.site p.dir2 p.dir1]
  group

/-- The complex trace of a plaquette holonomy is gauge invariant. -/
theorem trace_gauge_invariant (g : GaugeTransformation G Site)
    (U : GaugeConfig G Site) (p : Plaquette Site) :
    Matrix.trace
        ((plaquetteHolonomy (gaugeAction g U) p :
          SU2) : Matrix (Fin d) (Fin d) ℂ) =
      Matrix.trace
        ((plaquetteHolonomy U p :
          SU2) : Matrix (Fin d) (Fin d) ℂ) := by
  rw [plaquette_gauge_covariant]
  simp only [Submonoid.coe_mul]
  rw [Matrix.trace_mul_cycle]
  have h_inv :
      (((g p.site)⁻¹ : SU2) : Matrix (Fin d) (Fin d) ℂ) *
        (g p.site : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel]
    rfl
  rw [h_inv, Matrix.one_mul]

end Kinematics

end YangMillsMassGap.G5A
