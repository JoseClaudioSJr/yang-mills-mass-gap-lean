import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Group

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

/-- The special unitary group of complex two-by-two matrices. -/
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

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
  fun ν => if ν = μ then x ν + 1 else x ν

/-- The periodic four-dimensional torus is a lattice with commuting shifts. -/
instance instLattice4DTorus (L : ℕ) [NeZero L] : Lattice4D (Torus4D L) where
  shift := torusShift
  shift_comm x μ ν := by
    funext α
    by_cases hμν : μ = ν
    · subst ν
      simp [torusShift]
    · by_cases hμ : α = μ
      · by_cases hν : α = ν
        · exact False.elim (hμν (Eq.trans (Eq.symm hμ) hν))
        · simp [torusShift, hμ, hν]
      · by_cases hν : α = ν
        · simp [torusShift, hμ, hν]
        · simp [torusShift, hμ, hν]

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
abbrev GaugeConfig (Site : Type*) := Link Site → SU2

/-- A local gauge transformation assigns an SU(2) matrix to every site. -/
abbrev GaugeTransformation (Site : Type*) := Site → SU2

/-- The identity gauge transformation. -/
def gaugeOne : GaugeTransformation Site :=
  fun _ => 1

/-- Pointwise composition of gauge transformations. -/
def gaugeComp (g₁ g₂ : GaugeTransformation Site) : GaugeTransformation Site :=
  fun x => g₁ x * g₂ x

/-- Local gauge action:
`U_{x,μ}^g = g_x U_{x,μ} g_{x+e_μ}^{-1}`. -/
def gaugeAction (g : GaugeTransformation Site) (U : GaugeConfig Site) :
    GaugeConfig Site :=
  fun ℓ => g ℓ.site * U ℓ * (g (Lattice4D.shift ℓ.site ℓ.dir))⁻¹

/-- The identity gauge transformation leaves every link configuration unchanged. -/
theorem gaugeAction_one (U : GaugeConfig Site) :
    gaugeAction (gaugeOne (Site := Site)) U = U := by
  funext ℓ
  simp [gaugeAction, gaugeOne]

/-- The gauge action is a left action: it respects pointwise composition. -/
theorem gaugeAction_comp (g₁ g₂ : GaugeTransformation Site) (U : GaugeConfig Site) :
    gaugeAction g₁ (gaugeAction g₂ U) =
      gaugeAction (gaugeComp g₁ g₂) U := by
  funext ℓ
  simp only [gaugeAction, gaugeComp]
  group

/-- Ordered holonomy around an oriented plaquette. -/
def plaquetteHolonomy (U : GaugeConfig Site) (p : Plaquette Site) : SU2 :=
  let x := p.site
  let μ := p.dir1
  let ν := p.dir2
  let xμ := Lattice4D.shift x μ
  let xν := Lattice4D.shift x ν
  U ⟨x, μ⟩ * U ⟨xμ, ν⟩ *
    (U ⟨xν, μ⟩)⁻¹ * (U ⟨x, ν⟩)⁻¹

/-- Plaquette holonomy transforms by conjugation at its base point. -/
theorem plaquette_gauge_covariant (g : GaugeTransformation Site)
    (U : GaugeConfig Site) (p : Plaquette Site) :
    plaquetteHolonomy (gaugeAction g U) p =
      g p.site * plaquetteHolonomy U p * (g p.site)⁻¹ := by
  simp only [plaquetteHolonomy, gaugeAction]
  rw [Lattice4D.shift_comm p.site p.dir2 p.dir1]
  group

/-- The complex trace of a plaquette holonomy is gauge invariant. -/
theorem trace_gauge_invariant (g : GaugeTransformation Site)
    (U : GaugeConfig Site) (p : Plaquette Site) :
    Matrix.trace
        ((plaquetteHolonomy (gaugeAction g U) p :
          SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace
        ((plaquetteHolonomy U p :
          SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [plaquette_gauge_covariant]
  simp only [Submonoid.coe_mul]
  rw [Matrix.trace_mul_cycle]
  have h_inv :
      (((g p.site)⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
        (g p.site : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel]
    rfl
  rw [h_inv, Matrix.one_mul]

end Kinematics

end YangMillsMassGap.G5A
