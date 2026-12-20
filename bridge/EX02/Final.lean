import EX02.SU2
import EX02.JointExcited

/-!
# EX-02: combined, non-vacuous statement

For the concrete compact simple group SU(2), the published existence theorem holds,
and every continuum limit it produces has an excited state charging
`forwardCone \ {0}`. No mass gap is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace YangMills.EX02
open scoped InnerProductSpace

theorem su2_existence_excited :
    ∃ (free : Maxwell.Reference su2Gauge) (run : Wilson.Construction su2Gauge),
      run.Realizes free ∧
      ∀ (p : ℕ → ℕ) (increasing : StrictMono p),
        let T := (run.refine p increasing).hierarchy
        ∃ ψ : T.H.carrier, ψ ≠ 0 ∧
          ⟪(T.theory.fields.vacuum : T.H.carrier), ψ⟫_ℂ = 0 ∧
          T.theory.energyMomentum.diagonal ψ (forwardCone ∩ {0}ᶜ) ≠ 0 ∧
          T.theory.energyMomentum.projection (forwardCone ∩ {0}ᶜ) ≠ 0 :=
  jointExistence_excited su2Gauge su2Gauge_isSimple

end YangMills.EX02
