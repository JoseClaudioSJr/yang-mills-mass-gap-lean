import Comparators.Existence.Solution
import EX02.Excited

/-!
# EX-02C applied to the published construction

For the very witness of `YangMills.jointExistence`, every continuum limit produced
by `Realizes` (every strictly increasing volume sequence) has a nonzero state
orthogonal to the vacuum whose spectral measure charges `forwardCone \ {0}`.
No mass gap is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills.EX02
open scoped InnerProductSpace

theorem jointExistence_excited (g : GaugeGroup) (simple : g.IsSimple) :
    ∃ (free : Maxwell.Reference g) (run : Wilson.Construction g),
      run.Realizes free ∧
      ∀ (p : ℕ → ℕ) (increasing : StrictMono p),
        let T := (run.refine p increasing).hierarchy
        ∃ ψ : T.H.carrier, ψ ≠ 0 ∧
          ⟪(T.theory.fields.vacuum : T.H.carrier), ψ⟫_ℂ = 0 ∧
          T.theory.energyMomentum.diagonal ψ (forwardCone ∩ {0}ᶜ) ≠ 0 ∧
          T.theory.energyMomentum.projection (forwardCone ∩ {0}ᶜ) ≠ 0 := by
  obtain ⟨free, run, h⟩ := YangMills.jointExistence g simple
  refine ⟨free, run, h, fun p increasing => ?_⟩
  obtain ⟨_, _, _, _, hlim⟩ := h
  have L := hlim p increasing
  exact excited_state _ L.reconstruction L.trace

end YangMills.EX02
