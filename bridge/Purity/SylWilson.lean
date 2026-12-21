import SylInd
import E7SYL

/-!
# SYL-ONEBOX, linha `L ≥ 256`, provado para a energia livre de Wilson

Crédito: SYLforge (one-box.tex, commit 6235f22), teorema "purity". A prova formal segue o artigo,
com duas mudanças: o lema "loss" é provado por Hölder entre momentos (não por rearranjo), e a
barreira é usada sem `φ⁻¹`. Constantes: `c = 3.4835`, `b = e^{−3.4935}`, `m = 0.01/L`.

Resultado: `SylPurity g` deixa de ser hipótese. `bridge_of_relaxed_proved` compõe com
`E7SYL.bridge_of_relaxed` (inalterado) e com a ponte congelada `HB114.bridge_of_SeedG`.
-/

set_option autoImplicit false

noncomputable section

namespace SylWilson

open YangMills YangMills.Wilson YangMillsMassGap YangMillsMassGap.SeedPublic
  YangMillsMassGap.PublicBridge

variable {dG : ℕ} (G : G5A.UGroup dG)

/-- A função de partição de Wilson como função de quatro lados. -/
def Zw (β : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d => R5.ZqG G β ![a, b, c, d]

lemma Zw_perm (β : ℝ) (N N' : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) (h : N' = N ∘ π) :
    R5.ZqG G β N' = R5.ZqG G β N := by
  rw [h, R5.Zq_perm]

theorem symSpec {β : ℝ} (hβ : 0 ≤ β) : Syl.SymSpec (Zw G β) where
  s01 a b c d := (Zw_perm G β _ _ (Equiv.swap 0 1) (by funext μ; fin_cases μ <;> rfl)).symm
  s12 a b c d := (Zw_perm G β _ _ (Equiv.swap 1 2) (by funext μ; fin_cases μ <;> rfl)).symm
  s23 a b c d := (Zw_perm G β _ _ (Equiv.swap 2 3) (by funext μ; fin_cases μ <;> rfl)).symm
  spec b c d hb hc hd := by
    obtain ⟨ι, μ, j0, h0, hmax, hpos, key⟩ := R5.eigen_family (G := G) hβ hb hc hd
    exact ⟨ι, μ, j0, h0, hmax, hpos, key⟩

lemma seed0_eq (β : ℝ) (L : ℕ) :
    E8.seed0 (R5.FwG G β) L = Syl.A4 (Zw G β) L (2 * L) (2 * L) (2 * L) := rfl

lemma seed1_eq {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) :
    E8.seed1 (R5.FwG G β) L = E8.seed0 (R5.FwG G β) L := by
  have h := symSpec G hβ
  simp only [E8.seed1, E8.seed0, R5.FwG]
  rw [show R5.ZqG G β ![2 * L, L, 2 * L, 2 * L] = R5.ZqG G β ![L, 2 * L, 2 * L, 2 * L] from
    (h.s01 L (2 * L) (2 * L) (2 * L)).symm]

lemma seed2_eq {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) :
    E8.seed2 (R5.FwG G β) L = E8.seed0 (R5.FwG G β) L := by
  have h := symSpec G hβ
  simp only [E8.seed2, E8.seed0, R5.FwG]
  rw [show R5.ZqG G β ![2 * L, 2 * L, L, 2 * L] = R5.ZqG G β ![L, 2 * L, 2 * L, 2 * L] from
    ((h.s12 (2 * L) L (2 * L) (2 * L)).symm.trans (h.s01 L (2 * L) (2 * L) (2 * L)).symm)]

lemma seed3_eq {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) :
    E8.seed3 (R5.FwG G β) L = E8.seed0 (R5.FwG G β) L := by
  have h := symSpec G hβ
  simp only [E8.seed3, E8.seed0, R5.FwG]
  rw [show R5.ZqG G β ![2 * L, 2 * L, 2 * L, L] = R5.ZqG G β ![L, 2 * L, 2 * L, 2 * L] from
    ((h.s23 (2 * L) (2 * L) L (2 * L)).symm.trans
      ((h.s12 (2 * L) L (2 * L) (2 * L)).symm.trans (h.s01 L (2 * L) (2 * L) (2 * L)).symm))]

/-- **SYL-ONEBOX, linha `L ≥ 256`, provado** para todo grupo de gauge e todo `β > 0`. -/
theorem sylPurityAt (g : GaugeGroup) {β : ℝ} (hβ : 0 < β) : E7SYL.SylPurityAt g β := by
  intro L hL hseed S hS
  have h0 := hseed.1
  rw [seed0_eq] at h0
  have hP := Syl.purity_abstract (symSpec (toUGroup g) hβ.le) hL h0 S hS
  have e0 := seed0_eq (toUGroup g) β S
  refine ⟨?_, ?_, ?_, ?_⟩
  · show E8.seed0 (Fw g β) S ≤ _
    rw [e0]; exact hP
  · show E8.seed1 (Fw g β) S ≤ _
    rw [seed1_eq _ hβ.le, e0]; exact hP
  · show E8.seed2 (Fw g β) S ≤ _
    rw [seed2_eq _ hβ.le, e0]; exact hP
  · show E8.seed3 (Fw g β) S ≤ _
    rw [seed3_eq _ hβ.le, e0]; exact hP

theorem sylPurity (g : GaugeGroup) : E7SYL.SylPurity g := fun _ hβ => sylPurityAt g hβ

open MeasureTheory Filter Topology YangMills.Hierarchy MassGapBridge MassGapBridge.Public in
/-- **Semente relaxada (`δ ≤ 0.058`, `b₀ ≥ 256`) + ponte congelada**, sem a hipótese SYL. -/
theorem bridge_of_relaxed_proved {g : GaugeGroup} (h : E7SYL.RelaxedSeedG g) :
    ∃ (run : Construction g) (B : Maxwell.Reference g) (_ : run.Realizes B)
      (S : SeedData run.family) (p : ℕ → ℕ) (hp : StrictMono p)
      (lattice : WilsonData B run.family) (values : PeriodPointTable run.family)
      (_ : ContinuumLimit lattice values (p ∘ (run.refine p hp).indices)
        (run.refine p hp).hierarchy),
      0 < MassGapBridge.gapTarget S.ell ∧
      HasEnergyGapAt (run.refine p hp).hierarchy.theory (MassGapBridge.gapTarget S.ell) ∧
      HasMassGapAt (run.refine p hp).hierarchy.theory (MassGapBridge.gapTarget S.ell) :=
  E7SYL.bridge_of_relaxed (sylPurity g) h

end SylWilson
