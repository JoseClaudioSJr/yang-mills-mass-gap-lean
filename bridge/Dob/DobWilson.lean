import DobGibbs
import YangMillsMassGap.G5B_Wilson

/-!
# D2 para Wilson (FECHO): núcleos condicionais de um elo, grupo compacto qualquer

`G : UGroup d` arbitrário (SU(2), G₂, …), rede `Site` com `Lattice4D`, finita.

* `plaqSupp p`: os quatro elos da plaqueta.
* `plaqTerm_update_of_not_mem`: `plaqTerm` só depende dos elos de `plaqSupp p`.
* `wilsonK β ℓ`: núcleo condicional de Wilson no elo `ℓ` (relativo a Haar).
* `wilson_kerDataTV`: hipóteses de `Dob.compare_tv` com
  `c ℓ ℓ' = β · #{p : ℓ, ℓ' ∈ p}` (`ℓ ≠ ℓ'`), isto é `osc(ΔV) ≤ 4β m`, `TV ≤ β m`.
* `ym_invariant`: a medida de Wilson do corredor (`ymMeasureG`) é invariante por `wilsonK`.

Nada do corredor é alterado.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory Function
open YangMillsMassGap.G5A YangMillsMassGap.G5B

namespace Dob.Wilson

variable {d : ℕ} {G : UGroup d}
variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]

/-- Os quatro elos de uma plaqueta. -/
def plaqSupp (p : Plaquette Site) : Finset (Link Site) :=
  {⟨p.site, p.dir1⟩, ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩,
    ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩, ⟨p.site, p.dir2⟩}

omit [Fintype Site] in
theorem plaqTerm_update_of_not_mem (p : Plaquette Site) (U : GaugeConfig G Site)
    (ℓ : Link Site) (t : G.carrier) (h : ℓ ∉ plaqSupp p) :
    plaqTerm (update U ℓ t) p = plaqTerm U p := by
  simp only [plaqSupp, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold plaqTerm plaquetteHolonomy
  simp only [update_of_ne (Ne.symm h1), update_of_ne (Ne.symm h2), update_of_ne (Ne.symm h3),
    update_of_ne (Ne.symm h4)]

/-- Multiplicidade: número de plaquetas que contêm `ℓ` e `ℓ'`. -/
def mult (ℓ ℓ' : Link Site) : ℕ :=
  (Finset.univ.filter fun p : Plaquette Site => ℓ ∈ plaqSupp p ∧ ℓ' ∈ plaqSupp p).card

/-- Coeficientes de influência de Wilson (VT): `β · m_{ℓℓ'}` fora da diagonal. -/
noncomputable def coef (β : ℝ) (ℓ ℓ' : Link Site) : ℝ :=
  if ℓ' = ℓ then 0 else β * (mult ℓ ℓ' : ℝ)

/-- Núcleo condicional de Wilson no elo `ℓ`. -/
noncomputable def wilsonK (β : ℝ) (ℓ : Link Site) : GaugeConfig G Site → G.carrier → ℝ :=
  condK (haarG G) (wilsonAction β) ℓ

theorem continuous_wilsonAction' (β : ℝ) :
    Continuous fun U : GaugeConfig G Site => wilsonAction β U := by
  unfold wilsonAction
  exact continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_plaqTerm p)

/-- **Hipóteses de Dobrushin para Wilson**, influência em VT `c = β m`. -/
theorem wilson_kerDataTV {β : ℝ} (hβ : 0 ≤ β) (J : Finset (Link Site)) :
    KerDataTV (haarG G) (fun ℓ => wilsonK (G := G) β ℓ) J (coef β) := by
  have hV := continuous_wilsonAction' (G := G) (Site := Site) β
  refine ⟨fun i _ => continuous_condK _ hV i, fun i _ => condK_nonneg _ hV i,
    fun i _ => condK_norm _ hV i, fun i _ => condK_indep _ i, ?_, ?_⟩
  · intro i _ x j t hji
    have hω : 0 ≤ 2 * 2 * β * (mult i j : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hβ) (Nat.cast_nonneg _)
    have hosc : ∀ (x : GaugeConfig G Site) (t s s' : G.carrier), (wilsonAction β (update (update x j t) i s)
          - wilsonAction β (update x i s))
        - (wilsonAction β (update (update x j t) i s') - wilsonAction β (update x i s'))
        ≤ 2 * 2 * β * (mult i j : ℝ) := by
      intro x t s s'
      have := osc_local (I := Link Site) (S := G.carrier) (P := Plaquette Site)
        (fun p U => plaqTerm U p) plaqSupp (B := 2) hβ
        (fun p U => plaqTerm_nonneg U p) (fun p U => plaqTerm_le_two U p)
        (fun p U ℓ t h => plaqTerm_update_of_not_mem p U ℓ t h) hji x t s s'
      simpa [wilsonAction, mult] using this
    have := condK_infl (haarG G) hV i j hω hosc x t
    have hc : coef β i j = β * (mult i j : ℝ) := by simp [coef, hji]
    rw [hc]
    unfold wilsonK
    linarith
  · intro i j
    unfold coef
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hβ (Nat.cast_nonneg _)

/-- **Invariância da medida de Wilson do corredor** pelo núcleo de um elo. -/
theorem ym_invariant {β : ℝ} (ℓ : Link Site) {g : GaugeConfig G Site → ℝ} (hg : Continuous g) :
    ∫ U, Kop (haarG G) (wilsonK β ℓ) ℓ g U ∂(ymMeasureG G (Site := Site) β)
      = ∫ U, g U ∂(ymMeasureG G (Site := Site) β) := by
  have hV := continuous_wilsonAction' (G := G) (Site := Site) β
  have hmeas : Measurable fun U : GaugeConfig G Site => ENNReal.ofReal (boltz β U) :=
    ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable
  have hlt : ∀ᵐ U ∂(haarConfigG G (Site := Site)), ENNReal.ofReal (boltz β U) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  simp only [ymMeasureG, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hmeas hlt, smul_eq_mul]
  congr 1
  have hb : ∀ U : GaugeConfig G Site, (ENNReal.ofReal (boltz β U)).toReal = Real.exp (-wilsonAction β U) := fun U =>
    ENNReal.toReal_ofReal (Real.exp_pos _).le
  simp only [hb]
  have := condK_invariant (haarG G) hV ℓ hg
  simp only [haarConfigG]
  rw [show (fun U => Real.exp (-wilsonAction β U) * Kop (haarG G) (wilsonK β ℓ) ℓ g U)
      = fun U => Kop (haarG G) (condK (haarG G) (wilsonAction β) ℓ) ℓ g U
          * Real.exp (-wilsonAction β U) from funext fun U => mul_comm _ _,
    show (fun U => Real.exp (-wilsonAction β U) * g U)
      = fun U => g U * Real.exp (-wilsonAction β U) from funext fun U => mul_comm _ _]
  exact this

end Dob.Wilson

