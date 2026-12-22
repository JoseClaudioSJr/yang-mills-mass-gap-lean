import DobGeom

/-!
# SC-ROB-1: robustez da contração de Dobrushin sob perturbação local da ação de Wilson

Ação perturbada `S = β Σ_p plaq_p + ε Σ_X ψ_X`, com termos extras `ψ_X` contínuos,
`0 ≤ ψ_X ≤ B`, e `ψ_X` dependendo só dos elos de `supp X` (alcance arbitrário, sem
hipótese de invariância por translação). `G` é qualquer `UGroup`.

* `rob_kerDataTV`: os núcleos condicionais de `S` satisfazem as hipóteses de
  `Dob.compare_tv` com `c ℓ ℓ' = β·m_{ℓℓ'} + (B/2)·ε·m^X_{ℓℓ'}` (`ℓ ≠ ℓ'`).
* `sum_multX_le`: `Σ_j m^X_{ij} ≤ N·r` se `≤ N` termos contêm `i` e `|supp X| ≤ r`.
* `rob_row_le` (toro `RTorus`): `Σ_j c_{ij} ≤ 18β + (B/2)·ε·N·r`.
* `rob_invariant`: a medida `e^{−S}·Haar` (normalizada ou não) é invariante pelos núcleos.
* `rob_compare`: comparação de Dobrushin (pesos `w`) para quaisquer duas medidas invariantes.

Isto **não** conecta à trajetória RG; é só o passo 1 da frente de robustez.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory Function
open YangMillsMassGap.G5A YangMillsMassGap.G5B
open Dob.Wilson

namespace Dob.Rob

variable {d : ℕ} {G : UGroup d}
variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]
variable {P : Type*} [Fintype P]

/-- Ação de Wilson perturbada por termos locais. -/
noncomputable def pertAction (β ε : ℝ) (ψ : P → GaugeConfig G Site → ℝ)
    (U : GaugeConfig G Site) : ℝ :=
  wilsonAction β U + ε * ∑ X, ψ X U

/-- Número de termos extras que contêm `ℓ` e `ℓ'`. -/
def multX (supp : P → Finset (Link Site)) (ℓ ℓ' : Link Site) : ℕ :=
  (Finset.univ.filter fun X => ℓ ∈ supp X ∧ ℓ' ∈ supp X).card

/-- Coeficientes de influência (VT) da ação perturbada. -/
noncomputable def coefR (β ε B : ℝ) (supp : P → Finset (Link Site)) (ℓ ℓ' : Link Site) : ℝ :=
  if ℓ' = ℓ then 0 else β * (mult ℓ ℓ' : ℝ) + B / 2 * ε * (multX supp ℓ ℓ' : ℝ)

/-- Hipóteses sobre os termos extras. -/
structure LocalTerms (ψ : P → GaugeConfig G Site → ℝ) (supp : P → Finset (Link Site))
    (B : ℝ) : Prop where
  cont : ∀ X, Continuous (ψ X)
  nonneg : ∀ X U, 0 ≤ ψ X U
  le : ∀ X U, ψ X U ≤ B
  loc : ∀ X U ℓ t, ℓ ∉ supp X → ψ X (update U ℓ t) = ψ X U

variable {ψ : P → GaugeConfig G Site → ℝ} {supp : P → Finset (Link Site)} {B : ℝ}

theorem continuous_pertAction (hψ : LocalTerms ψ supp B) (β ε : ℝ) :
    Continuous fun U : GaugeConfig G Site => pertAction β ε ψ U := by
  unfold pertAction
  exact (continuous_wilsonAction' β).add
    (continuous_const.mul (continuous_finsetSum _ fun X _ => hψ.cont X))

/-- **Hipóteses de Dobrushin para a ação perturbada.** -/
theorem rob_kerDataTV (hψ : LocalTerms ψ supp B) (hB : 0 ≤ B) {β ε : ℝ} (hβ : 0 ≤ β)
    (hε : 0 ≤ ε) (J : Finset (Link Site)) :
    KerDataTV (haarG G) (fun ℓ => condK (haarG G) (pertAction β ε ψ) ℓ) J
      (coefR β ε B supp) := by
  have hV := continuous_pertAction hψ (G := G) (Site := Site) β ε
  refine ⟨fun i _ => continuous_condK _ hV i, fun i _ => condK_nonneg _ hV i,
    fun i _ => condK_norm _ hV i, fun i _ => condK_indep _ i, ?_, ?_⟩
  · intro i _ x j t hji
    have hω : 0 ≤ 2 * 2 * β * (mult i j : ℝ) + 2 * B * ε * (multX supp i j : ℝ) := by positivity
    have hosc : ∀ (x : GaugeConfig G Site) (t s s' : G.carrier),
        (pertAction β ε ψ (update (update x j t) i s) - pertAction β ε ψ (update x i s))
          - (pertAction β ε ψ (update (update x j t) i s') - pertAction β ε ψ (update x i s'))
        ≤ 2 * 2 * β * (mult i j : ℝ) + 2 * B * ε * (multX supp i j : ℝ) := by
      intro x t s s'
      have hW := osc_local (I := Link Site) (S := G.carrier) (P := Plaquette Site)
        (fun p U => plaqTerm U p) plaqSupp (B := 2) hβ
        (fun p U => plaqTerm_nonneg U p) (fun p U => plaqTerm_le_two U p)
        (fun p U ℓ t h => plaqTerm_update_of_not_mem p U ℓ t h) hji x t s s'
      have hE := osc_local (I := Link Site) (S := G.carrier) (P := P)
        ψ supp (B := B) hε hψ.nonneg hψ.le hψ.loc hji x t s s'
      simp only [] at hW hE
      simp only [pertAction, wilsonAction, mult, multX] at hW hE ⊢
      linarith
    have := condK_infl (haarG G) hV i j hω hosc x t
    have hc : coefR β ε B supp i j = β * (mult i j : ℝ) + B / 2 * ε * (multX supp i j : ℝ) := by
      simp [coefR, hji]
    rw [hc]
    linarith
  · intro i j
    unfold coefR
    split_ifs
    · exact le_rfl
    · positivity

omit [Fintype Site] in
/-- Contagem dupla: `Σ_j m^X_{ij} ≤ N·r`. -/
theorem sum_multX_le [Fintype Site] (i : Link Site) {N r : ℕ}
    (hN : (Finset.univ.filter fun X => i ∈ supp X).card ≤ N) (hr : ∀ X, (supp X).card ≤ r) :
    ∑ j, multX supp i j ≤ N * r := by
  unfold multX
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hX : ∀ X : P, (∑ j : Link Site, if i ∈ supp X ∧ j ∈ supp X then 1 else 0)
      ≤ if i ∈ supp X then r else 0 := by
    intro X
    by_cases hi : i ∈ supp X
    · simp only [hi, true_and, if_true]
      rw [Finset.sum_boole, Nat.cast_id]
      calc (Finset.univ.filter fun j => j ∈ supp X).card = (supp X).card := by
            congr 1; ext j; simp
        _ ≤ r := hr X
    · simp [hi]
  calc ∑ X : P, ∑ j : Link Site, (if i ∈ supp X ∧ j ∈ supp X then 1 else 0)
      ≤ ∑ X : P, (if i ∈ supp X then r else 0) := Finset.sum_le_sum fun X _ => hX X
    _ = (Finset.univ.filter fun X => i ∈ supp X).card * r := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ N * r := Nat.mul_le_mul_right r hN

end Dob.Rob

namespace Dob.Rob

open Dob.Geom YangMillsMassGap.R5

variable {d : ℕ} {G : UGroup d}
variable {T : ℕ} [NeZero T] {Sp : Fin 3 → ℕ} [∀ k, NeZero (Sp k)]
variable {P : Type*} [Fintype P]

/-- **Soma por linha** no toro: `Σ_j c_{ij} ≤ 18β + (B/2)·ε·N·r`. -/
theorem rob_row_le {β ε B : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (supp : P → Finset (Link (RTorus T Sp))) (i : Link (RTorus T Sp)) {N r : ℕ}
    (hN : (Finset.univ.filter fun X => i ∈ supp X).card ≤ N) (hr : ∀ X, (supp X).card ≤ r) :
    ∑ j, coefR β ε B supp i j ≤ 18 * β + B / 2 * ε * ((N : ℝ) * r) := by
  have hsplit : ∀ j, coefR β ε B supp i j
      = coef β i j + (if j = i then 0 else B / 2 * ε * (multX supp i j : ℝ)) := by
    intro j; unfold coefR coef; split_ifs <;> ring
  simp only [hsplit, Finset.sum_add_distrib]
  have h1 := sum_coef_le hβ i
  have h2 : ∑ j, (if j = i then (0 : ℝ) else B / 2 * ε * (multX supp i j : ℝ))
      ≤ B / 2 * ε * ((N : ℝ) * r) := by
    calc _ ≤ ∑ j, B / 2 * ε * (multX supp i j : ℝ) := by
          apply Finset.sum_le_sum; intro j _; split_ifs
          · positivity
          · exact le_rfl
      _ = B / 2 * ε * ((∑ j, multX supp i j : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]; push_cast; ring
      _ ≤ B / 2 * ε * ((N : ℝ) * r) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast sum_multX_le i hN hr
  linarith

end Dob.Rob

namespace Dob.Rob

variable {d : ℕ} {G : UGroup d}
variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]
variable {P : Type*} [Fintype P]
variable {ψ : P → GaugeConfig G Site → ℝ} {supp : P → Finset (Link Site)} {B : ℝ}

/-- Medida de Gibbs (não normalizada) da ação perturbada. -/
noncomputable def pertMeasure (β ε : ℝ) (ψ : P → GaugeConfig G Site → ℝ) :
    Measure (GaugeConfig G Site) :=
  (haarConfigG G (Site := Site)).withDensity
    fun U => ENNReal.ofReal (Real.exp (-pertAction β ε ψ U))

/-- **Invariância** de `e^{−S}·Haar` pelo núcleo de um elo. -/
theorem rob_invariant (hψ : LocalTerms ψ supp B) (β ε : ℝ) (ℓ : Link Site)
    {g : GaugeConfig G Site → ℝ} (hg : Continuous g) :
    ∫ U, Kop (haarG G) (condK (haarG G) (pertAction β ε ψ) ℓ) ℓ g U ∂(pertMeasure β ε ψ)
      = ∫ U, g U ∂(pertMeasure β ε ψ) := by
  have hV := continuous_pertAction hψ (G := G) (Site := Site) β ε
  have hmeas : Measurable fun U : GaugeConfig G Site =>
      ENNReal.ofReal (Real.exp (-pertAction β ε ψ U)) :=
    ENNReal.measurable_ofReal.comp hV.neg.rexp.measurable
  have hlt : ∀ᵐ U ∂(haarConfigG G (Site := Site)),
      ENNReal.ofReal (Real.exp (-pertAction β ε ψ U)) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  simp only [pertMeasure, integral_withDensity_eq_integral_toReal_smul hmeas hlt, smul_eq_mul]
  have hb : ∀ U : GaugeConfig G Site,
      (ENNReal.ofReal (Real.exp (-pertAction β ε ψ U))).toReal
        = Real.exp (-pertAction β ε ψ U) := fun U =>
    ENNReal.toReal_ofReal (Real.exp_pos _).le
  simp only [hb]
  have := condK_invariant (haarG G) hV ℓ hg
  simp only [haarConfigG]
  rw [show (fun U => Real.exp (-pertAction β ε ψ U)
        * Kop (haarG G) (condK (haarG G) (pertAction β ε ψ) ℓ) ℓ g U)
      = fun U => Kop (haarG G) (condK (haarG G) (pertAction β ε ψ) ℓ) ℓ g U
          * Real.exp (-pertAction β ε ψ U) from funext fun U => mul_comm _ _,
    show (fun U => Real.exp (-pertAction β ε ψ U) * g U)
      = fun U => g U * Real.exp (-pertAction β ε ψ U) from funext fun U => mul_comm _ _]
  exact this

/-- Versão normalizada: invariância passa para qualquer múltiplo escalar. -/
theorem rob_invariant_smul (hψ : LocalTerms ψ supp B) (β ε : ℝ) (c : ENNReal) (ℓ : Link Site)
    {g : GaugeConfig G Site → ℝ} (hg : Continuous g) :
    ∫ U, Kop (haarG G) (condK (haarG G) (pertAction β ε ψ) ℓ) ℓ g U ∂(c • pertMeasure β ε ψ)
      = ∫ U, g U ∂(c • pertMeasure β ε ψ) := by
  simp only [integral_smul_measure, rob_invariant hψ β ε ℓ hg]

end Dob.Rob

namespace Dob.Rob

open Dob.Geom YangMillsMassGap.R5

variable {d : ℕ} {G : UGroup d}
variable {T : ℕ} [NeZero T] {Sp : Fin 3 → ℕ} [∀ k, NeZero (Sp k)]
variable {P : Type*} [Fintype P]

/-- **Comparação robusta.** Para a ação perturbada no toro, quaisquer duas medidas de
probabilidade invariantes pelos núcleos do interior `J` diferem numa observável contínua `g`
(oscilações `δ`) no máximo `Φ(w, δ)`, para pesos `w` com `Σ_j c_{ij} w_j ≤ θ w_i` em `J`
e `w ≥ 1` fora de `J`. Com `w ≡ 1`, a condição segue de `rob_row_le` se
`18β + (B/2)εNr ≤ θ < 1`. -/
theorem rob_compare {β ε B θ : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    {ψ : P → GaugeConfig G (RTorus T Sp) → ℝ} {supp : P → Finset (Link (RTorus T Sp))}
    (hψ : LocalTerms ψ supp B) (hB : 0 ≤ B) (hθ1 : θ < 1)
    {J : Finset (Link (RTorus T Sp))} (hJ : J.Nonempty) {w : Link (RTorus T Sp) → ℝ}
    (hw : ∀ i ∈ J, ∑ j, coefR β ε B supp i j * w j ≤ θ * w i)
    (hwpos : ∀ j, 0 < w j) (hwb : ∀ j ∉ J, 1 ≤ w j)
    (μ ν : Measure (GaugeConfig G (RTorus T Sp))) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hμ : ∀ i ∈ J, ∀ g : GaugeConfig G (RTorus T Sp) → ℝ, Continuous g →
      ∫ x, Kop (haarG G) (condK (haarG G) (pertAction β ε ψ) i) i g x ∂μ = ∫ x, g x ∂μ)
    (hν : ∀ i ∈ J, ∀ g : GaugeConfig G (RTorus T Sp) → ℝ, Continuous g →
      ∫ x, Kop (haarG G) (condK (haarG G) (pertAction β ε ψ) i) i g x ∂ν = ∫ x, g x ∂ν)
    {g : GaugeConfig G (RTorus T Sp) → ℝ} (hg : Continuous g) {δ : Link (RTorus T Sp) → ℝ}
    (hδ0 : ∀ j, 0 ≤ δ j) (hδ : OscBound g δ) :
    |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ Phi w δ :=
  compare_tv (haarG G) hJ (rob_kerDataTV hψ hB hβ hε J) hθ1 hw hwpos hwb μ ν hμ hν hg hδ0 hδ

end Dob.Rob

