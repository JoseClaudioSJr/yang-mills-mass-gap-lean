import DobSlab

/-!
# D3 + montagem: a semente retangular em acoplamento forte (FECHO)

* `hasDerivAt_logZ`: `d/dβ log Z_β = −⟨Σ_p plaq_p⟩_β` (qualquer rede finita, `β ≥ 0`).
* `seed_deriv`: para `F(β) = 2 log Z(L × S) − log Z(2L × S)`,
  `F'(β) = Σ_{p ∈ 2L×S} (⟨plaq p⟩_{2L} − ⟨plaq (cov p)⟩_{L})`.
* `seed0_bound`: `|seed0 (FwG G β) L| ≤ β · 6(2L)⁴ · 8 s^{−(R−1)}`
  se `0 ≤ β`, `1 ≤ s`, `18 β s < 1`, `2 ≤ R`, `2R+1 ≤ L`.
* `seed0_strong`: `β ∈ [0, 1/100]`, `L = 512` ⇒ `|seed0| ≤ 8/1000`.

`G` é qualquer `UGroup` (SU(2), G₂, …).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory Function Set
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Dob.Wilson Dob.Geom Dob.Slab

namespace Dob.Seed

variable {d : ℕ} {G : UGroup d}

/-! ## Derivada de `log Z` -/

section Deriv

variable {X : Type*} [Lattice4D X] [Fintype X] [DecidableEq X]

/-- Ação sem `β`. -/
noncomputable def act (U : GaugeConfig G X) : ℝ := ∑ p : Plaquette X, plaqTerm U p

theorem continuous_act : Continuous (act (G := G) (X := X)) :=
  continuous_finsetSum _ fun p _ => continuous_plaqTerm p

theorem act_nonneg (U : GaugeConfig G X) : 0 ≤ act U :=
  Finset.sum_nonneg fun p _ => plaqTerm_nonneg U p

theorem act_le (U : GaugeConfig G X) : act U ≤ 2 * Fintype.card (Plaquette X) := by
  unfold act
  calc ∑ p : Plaquette X, plaqTerm U p ≤ ∑ _p : Plaquette X, (2 : ℝ) :=
        Finset.sum_le_sum fun p _ => plaqTerm_le_two U p
    _ = 2 * Fintype.card (Plaquette X) := by simp [mul_comm]

theorem partition_eq (β : ℝ) :
    partitionG G (Site := X) β = ∫ U, Real.exp (-(β * act U)) ∂(haarConfigG G (Site := X)) := rfl

/-- `∫ f dμ_β = Z⁻¹ ∫ e^{−β A} f dHaar`. -/
theorem integral_ym {β : ℝ} (hβ : 0 ≤ β) {f : GaugeConfig G X → ℝ} :
    ∫ U, f U ∂(ymMeasureG G (Site := X) β)
      = (partitionG G (Site := X) β)⁻¹ * ∫ U, Real.exp (-(β * act U)) * f U
          ∂(haarConfigG G (Site := X)) := by
  have hmeas : Measurable fun U : GaugeConfig G X => ENNReal.ofReal (boltz β U) :=
    ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable
  have hlt : ∀ᵐ U ∂(haarConfigG G (Site := X)), ENNReal.ofReal (boltz β U) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  simp only [ymMeasureG, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hmeas hlt, smul_eq_mul]
  have hZ := (partition_pos (G := G) (Site := X) hβ).le
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U => by
    show (ENNReal.ofReal (boltz β U)).toReal * f U = Real.exp (-(β * act U)) * f U
    rw [show boltz β U = Real.exp (-(β * act U)) from rfl,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem integrable_cont {f : GaugeConfig G X → ℝ} (hf : Continuous f) :
    Integrable f (haarConfigG G (Site := X)) :=
  Dob.integrable_of_continuous' hf

/-- `Z'(β) = −∫ A e^{−βA}`. -/
theorem hasDerivAt_partition (β : ℝ) :
    HasDerivAt (fun b => partitionG G (Site := X) b)
      (∫ U, -(act U * Real.exp (-(β * act U))) ∂(haarConfigG G (Site := X))) β := by
  set C : ℝ := 2 * Fintype.card (Plaquette X)
  have hC0 : 0 ≤ C := by positivity
  have hA : ∀ U : GaugeConfig G X, |act U| ≤ C := fun U => by
    rw [abs_of_nonneg (act_nonneg U)]; exact act_le U
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarConfigG G (Site := X))
    (F := fun b U => Real.exp (-(b * act U)))
    (F' := fun b U => -(act U * Real.exp (-(b * act U))))
    (x₀ := β) (s := Metric.ball β 1) (bound := fun _ => C * Real.exp ((|β| + 1) * C))
    (Metric.ball_mem_nhds β one_pos)
    (Filter.Eventually.of_forall fun b =>
      (continuous_act.const_smul b |>.neg.rexp).aestronglyMeasurable)
    (integrable_cont (continuous_act.const_smul β |>.neg.rexp))
    ((continuous_act.mul (continuous_act.const_smul β |>.neg.rexp)).neg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun U b hb => by
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul (hA U) _ (Real.exp_pos _).le hC0
      apply Real.exp_le_exp.mpr
      have hb' : |b| ≤ |β| + 1 := by
        have := Metric.mem_ball.mp hb
        rw [Real.dist_eq] at this
        have := abs_sub_abs_le_abs_sub b β
        linarith
      calc -(b * act U) ≤ |b * act U| := neg_le_abs _
        _ = |b| * |act U| := abs_mul _ _
        _ ≤ (|β| + 1) * C := mul_le_mul hb' (hA U) (abs_nonneg _) (by positivity))
    (integrable_const _)
    (Filter.Eventually.of_forall fun U b _ => by
      have := (hasDerivAt_mul_const (act U) (x := b)).neg.exp
      exact this.congr_deriv (by simp only [Pi.neg_apply]; ring_nf))
  exact key.2

/-- **`d/dβ log Z = −⟨A⟩_β`.** -/
theorem hasDerivAt_logZ {β : ℝ} (hβ : 0 ≤ β) :
    HasDerivAt (fun b => Real.log (partitionG G (Site := X) b))
      (-∫ U, act U ∂(ymMeasureG G (Site := X) β)) β := by
  have hZ := partition_pos (G := G) (Site := X) hβ
  have h := (hasDerivAt_partition (G := G) (X := X) β).log hZ.ne'
  convert h using 1
  rw [integral_ym hβ, integral_neg, div_eq_inv_mul, mul_neg]
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U => by ring

end Deriv

/-! ## A derivada da semente -/

section SeedDeriv

variable {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

theorem integral_act {X : Type*} [Lattice4D X] [Fintype X] [DecidableEq X] {β : ℝ}
    (hβ : 0 ≤ β) :
    ∫ U, act U ∂(ymMeasureG G (Site := X) β)
      = ∑ p : Plaquette X, ∫ U, plaqTerm U p ∂(ymMeasureG G (Site := X) β) := by
  haveI := isProbabilityMeasure_ymMeasure (G := G) (Site := X) hβ
  unfold act
  exact integral_finsetSum _ fun p _ => Dob.integrable_of_continuous' (continuous_plaqTerm p)

/-- `F(β) = 2 log Z(L × S) − log Z(2L × S)`. -/
noncomputable def Fseed (G : UGroup d) (L : ℕ) (S : Fin 3 → ℕ) [NeZero L] [∀ k, NeZero (S k)]
    (β : ℝ) : ℝ :=
  2 * Real.log (partitionG G (Site := RTorus L S) β)
    - Real.log (partitionG G (Site := RTorus (2 * L) S) β)

theorem hasDerivAt_Fseed {β : ℝ} (hβ : 0 ≤ β) :
    HasDerivAt (Fseed G L S)
      (∑ p : Plaquette (RTorus (2 * L) S),
        (∫ U, plaqTerm U p ∂(ymMeasureG G (Site := RTorus (2 * L) S) β)
          - ∫ U, plaqTerm U (homP cov p) ∂(ymMeasureG G (Site := RTorus L S) β))) β := by
  have h1 := (hasDerivAt_logZ (G := G) (X := RTorus L S) hβ).const_mul 2
  have h2 := hasDerivAt_logZ (G := G) (X := RTorus (2 * L) S) hβ
  have h : HasDerivAt (Fseed G L S) _ β := h1.sub h2
  refine h.congr_deriv ?_
  rw [integral_act hβ, integral_act hβ, Finset.sum_sub_distrib,
    sum_cov_plaq (fun q => ∫ U, plaqTerm U q ∂(ymMeasureG G (Site := RTorus L S) β)),
    nsmul_eq_mul]
  push_cast; ring

theorem Fseed_zero : Fseed G L S 0 = 0 := by
  unfold Fseed
  simp only [partition_eq, zero_mul, neg_zero, Real.exp_zero, integral_const,
    measureReal_univ_eq_one, smul_eq_mul, mul_one, Real.log_one, sub_self, mul_zero]

/-- **Cota da semente** (forma `Fseed`). -/
theorem Fseed_bound {β s : ℝ} (hβ : 0 ≤ β) (hs : 1 ≤ s) (hθ : 18 * β * s < 1)
    {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) (hS : ∀ k, 1 < S k) :
    |Fseed G L S β|
      ≤ (Fintype.card (Plaquette (RTorus (2 * L) S)) * (8 * (s⁻¹) ^ (R - 1))) * β := by
  set C := (Fintype.card (Plaquette (RTorus (2 * L) S)) : ℝ) * (8 * (s⁻¹) ^ (R - 1))
  have hder : ∀ b ∈ Icc (0 : ℝ) β, HasDerivWithinAt (Fseed G L S)
      (∑ p : Plaquette (RTorus (2 * L) S),
        (∫ U, plaqTerm U p ∂(ymMeasureG G (Site := RTorus (2 * L) S) b)
          - ∫ U, plaqTerm U (homP cov p) ∂(ymMeasureG G (Site := RTorus L S) b)))
      (Icc 0 β) b := fun b hb => (hasDerivAt_Fseed hb.1).hasDerivWithinAt
  have hbd : ∀ b ∈ Ico (0 : ℝ) β, ‖∑ p : Plaquette (RTorus (2 * L) S),
        (∫ U, plaqTerm U p ∂(ymMeasureG G (Site := RTorus (2 * L) S) b)
          - ∫ U, plaqTerm U (homP cov p) ∂(ymMeasureG G (Site := RTorus L S) b))‖ ≤ C := by
    intro b hb
    have hb0 := hb.1
    have hθb : 18 * b * s < 1 := by
      have : 18 * b * s ≤ 18 * β * s := by
        have := hb.2.le; have : 0 ≤ s := by linarith
        nlinarith
      linarith
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p : Plaquette (RTorus (2 * L) S), |∫ U, plaqTerm U p ∂(ymMeasureG G (Site := RTorus (2 * L) S) b)
          - ∫ U, plaqTerm U (homP cov p) ∂(ymMeasureG G (Site := RTorus L S) b)|
        ≤ ∑ _p : Plaquette (RTorus (2 * L) S), 8 * (s⁻¹) ^ (R - 1) :=
          Finset.sum_le_sum fun p _ => plaq_compare hb0 hs hθb hR hRL hS p
      _ = C := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd β ⟨hβ, le_rfl⟩
  rw [Fseed_zero, sub_zero, sub_zero, Real.norm_eq_abs] at this
  exact this

end SeedDeriv

/-! ## Identificação com `seed0` do corredor -/

section Identify

variable {L : ℕ} [NeZero L]

/-- Lados espaciais do toro da semente: `(2L, 2L, 2L)`. -/
abbrev Ssp (L : ℕ) : Fin 3 → ℕ := ![2 * L, 2 * L, 2 * L]

instance neZero_Ssp (k : Fin 3) : NeZero (Ssp L k) := by
  have : NeZero (2 * L) := inferInstance
  fin_cases k <;> exact this

theorem seed0_eq_Fseed (β : ℝ) :
    YangMillsMassGap.E8.seed0 (FwG G β) L = Fseed G L (Ssp L) β := by
  have e1 : ZqG G β ![L, 2 * L, 2 * L, 2 * L] = partitionG G (Site := RTorus L (Ssp L)) β :=
    (partition_rtorus_eq_Zq β).symm
  have e2 : ZqG G β ![2 * L, 2 * L, 2 * L, 2 * L]
      = partitionG G (Site := RTorus (2 * L) (Ssp L)) β :=
    (partition_rtorus_eq_Zq β).symm
  unfold YangMillsMassGap.E8.seed0 FwG Fseed
  rw [e1, e2]

theorem card_plaq_seed :
    (Fintype.card (Plaquette (RTorus (2 * L) (Ssp L))) : ℝ) = 6 * (2 * L : ℝ) ^ 4 := by
  rw [card_plaquette]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_pi, Fin.prod_univ_three, Ssp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  push_cast; ring

/-- **Semente retangular em acoplamento forte (forma geral).** -/
theorem seed0_bound {β s : ℝ} (hβ : 0 ≤ β) (hs : 1 ≤ s) (hθ : 18 * β * s < 1)
    {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) :
    |YangMillsMassGap.E8.seed0 (FwG G β) L|
      ≤ 6 * (2 * L : ℝ) ^ 4 * (8 * (s⁻¹) ^ (R - 1)) * β := by
  have hS : ∀ k, 1 < Ssp L k := by
    intro k; fin_cases k <;> simp [Ssp] <;> omega
  rw [seed0_eq_Fseed, ← card_plaq_seed]
  exact Fseed_bound hβ hs hθ hR hRL hS

end Identify

/-! ## Constantes: `β ≤ 1/100`, `L = 512` -/

theorem seed0_strong {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 100) :
    |YangMillsMassGap.E8.seed0 (FwG G β) 512| ≤ 8 / 1000 := by
  have hθ : 18 * β * 4 < 1 := by linarith
  have h := seed0_bound (G := G) (L := 512) (R := 255) hβ (by norm_num) hθ (by norm_num)
    (by norm_num)
  refine h.trans ?_
  have hc : (6 * (2 * (512 : ℕ) : ℝ) ^ 4 * (8 * ((4 : ℝ)⁻¹) ^ (255 - 1))) ≤ 1 := by norm_num
  have hc0 : 0 ≤ (6 * (2 * (512 : ℕ) : ℝ) ^ 4 * (8 * ((4 : ℝ)⁻¹) ^ (255 - 1))) := by positivity
  nlinarith

end Dob.Seed

