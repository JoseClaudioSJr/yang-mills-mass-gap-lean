import DobSeed

/-!
# SC-ROB-1, passo 2: a semente para qualquer ação de plaqueta `β Σ_p φ(U_p)`

`φ : G → ℝ` contínua com `0 ≤ φ ≤ B` (ex.: Wilson `φ = 1 − Re tr/d`, `B = 2`; ação mista
fundamental–adjunta `φ = β_f(1 − Re tr/d) + β_a ψ_adj`). Toda a geometria (suportes,
recobrimento, laje, contagem 18) é a de Wilson; só os termos mudam.

* `phi_kerDataTV`: influência em VT `c = β·(B/2)·m` (`coef (β·B/2)`).
* `phi_compare`: `|⟨φ_{p₀}⟩_{2L} − ⟨φ_{cov p₀}⟩_L| ≤ 4B s^{−(R−1)}` se `18·(βB/2)·s < 1`.
* `Fphi_bound`: `|2 log Z_φ(L×S) − log Z_φ(2L×S)| ≤ |P|·4B s^{−(R−1)}·β`.
* `phi_seed_bound`, `phi_seed_strong`: no toro da semente; `βB ≤ 1/50`, `L = 512` ⇒ `≤ 0,008`.

Acoplamento forte; **não** é a semente na trajetória contínua.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory Function Set
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Dob.Wilson Dob.Geom Dob.Slab Dob.Seed

namespace Dob.Phi

variable {d : ℕ} {G : UGroup d}

/-! ## Termos de plaqueta -/

section Term

variable {X : Type*} [Lattice4D X] [DecidableEq X]

/-- Termo de plaqueta `φ(U_p)`. -/
def phiT (φ : G.carrier → ℝ) (U : GaugeConfig G X) (p : Plaquette X) : ℝ :=
  φ (plaquetteHolonomy U p)

/-- Hipóteses sobre `φ`. -/
structure PhiData (φ : G.carrier → ℝ) (B : ℝ) : Prop where
  cont : Continuous φ
  nonneg : ∀ g, 0 ≤ φ g
  le : ∀ g, φ g ≤ B

variable {φ : G.carrier → ℝ}

theorem phiT_congr (p : Plaquette X) {U U' : GaugeConfig G X}
    (h : ∀ ℓ ∈ plaqSupp p, U ℓ = U' ℓ) : phiT φ U p = phiT φ U' p := by
  have h1 := h ⟨p.site, p.dir1⟩ (by simp [plaqSupp])
  have h2 := h ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ (by simp [plaqSupp])
  have h3 := h ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ (by simp [plaqSupp])
  have h4 := h ⟨p.site, p.dir2⟩ (by simp [plaqSupp])
  unfold phiT plaquetteHolonomy
  simp only [h1, h2, h3, h4]

theorem phiT_update_of_not_mem (p : Plaquette X) (U : GaugeConfig G X)
    (ℓ : Link X) (t : G.carrier) (h : ℓ ∉ plaqSupp p) :
    phiT φ (update U ℓ t) p = phiT φ U p := by
  apply phiT_congr; intro ℓ' hℓ'
  have : ℓ' ≠ ℓ := fun e => h (e ▸ hℓ')
  rw [update_of_ne this]

theorem phiT_pullback {Y : Type*} [Lattice4D Y] [DecidableEq Y] {f : X → Y}
    (hf : ∀ x μ, f (Lattice4D.shift x μ) = Lattice4D.shift (f x) μ)
    (U : GaugeConfig G Y) (p : Plaquette X) :
    phiT φ (fun ℓ => U (homL f ℓ)) p = phiT φ U (homP f p) := by
  unfold phiT plaquetteHolonomy
  simp only [homL, homP, hf]

theorem continuous_phiT {B : ℝ} (hφ : PhiData φ B) (p : Plaquette X) :
    Continuous fun U : GaugeConfig G X => phiT φ U p :=
  hφ.cont.comp (continuous_holonomy p)

end Term

/-! ## Ação, núcleos, medida -/

section Kernel

variable {X : Type*} [Lattice4D X] [Fintype X] [DecidableEq X]
variable {φ : G.carrier → ℝ} {B : ℝ}

/-- Ação `β Σ_p φ(U_p)`. -/
noncomputable def phiAction (φ : G.carrier → ℝ) (β : ℝ) (U : GaugeConfig G X) : ℝ :=
  β * ∑ p : Plaquette X, phiT φ U p

/-- Núcleo condicional no elo `ℓ`. -/
noncomputable def phiK (φ : G.carrier → ℝ) (β : ℝ) (ℓ : Link X) :
    GaugeConfig G X → G.carrier → ℝ :=
  condK (haarG G) (phiAction φ β) ℓ

theorem continuous_phiAction (hφ : PhiData φ B) (β : ℝ) :
    Continuous fun U : GaugeConfig G X => phiAction φ β U :=
  continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_phiT hφ p)

theorem phi_kerDataTV (hφ : PhiData φ B) {β : ℝ} (hβ : 0 ≤ β) (J : Finset (Link X)) :
    KerDataTV (haarG G) (fun ℓ => phiK (G := G) φ β ℓ) J (coef (β * (B / 2))) := by
  have hV := continuous_phiAction (X := X) hφ β
  have hB : 0 ≤ B := by
    haveI : Nonempty G.carrier := ⟨1⟩
    exact (hφ.nonneg 1).trans (hφ.le 1)
  refine ⟨fun i _ => continuous_condK _ hV i, fun i _ => condK_nonneg _ hV i,
    fun i _ => condK_norm _ hV i, fun i _ => condK_indep _ i, ?_, ?_⟩
  · intro i _ x j t hji
    have hω : 0 ≤ 2 * B * β * (mult i j : ℝ) := by positivity
    have hosc : ∀ (x : GaugeConfig G X) (t s s' : G.carrier),
        (phiAction φ β (update (update x j t) i s) - phiAction φ β (update x i s))
          - (phiAction φ β (update (update x j t) i s') - phiAction φ β (update x i s'))
        ≤ 2 * B * β * (mult i j : ℝ) := by
      intro x t s s'
      have := osc_local (I := Link X) (S := G.carrier) (P := Plaquette X)
        (fun p U => phiT φ U p) plaqSupp (B := B) hβ
        (fun p U => hφ.nonneg _) (fun p U => hφ.le _)
        (fun p U ℓ t h => phiT_update_of_not_mem p U ℓ t h) hji x t s s'
      simpa [phiAction, mult] using this
    have := condK_infl (haarG G) hV i j hω hosc x t
    have hc : coef (β * (B / 2)) i j = β * (B / 2) * (mult i j : ℝ) := by simp [coef, hji]
    rw [hc]
    unfold phiK
    linarith
  · intro i j
    unfold coef
    split_ifs
    · exact le_rfl
    · positivity

theorem phiAction_le (hφ : PhiData φ B) {β : ℝ} (hβ : 0 ≤ β) (U : GaugeConfig G X) :
    phiAction φ β U ≤ β * (B * Fintype.card (Plaquette X)) := by
  unfold phiAction
  apply mul_le_mul_of_nonneg_left _ hβ
  calc ∑ p : Plaquette X, phiT φ U p ≤ ∑ _p : Plaquette X, B :=
        Finset.sum_le_sum fun p _ => hφ.le _
    _ = B * Fintype.card (Plaquette X) := by simp [mul_comm]

/-- Função de partição. -/
noncomputable def phiZ (φ : G.carrier → ℝ) (X : Type*) [Lattice4D X] [Fintype X] [DecidableEq X]
    (β : ℝ) : ℝ :=
  ∫ U, Real.exp (-phiAction φ β U) ∂(haarConfigG G (Site := X))

theorem phiZ_pos (hφ : PhiData φ B) {β : ℝ} (hβ : 0 ≤ β) : 0 < phiZ φ X β := by
  have hc := (continuous_phiAction (X := X) hφ β).neg.rexp
  calc 0 < Real.exp (-(β * (B * Fintype.card (Plaquette X)))) := Real.exp_pos _
    _ = ∫ _U, Real.exp (-(β * (B * Fintype.card (Plaquette X))))
          ∂(haarConfigG G (Site := X)) := by simp
    _ ≤ phiZ φ X β := integral_mono (integrable_const _) (Dob.integrable_of_continuous' hc)
          fun U => Real.exp_le_exp.mpr (neg_le_neg (phiAction_le hφ hβ U))

/-- Medida de Gibbs normalizada. -/
noncomputable def phiMeasure (φ : G.carrier → ℝ) (X : Type*) [Lattice4D X] [Fintype X]
    [DecidableEq X] (β : ℝ) : Measure (GaugeConfig G X) :=
  (ENNReal.ofReal (phiZ φ X β))⁻¹ •
    (haarConfigG G (Site := X)).withDensity fun U => ENNReal.ofReal (Real.exp (-phiAction φ β U))

theorem isProbabilityMeasure_phi (hφ : PhiData φ B) {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure (phiMeasure φ X β) := by
  constructor
  have hZ : ENNReal.ofReal (phiZ φ X β) ≠ 0 := (ENNReal.ofReal_pos.2 (phiZ_pos hφ hβ)).ne'
  have hc : Continuous fun U : GaugeConfig G X => Real.exp (-phiAction φ β U) :=
    (continuous_phiAction (X := X) hφ β).neg.rexp
  have hint : Integrable (fun U : GaugeConfig G X => Real.exp (-phiAction φ β U))
      (haarConfigG G (Site := X)) := Dob.integrable_of_continuous' hc
  rw [phiMeasure, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun U => (Real.exp_pos _).le)]
  exact ENNReal.inv_mul_cancel hZ ENNReal.ofReal_ne_top

/-- `∫ f dμ = Z⁻¹ ∫ e^{−S} f dHaar`. -/
theorem integral_phi (hφ : PhiData φ B) {β : ℝ} (hβ : 0 ≤ β) {f : GaugeConfig G X → ℝ} :
    ∫ U, f U ∂(phiMeasure φ X β)
      = (phiZ φ X β)⁻¹ * ∫ U, Real.exp (-phiAction φ β U) * f U ∂(haarConfigG G (Site := X)) := by
  have hc := (continuous_phiAction (X := X) hφ β).neg.rexp
  have hmeas : Measurable fun U : GaugeConfig G X => ENNReal.ofReal (Real.exp (-phiAction φ β U)) :=
    ENNReal.measurable_ofReal.comp hc.measurable
  have hlt : ∀ᵐ U ∂(haarConfigG G (Site := X)),
      ENNReal.ofReal (Real.exp (-phiAction φ β U)) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  simp only [phiMeasure, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hmeas hlt, smul_eq_mul]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (phiZ_pos hφ hβ).le]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U => by
    show (ENNReal.ofReal (Real.exp (-phiAction φ β U))).toReal * f U = _
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **Invariância** pelo núcleo de um elo. -/
theorem phi_invariant (hφ : PhiData φ B) (β : ℝ) (ℓ : Link X)
    {g : GaugeConfig G X → ℝ} (hg : Continuous g) :
    ∫ U, Kop (haarG G) (phiK φ β ℓ) ℓ g U ∂(phiMeasure φ X β)
      = ∫ U, g U ∂(phiMeasure φ X β) := by
  have hV := continuous_phiAction (X := X) hφ β
  have hmeas : Measurable fun U : GaugeConfig G X => ENNReal.ofReal (Real.exp (-phiAction φ β U)) :=
    ENNReal.measurable_ofReal.comp hV.neg.rexp.measurable
  have hlt : ∀ᵐ U ∂(haarConfigG G (Site := X)),
      ENNReal.ofReal (Real.exp (-phiAction φ β U)) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  simp only [phiMeasure, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hmeas hlt, smul_eq_mul]
  congr 1
  have hb : ∀ U : GaugeConfig G X, (ENNReal.ofReal (Real.exp (-phiAction φ β U))).toReal
      = Real.exp (-phiAction φ β U) := fun U => ENNReal.toReal_ofReal (Real.exp_pos _).le
  simp only [hb]
  have := condK_invariant (haarG G) hV ℓ hg
  simp only [haarConfigG]
  rw [show (fun U => Real.exp (-phiAction φ β U) * Kop (haarG G) (phiK φ β ℓ) ℓ g U)
      = fun U => Kop (haarG G) (condK (haarG G) (phiAction φ β) ℓ) ℓ g U
          * Real.exp (-phiAction φ β U) from funext fun U => mul_comm _ _,
    show (fun U => Real.exp (-phiAction φ β U) * g U)
      = fun U => g U * Real.exp (-phiAction φ β U) from funext fun U => mul_comm _ _]
  exact this

end Kernel

/-! ## Forma local e recobrimento -/

section Cover

variable {φ : G.carrier → ℝ} {B : ℝ}

noncomputable def locVphi {X : Type*} [Lattice4D X] [Fintype X] [DecidableEq X]
    (φ : G.carrier → ℝ) (β : ℝ) (ℓ : Link X) (U : GaugeConfig G X) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette X => ℓ ∈ plaqSupp p), phiT φ U p

theorem phiK_eq_local {X : Type*} [Lattice4D X] [Fintype X] [DecidableEq X]
    (β : ℝ) (ℓ : Link X) (U : GaugeConfig G X) :
    phiK φ β ℓ U = condK (haarG G) (locVphi φ β ℓ) ℓ U := by
  unfold phiK
  apply condK_split (haarG G) ℓ
    (A := fun U => β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette X => ℓ ∉ plaqSupp p),
      phiT φ U p)
  · intro U
    simp only [phiAction, locVphi, ← mul_add]
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  · intro U s
    beta_reduce
    refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact phiT_update_of_not_mem p U ℓ s hp

variable {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

theorem phiK_cover (hL : 1 < L) (hS : ∀ k, 1 < S k) (β : ℝ)
    (ℓ : Link (RTorus (2 * L) S)) (V : GaugeConfig G (RTorus (2 * L) S))
    (U : GaugeConfig G (RTorus L S))
    (hVU : ∀ p : Plaquette (RTorus (2 * L) S), ℓ ∈ plaqSupp p →
      ∀ ℓ' ∈ plaqSupp p, V ℓ' = U (homL cov ℓ')) :
    phiK φ β ℓ V = phiK φ β (homL cov ℓ) U := by
  rw [phiK_eq_local, phiK_eq_local]
  apply condK_congr
  intro r
  unfold locVphi
  congr 1
  have hne : ∀ (y : RTorus L S) μ, Lattice4D.shift y μ ≠ y := rt_shift_ne hL hS
  calc ∑ p ∈ Finset.univ.filter (fun p : Plaquette (RTorus (2 * L) S) => ℓ ∈ plaqSupp p),
        phiT φ (update V ℓ r) p
      = ∑ p ∈ Finset.univ.filter (fun p : Plaquette (RTorus (2 * L) S) => ℓ ∈ plaqSupp p),
        phiT φ (fun ℓ' => update U (homL cov ℓ) r (homL cov ℓ')) p := by
        apply Finset.sum_congr rfl; intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        apply phiT_congr; intro ℓ' hℓ'
        by_cases he : ℓ' = ℓ
        · subst he; simp
        · have hc : homL cov ℓ' ≠ homL cov ℓ := fun h =>
            he (homL_inj_supp cov_shift hne hℓ' hp h)
          rw [update_of_ne he, update_of_ne hc]
          exact hVU p hp ℓ' hℓ'
    _ = ∑ p ∈ Finset.univ.filter (fun p : Plaquette (RTorus (2 * L) S) => ℓ ∈ plaqSupp p),
        phiT φ (update U (homL cov ℓ) r) (homP cov p) := by
        apply Finset.sum_congr rfl; intro p _
        exact phiT_pullback cov_shift _ p
    _ = _ := sum_local cov_shift rt_shift_inj rt_shift_surj rt_shift_inj hne ℓ
        (fun q => phiT φ (update U (homL cov ℓ) r) q)

end Cover

/-! ## Comparação por plaqueta -/

section Compare

variable {φ : G.carrier → ℝ} {B : ℝ}
variable {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

theorem phi_compare (hφ : PhiData φ B) {β s : ℝ} (hβ : 0 ≤ β) (hs : 1 ≤ s)
    (hθ : 18 * (β * (B / 2)) * s < 1)
    {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) (hS : ∀ k, 1 < S k)
    (p₀ : Plaquette (RTorus (2 * L) S)) :
    |∫ U, phiT φ U p₀ ∂(phiMeasure φ (RTorus (2 * L) S) β)
      - ∫ U, phiT φ U (homP cov p₀) ∂(phiMeasure φ (RTorus L S) β)|
      ≤ 4 * B * (s⁻¹) ^ (R - 1) := by
  haveI := isProbabilityMeasure_phi (X := RTorus (2 * L) S) hφ hβ
  haveI := isProbabilityMeasure_phi (X := RTorus L S) hφ hβ
  have hB : 0 ≤ B := by
    haveI : Nonempty G.carrier := ⟨1⟩
    exact (hφ.nonneg 1).trans (hφ.le 1)
  have hβB : 0 ≤ β * (B / 2) := by positivity
  have hL1 : 1 < L := by omega
  have hRL' : 2 * R < L := by omega
  have hR2 : 2 * R < 2 * L := by omega
  have hs0 : s ≠ 0 := by positivity
  have hsinv0 : 0 < s⁻¹ := inv_pos.mpr (by linarith)
  have hsinv1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hk0 : ∀ ℓ ∈ plaqSupp p₀, kk p₀.site.1 R ℓ = R ∨ kk p₀.site.1 R ℓ = R + 1 := by
    intro ℓ hℓ
    unfold kk
    rcases time_of_mem_supp hℓ with h | h <;> rw [h]
    · left; rw [sub_self, zero_add]; exact ZMod.val_cast_of_lt (by omega)
    · right
      rw [show p₀.site.1 + 1 - p₀.site.1 + (R : ZMod (2 * L)) = ((R + 1 : ℕ) : ZMod (2 * L)) by
        push_cast; ring]
      exact ZMod.val_cast_of_lt (by omega)
  let J : Finset (Link (RTorus (2 * L) S)) :=
    Finset.univ.filter fun ℓ => 1 ≤ kk p₀.site.1 R ℓ ∧ kk p₀.site.1 R ℓ ≤ 2 * R - 1
  let dist : Link (RTorus (2 * L) S) → ℕ :=
    fun ℓ => min (kk p₀.site.1 R ℓ) (2 * R - kk p₀.site.1 R ℓ)
  let w : Link (RTorus (2 * L) S) → ℝ :=
    fun ℓ => if kk p₀.site.1 R ℓ ≤ 2 * R then (s⁻¹) ^ dist ℓ else 1
  let δ : Link (RTorus (2 * L) S) → ℝ := fun ℓ => if ℓ ∈ plaqSupp p₀ then B else 0
  let ν := (phiMeasure φ (RTorus L S) β).map (slabMap p₀.site.1 R)
  haveI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (continuous_slabMap _ _).measurable.aemeasurable
  have hℓ0 : (⟨p₀.site, p₀.dir1⟩ : Link (RTorus (2 * L) S)) ∈ plaqSupp p₀ := by
    simp [plaqSupp]
  have hJ : J.Nonempty := ⟨⟨p₀.site, p₀.dir1⟩, by
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hk0 _ hℓ0 with h | h <;> rw [h] <;> omega⟩
  have hK := phi_kerDataTV (X := RTorus (2 * L) S) hφ hβ J
  have hwpos : ∀ j, 0 < w j := by
    intro j; simp only [w]; split_ifs
    · exact pow_pos hsinv0 _
    · exact one_pos
  have hwb : ∀ j ∉ J, 1 ≤ w j := by
    intro j hj
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hj
    simp only [w, dist]
    split_ifs with h
    · have : min (kk p₀.site.1 R j) (2 * R - kk p₀.site.1 R j) = 0 := by omega
      rw [this, pow_zero]
    · exact le_rfl
  have hstep : ∀ i ∈ J, ∀ j, coef (β * (B / 2)) i j ≠ 0 → w j ≤ s * w i := by
    intro i hi j hc
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hn := kk_neighbor hR2 hi.1 hi.2 (time_of_coef_ne hc)
    have hj2 : kk p₀.site.1 R j ≤ 2 * R := by omega
    have hi2 : kk p₀.site.1 R i ≤ 2 * R := by omega
    simp only [w, dist, if_pos hj2, if_pos hi2]
    obtain ⟨e, he⟩ : ∃ e, min (kk p₀.site.1 R i) (2 * R - kk p₀.site.1 R i) = e + 1 :=
      ⟨min (kk p₀.site.1 R i) (2 * R - kk p₀.site.1 R i) - 1, by omega⟩
    rw [he]
    calc (s⁻¹) ^ min (kk p₀.site.1 R j) (2 * R - kk p₀.site.1 R j) ≤ (s⁻¹) ^ e :=
          pow_le_pow_of_le_one hsinv0.le hsinv1 (by omega)
      _ = s * (s⁻¹) ^ (e + 1) := by
          rw [pow_succ, mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  have hθ' : ∀ i ∈ J, ∑ j, coef (β * (B / 2)) i j * w j ≤ (18 * (β * (B / 2)) * s) * w i := by
    intro i hi
    calc ∑ j, coef (β * (B / 2)) i j * w j ≤ ∑ j, coef (β * (B / 2)) i j * (s * w i) := by
          apply Finset.sum_le_sum; intro j _
          by_cases hc : coef (β * (B / 2)) i j = 0
          · rw [hc, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hstep i hi j hc) (hK.cnonneg i j)
      _ = (∑ j, coef (β * (B / 2)) i j) * (s * w i) := by rw [Finset.sum_mul]
      _ ≤ (18 * (β * (B / 2))) * (s * w i) :=
          mul_le_mul_of_nonneg_right (sum_coef_le hβB i)
            (mul_nonneg (by linarith) (hwpos i).le)
      _ = (18 * (β * (B / 2)) * s) * w i := by ring
  have hμ : ∀ i ∈ J, ∀ g : GaugeConfig G (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ x, Kop (haarG G) (phiK φ β i) i g x ∂(phiMeasure φ (RTorus (2 * L) S) β)
        = ∫ x, g x ∂(phiMeasure φ (RTorus (2 * L) S) β) :=
    fun i _ g hg => phi_invariant hφ β i hg
  have hν : ∀ i ∈ J, ∀ g : GaugeConfig G (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ x, Kop (haarG G) (phiK φ β i) i g x ∂ν = ∫ x, g x ∂ν := by
    intro i hi g hg
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi2 : kk p₀.site.1 R i ≤ 2 * R := by omega
    have hKc : Continuous (Kop (haarG G) (phiK φ β i) i g) :=
      continuous_Kop' _ ((phi_kerDataTV (X := RTorus (2 * L) S) hφ hβ {i}).cont i
        (Finset.mem_singleton_self i)) i hg
    rw [integral_map (continuous_slabMap _ _).measurable.aemeasurable hKc.aestronglyMeasurable,
      integral_map (continuous_slabMap _ _).measurable.aemeasurable hg.aestronglyMeasurable]
    have hpt : ∀ U, Kop (haarG G) (phiK φ β i) i g (slabMap p₀.site.1 R U)
        = Kop (haarG G) (phiK φ β (homL cov i)) (homL cov i)
            (fun U => g (slabMap p₀.site.1 R U)) U := by
      intro U
      have hk : phiK φ β i (slabMap p₀.site.1 R U) = phiK φ β (homL cov i) U := by
        apply phiK_cover hL1 hS
        intro p hp ℓ' hℓ'
        have ht := time_diff_of_mem_supp hp hℓ'
        have hn := kk_neighbor hR2 hi.1 hi.2 ht
        have : kk p₀.site.1 R ℓ' ≤ 2 * R := by omega
        simp only [slabMap, if_pos this]
      simp only [Kop, hk, slabMap_update hRL' U hi2]
    simp only [hpt]
    exact phi_invariant hφ β (homL cov i) (hg.comp (continuous_slabMap _ _))
  have hg : Continuous fun U : GaugeConfig G (RTorus (2 * L) S) => phiT φ U p₀ :=
    continuous_phiT hφ p₀
  have hδ0 : ∀ j, 0 ≤ δ j := by intro j; simp only [δ]; split_ifs <;> linarith
  have hosc : OscBound (fun U : GaugeConfig G (RTorus (2 * L) S) => phiT φ U p₀) δ := by
    intro x j t
    simp only [δ]
    split_ifs with hj
    · have := hφ.nonneg (plaquetteHolonomy (update x j t) p₀)
      have := hφ.le (plaquetteHolonomy (update x j t) p₀)
      have := hφ.nonneg (plaquetteHolonomy x p₀); have := hφ.le (plaquetteHolonomy x p₀)
      unfold phiT
      rw [abs_le]; constructor <;> linarith
    · rw [phiT_update_of_not_mem p₀ x j t hj, sub_self, abs_zero]
  have key := compare_tv (haarG G) hJ hK hθ hθ' hwpos hwb _ ν hμ hν hg hδ0 hosc
  have hνg : ∫ x, phiT φ x p₀ ∂ν
      = ∫ U, phiT φ U (homP cov p₀) ∂(phiMeasure φ (RTorus L S) β) := by
    rw [integral_map (continuous_slabMap _ _).measurable.aemeasurable hg.aestronglyMeasurable]
    congr 1; funext U
    rw [← phiT_pullback cov_shift]
    apply phiT_congr; intro ℓ hℓ
    have : kk p₀.site.1 R ℓ ≤ 2 * R := by rcases hk0 ℓ hℓ with h | h <;> omega
    simp only [slabMap, if_pos this]
  rw [hνg] at key
  refine key.trans ?_
  unfold Phi
  have hsub := Finset.sum_subset (Finset.subset_univ (plaqSupp p₀)) (f := fun j => w j * δ j)
    (fun j _ hj => by simp only [δ, if_neg hj, mul_zero])
  rw [← hsub]
  calc ∑ j ∈ plaqSupp p₀, w j * δ j ≤ ∑ j ∈ plaqSupp p₀, (s⁻¹) ^ (R - 1) * B := by
        apply Finset.sum_le_sum; intro j hj
        simp only [δ, if_pos hj]
        apply mul_le_mul_of_nonneg_right _ hB
        have hk := hk0 j hj
        have h2 : kk p₀.site.1 R j ≤ 2 * R := by omega
        simp only [w, dist, if_pos h2]
        exact pow_le_pow_of_le_one hsinv0.le hsinv1 (by omega)
    _ = (plaqSupp p₀).card * ((s⁻¹) ^ (R - 1) * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * ((s⁻¹) ^ (R - 1) * B) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_plaqSupp_le p₀
    _ = 4 * B * (s⁻¹) ^ (R - 1) := by ring

end Compare

/-! ## Derivada de `log Z_φ` e a semente -/

section Seed

variable {φ : G.carrier → ℝ} {B : ℝ}

/-- Ação sem `β`. -/
noncomputable def actφ {X : Type*} [Lattice4D X] [Fintype X] [DecidableEq X]
    (φ : G.carrier → ℝ) (U : GaugeConfig G X) : ℝ := ∑ p : Plaquette X, phiT φ U p

theorem hasDerivAt_phiZ {X : Type*} [Lattice4D X] [Fintype X] [DecidableEq X]
    (hφ : PhiData φ B) (β : ℝ) :
    HasDerivAt (fun b => phiZ φ X b)
      (∫ U, -(actφ φ U * Real.exp (-(β * actφ φ U))) ∂(haarConfigG G (Site := X))) β := by
  have hcA : Continuous (actφ (X := X) φ) :=
    continuous_finsetSum _ fun p _ => continuous_phiT hφ p
  have hB : 0 ≤ B := by
    haveI : Nonempty G.carrier := ⟨1⟩
    exact (hφ.nonneg 1).trans (hφ.le 1)
  set C : ℝ := B * Fintype.card (Plaquette X)
  have hC0 : 0 ≤ C := by positivity
  have hA : ∀ U : GaugeConfig G X, |actφ φ U| ≤ C := fun U => by
    have h0 : 0 ≤ actφ φ U := Finset.sum_nonneg fun p _ => hφ.nonneg _
    rw [abs_of_nonneg h0]
    calc actφ φ U ≤ ∑ _p : Plaquette X, B := Finset.sum_le_sum fun p _ => hφ.le _
      _ = C := by simp [C, mul_comm]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarConfigG G (Site := X))
    (F := fun b U => Real.exp (-(b * actφ φ U)))
    (F' := fun b U => -(actφ φ U * Real.exp (-(b * actφ φ U))))
    (x₀ := β) (s := Metric.ball β 1) (bound := fun _ => C * Real.exp ((|β| + 1) * C))
    (Metric.ball_mem_nhds β one_pos)
    (Filter.Eventually.of_forall fun b =>
      (hcA.const_smul b |>.neg.rexp).aestronglyMeasurable)
    (Dob.integrable_of_continuous' (hcA.const_smul β |>.neg.rexp))
    ((hcA.mul (hcA.const_smul β |>.neg.rexp)).neg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun U b hb => by
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul (hA U) _ (Real.exp_pos _).le hC0
      apply Real.exp_le_exp.mpr
      have hb' : |b| ≤ |β| + 1 := by
        have := Metric.mem_ball.mp hb
        rw [Real.dist_eq] at this
        have := abs_sub_abs_le_abs_sub b β
        linarith
      calc -(b * actφ φ U) ≤ |b * actφ φ U| := neg_le_abs _
        _ = |b| * |actφ φ U| := abs_mul _ _
        _ ≤ (|β| + 1) * C := mul_le_mul hb' (hA U) (abs_nonneg _) (by positivity))
    (integrable_const _)
    (Filter.Eventually.of_forall fun U b _ => by
      have := (hasDerivAt_mul_const (actφ φ U) (x := b)).neg.exp
      exact this.congr_deriv (by simp only [Pi.neg_apply]; ring_nf))
  exact key.2

theorem hasDerivAt_logZφ {X : Type*} [Lattice4D X] [Fintype X] [DecidableEq X]
    (hφ : PhiData φ B) {β : ℝ} (hβ : 0 ≤ β) :
    HasDerivAt (fun b => Real.log (phiZ φ X b))
      (-∫ U, actφ φ U ∂(phiMeasure φ X β)) β := by
  have hZ := phiZ_pos (X := X) hφ hβ
  have h := (hasDerivAt_phiZ (X := X) hφ β).log hZ.ne'
  convert h using 1
  rw [integral_phi hφ hβ, integral_neg, div_eq_inv_mul, mul_neg]
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U => by simp only [phiAction, actφ]; ring

theorem integral_actφ {X : Type*} [Lattice4D X] [Fintype X] [DecidableEq X]
    (hφ : PhiData φ B) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ U, actφ φ U ∂(phiMeasure φ X β)
      = ∑ p : Plaquette X, ∫ U, phiT φ U p ∂(phiMeasure φ X β) := by
  haveI := isProbabilityMeasure_phi (X := X) hφ hβ
  unfold actφ
  exact integral_finsetSum _ fun p _ => Dob.integrable_of_continuous' (continuous_phiT hφ p)

variable {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- `F_φ(β) = 2 log Z_φ(L × S) − log Z_φ(2L × S)`. -/
noncomputable def Fphi (φ : G.carrier → ℝ) (L : ℕ) (S : Fin 3 → ℕ) [NeZero L]
    [∀ k, NeZero (S k)] (β : ℝ) : ℝ :=
  2 * Real.log (phiZ φ (RTorus L S) β) - Real.log (phiZ φ (RTorus (2 * L) S) β)

theorem hasDerivAt_Fphi (hφ : PhiData φ B) {β : ℝ} (hβ : 0 ≤ β) :
    HasDerivAt (Fphi φ L S)
      (∑ p : Plaquette (RTorus (2 * L) S),
        (∫ U, phiT φ U p ∂(phiMeasure φ (RTorus (2 * L) S) β)
          - ∫ U, phiT φ U (homP cov p) ∂(phiMeasure φ (RTorus L S) β))) β := by
  have h1 := (hasDerivAt_logZφ (X := RTorus L S) hφ hβ).const_mul 2
  have h2 := hasDerivAt_logZφ (X := RTorus (2 * L) S) hφ hβ
  have h : HasDerivAt (Fphi φ L S) _ β := h1.sub h2
  refine h.congr_deriv ?_
  rw [integral_actφ hφ hβ, integral_actφ hφ hβ, Finset.sum_sub_distrib,
    sum_cov_plaq (fun q => ∫ U, phiT φ U q ∂(phiMeasure φ (RTorus L S) β)), nsmul_eq_mul]
  push_cast; ring

theorem Fphi_zero : Fphi (G := G) φ L S 0 = 0 := by
  unfold Fphi phiZ phiAction
  simp only [zero_mul, neg_zero, Real.exp_zero, integral_const,
    measureReal_univ_eq_one, smul_eq_mul, mul_one, Real.log_one, sub_self, mul_zero]

/-- **Cota da semente para a ação `β Σ φ(U_p)`.** -/
theorem Fphi_bound (hφ : PhiData φ B) {β s : ℝ} (hβ : 0 ≤ β) (hs : 1 ≤ s)
    (hθ : 18 * (β * (B / 2)) * s < 1)
    {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) (hS : ∀ k, 1 < S k) :
    |Fphi φ L S β|
      ≤ (Fintype.card (Plaquette (RTorus (2 * L) S)) * (4 * B * (s⁻¹) ^ (R - 1))) * β := by
  have hB : 0 ≤ B := by
    haveI : Nonempty G.carrier := ⟨1⟩
    exact (hφ.nonneg 1).trans (hφ.le 1)
  set C := (Fintype.card (Plaquette (RTorus (2 * L) S)) : ℝ) * (4 * B * (s⁻¹) ^ (R - 1))
  have hder : ∀ b ∈ Icc (0 : ℝ) β, HasDerivWithinAt (Fphi φ L S)
      (∑ p : Plaquette (RTorus (2 * L) S),
        (∫ U, phiT φ U p ∂(phiMeasure φ (RTorus (2 * L) S) b)
          - ∫ U, phiT φ U (homP cov p) ∂(phiMeasure φ (RTorus L S) b)))
      (Icc 0 β) b := fun b hb => (hasDerivAt_Fphi hφ hb.1).hasDerivWithinAt
  have hbd : ∀ b ∈ Ico (0 : ℝ) β, ‖∑ p : Plaquette (RTorus (2 * L) S),
        (∫ U, phiT φ U p ∂(phiMeasure φ (RTorus (2 * L) S) b)
          - ∫ U, phiT φ U (homP cov p) ∂(phiMeasure φ (RTorus L S) b))‖ ≤ C := by
    intro b hb
    have hb0 := hb.1
    have hθb : 18 * (b * (B / 2)) * s < 1 := by
      have : 18 * (b * (B / 2)) * s ≤ 18 * (β * (B / 2)) * s := by
        have := hb.2.le; have : 0 ≤ s := by linarith
        have : 0 ≤ B / 2 := by positivity
        have : b * (B / 2) ≤ β * (B / 2) := mul_le_mul_of_nonneg_right hb.2.le this
        nlinarith
      linarith
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p : Plaquette (RTorus (2 * L) S),
          |∫ U, phiT φ U p ∂(phiMeasure φ (RTorus (2 * L) S) b)
            - ∫ U, phiT φ U (homP cov p) ∂(phiMeasure φ (RTorus L S) b)|
        ≤ ∑ _p : Plaquette (RTorus (2 * L) S), 4 * B * (s⁻¹) ^ (R - 1) :=
          Finset.sum_le_sum fun p _ => phi_compare hφ hb0 hs hθb hR hRL hS p
      _ = C := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd β ⟨hβ, le_rfl⟩
  rw [Fphi_zero, sub_zero, sub_zero, Real.norm_eq_abs] at this
  exact this

/-- **No toro da semente** `(L,2L,2L,2L)` / `(2L,…)`. -/
theorem phi_seed_bound (hφ : PhiData φ B) {β s : ℝ} (hβ : 0 ≤ β) (hs : 1 ≤ s)
    (hθ : 18 * (β * (B / 2)) * s < 1) {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) :
    |Fphi φ L (Ssp L) β| ≤ 6 * (2 * L : ℝ) ^ 4 * (4 * B * (s⁻¹) ^ (R - 1)) * β := by
  have hS : ∀ k, 1 < Ssp L k := by
    intro k; fin_cases k <;> simp [Ssp] <;> omega
  rw [← card_plaq_seed]
  exact Fphi_bound hφ hβ hs hθ hR hRL hS

end Seed

/-- **Constantes:** `βB ≤ 1/50`, `L = 512` ⇒ `|F_φ| ≤ 8/1000`. -/
theorem phi_seed_strong {φ : G.carrier → ℝ} {B : ℝ} (hφ : PhiData φ B) {β : ℝ} (hβ : 0 ≤ β)
    (hβB : β * B ≤ 1 / 50) (hβ1 : β ≤ 1) :
    |Fphi φ 512 (Ssp 512) β| ≤ 8 / 1000 := by
  have hB : 0 ≤ B := by
    haveI : Nonempty G.carrier := ⟨1⟩
    exact (hφ.nonneg 1).trans (hφ.le 1)
  have hθ : 18 * (β * (B / 2)) * 4 < 1 := by nlinarith
  have h := phi_seed_bound (L := 512) (R := 255) hφ hβ (by norm_num) hθ (by norm_num)
    (by norm_num)
  refine h.trans ?_
  have hc : (6 * (2 * (512 : ℕ) : ℝ) ^ 4 * (4 * ((4 : ℝ)⁻¹) ^ (255 - 1))) ≤ 1 := by norm_num
  have hc0 : 0 ≤ (6 * (2 * (512 : ℕ) : ℝ) ^ 4 * (4 * ((4 : ℝ)⁻¹) ^ (255 - 1))) := by positivity
  have e : 6 * (2 * ((512 : ℕ) : ℝ)) ^ 4 * (4 * B * (4⁻¹) ^ (255 - 1)) * β
      = (6 * (2 * (512 : ℕ) : ℝ) ^ 4 * (4 * ((4 : ℝ)⁻¹) ^ (255 - 1))) * (β * B) := by
    push_cast; ring
  rw [e]
  have hβB0 : 0 ≤ β * B := mul_nonneg hβ hB
  nlinarith

end Dob.Phi

