import YangMillsMassGap.G7_BlockKernel

/-!
# G7 — The pair bound `‖P_e P_f − P_{ef}‖ ≤ e^{4βk} − 1`

For two distinct links `e ≠ f` of the finite-volume SU(2) Wilson measure `μ = ymMeasure β`, let
* `P_e`, `P_f` be the `L²(μ)` conditional expectations given the links other than `e`, resp. `f`;
* `P_{ef}` the conditional expectation given the links outside the pair `{e, f}`;
* `k = #{plaquettes containing both e and f}` (`sharedCard e f`).

**Main theorem** (`pair_condProj_bound`): for every `u ∈ L²(μ)`,

  `‖P_e (P_f u) − P_{ef} u‖ ≤ (e^{4βk} − 1) · ‖u‖`.

For `k = 0` (no common plaquette) this gives `P_e P_f = P_{ef}`. The constant is crude but fully
explicit and uniform in the volume; it is the input `hD` of `Angle.pair_bound_of_proj`.

Proof outline.
1. `localEnergy_update_other_abs`: changing the value on `f` changes the local energy of `e` by at
   most `2βk` (only the plaquettes containing both links see it).
2. `condDensity_sub_le`: hence the single-link conditional densities of `e` at two configurations
   differing only on `f` satisfy `|ρ − ρ'| ≤ (e^{4βk} − 1) ρ'`.
3. `abs_linkExp_sub_update_other_le`: for `v` not depending on `U_f`,
   `|P_e v(U) − P_e v(U')| ≤ ε · P_e|v|(U')`.
4. `abs_linkExp_sub_blockExp_le`: averaging over the block kernel,
   `|P_e v − P_{ef}(P_e v)| ≤ ε · P_{ef}(P_e |v|)` pointwise.
5. Tower property (`blockExp_linkExp_ae`) and `L²` contraction of conditional expectations give the
   bound for bounded measurable `u` (`pair_bound_bounded`); density of simple functions in `L²`
   extends it to all of `L²`.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace YangMillsMassGap.G7

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C5

variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]

/-! ## 1. Local energy of `e` under a change on `f` -/

/-- Number of plaquettes containing both `e` and `f`. -/
def sharedCard (e f : Link Site) : ℕ :=
  ((plaqsAt e).filter fun p => f ∈ plaqLinkSet p).card

theorem localEnergy_split (β : ℝ) (e f : Link Site) (V : GaugeConfig Site) (g : SU2) :
    localEnergy β e V g =
      β * ∑ p ∈ (plaqsAt e).filter (fun p => f ∈ plaqLinkSet p),
          plaqTerm (Function.update V e g) p +
        β * ∑ p ∈ (plaqsAt e).filter (fun p => f ∉ plaqLinkSet p),
          plaqTerm (Function.update V e g) p := by
  unfold localEnergy
  rw [← mul_add, Finset.sum_filter_add_sum_filter_not]

theorem sum_rest_update_other {e f : Link Site} (hef : e ≠ f) (U : GaugeConfig Site)
    (h' g : SU2) :
    ∑ p ∈ (plaqsAt e).filter (fun p => f ∉ plaqLinkSet p),
        plaqTerm (Function.update (Function.update U f h') e g) p =
      ∑ p ∈ (plaqsAt e).filter (fun p => f ∉ plaqLinkSet p),
        plaqTerm (Function.update U e g) p := by
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Function.update_comm hef.symm h' g U]
  exact plaqTerm_update_of_not_mem (Finset.mem_filter.1 hp).2 _ h'

theorem abs_sum_plaqTerm_sub_le (s : Finset (Plaquette Site)) (A B : GaugeConfig Site) :
    |∑ p ∈ s, plaqTerm A p - ∑ p ∈ s, plaqTerm B p| ≤ 2 * s.card := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ p ∈ s, (plaqTerm A p - plaqTerm B p)|
      ≤ ∑ p ∈ s, |plaqTerm A p - plaqTerm B p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ s, (2 : ℝ) := Finset.sum_le_sum fun p _ => by
        have h1 := plaqTerm_nonneg A p
        have h2 := plaqTerm_le_two A p
        have h3 := plaqTerm_nonneg B p
        have h4 := plaqTerm_le_two B p
        rw [abs_sub_le_iff]
        constructor <;> linarith
    _ = 2 * s.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Changing `U_f` changes the local energy of `e` by at most `2βk`.** -/
theorem localEnergy_update_other_abs {β : ℝ} (hβ : 0 ≤ β) {e f : Link Site} (hef : e ≠ f)
    (U : GaugeConfig Site) (h' g : SU2) :
    |localEnergy β e (Function.update U f h') g - localEnergy β e U g| ≤
      2 * β * sharedCard e f := by
  rw [localEnergy_split β e f (Function.update U f h'), localEnergy_split β e f U,
    sum_rest_update_other hef]
  set S' := ∑ p ∈ (plaqsAt e).filter (fun p => f ∈ plaqLinkSet p),
    plaqTerm (Function.update (Function.update U f h') e g) p
  set S := ∑ p ∈ (plaqsAt e).filter (fun p => f ∈ plaqLinkSet p),
    plaqTerm (Function.update U e g) p
  set R := ∑ p ∈ (plaqsAt e).filter (fun p => f ∉ plaqLinkSet p),
    plaqTerm (Function.update U e g) p
  have hS : |S' - S| ≤ 2 * sharedCard e f := abs_sum_plaqTerm_sub_le _ _ _
  have e1 : β * S' + β * R - (β * S + β * R) = β * (S' - S) := by ring
  rw [e1, abs_mul, abs_of_nonneg hβ]
  calc β * |S' - S| ≤ β * (2 * sharedCard e f) := mul_le_mul_of_nonneg_left hS hβ
    _ = 2 * β * sharedCard e f := by ring

/-! ## 2. Comparison of the single-link conditional densities -/

theorem condDensity_le_of_energy {β : ℝ} (hβ : 0 ≤ β) (e : Link Site) {U U' : GaugeConfig Site}
    {δ : ℝ} (hδ : ∀ g, |localEnergy β e U g - localEnergy β e U' g| ≤ δ) (g : SU2) :
    condDensity β e U g ≤ Real.exp (2 * δ) * condDensity β e U' g := by
  have hZ := Zloc_pos hβ e U
  have hZ' := Zloc_pos hβ e U'
  have h1 : Real.exp (-localEnergy β e U g) ≤
      Real.exp δ * Real.exp (-localEnergy β e U' g) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := (abs_le.1 (hδ g)).2
    linarith
  have h2 : Zloc β e U' ≤ Real.exp δ * Zloc β e U := by
    unfold Zloc
    rw [← integral_const_mul]
    refine integral_mono (integrable_expLocal hβ e U')
      ((integrable_expLocal hβ e U).const_mul _) fun g' => ?_
    show Real.exp (-localEnergy β e U' g') ≤ Real.exp δ * Real.exp (-localEnergy β e U g')
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := (abs_le.1 (hδ g')).1
    linarith
  rw [condDensity, condDensity, ← mul_div_assoc, div_le_div_iff₀ hZ hZ']
  calc Real.exp (-localEnergy β e U g) * Zloc β e U'
      ≤ (Real.exp δ * Real.exp (-localEnergy β e U' g)) * (Real.exp δ * Zloc β e U) :=
        mul_le_mul h1 h2 (Zloc_nonneg β e U') (by positivity)
    _ = Real.exp (2 * δ) * Real.exp (-localEnergy β e U' g) * Zloc β e U := by
        rw [show 2 * δ = δ + δ by ring, Real.exp_add]
        ring

theorem one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ Real.exp x - 1 := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  linarith

/-- **`|ρ_e(·|U) − ρ_e(·|U')| ≤ (e^{4βk} − 1) ρ_e(·|U')`** for `U, U'` differing only on `f`. -/
theorem condDensity_sub_le {β : ℝ} (hβ : 0 ≤ β) {e f : Link Site} (hef : e ≠ f)
    (U : GaugeConfig Site) (h' g : SU2) :
    |condDensity β e U g - condDensity β e (Function.update U f h') g| ≤
      (Real.exp (4 * β * sharedCard e f) - 1) * condDensity β e (Function.update U f h') g := by
  have hU : U = Function.update (Function.update U f h') f (U f) := by
    rw [Function.update_idem, Function.update_eq_self]
  have hδ1 : ∀ g, |localEnergy β e U g - localEnergy β e (Function.update U f h') g| ≤
      2 * β * sharedCard e f := fun g => by
    rw [abs_sub_comm]
    exact localEnergy_update_other_abs hβ hef U h' g
  have hδ2 : ∀ g, |localEnergy β e (Function.update U f h') g - localEnergy β e U g| ≤
      2 * β * sharedCard e f := fun g => by
    have := localEnergy_update_other_abs hβ hef (Function.update U f h') (U f) g
    rwa [← hU] at this
  have a1 := condDensity_le_of_energy hβ e hδ1 g
  have a2 := condDensity_le_of_energy hβ e hδ2 g
  have h4 : 2 * (2 * β * (sharedCard e f : ℝ)) = 4 * β * sharedCard e f := by ring
  rw [h4] at a1 a2
  have hd' := condDensity_nonneg β e (Function.update U f h') g
  have b := one_sub_exp_neg_le (4 * β * (sharedCard e f : ℝ))
  have b' := mul_le_mul_of_nonneg_right b hd'
  have hinv : Real.exp (-(4 * β * (sharedCard e f : ℝ))) * Real.exp (4 * β * sharedCard e f) =
      1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have low : Real.exp (-(4 * β * (sharedCard e f : ℝ))) *
      condDensity β e (Function.update U f h') g ≤ condDensity β e U g := by
    calc Real.exp (-(4 * β * (sharedCard e f : ℝ))) * condDensity β e (Function.update U f h') g
        ≤ Real.exp (-(4 * β * (sharedCard e f : ℝ))) *
            (Real.exp (4 * β * sharedCard e f) * condDensity β e U g) :=
          mul_le_mul_of_nonneg_left a2 (Real.exp_pos _).le
      _ = condDensity β e U g := by rw [← mul_assoc, hinv, one_mul]
  rw [abs_sub_le_iff]
  constructor
  · linarith
  · linarith

/-! ## 3. Single-link kernel at two configurations differing on `f` -/

theorem linkExp_eq_integral_condDensity (β : ℝ) (e : Link Site) (F : GaugeConfig Site → ℝ)
    (U : GaugeConfig Site) :
    linkExp β e F U = ∫ g, condDensity β e U g * F (Function.update U e g) ∂haarSU2 := by
  rw [linkExp, linkNum, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show Real.exp (-localEnergy β e U g) * F (Function.update U e g) / Zloc β e U =
    condDensity β e U g * F (Function.update U e g)
  rw [condDensity]
  ring

theorem integrable_condDensity_mul {β : ℝ} (hβ : 0 ≤ β) (e : Link Site) (U : GaugeConfig Site)
    {G : SU2 → ℝ} (hG : Measurable G) {C : ℝ} (hC : ∀ g, |G g| ≤ C) :
    Integrable (fun g => condDensity β e U g * G g) haarSU2 :=
  Integrable.of_bound ((measurable_condDensity β e U).mul hG).aestronglyMeasurable
    (Real.exp (2 * β * (plaqsAt e).card) * C) (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (condDensity_nonneg β e U g)]
      exact mul_le_mul (condDensity_bounds hβ e U g).2 (hC g) (abs_nonneg _) (Real.exp_pos _).le)

/-- **Step 3**: for `v` not depending on `U_f`,
`|P_e v(U) − P_e v(U with f ↦ h')| ≤ (e^{4βk} − 1) · P_e|v|(U with f ↦ h')`. -/
theorem abs_linkExp_sub_update_other_le {β : ℝ} (hβ : 0 ≤ β) {e f : Link Site} (hef : e ≠ f)
    {v : GaugeConfig Site → ℝ} (hvm : Measurable v) {C : ℝ} (hC : ∀ V, |v V| ≤ C)
    (hv : ∀ U h', v (Function.update U f h') = v U) (U : GaugeConfig Site) (h' : SU2) :
    |linkExp β e v U - linkExp β e v (Function.update U f h')| ≤
      (Real.exp (4 * β * sharedCard e f) - 1) *
        linkExp β e (fun W => |v W|) (Function.update U f h') := by
  set U' := Function.update U f h'
  set ε := Real.exp (4 * β * (sharedCard e f : ℝ)) - 1
  have hvv : ∀ g, v (Function.update U' e g) = v (Function.update U e g) := fun g => by
    show v (Function.update (Function.update U f h') e g) = _
    rw [Function.update_comm hef.symm h' g U, hv]
  have hmv : Measurable fun g => v (Function.update U e g) := hvm.comp (measurable_update U)
  have hCv : ∀ g, |v (Function.update U e g)| ≤ C := fun g => hC _
  have i1 := integrable_condDensity_mul hβ e U hmv hCv
  have i2 := integrable_condDensity_mul hβ e U' hmv hCv
  have i3 := integrable_condDensity_mul hβ e U' hmv.abs (fun g => by
    simpa only [abs_abs] using hC (Function.update U e g))
  rw [linkExp_eq_integral_condDensity, linkExp_eq_integral_condDensity,
    linkExp_eq_integral_condDensity]
  simp_rw [hvv]
  rw [← integral_sub i1 i2, ← integral_const_mul]
  calc |∫ g, (condDensity β e U g * v (Function.update U e g) -
          condDensity β e U' g * v (Function.update U e g)) ∂haarSU2|
      ≤ ∫ g, |condDensity β e U g * v (Function.update U e g) -
          condDensity β e U' g * v (Function.update U e g)| ∂haarSU2 :=
        abs_integral_le_integral_abs
    _ ≤ ∫ g, ε * (condDensity β e U' g * |v (Function.update U e g)|) ∂haarSU2 := by
        refine integral_mono (i1.sub i2).abs (i3.const_mul ε) fun g => ?_
        show |condDensity β e U g * v (Function.update U e g) -
            condDensity β e U' g * v (Function.update U e g)| ≤
          ε * (condDensity β e U' g * |v (Function.update U e g)|)
        rw [← sub_mul, abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (condDensity_sub_le hβ hef U h' g) (abs_nonneg _)

/-! ## 4. Averaging over the block kernel -/

/-- Density of the block conditional law. -/
def blockDensity (β : ℝ) (B : Finset (Link Site)) (U V : GaugeConfig Site) : ℝ :=
  Real.exp (-blockEnergy β B U V) / Zblock β B U

theorem blockDensity_nonneg {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    (U V : GaugeConfig Site) : 0 ≤ blockDensity β B U V :=
  div_nonneg (Real.exp_pos _).le (Zblock_pos hβ B U).le

theorem measurable_blockDensity (β : ℝ) (B : Finset (Link Site)) (U : GaugeConfig Site) :
    Measurable (blockDensity β B U) :=
  (Real.measurable_exp.comp (measurable_blockEnergy_left β B U).neg).div_const _

theorem blockDensity_le {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site)) (U V : GaugeConfig Site) :
    blockDensity β B U V ≤ Real.exp (2 * β * (plaqsMeet B).card) := by
  obtain ⟨hZl, -⟩ := Zblock_bounds hβ B U
  have hZ := Zblock_pos hβ B U
  rw [blockDensity, div_le_iff₀ hZ]
  calc Real.exp (-blockEnergy β B U V) ≤ 1 := exp_neg_blockEnergy_le_one hβ B U V
    _ = Real.exp (2 * β * (plaqsMeet B).card) * Real.exp (-(2 * β * (plaqsMeet B).card)) := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ ≤ Real.exp (2 * β * (plaqsMeet B).card) * Zblock β B U :=
      mul_le_mul_of_nonneg_left hZl (Real.exp_pos _).le

theorem integrable_blockDensity_mul {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    (U : GaugeConfig Site) {G : GaugeConfig Site → ℝ} (hG : Measurable G) {C : ℝ}
    (hC : ∀ V, |G V| ≤ C) :
    Integrable (fun V => blockDensity β B U V * G V) haarConfig :=
  Integrable.of_bound ((measurable_blockDensity β B U).mul hG).aestronglyMeasurable
    (Real.exp (2 * β * (plaqsMeet B).card) * C) (Filter.Eventually.of_forall fun V => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (blockDensity_nonneg hβ B U V)]
      exact mul_le_mul (blockDensity_le hβ B U V) (hC V) (abs_nonneg _) (Real.exp_pos _).le)

theorem blockExp_eq_integral (β : ℝ) (B : Finset (Link Site)) (F : GaugeConfig Site → ℝ)
    (U : GaugeConfig Site) :
    blockExp β B F U = ∫ V, blockDensity β B U V * F (blockUpd B U V) ∂haarConfig := by
  rw [blockExp, blockNum, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  show Real.exp (-blockEnergy β B U V) * F (blockUpd B U V) / Zblock β B U =
    blockDensity β B U V * F (blockUpd B U V)
  rw [blockDensity]
  ring

theorem integral_blockDensity {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    (U : GaugeConfig Site) : ∫ V, blockDensity β B U V ∂haarConfig = 1 := by
  unfold blockDensity
  rw [integral_div]
  exact div_self (Zblock_pos hβ B U).ne'

omit [Lattice4D Site] [Fintype Site] in
theorem blockUpd_pair {e f : Link Site} (U V : GaugeConfig Site) :
    blockUpd {e, f} U V = Function.update (Function.update U e (V e)) f (V f) := by
  funext l
  simp only [blockUpd, Finset.mem_insert, Finset.mem_singleton, Function.update_apply]
  by_cases hf : l = f
  · subst hf
    simp
  · by_cases he : l = e
    · subst he
      simp [hf]
    · simp [he, hf]

/-- **Step 4** (pointwise): `|P_e v − P_{ef}(P_e v)| ≤ ε · P_{ef}(P_e|v|)`, for `v` not depending
on `U_f`. -/
theorem abs_linkExp_sub_blockExp_le {β : ℝ} (hβ : 0 ≤ β) {e f : Link Site} (hef : e ≠ f)
    {v : GaugeConfig Site → ℝ} (hvm : Measurable v) {C : ℝ} (hC : ∀ V, |v V| ≤ C)
    (hv : ∀ U h', v (Function.update U f h') = v U) (U : GaugeConfig Site) :
    |linkExp β e v U - blockExp β {e, f} (linkExp β e v) U| ≤
      (Real.exp (4 * β * sharedCard e f) - 1) *
        blockExp β {e, f} (linkExp β e (fun W => |v W|)) U := by
  set ε := Real.exp (4 * β * (sharedCard e f : ℝ)) - 1
  set D := linkExp β e v
  set A := linkExp β e (fun W => |v W|)
  have hDm : Measurable D := measurable_linkExp β e hvm
  have hDC : ∀ W, |D W| ≤ C := abs_linkExp_le hβ e hvm hC
  have hAm : Measurable A := measurable_linkExp β e hvm.abs
  have hAC : ∀ W, |A W| ≤ C := abs_linkExp_le hβ e hvm.abs (fun W => by simpa only [abs_abs] using hC W)
  have hpt : ∀ V, |D U - D (blockUpd {e, f} U V)| ≤ ε * A (blockUpd {e, f} U V) := fun V => by
    rw [blockUpd_pair]
    have h0 : D U = D (Function.update U e (V e)) := (linkExp_update β e v U (V e)).symm
    rw [h0]
    exact abs_linkExp_sub_update_other_le hβ hef hvm hC hv _ (V f)
  have i1 := integrable_blockDensity_mul hβ {e, f} U (measurable_const (a := D U))
    (C := |D U|) (fun _ => le_rfl)
  have hDb : Measurable fun V => D (blockUpd {e, f} U V) := hDm.comp (measurable_blockUpd_right _ U)
  have hAb : Measurable fun V => A (blockUpd {e, f} U V) := hAm.comp (measurable_blockUpd_right _ U)
  have i2 := integrable_blockDensity_mul hβ {e, f} U hDb (fun V => hDC _)
  have i3 := integrable_blockDensity_mul hβ {e, f} U hAb (fun V => hAC _)
  have hconst : D U = ∫ V, blockDensity β {e, f} U V * D U ∂haarConfig := by
    rw [integral_mul_const, integral_blockDensity hβ, one_mul]
  rw [blockExp_eq_integral, blockExp_eq_integral]
  conv_lhs => rw [hconst]
  rw [← integral_sub i1 i2, ← integral_const_mul]
  calc |∫ V, (blockDensity β {e, f} U V * D U -
          blockDensity β {e, f} U V * D (blockUpd {e, f} U V)) ∂haarConfig|
      ≤ ∫ V, |blockDensity β {e, f} U V * D U -
          blockDensity β {e, f} U V * D (blockUpd {e, f} U V)| ∂haarConfig :=
        abs_integral_le_integral_abs
    _ ≤ ∫ V, ε * (blockDensity β {e, f} U V * A (blockUpd {e, f} U V)) ∂haarConfig := by
        refine integral_mono (i1.sub i2).abs (i3.const_mul ε) fun V => ?_
        show |blockDensity β {e, f} U V * D U -
            blockDensity β {e, f} U V * D (blockUpd {e, f} U V)| ≤
          ε * (blockDensity β {e, f} U V * A (blockUpd {e, f} U V))
        rw [← mul_sub, abs_mul, abs_of_nonneg (blockDensity_nonneg hβ _ U V)]
        calc blockDensity β {e, f} U V * |D U - D (blockUpd {e, f} U V)|
            ≤ blockDensity β {e, f} U V * (ε * A (blockUpd {e, f} U V)) :=
              mul_le_mul_of_nonneg_left (hpt V) (blockDensity_nonneg hβ _ U V)
          _ = ε * (blockDensity β {e, f} U V * A (blockUpd {e, f} U V)) := by ring

/-! ## 5. Tower property and the `L²` bound -/

theorem mOff_le_mOut {B : Finset (Link Site)} {ℓ : Link Site} (hℓ : ℓ ∈ B) :
    mOff (Site := Site) B ≤ mOut ℓ := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := hs
  let π : ({l : Link Site // l ≠ ℓ} → SU2) → ({l : Link Site // l ∉ B} → SU2) :=
    fun r l => r ⟨l.1, fun hl => l.2 (by rw [hl]; exact hℓ)⟩
  have hπ : Measurable π := measurable_pi_lambda _ fun l => measurable_pi_apply _
  refine ⟨π ⁻¹' t, hπ ht, ?_⟩
  rfl

/-- **Tower property at the kernel level**, `P_B P_ℓ = P_B` for `ℓ ∈ B`, almost everywhere. -/
theorem blockExp_linkExp_ae {β : ℝ} (hβ : 0 ≤ β) {B : Finset (Link Site)} {ℓ : Link Site}
    (hℓ : ℓ ∈ B) {F : GaugeConfig Site → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ V, |F V| ≤ C) :
    blockExp β B (linkExp β ℓ F) =ᵐ[ymMeasure β] blockExp β B F := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Site) hβ
  have h1 := blockExp_ae_eq_condExp hβ B (measurable_linkExp β ℓ hF)
    (fun U => abs_linkExp_le hβ ℓ hF hC U)
  have h2 : (ymMeasure β)[linkExp β ℓ F | mOff B] =ᵐ[ymMeasure β]
      (ymMeasure β)[(ymMeasure β)[F | mOut ℓ] | mOff B] :=
    condExp_congr_ae (linkExp_ae_eq_condExp hβ ℓ hF hC)
  have h3 : (ymMeasure β)[(ymMeasure β)[F | mOut ℓ] | mOff B] =ᵐ[ymMeasure β]
      (ymMeasure β)[F | mOff B] :=
    condExp_condExp_of_le (mOff_le_mOut hℓ) (mOut_le ℓ)
  have h4 := blockExp_ae_eq_condExp hβ B hF hC
  exact h1.trans (h2.trans (h3.trans h4.symm))

theorem norm_condProj_le {β : ℝ} {m : MeasurableSpace (GaugeConfig Site)}
    (hm : m ≤ (inferInstance : MeasurableSpace (GaugeConfig Site)))
    (u : Lp ℝ 2 (ymMeasure (Site := Site) β)) :
    ‖Gibbs.condProj (μ := ymMeasure β) hm u‖ ≤ ‖u‖ := by
  show ‖((condExpL2 ℝ ℝ hm u : lpMeas ℝ ℝ m 2 (ymMeasure β)) : Lp ℝ 2 (ymMeasure β))‖ ≤ ‖u‖
  exact norm_condExpL2_le hm u

/-- **Pair bound for bounded measurable functions.** -/
theorem pair_bound_bounded {β : ℝ} (hβ : 0 ≤ β) {e f : Link Site} (hef : e ≠ f)
    {F : GaugeConfig Site → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ V, |F V| ≤ C) :
    ‖Gibbs.condProj (μ := ymMeasure β) (mOut_le e)
        (Gibbs.condProj (μ := ymMeasure β) (mOut_le f) ((memLp_two_of_bound hβ hF hC).toLp F)) -
      Gibbs.condProj (μ := ymMeasure β) (mOff_le {e, f}) ((memLp_two_of_bound hβ hF hC).toLp F)‖
      ≤ (Real.exp (4 * β * sharedCard e f) - 1) * ‖(memLp_two_of_bound hβ hF hC).toLp F‖ := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Site) hβ
  -- rewrite the three projections as explicit kernels
  rw [condProj_toLp hβ f hF hC,
    condProj_toLp hβ e (measurable_linkExp β f hF) (abs_linkExp_le hβ f hF hC),
    condProj_toLp_block hβ {e, f} hF hC]
  set ε := Real.exp (4 * β * (sharedCard e f : ℝ)) - 1 with hεdef
  have hε : 0 ≤ ε := by
    have : (1 : ℝ) ≤ Real.exp (4 * β * sharedCard e f) := Real.one_le_exp (by positivity)
    rw [hεdef]; linarith
  have he : e ∈ ({e, f} : Finset (Link Site)) := by simp
  have hf : f ∈ ({e, f} : Finset (Link Site)) := by simp
  -- v = P_f F, D = P_e v, A = P_e |v|, G = P_B A
  set v := linkExp β f F with hvdef
  have hvm : Measurable v := measurable_linkExp β f hF
  have hvC : ∀ V, |v V| ≤ C := abs_linkExp_le hβ f hF hC
  have hvf : ∀ U h', v (Function.update U f h') = v U := linkExp_update β f F
  set D := linkExp β e v with hDdef
  have hDm : Measurable D := measurable_linkExp β e hvm
  have hDC : ∀ V, |D V| ≤ C := abs_linkExp_le hβ e hvm hvC
  have hvaC : ∀ V, |(fun W => |v W|) V| ≤ C := fun V => by
    simpa only [abs_abs] using hvC V
  set A := linkExp β e (fun W => |v W|) with hAdef
  have hAm : Measurable A := measurable_linkExp β e hvm.abs
  have hAC : ∀ V, |A V| ≤ C := abs_linkExp_le hβ e hvm.abs hvaC
  set G := blockExp β {e, f} A with hGdef
  have hGm : Measurable G := measurable_blockExp β {e, f} hAm
  have hGC : ∀ V, |G V| ≤ C := abs_blockExp_le hβ {e, f} hAm hAC
  set BF := blockExp β {e, f} F with hBFdef
  have hBm : Measurable BF := measurable_blockExp β {e, f} hF
  have hBC : ∀ V, |BF V| ≤ C := abs_blockExp_le hβ {e, f} hF hC
  -- BF =ᵐ P_B D
  have hBD : blockExp β {e, f} D =ᵐ[ymMeasure β] BF :=
    (blockExp_linkExp_ae hβ he hvm hvC).trans (blockExp_linkExp_ae hβ hf hF hC)
  -- pointwise bound
  have hpt : ∀ U, |D U - blockExp β {e, f} D U| ≤ ε * G U := fun U =>
    abs_linkExp_sub_blockExp_le hβ hef hvm hvC hvf U
  -- step A: ‖[D] − [BF]‖ ≤ ‖ε • [G]‖
  have stepA : ‖(memLp_two_of_bound hβ hDm hDC).toLp D -
      (memLp_two_of_bound hβ hBm hBC).toLp BF‖ ≤
      ‖ε • (memLp_two_of_bound hβ hGm hGC).toLp G‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub ((memLp_two_of_bound hβ hDm hDC).toLp D)
        ((memLp_two_of_bound hβ hBm hBC).toLp BF),
      MemLp.coeFn_toLp (memLp_two_of_bound hβ hDm hDC),
      MemLp.coeFn_toLp (memLp_two_of_bound hβ hBm hBC),
      Lp.coeFn_smul ε ((memLp_two_of_bound hβ hGm hGC).toLp G),
      MemLp.coeFn_toLp (memLp_two_of_bound hβ hGm hGC), hBD] with U h1 h2 h3 h4 h5 h6
    rw [h1, h4]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [h2, h3, h5, ← h6, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hpt U).trans (le_abs_self _)
  -- step C: ‖[G]‖ ≤ ‖[F]‖
  have stepC : ‖(memLp_two_of_bound hβ hGm hGC).toLp G‖ ≤ ‖(memLp_two_of_bound hβ hF hC).toLp F‖ := by
    have c1 : (memLp_two_of_bound hβ hGm hGC).toLp G =
        Gibbs.condProj (μ := ymMeasure β) (mOff_le {e, f})
          ((memLp_two_of_bound hβ hAm hAC).toLp A) :=
      (condProj_toLp_block hβ {e, f} hAm hAC).symm
    have c2 : (memLp_two_of_bound hβ hAm hAC).toLp A =
        Gibbs.condProj (μ := ymMeasure β) (mOut_le e)
          ((memLp_two_of_bound hβ hvm.abs hvaC).toLp (fun W => |v W|)) :=
      (condProj_toLp hβ e hvm.abs hvaC).symm
    have c3 : ‖(memLp_two_of_bound hβ hvm.abs hvaC).toLp (fun W => |v W|)‖ ≤
        ‖(memLp_two_of_bound hβ hvm hvC).toLp v‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_two_of_bound hβ hvm.abs hvaC),
        MemLp.coeFn_toLp (memLp_two_of_bound hβ hvm hvC)] with U h1 h2
      rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (abs_abs (v U)).le
    have c4 : (memLp_two_of_bound hβ hvm hvC).toLp v =
        Gibbs.condProj (μ := ymMeasure β) (mOut_le f) ((memLp_two_of_bound hβ hF hC).toLp F) :=
      (condProj_toLp hβ f hF hC).symm
    calc ‖(memLp_two_of_bound hβ hGm hGC).toLp G‖
        ≤ ‖(memLp_two_of_bound hβ hAm hAC).toLp A‖ := by rw [c1]; exact norm_condProj_le _ _
      _ ≤ ‖(memLp_two_of_bound hβ hvm.abs hvaC).toLp (fun W => |v W|)‖ := by
          rw [c2]; exact norm_condProj_le _ _
      _ ≤ ‖(memLp_two_of_bound hβ hvm hvC).toLp v‖ := c3
      _ ≤ ‖(memLp_two_of_bound hβ hF hC).toLp F‖ := by rw [c4]; exact norm_condProj_le _ _
  calc ‖(memLp_two_of_bound hβ hDm hDC).toLp D - (memLp_two_of_bound hβ hBm hBC).toLp BF‖
      ≤ ‖ε • (memLp_two_of_bound hβ hGm hGC).toLp G‖ := stepA
    _ = ε * ‖(memLp_two_of_bound hβ hGm hGC).toLp G‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    _ ≤ ε * ‖(memLp_two_of_bound hβ hF hC).toLp F‖ := mul_le_mul_of_nonneg_left stepC hε

/-- **Main theorem**: `‖P_e (P_f u) − P_{ef} u‖ ≤ (e^{4βk} − 1) ‖u‖` on all of `L²(μ)`. -/
theorem pair_condProj_bound {β : ℝ} (hβ : 0 ≤ β) {e f : Link Site} (hef : e ≠ f)
    (u : Lp ℝ 2 (ymMeasure (Site := Site) β)) :
    ‖Gibbs.condProj (μ := ymMeasure β) (mOut_le e) (Gibbs.condProj (μ := ymMeasure β) (mOut_le f) u) -
      Gibbs.condProj (μ := ymMeasure β) (mOff_le {e, f}) u‖ ≤
      (Real.exp (4 * β * sharedCard e f) - 1) * ‖u‖ := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Site) hβ
  refine (Lp.simpleFunc.denseRange (E := ℝ) (μ := ymMeasure (Site := Site) β)
    (p := 2) (by norm_num)).induction_on u ?_ ?_
  · exact isClosed_le
      (continuous_norm.comp (((Gibbs.condProj (μ := ymMeasure β) (mOut_le e)).continuous.comp
        (Gibbs.condProj (μ := ymMeasure β) (mOut_le f)).continuous).sub
        (Gibbs.condProj (μ := ymMeasure β) (mOff_le {e, f})).continuous))
      (continuous_const.mul continuous_norm)
  · intro s
    obtain ⟨C, hC⟩ := (Lp.simpleFunc.toSimpleFunc s).exists_forall_norm_le
    have hC' : ∀ V, |(Lp.simpleFunc.toSimpleFunc s) V| ≤ C := fun V => by
      rw [← Real.norm_eq_abs]; exact hC V
    have hs : (s : Lp ℝ 2 (ymMeasure (Site := Site) β)) =
        (memLp_two_of_bound hβ (Lp.simpleFunc.toSimpleFunc s).measurable hC').toLp
          (Lp.simpleFunc.toSimpleFunc s) := by
      rw [← Lp.simpleFunc.toLp_eq_toLp, Lp.simpleFunc.toLp_toSimpleFunc]
    rw [hs]
    exact pair_bound_bounded hβ hef (Lp.simpleFunc.toSimpleFunc s).measurable hC'

end YangMillsMassGap.G7
