import YangMillsMassGap.G5C5_SingleLink

/-!
# G5-C5.3: influence bounds for the single-link conditional laws, and the Dobrushin row sum

Setting as in G5-C5.1: a finite lattice with commuting shifts, the SU(2) Wilson action with
`β ≥ 0`, the single-link conditional law `γ_ℓ(dg | U) = ρ_ℓ(g | U) dHaar(g)`,
`ρ_ℓ = e^{−H_ℓ(g;U)}/Z_ℓ(U)`.

* `sharedPlaqs ℓ ℓ'`: the plaquettes containing both `ℓ` and `ℓ'`; `m(ℓ,ℓ') = #sharedPlaqs ℓ ℓ'`.
* **Energy comparison** (`abs_localEnergy_sub_le`): if `U` and `V` agree off the link `ℓ'`, then
  `|H_ℓ(g;U) − H_ℓ(g;V)| ≤ 2β m(ℓ,ℓ')` for every `g` (only the shared plaquettes change, each
  term `1 − ½ Re tr` lies in `[0,2]`).
* **Density comparison** (`condDensity_le_of_localEnergy`): if `|H_ℓ(·;U) − H_ℓ(·;V)| ≤ D`, then
  `ρ_ℓ(g|U) ≤ e^{2D} ρ_ℓ(g|V)`; hence `|ρ_ℓ(g|U) − ρ_ℓ(g|V)| ≤ (e^{2D} − 1) ρ_ℓ(g|V)`.
* **Test-function form** (`abs_integral_condLaw_sub_le`): `|∫φ dγ_U − ∫φ dγ_V| ≤ C (e^{2D} − 1)`
  for `|φ| ≤ C`; **total-variation form** (`abs_integral_condLaw_sub_le_half`):
  `≤ (e^{2D} − 1)/2` for `0 ≤ φ ≤ 1`.
* **Influence bound** (`influence_bound`): for `U`, `V` differing only at `ℓ'` and `0 ≤ φ ≤ 1`,
  `|∫φ dγ_ℓ(·|U) − ∫φ dγ_ℓ(·|V)| ≤ c(ℓ,ℓ') := (e^{4β m(ℓ,ℓ')} − 1)/2`. In particular
  `c(ℓ,ℓ') = 0` when `ℓ` and `ℓ'` share no plaquette.
* **Double counting** (`sum_card_sharedPlaqs_le`): `Σ_{ℓ' ≠ ℓ} m(ℓ,ℓ') ≤ 3 n_ℓ`.
* **Row sum** (`influence_row_sum_le`): `Σ_{ℓ' ≠ ℓ} c(ℓ,ℓ') ≤ 6 β n_ℓ e^{4β n_ℓ}`, from
  `e^x − 1 ≤ x e^x`; no geometric non-degeneracy assumption is used.
* **Counting** (`card_plaqsAt_le`): with invertible shifts, at most 6 plaquettes contain a link
  (any `L ≥ 1` on the torus `(ℤ/L)^4`).
* **Dobrushin condition on the torus** (`torus_influence_row_sum_le`, `torus_dobrushin_row_sum`):
  on `(ℤ/L)^4`, every `L ≥ 1`, `Σ_{ℓ' ≠ ℓ} c(ℓ,ℓ') ≤ 36 β e^{24β}`, which is `< 1` for
  `0 ≤ β ≤ 1/100` — **uniformly in `L`**.

Scope: the uniform (unweighted) Dobrushin uniqueness condition for the true single-link
conditional laws of the Wilson measure, with crude constants (the sharper
`9(e^{4β} − 1)` needs `m(ℓ,ℓ') ≤ 1`, i.e. `L ≥ 3`; not used here). Not done here: the coupling
argument turning the influence matrix into decay of correlations (G5-C5.4, with
`DobrushinInfluence.lean`), the weighted condition, the cylinder torus `L³ × N` (its shifts are
not yet given an inverse), anything about the continuum.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G5C5

open YangMillsMassGap.G5A YangMillsMassGap.G5B

section General

variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]

/-! ## Shared plaquettes and the energy comparison -/

/-- Plaquettes containing both `ℓ` and `ℓ'`. -/
def sharedPlaqs (ℓ ℓ' : Link Site) : Finset (Plaquette Site) :=
  (plaqsAt ℓ).filter fun p => ℓ' ∈ plaqLinkSet p

theorem card_sharedPlaqs_le (ℓ ℓ' : Link Site) :
    (sharedPlaqs ℓ ℓ').card ≤ (plaqsAt ℓ).card :=
  Finset.card_filter_le _ _

/-- Difference of one plaquette term between two configurations, both updated at `ℓ`. -/
def plaqDiff (ℓ : Link Site) (U V : GaugeConfig Site) (g : SU2) (p : Plaquette Site) : ℝ :=
  plaqTerm (Function.update U ℓ g) p - plaqTerm (Function.update V ℓ g) p

omit [Fintype Site] in
theorem abs_plaqDiff_le (ℓ : Link Site) (U V : GaugeConfig Site) (g : SU2)
    (p : Plaquette Site) : |plaqDiff ℓ U V g p| ≤ 2 := by
  unfold plaqDiff
  have h1 := plaqTerm_nonneg (Function.update U ℓ g) p
  have h2 := plaqTerm_le_two (Function.update U ℓ g) p
  have h3 := plaqTerm_nonneg (Function.update V ℓ g) p
  have h4 := plaqTerm_le_two (Function.update V ℓ g) p
  rw [abs_le]
  constructor <;> linarith

omit [Fintype Site] in
theorem plaqDiff_eq_zero {ℓ ℓ' : Link Site} {U V : GaugeConfig Site}
    (hUV : ∀ k, k ≠ ℓ' → U k = V k) (g : SU2) {p : Plaquette Site}
    (hp : ℓ' ∉ plaqLinkSet p) : plaqDiff ℓ U V g p = 0 := by
  unfold plaqDiff
  rw [sub_eq_zero]
  refine plaqTerm_congr fun k hk => ?_
  by_cases hkℓ : k = ℓ
  · rw [hkℓ, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hkℓ, Function.update_of_ne hkℓ]
    exact hUV k fun he => hp (he ▸ hk)

theorem localEnergy_sub_eq (β : ℝ) (ℓ : Link Site) (U V : GaugeConfig Site) (g : SU2) :
    localEnergy β ℓ U g - localEnergy β ℓ V g = β * ∑ p ∈ plaqsAt ℓ, plaqDiff ℓ U V g p := by
  simp only [localEnergy, plaqDiff, Finset.sum_sub_distrib, mul_sub]

/-- **Energy comparison**: if `U` and `V` agree off `ℓ'`, then
`|H_ℓ(g;U) − H_ℓ(g;V)| ≤ 2β m(ℓ,ℓ')`. -/
theorem abs_localEnergy_sub_le {β : ℝ} (hβ : 0 ≤ β) {ℓ ℓ' : Link Site}
    {U V : GaugeConfig Site} (hUV : ∀ k, k ≠ ℓ' → U k = V k) (g : SU2) :
    |localEnergy β ℓ U g - localEnergy β ℓ V g| ≤ 2 * β * (sharedPlaqs ℓ ℓ').card := by
  have hsum : ∑ p ∈ sharedPlaqs ℓ ℓ', plaqDiff ℓ U V g p = ∑ p ∈ plaqsAt ℓ, plaqDiff ℓ U V g p :=
    Finset.sum_filter_of_ne fun p _ hne =>
      Classical.byContradiction fun hmem => hne (plaqDiff_eq_zero hUV g hmem)
  rw [localEnergy_sub_eq, ← hsum, abs_mul, abs_of_nonneg hβ]
  calc β * |∑ p ∈ sharedPlaqs ℓ ℓ', plaqDiff ℓ U V g p|
      ≤ β * ∑ p ∈ sharedPlaqs ℓ ℓ', |plaqDiff ℓ U V g p| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ
    _ ≤ β * ∑ _p ∈ sharedPlaqs ℓ ℓ', (2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => abs_plaqDiff_le ℓ U V g p) hβ
    _ = 2 * β * (sharedPlaqs ℓ ℓ').card := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ## Comparison of the conditional densities -/

theorem exp_neg_mul_exp_neg_le {a b D : ℝ} (h : |a - b| ≤ D) :
    Real.exp (-D) * Real.exp (-b) ≤ Real.exp (-a) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h).2])

theorem Zloc_ge_of_localEnergy {β : ℝ} (hβ : 0 ≤ β) {ℓ : Link Site} {U V : GaugeConfig Site}
    {D : ℝ} (hH : ∀ g, |localEnergy β ℓ U g - localEnergy β ℓ V g| ≤ D) :
    Real.exp (-D) * Zloc β ℓ V ≤ Zloc β ℓ U := by
  rw [Zloc, Zloc, ← integral_const_mul]
  exact integral_mono ((integrable_expLocal hβ ℓ V).const_mul _) (integrable_expLocal hβ ℓ U)
    fun g => exp_neg_mul_exp_neg_le (hH g)

/-- **Density comparison**: `|H_ℓ(·;U) − H_ℓ(·;V)| ≤ D ⇒ ρ_ℓ(g|U) ≤ e^{2D} ρ_ℓ(g|V)`. -/
theorem condDensity_le_of_localEnergy {β : ℝ} (hβ : 0 ≤ β) {ℓ : Link Site}
    {U V : GaugeConfig Site} {D : ℝ}
    (hH : ∀ g, |localEnergy β ℓ U g - localEnergy β ℓ V g| ≤ D) (g : SU2) :
    condDensity β ℓ U g ≤ Real.exp (2 * D) * condDensity β ℓ V g := by
  have hZU := Zloc_pos hβ ℓ U
  have hZV := Zloc_pos hβ ℓ V
  have hZ := Zloc_ge_of_localEnergy hβ hH
  have he : Real.exp (-localEnergy β ℓ U g) ≤
      Real.exp D * Real.exp (-localEnergy β ℓ V g) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hH g)).1])
  have hDD : Real.exp (2 * D) * Real.exp (-D) = Real.exp D := by
    rw [← Real.exp_add]
    ring_nf
  have hx : Real.exp (-localEnergy β ℓ V g) / Zloc β ℓ V * Zloc β ℓ V =
      Real.exp (-localEnergy β ℓ V g) := div_mul_cancel₀ _ hZV.ne'
  rw [condDensity, condDensity, div_le_iff₀ hZU]
  calc Real.exp (-localEnergy β ℓ U g)
      ≤ Real.exp D * Real.exp (-localEnergy β ℓ V g) := he
    _ = Real.exp (2 * D) * Real.exp (-D) *
          (Real.exp (-localEnergy β ℓ V g) / Zloc β ℓ V * Zloc β ℓ V) := by rw [hx, hDD]
    _ = Real.exp (2 * D) * (Real.exp (-localEnergy β ℓ V g) / Zloc β ℓ V) *
          (Real.exp (-D) * Zloc β ℓ V) := by ring
    _ ≤ Real.exp (2 * D) * (Real.exp (-localEnergy β ℓ V g) / Zloc β ℓ V) * Zloc β ℓ U :=
        mul_le_mul_of_nonneg_left hZ
          (mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le hZV.le))

/-- Pointwise: `|ρ_ℓ(g|U) − ρ_ℓ(g|V)| ≤ (e^{2D} − 1) ρ_ℓ(g|V)`. -/
theorem abs_condDensity_sub_le {β : ℝ} (hβ : 0 ≤ β) {ℓ : Link Site} {U V : GaugeConfig Site}
    {D : ℝ} (hH : ∀ g, |localEnergy β ℓ U g - localEnergy β ℓ V g| ≤ D) (g : SU2) :
    |condDensity β ℓ U g - condDensity β ℓ V g| ≤
      (Real.exp (2 * D) - 1) * condDensity β ℓ V g := by
  have hH' : ∀ g, |localEnergy β ℓ V g - localEnergy β ℓ U g| ≤ D := fun g => by
    rw [abs_sub_comm]
    exact hH g
  have hup := condDensity_le_of_localEnergy hβ hH g
  have hlo := condDensity_le_of_localEnergy hβ hH' g
  have hE := Real.exp_pos (2 * D)
  have hV0 := condDensity_nonneg β ℓ V g
  have key : 0 ≤ Real.exp (2 * D) * (condDensity β ℓ U g +
      Real.exp (2 * D) * condDensity β ℓ V g - 2 * condDensity β ℓ V g) := by
    nlinarith [mul_nonneg (sq_nonneg (Real.exp (2 * D) - 1)) hV0]
  have key' := (mul_nonneg_iff_of_pos_left hE).1 key
  rw [abs_le]
  constructor <;> nlinarith

/-! ## Integrals against the conditional laws -/

theorem integral_condDensity {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) (U : GaugeConfig Site) :
    ∫ g, condDensity β ℓ U g ∂haarSU2 = 1 := by
  unfold condDensity
  rw [integral_div]
  exact div_self (Zloc_pos hβ ℓ U).ne'

theorem integrable_condDensity {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) (U : GaugeConfig Site) :
    Integrable (condDensity β ℓ U) haarSU2 :=
  (integrable_expLocal hβ ℓ U).div_const _

theorem integrable_condDensity_mul {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) (U : GaugeConfig Site)
    {φ : SU2 → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ g, |φ g| ≤ C) :
    Integrable (fun g => condDensity β ℓ U g * φ g) haarSU2 :=
  Integrable.of_bound ((measurable_condDensity β ℓ U).mul hφ).aestronglyMeasurable
    (Real.exp (2 * β * (plaqsAt ℓ).card) * C) (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (condDensity_nonneg β ℓ U g)]
      exact mul_le_mul (condDensity_bounds hβ ℓ U g).2 (hC g) (abs_nonneg _)
        (Real.exp_pos _).le)

/-- `∫ φ dγ_ℓ(·|U) = ∫ ρ_ℓ(g|U) φ(g) dHaar(g)`. -/
theorem integral_condLaw_eq (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) (φ : SU2 → ℝ) :
    ∫ g, φ g ∂condLaw β ℓ U = ∫ g, condDensity β ℓ U g * φ g ∂haarSU2 := by
  rw [integral_condLaw, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show Real.exp (-localEnergy β ℓ U g) * φ g / Zloc β ℓ U = condDensity β ℓ U g * φ g
  rw [condDensity]
  ring

/-- **Test-function comparison**: `|∫φ dγ_U − ∫φ dγ_V| ≤ C (e^{2D} − 1)` for `|φ| ≤ C`. -/
theorem abs_integral_condLaw_sub_le {β : ℝ} (hβ : 0 ≤ β) {ℓ : Link Site}
    {U V : GaugeConfig Site} {D : ℝ}
    (hH : ∀ g, |localEnergy β ℓ U g - localEnergy β ℓ V g| ≤ D)
    {φ : SU2 → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ g, |φ g| ≤ C) :
    |∫ g, φ g ∂condLaw β ℓ U - ∫ g, φ g ∂condLaw β ℓ V| ≤ C * (Real.exp (2 * D) - 1) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1)
  rw [integral_condLaw_eq, integral_condLaw_eq,
    ← integral_sub (integrable_condDensity_mul hβ ℓ U hφ hC)
      (integrable_condDensity_mul hβ ℓ V hφ hC)]
  have hpt : ∀ g, |condDensity β ℓ U g * φ g - condDensity β ℓ V g * φ g| ≤
      C * ((Real.exp (2 * D) - 1) * condDensity β ℓ V g) := fun g => by
    rw [← sub_mul, abs_mul]
    exact (mul_comm _ _).trans_le
      (mul_le_mul (hC g) (abs_condDensity_sub_le hβ hH g) (abs_nonneg _) hC0)
  calc _ ≤ ∫ g, |condDensity β ℓ U g * φ g - condDensity β ℓ V g * φ g| ∂haarSU2 :=
        abs_integral_le_integral_abs
    _ ≤ ∫ g, C * ((Real.exp (2 * D) - 1) * condDensity β ℓ V g) ∂haarSU2 :=
        integral_mono ((integrable_condDensity_mul hβ ℓ U hφ hC).sub
            (integrable_condDensity_mul hβ ℓ V hφ hC)).abs
          (((integrable_condDensity hβ ℓ V).const_mul _).const_mul _) hpt
    _ = C * (Real.exp (2 * D) - 1) := by
        rw [integral_const_mul, integral_const_mul, integral_condDensity hβ ℓ V, mul_one]

/-- **Total-variation comparison**: `|∫φ dγ_U − ∫φ dγ_V| ≤ (e^{2D} − 1)/2` for `0 ≤ φ ≤ 1`. -/
theorem abs_integral_condLaw_sub_le_half {β : ℝ} (hβ : 0 ≤ β) {ℓ : Link Site}
    {U V : GaugeConfig Site} {D : ℝ}
    (hH : ∀ g, |localEnergy β ℓ U g - localEnergy β ℓ V g| ≤ D)
    {φ : SU2 → ℝ} (hφ : Measurable φ) (hφ0 : ∀ g, 0 ≤ φ g) (hφ1 : ∀ g, φ g ≤ 1) :
    |∫ g, φ g ∂condLaw β ℓ U - ∫ g, φ g ∂condLaw β ℓ V| ≤ (Real.exp (2 * D) - 1) / 2 := by
  have h := abs_integral_condLaw_sub_le hβ hH (φ := fun g => φ g - 1 / 2)
    (hφ.sub measurable_const) (C := 1 / 2) fun g => by
      rw [abs_le]
      constructor <;> linarith [hφ0 g, hφ1 g]
  have hint : ∀ W : GaugeConfig Site, ∫ g, (φ g - 1 / 2) ∂condLaw β ℓ W =
      ∫ g, φ g ∂condLaw β ℓ W - 1 / 2 := fun W => by
    haveI := isProbabilityMeasure_condLaw hβ ℓ W
    have hφi : Integrable φ (condLaw β ℓ W) :=
      Integrable.of_bound hφ.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 g)]
        exact hφ1 g)
    rw [integral_sub hφi (integrable_const _)]
    simp
  rw [hint U, hint V, sub_sub_sub_cancel_right] at h
  linarith

/-- **Influence bound**: if `U` and `V` differ only at `ℓ'`, then for `0 ≤ φ ≤ 1`,
`|∫φ dγ_ℓ(·|U) − ∫φ dγ_ℓ(·|V)| ≤ (e^{4β m(ℓ,ℓ')} − 1)/2`. -/
theorem influence_bound {β : ℝ} (hβ : 0 ≤ β) {ℓ ℓ' : Link Site} {U V : GaugeConfig Site}
    (hUV : ∀ k, k ≠ ℓ' → U k = V k) {φ : SU2 → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ g, 0 ≤ φ g) (hφ1 : ∀ g, φ g ≤ 1) :
    |∫ g, φ g ∂condLaw β ℓ U - ∫ g, φ g ∂condLaw β ℓ V| ≤
      (Real.exp (4 * β * (sharedPlaqs ℓ ℓ').card) - 1) / 2 := by
  have h := abs_integral_condLaw_sub_le_half hβ (abs_localEnergy_sub_le hβ hUV) hφ hφ0 hφ1
  have h4 : 2 * (2 * β * ((sharedPlaqs ℓ ℓ').card : ℝ)) =
      4 * β * (sharedPlaqs ℓ ℓ').card := by ring
  rwa [h4] at h

/-! ## The row sum of the influence matrix -/

omit [Fintype Site] in
theorem card_plaqLinkSet_le (p : Plaquette Site) : (plaqLinkSet p).card ≤ 4 := by
  unfold plaqLinkSet
  exact Finset.card_le_four

/-- **Double counting**: `Σ_{ℓ' ≠ ℓ} m(ℓ,ℓ') ≤ 3 n_ℓ`. -/
theorem sum_card_sharedPlaqs_le (ℓ : Link Site) :
    ∑ ℓ' ∈ Finset.univ.erase ℓ, (sharedPlaqs ℓ ℓ').card ≤ 3 * (plaqsAt ℓ).card := by
  have h1 : ∀ ℓ' : Link Site, (sharedPlaqs ℓ ℓ').card =
      ∑ p ∈ plaqsAt ℓ, if ℓ' ∈ plaqLinkSet p then 1 else 0 :=
    fun ℓ' => Finset.card_filter _ _
  rw [Finset.sum_congr rfl fun ℓ' _ => h1 ℓ', Finset.sum_comm]
  calc ∑ p ∈ plaqsAt ℓ, ∑ ℓ' ∈ Finset.univ.erase ℓ, (if ℓ' ∈ plaqLinkSet p then 1 else 0)
      = ∑ p ∈ plaqsAt ℓ, ((Finset.univ.erase ℓ).filter fun ℓ' => ℓ' ∈ plaqLinkSet p).card :=
        Finset.sum_congr rfl fun p _ => (Finset.card_filter _ _).symm
    _ ≤ ∑ _p ∈ plaqsAt ℓ, 3 := Finset.sum_le_sum fun p hp => by
        have hsub : ((Finset.univ.erase ℓ).filter fun ℓ' => ℓ' ∈ plaqLinkSet p) ⊆
            (plaqLinkSet p).erase ℓ := by
          intro k hk
          rw [Finset.mem_filter, Finset.mem_erase] at hk
          exact Finset.mem_erase.2 ⟨hk.1.1, hk.2⟩
        have hmem : ℓ ∈ plaqLinkSet p := (Finset.mem_filter.1 hp).2
        calc _ ≤ ((plaqLinkSet p).erase ℓ).card := Finset.card_le_card hsub
          _ = (plaqLinkSet p).card - 1 := Finset.card_erase_of_mem hmem
          _ ≤ 4 - 1 := Nat.sub_le_sub_right (card_plaqLinkSet_le p) 1
    _ = 3 * (plaqsAt ℓ).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  nlinarith

/-- **Row sum of the influence matrix**:
`Σ_{ℓ' ≠ ℓ} (e^{4β m(ℓ,ℓ')} − 1)/2 ≤ 6 β n_ℓ e^{4β n_ℓ}`. -/
theorem influence_row_sum_le {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) :
    ∑ ℓ' ∈ Finset.univ.erase ℓ, (Real.exp (4 * β * (sharedPlaqs ℓ ℓ').card) - 1) / 2 ≤
      6 * β * (plaqsAt ℓ).card * Real.exp (4 * β * (plaqsAt ℓ).card) := by
  have hK : 0 ≤ 2 * β * Real.exp (4 * β * (plaqsAt ℓ).card) :=
    mul_nonneg (mul_nonneg zero_le_two hβ) (Real.exp_pos _).le
  have hterm : ∀ ℓ' : Link Site,
      (Real.exp (4 * β * (sharedPlaqs ℓ ℓ').card) - 1) / 2 ≤
        2 * β * Real.exp (4 * β * (plaqsAt ℓ).card) * (sharedPlaqs ℓ ℓ').card := fun ℓ' => by
    have hm : ((sharedPlaqs ℓ ℓ').card : ℝ) ≤ (plaqsAt ℓ).card := by
      exact_mod_cast card_sharedPlaqs_le ℓ ℓ'
    have hm0 : (0 : ℝ) ≤ (sharedPlaqs ℓ ℓ').card := Nat.cast_nonneg _
    have he : Real.exp (4 * β * (sharedPlaqs ℓ ℓ').card) ≤
        Real.exp (4 * β * (plaqsAt ℓ).card) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hm (by linarith))
    have h1 := exp_sub_one_le_mul_exp (4 * β * (sharedPlaqs ℓ ℓ').card)
    have h2 : 0 ≤ 4 * β * ((sharedPlaqs ℓ ℓ').card : ℝ) := mul_nonneg (by linarith) hm0
    have h3 := mul_le_mul_of_nonneg_left he h2
    nlinarith
  have hsum : ((∑ ℓ' ∈ Finset.univ.erase ℓ, (sharedPlaqs ℓ ℓ').card : ℕ) : ℝ) ≤
      ((3 * (plaqsAt ℓ).card : ℕ) : ℝ) := by
    exact_mod_cast sum_card_sharedPlaqs_le ℓ
  calc ∑ ℓ' ∈ Finset.univ.erase ℓ, (Real.exp (4 * β * (sharedPlaqs ℓ ℓ').card) - 1) / 2
      ≤ ∑ ℓ' ∈ Finset.univ.erase ℓ,
          2 * β * Real.exp (4 * β * (plaqsAt ℓ).card) * (sharedPlaqs ℓ ℓ').card :=
        Finset.sum_le_sum fun ℓ' _ => hterm ℓ'
    _ = 2 * β * Real.exp (4 * β * (plaqsAt ℓ).card) *
          ((∑ ℓ' ∈ Finset.univ.erase ℓ, (sharedPlaqs ℓ ℓ').card : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ 2 * β * Real.exp (4 * β * (plaqsAt ℓ).card) * ((3 * (plaqsAt ℓ).card : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum hK
    _ = 6 * β * (plaqsAt ℓ).card * Real.exp (4 * β * (plaqsAt ℓ).card) := by
        push_cast
        ring

end General

/-! ## Counting plaquettes at a link, with invertible shifts -/

section Count

variable {Site : Type*} [Lattice4DInv Site] [Fintype Site] [DecidableEq Site]

/-- Candidate plaquettes at the link `⟨y, α⟩`, indexed by the other direction and by whether the
plaquette is based at `y`. -/
def candPlaq (y : Site) (α : Fin 4) (q : Fin 4 × Bool) : Plaquette Site :=
  if h : α < q.1 then ⟨if q.2 then y else Lattice4DInv.unshift y q.1, α, q.1, h⟩
  else if h' : q.1 < α then ⟨if q.2 then y else Lattice4DInv.unshift y q.1, q.1, α, h'⟩
  else ⟨y, 0, 1, by decide⟩

/-- **At most six plaquettes contain a link**, for any lattice with invertible shifts. -/
theorem card_plaqsAt_le (ℓ : Link Site) : (plaqsAt ℓ).card ≤ 6 := by
  obtain ⟨y, α⟩ := ℓ
  have hsub : plaqsAt (⟨y, α⟩ : Link Site) ⊆
      ((Finset.univ.erase α) ×ˢ (Finset.univ : Finset Bool)).image (candPlaq y α) := by
    intro p hp
    simp only [plaqsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_image]
    obtain ⟨x, μ, ν, hμν⟩ := p
    simp only [plaqLinkSet, Finset.mem_insert, Finset.mem_singleton, Link.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨(ν, true), by simp [hμν.ne, hμν.ne'], ?_⟩
      simp [candPlaq, hμν]
    · refine ⟨(μ, false), by simp [hμν.ne, hμν.ne'], ?_⟩
      simp [candPlaq, hμν, not_lt.2 hμν.le, Lattice4DInv.unshift_shift]
    · refine ⟨(ν, false), by simp [hμν.ne, hμν.ne'], ?_⟩
      simp [candPlaq, hμν, Lattice4DInv.unshift_shift]
    · refine ⟨(μ, true), by simp [hμν.ne, hμν.ne'], ?_⟩
      simp [candPlaq, hμν, not_lt.2 hμν.le]
  calc (plaqsAt (⟨y, α⟩ : Link Site)).card
      ≤ (((Finset.univ.erase α) ×ˢ (Finset.univ : Finset Bool)).image (candPlaq y α)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.univ.erase α) ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_le
    _ = 6 := by simp [Finset.card_product, Finset.card_erase_of_mem]

end Count

/-! ## The Dobrushin condition on the torus, uniformly in `L` -/

/-- On `(ℤ/L)^4` (any `L ≥ 1`): `Σ_{ℓ' ≠ ℓ} c(ℓ,ℓ') ≤ 36 β e^{24β}`. -/
theorem torus_influence_row_sum_le {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    (ℓ : Link (Torus4D L)) :
    ∑ ℓ' ∈ Finset.univ.erase ℓ, (Real.exp (4 * β * (sharedPlaqs ℓ ℓ').card) - 1) / 2 ≤
      36 * β * Real.exp (24 * β) := by
  have hn : ((plaqsAt ℓ).card : ℝ) ≤ 6 := by exact_mod_cast card_plaqsAt_le ℓ
  have hn0 : (0 : ℝ) ≤ (plaqsAt ℓ).card := Nat.cast_nonneg _
  have he : Real.exp (4 * β * (plaqsAt ℓ).card) ≤ Real.exp (24 * β) :=
    Real.exp_le_exp.2 (by nlinarith [hn0])
  have h1 := influence_row_sum_le hβ ℓ
  have h2 : 6 * β * ((plaqsAt ℓ).card : ℝ) ≤ 36 * β := by nlinarith [hn0]
  have h3 := mul_le_mul h2 he (Real.exp_pos _).le (by linarith)
  linarith

/-- **Dobrushin's uniqueness condition, uniformly in the volume**: on `(ℤ/L)^4`, for every
`L ≥ 1` and `0 ≤ β ≤ 1/100`, the row sums of the influence matrix
`c(ℓ,ℓ') = (e^{4β m(ℓ,ℓ')} − 1)/2` are `≤ 36 β e^{24β} < 1`. -/
theorem torus_dobrushin_row_sum {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 100)
    (ℓ : Link (Torus4D L)) :
    ∑ ℓ' ∈ Finset.univ.erase ℓ, (Real.exp (4 * β * (sharedPlaqs ℓ ℓ').card) - 1) / 2 < 1 := by
  have h1 := torus_influence_row_sum_le hβ ℓ
  have he : Real.exp (24 * β) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  have h2 := Real.exp_one_lt_d9
  have h3 : 36 * β * Real.exp (24 * β) ≤ 36 * β * Real.exp 1 :=
    mul_le_mul_of_nonneg_left he (by linarith)
  have h4 : β * Real.exp 1 ≤ 1 / 100 * Real.exp 1 :=
    mul_le_mul_of_nonneg_right hβ1 (Real.exp_pos 1).le
  nlinarith

end YangMillsMassGap.G5C5
