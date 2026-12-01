import YangMillsMassGap.G5B_Wilson

/-!
# G5-C5.1/C5.2: the single-link conditional law of the Wilson measure, and the finite DLR identity

Setting: a finite lattice `Site` with commuting shifts (e.g. `(ZMod L)^4` or the torus `L³ × N`
of G5-C4), the product Haar measure `haarConfig` and the finite-volume SU(2) Wilson measure
`ymMeasure β = Z_β⁻¹ e^{−S_β} haarConfig` of G5-B4, with the action
`S_β(U) = β Σ_p (1 − ½ Re tr U_p)`. Fix a link `ℓ`.

* `plaqLinkSet p` is the set of the four links of the plaquette `p`; `plaqsAt ℓ` the plaquettes
  containing `ℓ`. If `ℓ ∉ plaqLinkSet p`, the holonomy of `p` does not see the value on `ℓ`
  (`holonomy_update_of_not_mem`); the holonomy only sees the links of `p` (`holonomy_congr`).
* **Splitting of the action** (`wilsonAction_update`): for every configuration `U` and `g ∈ SU(2)`,
  `S_β(U with ℓ ↦ g) = H_ℓ(g; U) + R_ℓ(U)`, where
  `H_ℓ(g; U) = β Σ_{p ∋ ℓ} (1 − ½ Re tr U_p)` evaluated at the updated configuration
  (`localEnergy`) and `R_ℓ(U) = β Σ_{p ∌ ℓ} (1 − ½ Re tr U_p)` (`restAction`) does **not** depend on
  `U_ℓ` (`restAction_update`). `H_ℓ(g; U)` depends on `U` only through the links of the
  plaquettes at `ℓ` other than `ℓ` (`localEnergy_update`, `localEnergy_congr`).
* Bounds: `0 ≤ H_ℓ ≤ 2β n_ℓ` with `n_ℓ = #plaqsAt ℓ`; the local partition function
  `Z_ℓ(U) = ∫ e^{−H_ℓ(g;U)} dg` satisfies `e^{−2β n_ℓ} ≤ Z_ℓ ≤ 1` (`Zloc_bounds`); the density of the
  conditional law satisfies `e^{−2β n_ℓ} ≤ e^{−H_ℓ}/Z_ℓ ≤ e^{2β n_ℓ}` (`condDensity_bounds`).
* **Resampling one coordinate** (`haarConfig_resample`, `integral_resample`): under the product
  Haar measure, `(U, g) ↦ (U with ℓ ↦ g)` pushes `haarConfig ⊗ haarSU2` to `haarConfig`.
* **Conditional law** `condLaw β ℓ U = (e^{−H_ℓ(·;U)}/Z_ℓ(U)) · haarSU2`, a probability measure on
  SU(2) (`isProbabilityMeasure_condLaw`); `linkExp β ℓ F U = ∫ F(U with ℓ ↦ g) d condLaw(g)`
  (`linkExp_eq_integral_condLaw`).
* **Finite-volume DLR identity** (`dlr`), *derived* from the Wilson measure, not assumed: for every
  bounded measurable `F`, `E_β[linkExp F] = E_β[F]`; and, more precisely, `linkExp F` is the
  conditional expectation of `F` given the links other than `ℓ` (`dlr_mul`): for every bounded
  measurable `Φ` not depending on `U_ℓ`, `E_β[linkExp F · Φ] = E_β[F · Φ]`.

The proof of the DLR identity: resample `ℓ` under the product Haar measure, split
`e^{−S_β} = e^{−H_ℓ} e^{−R_ℓ}` and observe that both `E_β[F]` and `E_β[linkExp F]` equal
`Z_β⁻¹ ∫ e^{−R_ℓ(U)} ∫ e^{−H_ℓ(g;U)} F(U with ℓ ↦ g) dg dU`.

Scope: one finite lattice, one `β`, one link. This is the finite-volume specification; it says
nothing about infinite-volume Gibbs measures, influences, or the Dobrushin condition (G5-C5.3+).
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G5C5

open YangMillsMassGap.G5A YangMillsMassGap.G5B

section Combinatorics

variable {Site : Type*} [Lattice4D Site] [DecidableEq Site]

/-- The four links of a plaquette. -/
def plaqLinkSet (p : Plaquette Site) : Finset (Link Site) :=
  {⟨p.site, p.dir1⟩, ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩,
    ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩, ⟨p.site, p.dir2⟩}

/-- The holonomy of a plaquette only depends on the values on its four links. -/
theorem holonomy_congr {p : Plaquette Site} {U V : GaugeConfig Site}
    (h : ∀ ℓ ∈ plaqLinkSet p, U ℓ = V ℓ) : plaquetteHolonomy U p = plaquetteHolonomy V p := by
  simp only [plaquetteHolonomy]
  rw [h ⟨p.site, p.dir1⟩ (by simp [plaqLinkSet]),
    h ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ (by simp [plaqLinkSet]),
    h ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ (by simp [plaqLinkSet]),
    h ⟨p.site, p.dir2⟩ (by simp [plaqLinkSet])]

/-- If `ℓ` is not a link of `p`, changing the value on `ℓ` does not change the holonomy of `p`. -/
theorem holonomy_update_of_not_mem {ℓ : Link Site} {p : Plaquette Site}
    (h : ℓ ∉ plaqLinkSet p) (U : GaugeConfig Site) (g : SU2) :
    plaquetteHolonomy (Function.update U ℓ g) p = plaquetteHolonomy U p :=
  holonomy_congr fun ℓ' hℓ' => by
    have hne : ℓ' ≠ ℓ := fun he => h (he ▸ hℓ')
    exact Function.update_of_ne hne g U

theorem plaqTerm_update_of_not_mem {ℓ : Link Site} {p : Plaquette Site}
    (h : ℓ ∉ plaqLinkSet p) (U : GaugeConfig Site) (g : SU2) :
    plaqTerm (Function.update U ℓ g) p = plaqTerm U p := by
  unfold plaqTerm
  rw [holonomy_update_of_not_mem h]

theorem plaqTerm_congr {p : Plaquette Site} {U V : GaugeConfig Site}
    (h : ∀ ℓ ∈ plaqLinkSet p, U ℓ = V ℓ) : plaqTerm U p = plaqTerm V p := by
  unfold plaqTerm
  rw [holonomy_congr h]

end Combinatorics

variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]

/-! ## Splitting the Wilson action at a link -/

/-- The plaquettes containing the link `ℓ`. -/
def plaqsAt (ℓ : Link Site) : Finset (Plaquette Site) :=
  Finset.univ.filter fun p => ℓ ∈ plaqLinkSet p

/-- **Local energy** `H_ℓ(g; U) = β Σ_{p ∋ ℓ} (1 − ½ Re tr U_p)`, at the configuration
`U` with the value `g` on `ℓ`. -/
def localEnergy (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) (g : SU2) : ℝ :=
  β * ∑ p ∈ plaqsAt ℓ, plaqTerm (Function.update U ℓ g) p

/-- The rest of the action, `R_ℓ(U) = β Σ_{p ∌ ℓ} (1 − ½ Re tr U_p)`. -/
def restAction (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (fun p => ℓ ∉ plaqLinkSet p), plaqTerm U p

/-- `H_ℓ(g; U)` does not depend on `U_ℓ`. -/
theorem localEnergy_update (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) (g' g : SU2) :
    localEnergy β ℓ (Function.update U ℓ g') g = localEnergy β ℓ U g := by
  simp only [localEnergy, Function.update_idem]

/-- `R_ℓ(U)` does not depend on `U_ℓ`. -/
theorem restAction_update (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) (g : SU2) :
    restAction β ℓ (Function.update U ℓ g) = restAction β ℓ U := by
  unfold restAction
  exact congrArg (β * ·)
    (Finset.sum_congr rfl fun p hp => plaqTerm_update_of_not_mem (Finset.mem_filter.1 hp).2 U g)

/-- **Locality of `H_ℓ`**: it only depends on the links, other than `ℓ`, of the plaquettes
containing `ℓ`. -/
theorem localEnergy_congr (β : ℝ) (ℓ : Link Site) {U V : GaugeConfig Site}
    (h : ∀ p ∈ plaqsAt ℓ, ∀ ℓ' ∈ plaqLinkSet p, ℓ' ≠ ℓ → U ℓ' = V ℓ') (g : SU2) :
    localEnergy β ℓ U g = localEnergy β ℓ V g := by
  unfold localEnergy
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => plaqTerm_congr fun ℓ' hℓ' => ?_)
  by_cases he : ℓ' = ℓ
  · rw [he, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne he, Function.update_of_ne he]
    exact h p hp ℓ' hℓ' he

theorem wilsonAction_eq_local_add_rest (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) :
    wilsonAction β U = localEnergy β ℓ U (U ℓ) + restAction β ℓ U := by
  unfold wilsonAction localEnergy restAction plaqsAt
  rw [Function.update_eq_self, ← mul_add,
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => ℓ ∈ plaqLinkSet p)]

/-- **Splitting of the action**: `S_β(U with ℓ ↦ g) = H_ℓ(g; U) + R_ℓ(U)`. -/
theorem wilsonAction_update (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) (g : SU2) :
    wilsonAction β (Function.update U ℓ g) = localEnergy β ℓ U g + restAction β ℓ U := by
  rw [wilsonAction_eq_local_add_rest β ℓ, Function.update_self, localEnergy_update,
    restAction_update]

theorem boltz_update (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) (g : SU2) :
    boltz β (Function.update U ℓ g) =
      Real.exp (-localEnergy β ℓ U g) * Real.exp (-restAction β ℓ U) := by
  rw [boltz, wilsonAction_update, neg_add, Real.exp_add]

theorem localEnergy_nonneg {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) (U : GaugeConfig Site)
    (g : SU2) : 0 ≤ localEnergy β ℓ U g :=
  mul_nonneg hβ (Finset.sum_nonneg fun p _ => plaqTerm_nonneg _ p)

theorem localEnergy_le {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) (U : GaugeConfig Site) (g : SU2) :
    localEnergy β ℓ U g ≤ 2 * β * (plaqsAt ℓ).card := by
  have hs : ∑ p ∈ plaqsAt ℓ, plaqTerm (Function.update U ℓ g) p ≤ ∑ _p ∈ plaqsAt ℓ, (2 : ℝ) :=
    Finset.sum_le_sum fun p _ => plaqTerm_le_two _ p
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  unfold localEnergy
  calc β * ∑ p ∈ plaqsAt ℓ, plaqTerm (Function.update U ℓ g) p
      ≤ β * ((plaqsAt ℓ).card * 2) := mul_le_mul_of_nonneg_left hs hβ
    _ = 2 * β * (plaqsAt ℓ).card := by ring

theorem exp_neg_localEnergy_le_one {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) (U : GaugeConfig Site)
    (g : SU2) : Real.exp (-localEnergy β ℓ U g) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (localEnergy_nonneg hβ ℓ U g))

/-! ## Measurability -/

omit [Lattice4D Site] [Fintype Site] in
theorem measurable_update_link (ℓ : Link Site) :
    Measurable fun q : GaugeConfig Site × SU2 => Function.update q.1 ℓ q.2 :=
  measurable_update'

theorem measurable_localEnergy (β : ℝ) (ℓ : Link Site) :
    Measurable fun q : GaugeConfig Site × SU2 => localEnergy β ℓ q.1 q.2 := by
  unfold localEnergy
  exact Measurable.const_mul (Finset.measurable_sum (plaqsAt ℓ) fun p _ =>
    (continuous_plaqTerm p).measurable.comp (measurable_update_link ℓ)) β

theorem measurable_localEnergy_left (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) :
    Measurable (localEnergy β ℓ U) := by
  have hU : localEnergy β ℓ U =
      fun g => β * ∑ p ∈ plaqsAt ℓ, plaqTerm (Function.update U ℓ g) p := rfl
  rw [hU]
  exact Measurable.const_mul (Finset.measurable_sum (plaqsAt ℓ) fun p _ =>
    (continuous_plaqTerm p).measurable.comp (measurable_update U)) β

theorem measurable_linkIntegrand (β : ℝ) (ℓ : Link Site) {F : GaugeConfig Site → ℝ}
    (hF : Measurable F) :
    Measurable fun q : GaugeConfig Site × SU2 =>
      Real.exp (-localEnergy β ℓ q.1 q.2) * F (Function.update q.1 ℓ q.2) :=
  (Real.measurable_exp.comp (measurable_localEnergy β ℓ).neg).mul
    (hF.comp (measurable_update_link ℓ))

theorem abs_linkIntegrand_le {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) {F : GaugeConfig Site → ℝ}
    {C : ℝ} (hC : ∀ V, |F V| ≤ C) (U : GaugeConfig Site) (g : SU2) :
    |Real.exp (-localEnergy β ℓ U g) * F (Function.update U ℓ g)| ≤ C := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h2 := hC (Function.update U ℓ g)
  calc Real.exp (-localEnergy β ℓ U g) * |F (Function.update U ℓ g)| ≤ 1 * C :=
        mul_le_mul (exp_neg_localEnergy_le_one hβ ℓ U g) h2 (abs_nonneg _) zero_le_one
    _ = C := one_mul C

theorem abs_linkIntegrand_le_mul {β : ℝ} (ℓ : Link Site) {F : GaugeConfig Site → ℝ}
    {C : ℝ} (hC : ∀ V, |F V| ≤ C) (U : GaugeConfig Site) (g : SU2) :
    |Real.exp (-localEnergy β ℓ U g) * F (Function.update U ℓ g)| ≤
      C * Real.exp (-localEnergy β ℓ U g) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le

theorem integrable_linkIntegrand {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site)
    {F : GaugeConfig Site → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ V, |F V| ≤ C)
    (U : GaugeConfig Site) :
    Integrable (fun g => Real.exp (-localEnergy β ℓ U g) * F (Function.update U ℓ g)) haarSU2 :=
  Integrable.of_bound
    ((measurable_linkIntegrand β ℓ hF).comp (measurable_prodMk_left (x := U))).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs]
      exact abs_linkIntegrand_le hβ ℓ hC U g)

theorem integrable_expLocal {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) (U : GaugeConfig Site) :
    Integrable (fun g => Real.exp (-localEnergy β ℓ U g)) haarSU2 :=
  Integrable.of_bound
    (Real.measurable_exp.comp (measurable_localEnergy_left β ℓ U).neg).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_neg_localEnergy_le_one hβ ℓ U g)

/-! ## Local partition function and conditional expectation -/

/-- `∫ e^{−H_ℓ(g;U)} F(U with ℓ ↦ g) dg`. -/
def linkNum (β : ℝ) (ℓ : Link Site) (F : GaugeConfig Site → ℝ) (U : GaugeConfig Site) : ℝ :=
  ∫ g, Real.exp (-localEnergy β ℓ U g) * F (Function.update U ℓ g) ∂haarSU2

/-- **Local partition function** `Z_ℓ(U) = ∫ e^{−H_ℓ(g;U)} dg`. -/
def Zloc (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) : ℝ :=
  ∫ g, Real.exp (-localEnergy β ℓ U g) ∂haarSU2

/-- **Single-link conditional expectation** `Z_ℓ(U)⁻¹ ∫ e^{−H_ℓ(g;U)} F(U with ℓ ↦ g) dg`. -/
def linkExp (β : ℝ) (ℓ : Link Site) (F : GaugeConfig Site → ℝ) (U : GaugeConfig Site) : ℝ :=
  linkNum β ℓ F U / Zloc β ℓ U

theorem Zloc_eq_linkNum_one (β : ℝ) (ℓ : Link Site) :
    Zloc β ℓ = linkNum (Site := Site) β ℓ (fun _ => 1) := by
  funext U
  simp only [Zloc, linkNum, mul_one]

theorem Zloc_nonneg (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) : 0 ≤ Zloc β ℓ U :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- **`e^{−2β n_ℓ} ≤ Z_ℓ(U) ≤ 1`**. -/
theorem Zloc_bounds {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) (U : GaugeConfig Site) :
    Real.exp (-(2 * β * (plaqsAt ℓ).card)) ≤ Zloc β ℓ U ∧ Zloc β ℓ U ≤ 1 := by
  have hint := integrable_expLocal hβ ℓ U
  constructor
  · calc Real.exp (-(2 * β * (plaqsAt ℓ).card))
        = ∫ _g, Real.exp (-(2 * β * (plaqsAt ℓ).card)) ∂haarSU2 := by simp
      _ ≤ Zloc β ℓ U :=
        integral_mono (integrable_const _) hint fun g =>
          Real.exp_le_exp.2 (neg_le_neg (localEnergy_le hβ ℓ U g))
  · calc Zloc β ℓ U ≤ ∫ _g, (1 : ℝ) ∂haarSU2 :=
          integral_mono hint (integrable_const _) fun g => exp_neg_localEnergy_le_one hβ ℓ U g
      _ = 1 := by simp

theorem Zloc_pos {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) (U : GaugeConfig Site) :
    0 < Zloc β ℓ U :=
  (Real.exp_pos _).trans_le (Zloc_bounds hβ ℓ U).1

theorem linkNum_update (β : ℝ) (ℓ : Link Site) (F : GaugeConfig Site → ℝ)
    (U : GaugeConfig Site) (g : SU2) :
    linkNum β ℓ F (Function.update U ℓ g) = linkNum β ℓ F U := by
  simp only [linkNum, localEnergy_update, Function.update_idem]

theorem Zloc_update (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) (g : SU2) :
    Zloc β ℓ (Function.update U ℓ g) = Zloc β ℓ U := by
  simp only [Zloc, localEnergy_update]

/-- The conditional expectation does not depend on `U_ℓ`. -/
theorem linkExp_update (β : ℝ) (ℓ : Link Site) (F : GaugeConfig Site → ℝ)
    (U : GaugeConfig Site) (g : SU2) :
    linkExp β ℓ F (Function.update U ℓ g) = linkExp β ℓ F U := by
  rw [linkExp, linkExp, linkNum_update, Zloc_update]

theorem measurable_linkNum (β : ℝ) (ℓ : Link Site) {F : GaugeConfig Site → ℝ}
    (hF : Measurable F) : Measurable (linkNum β ℓ F) := by
  have h := (measurable_linkIntegrand β ℓ hF).stronglyMeasurable.integral_prod_right'
    (ν := haarSU2)
  exact h.measurable

theorem measurable_Zloc (β : ℝ) (ℓ : Link Site) : Measurable (Zloc (Site := Site) β ℓ) := by
  rw [Zloc_eq_linkNum_one]
  exact measurable_linkNum β ℓ measurable_const

theorem measurable_linkExp (β : ℝ) (ℓ : Link Site) {F : GaugeConfig Site → ℝ}
    (hF : Measurable F) : Measurable (linkExp β ℓ F) :=
  (measurable_linkNum β ℓ hF).div (measurable_Zloc β ℓ)

theorem abs_linkNum_le {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) {F : GaugeConfig Site → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ V, |F V| ≤ C) (U : GaugeConfig Site) :
    |linkNum β ℓ F U| ≤ C * Zloc β ℓ U := by
  calc |linkNum β ℓ F U|
      ≤ ∫ g, |Real.exp (-localEnergy β ℓ U g) * F (Function.update U ℓ g)| ∂haarSU2 :=
        abs_integral_le_integral_abs
    _ ≤ ∫ g, C * Real.exp (-localEnergy β ℓ U g) ∂haarSU2 :=
        integral_mono (integrable_linkIntegrand hβ ℓ hF hC U).abs
          ((integrable_expLocal hβ ℓ U).const_mul C) fun g => abs_linkIntegrand_le_mul ℓ hC U g
    _ = C * Zloc β ℓ U := integral_const_mul C _

theorem abs_linkExp_le {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) {F : GaugeConfig Site → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ V, |F V| ≤ C) (U : GaugeConfig Site) :
    |linkExp β ℓ F U| ≤ C := by
  have hZ := Zloc_pos hβ ℓ U
  rw [linkExp, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  exact abs_linkNum_le hβ ℓ hF hC U

/-- Integrating the conditional expectation against the local weight gives back the numerator. -/
theorem linkNum_linkExp {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) (F : GaugeConfig Site → ℝ)
    (U : GaugeConfig Site) : linkNum β ℓ (linkExp β ℓ F) U = linkNum β ℓ F U := by
  have hZ := (Zloc_pos hβ ℓ U).ne'
  calc linkNum β ℓ (linkExp β ℓ F) U
      = ∫ g, Real.exp (-localEnergy β ℓ U g) * linkExp β ℓ F U ∂haarSU2 := by
        unfold linkNum
        simp only [linkExp_update]
    _ = Zloc β ℓ U * linkExp β ℓ F U := integral_mul_const _ _
    _ = linkNum β ℓ F U := by rw [linkExp, mul_comm, div_mul_cancel₀ _ hZ]

/-! ## Resampling one link under the product Haar measure -/

omit [Lattice4D Site] in
/-- **Resampling**: `(U, g) ↦ (U with ℓ ↦ g)` pushes `haarConfig ⊗ haarSU2` to `haarConfig`. -/
theorem haarConfig_resample (ℓ : Link Site) :
    ((haarConfig (Site := Site)).prod haarSU2).map
      (fun q : GaugeConfig Site × SU2 => Function.update q.1 ℓ q.2) = haarConfig := by
  symm
  show Measure.pi (fun _ : Link Site => haarSU2) = _
  refine Measure.pi_eq fun s hs => ?_
  have hpre : (fun q : GaugeConfig Site × SU2 => Function.update q.1 ℓ q.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.update s ℓ Set.univ) ×ˢ s ℓ := by
    ext ⟨U, g⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h ℓ⟩
      by_cases hi : i = ℓ
      · subst hi
        simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = ℓ
      · subst hi
        simpa using h2
      · simpa [Function.update_of_ne hi] using h1 i
  have h1 : ∏ i, haarSU2 (Function.update s ℓ Set.univ i) =
      ∏ i ∈ Finset.univ \ {ℓ}, haarSU2 (s i) := by
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ ℓ),
      Function.update_self, measure_univ, one_mul]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ ℓ := by simpa using hi
    rw [Function.update_of_ne hne]
  rw [Measure.map_apply (measurable_update_link ℓ) (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod,
    haarConfig, Measure.pi_pi, h1,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ ℓ) (fun i => haarSU2 (s i)),
    mul_comm]

omit [Lattice4D Site] in
/-- **Resampling, integral form**: `∫ f = ∫∫ f(U with ℓ ↦ g) dg dU` under the product Haar
measure. -/
theorem integral_resample (ℓ : Link Site) {f : GaugeConfig Site → ℝ}
    (hf : Integrable f haarConfig) :
    ∫ U, f U ∂haarConfig = ∫ U, ∫ g, f (Function.update U ℓ g) ∂haarSU2 ∂haarConfig := by
  have hm := measurable_update_link (Site := Site) ℓ
  have hf' : Integrable f (((haarConfig (Site := Site)).prod haarSU2).map
      fun q : GaugeConfig Site × SU2 => Function.update q.1 ℓ q.2) := by
    rw [haarConfig_resample]
    exact hf
  calc ∫ U, f U ∂haarConfig
      = ∫ U, f U ∂(((haarConfig (Site := Site)).prod haarSU2).map
          fun q : GaugeConfig Site × SU2 => Function.update q.1 ℓ q.2) := by
        rw [haarConfig_resample]
    _ = ∫ q, f (Function.update q.1 ℓ q.2) ∂((haarConfig (Site := Site)).prod haarSU2) :=
        integral_map hm.aemeasurable hf'.aestronglyMeasurable
    _ = ∫ U, ∫ g, f (Function.update U ℓ g) ∂haarSU2 ∂haarConfig :=
        integral_prod _ ((integrable_map_measure hf'.aestronglyMeasurable hm.aemeasurable).1 hf')

/-! ## The finite-volume DLR identity -/

/-- Both sides of the DLR identity reduce to `∫ e^{−R_ℓ(U)} ∫ e^{−H_ℓ(g;U)} Φ(U with ℓ ↦ g)`. -/
theorem integral_mul_boltz_eq {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) {Φ : GaugeConfig Site → ℝ}
    (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ V, |Φ V| ≤ C) :
    ∫ U, Φ U * boltz β U ∂haarConfig =
      ∫ U, Real.exp (-restAction β ℓ U) * linkNum β ℓ Φ U ∂haarConfig := by
  have hint : Integrable (fun U => Φ U * boltz β U) (haarConfig (Site := Site)) :=
    Integrable.of_bound (hΦ.mul (continuous_boltz β).measurable).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun U => by
        have hb : 0 ≤ boltz β U := (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb]
        calc |Φ U| * boltz β U ≤ C * 1 :=
              mul_le_mul (hC U) (boltz_le_one hβ U) hb ((abs_nonneg _).trans (hC U))
          _ = C := mul_one C)
  rw [integral_resample ℓ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show ∫ g, Φ (Function.update U ℓ g) * boltz β (Function.update U ℓ g) ∂haarSU2 =
    Real.exp (-restAction β ℓ U) * linkNum β ℓ Φ U
  rw [linkNum, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [boltz_update]
  ring

/-- **DLR identity against the Boltzmann weight**. -/
theorem dlr_boltz {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) {F : GaugeConfig Site → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ V, |F V| ≤ C) :
    ∫ U, linkExp β ℓ F U * boltz β U ∂haarConfig = ∫ U, F U * boltz β U ∂haarConfig := by
  rw [integral_mul_boltz_eq hβ ℓ (measurable_linkExp β ℓ hF) (abs_linkExp_le hβ ℓ hF hC),
    integral_mul_boltz_eq hβ ℓ hF hC]
  simp_rw [linkNum_linkExp hβ ℓ F]

omit [DecidableEq Site] in
/-- Expectations under the Wilson measure, for a general finite lattice. -/
theorem integral_ymMeasure_eq {β : ℝ} (hβ : 0 ≤ β) (F : GaugeConfig Site → ℝ) :
    ∫ U, F U ∂(ymMeasure (Site := Site) β) =
      (partition (Site := Site) β)⁻¹ * ∫ U, F U * boltz β U ∂haarConfig := by
  have hw : Measurable fun U : GaugeConfig Site => ENNReal.ofReal (boltz β U) :=
    ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable
  rw [ymMeasure, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hw
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (partition_pos (Site := Site) hβ).le, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have hb : 0 ≤ boltz β U := (Real.exp_pos _).le
  show (ENNReal.ofReal (boltz β U)).toReal • F U = F U * boltz β U
  rw [ENNReal.toReal_ofReal hb, smul_eq_mul, mul_comm]

/-- **Finite-volume DLR identity**: `E_β[linkExp_ℓ F] = E_β[F]`. -/
theorem dlr {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) {F : GaugeConfig Site → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ V, |F V| ≤ C) :
    ∫ U, linkExp β ℓ F U ∂(ymMeasure (Site := Site) β) =
      ∫ U, F U ∂(ymMeasure (Site := Site) β) := by
  rw [integral_ymMeasure_eq hβ, integral_ymMeasure_eq hβ, dlr_boltz hβ ℓ hF hC]

theorem linkExp_mul_of_invariant (β : ℝ) (ℓ : Link Site) (F : GaugeConfig Site → ℝ)
    {Φ : GaugeConfig Site → ℝ} (hΦ : ∀ U g, Φ (Function.update U ℓ g) = Φ U)
    (U : GaugeConfig Site) :
    linkExp β ℓ (fun V => F V * Φ V) U = linkExp β ℓ F U * Φ U := by
  have hN : linkNum β ℓ (fun V => F V * Φ V) U = linkNum β ℓ F U * Φ U := by
    unfold linkNum
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [hΦ]
    ring
  rw [linkExp, linkExp, hN, mul_div_right_comm]

/-- **`linkExp_ℓ F` is the conditional expectation of `F` given the links other than `ℓ`**:
for every bounded measurable `Φ` not depending on `U_ℓ`, `E_β[linkExp_ℓ F · Φ] = E_β[F · Φ]`. -/
theorem dlr_mul {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) {F Φ : GaugeConfig Site → ℝ}
    (hF : Measurable F) (hΦm : Measurable Φ) {C D : ℝ} (hC : ∀ V, |F V| ≤ C)
    (hD : ∀ V, |Φ V| ≤ D) (hΦ : ∀ U g, Φ (Function.update U ℓ g) = Φ U) :
    ∫ U, linkExp β ℓ F U * Φ U ∂(ymMeasure (Site := Site) β) =
      ∫ U, F U * Φ U ∂(ymMeasure (Site := Site) β) := by
  have h := dlr hβ ℓ (F := fun V => F V * Φ V) (hF.mul hΦm) (C := C * D) fun V => by
    rw [abs_mul]
    exact mul_le_mul (hC V) (hD V) (abs_nonneg _) ((abs_nonneg _).trans (hC V))
  simp_rw [linkExp_mul_of_invariant β ℓ F hΦ] at h
  exact h

/-! ## The conditional law as a probability measure on SU(2) -/

/-- Density of the single-link conditional law, `e^{−H_ℓ(g;U)} / Z_ℓ(U)`. -/
def condDensity (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) (g : SU2) : ℝ :=
  Real.exp (-localEnergy β ℓ U g) / Zloc β ℓ U

/-- **Single-link conditional law** `γ_ℓ(dg | U) = e^{−H_ℓ(g;U)} / Z_ℓ(U) · dHaar(g)`. -/
def condLaw (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) : Measure SU2 :=
  haarSU2.withDensity fun g => ENNReal.ofReal (condDensity β ℓ U g)

theorem condDensity_nonneg (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) (g : SU2) :
    0 ≤ condDensity β ℓ U g :=
  div_nonneg (Real.exp_pos _).le (Zloc_nonneg β ℓ U)

theorem measurable_condDensity (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) :
    Measurable (condDensity β ℓ U) :=
  (Real.measurable_exp.comp (measurable_localEnergy_left β ℓ U).neg).div_const _

/-- **Density bounds**: `e^{−2β n_ℓ} ≤ e^{−H_ℓ(g;U)} / Z_ℓ(U) ≤ e^{2β n_ℓ}`. -/
theorem condDensity_bounds {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) (U : GaugeConfig Site)
    (g : SU2) :
    Real.exp (-(2 * β * (plaqsAt ℓ).card)) ≤ condDensity β ℓ U g ∧
      condDensity β ℓ U g ≤ Real.exp (2 * β * (plaqsAt ℓ).card) := by
  obtain ⟨hZl, hZu⟩ := Zloc_bounds hβ ℓ U
  have hZ := Zloc_pos hβ ℓ U
  have he1 : Real.exp (-(2 * β * (plaqsAt ℓ).card)) ≤ Real.exp (-localEnergy β ℓ U g) :=
    Real.exp_le_exp.2 (neg_le_neg (localEnergy_le hβ ℓ U g))
  constructor
  · rw [condDensity, le_div_iff₀ hZ]
    calc Real.exp (-(2 * β * (plaqsAt ℓ).card)) * Zloc β ℓ U
        ≤ Real.exp (-(2 * β * (plaqsAt ℓ).card)) :=
          mul_le_of_le_one_right (Real.exp_pos _).le hZu
      _ ≤ Real.exp (-localEnergy β ℓ U g) := he1
  · rw [condDensity, div_le_iff₀ hZ]
    calc Real.exp (-localEnergy β ℓ U g) ≤ 1 := exp_neg_localEnergy_le_one hβ ℓ U g
      _ = Real.exp (2 * β * (plaqsAt ℓ).card) * Real.exp (-(2 * β * (plaqsAt ℓ).card)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp (2 * β * (plaqsAt ℓ).card) * Zloc β ℓ U :=
        mul_le_mul_of_nonneg_left hZl (Real.exp_pos _).le

theorem integral_condLaw (β : ℝ) (ℓ : Link Site) (U : GaugeConfig Site) (φ : SU2 → ℝ) :
    ∫ g, φ g ∂condLaw β ℓ U =
      (∫ g, Real.exp (-localEnergy β ℓ U g) * φ g ∂haarSU2) / Zloc β ℓ U := by
  have hw : Measurable fun g => ENNReal.ofReal (condDensity β ℓ U g) :=
    ENNReal.measurable_ofReal.comp (measurable_condDensity β ℓ U)
  rw [condLaw, integral_withDensity_eq_integral_toReal_smul hw
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show (ENNReal.ofReal (condDensity β ℓ U g)).toReal • φ g =
    Real.exp (-localEnergy β ℓ U g) * φ g / Zloc β ℓ U
  rw [ENNReal.toReal_ofReal (condDensity_nonneg β ℓ U g), smul_eq_mul, condDensity]
  ring

/-- The single-link conditional expectation is the integral against the conditional law. -/
theorem linkExp_eq_integral_condLaw (β : ℝ) (ℓ : Link Site) (F : GaugeConfig Site → ℝ)
    (U : GaugeConfig Site) :
    linkExp β ℓ F U = ∫ g, F (Function.update U ℓ g) ∂condLaw β ℓ U :=
  (integral_condLaw β ℓ U _).symm

theorem isProbabilityMeasure_condLaw {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site)
    (U : GaugeConfig Site) : IsProbabilityMeasure (condLaw β ℓ U) := by
  constructor
  have hZ := (Zloc_pos hβ ℓ U).ne'
  have hint : Integrable (condDensity β ℓ U) haarSU2 :=
    (integrable_expLocal hβ ℓ U).div_const _
  have h1 : ∫ g, condDensity β ℓ U g ∂haarSU2 = 1 := by
    unfold condDensity
    rw [integral_div]
    exact div_self hZ
  rw [condLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun g => condDensity_nonneg β ℓ U g), h1, ENNReal.ofReal_one]

end YangMillsMassGap.G5C5
