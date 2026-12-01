import YangMillsMassGap.G5C5_SingleLink

/-!
# G6.2b: the conditional law of a finite block of links, and the block DLR identity

Setting: as in G5-C5.1 — a finite lattice `Site`, the product Haar measure `haarConfig = ν`, and
the finite-volume SU(2) Wilson measure `μ_β = ymMeasure β = Z_β⁻¹ e^{−S_β} ν` of G5-B4. This file
generalises the single-link DLR identity of `G5C5_SingleLink.lean` from one link `ℓ` to an
arbitrary finite set of links `B`.

* **Splicing.** For a configuration `U` (the exterior `η`) and `W` (the new values),
  `B.piecewise W U` is `W` on `B` and `U` off `B`. Under the product Haar measure,
  `(U, W) ↦ B.piecewise W U` pushes `ν ⊗ ν` to `ν` (`haarConfig_resample_block`). The values of
  `W` off `B` are never used, so integrating `W` against `ν` is integrating `U_B` against the
  product Haar measure `ν_B` on the block.
* **Splitting of the action** (`wilsonAction_splice`): with `P(B)` the plaquettes having at least
  one link in `B` (`plaqsMeet B`),
  `S_β(B.piecewise W U) = S_B(W; U) + R_B(U)`, where
  `S_B(W; U) = β Σ_{p ∈ P(B)} (1 − ½ Re tr U_p)` at the spliced configuration (`blockEnergy`) and
  `R_B(U) = β Σ_{p ∉ P(B)} (1 − ½ Re tr U_p)` (`blockRest`) does not see `U_B`.
* **Locality** (`blockEnergy_congr`, `blockLaw_congr`): `S_B(W; U)`, hence the conditional law,
  depends on the exterior `U` only through the links outside `B` of the plaquettes of `P(B)` —
  the collar of `B`.
* **Conditional law** `γ_B(dW | U) = e^{−S_B(W;U)} / Z_B(U) · ν(dW)` (`blockLaw`), a probability
  measure (`isProbabilityMeasure_blockLaw`), with `e^{−2β|P(B)|} ≤ Z_B ≤ 1` and density between
  `e^{−2β|P(B)|}` and `e^{2β|P(B)|}` (`blockDensity_bounds`).
* **Block DLR identity**, derived from the Wilson measure (`dlr_block`, `dlr_block_mul`): for
  every bounded measurable `F`, `E_β[E_B F] = E_β[F]`, where
  `E_B F (U) = ∫ F(B.piecewise W U) dγ_B(W | U)`; more precisely `E_B F` is the conditional
  expectation of `F` given the links outside `B`: `E_β[E_B F · Φ] = E_β[F · Φ]` for every bounded
  measurable `Φ` that does not depend on `U_B`.

Scope: one finite lattice, one `β`, one finite block. These are exact identities; they contain no
estimate that is uniform in the exterior volume, and no restriction on boundary conditions. The
uniform large-field bound for admissible boundary conditions is G6.2c.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C5

variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]

/-! ## Plaquettes meeting a block, and splitting of the action -/

/-- `P(B)`: the plaquettes having at least one link in `B`. -/
def plaqsMeet (B : Finset (Link Site)) : Finset (Plaquette Site) :=
  Finset.univ.filter fun p => (plaqLinkSet p ∩ B).Nonempty

omit [Fintype Site] in
theorem not_mem_block_of {B : Finset (Link Site)} {p : Plaquette Site}
    (hp : ¬ (plaqLinkSet p ∩ B).Nonempty) {ℓ : Link Site} (hℓ : ℓ ∈ plaqLinkSet p) : ℓ ∉ B :=
  fun hB => hp ⟨ℓ, Finset.mem_inter.2 ⟨hℓ, hB⟩⟩

omit [Fintype Site] in
/-- A plaquette with no link in `B` does not see the values on `B`. -/
theorem plaqTerm_splice_of_not_meet {B : Finset (Link Site)} {p : Plaquette Site}
    (hp : ¬ (plaqLinkSet p ∩ B).Nonempty) (U W : GaugeConfig Site) :
    plaqTerm (B.piecewise W U) p = plaqTerm U p :=
  plaqTerm_congr fun _ hℓ => Finset.piecewise_eq_of_notMem _ _ _ (not_mem_block_of hp hℓ)

/-- **Block energy** `S_B(W; U) = β Σ_{p ∈ P(B)} (1 − ½ Re tr U_p)`, at the configuration equal to
`W` on `B` and to `U` off `B`. -/
def blockEnergy (β : ℝ) (B : Finset (Link Site)) (U W : GaugeConfig Site) : ℝ :=
  β * ∑ p ∈ plaqsMeet B, plaqTerm (B.piecewise W U) p

/-- The rest of the action, `R_B(U) = β Σ_{p ∉ P(B)} (1 − ½ Re tr U_p)`. -/
def blockRest (β : ℝ) (B : Finset (Link Site)) (U : GaugeConfig Site) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (fun p => ¬ (plaqLinkSet p ∩ B).Nonempty), plaqTerm U p

/-- **Splitting of the action**: `S_β(B.piecewise W U) = S_B(W; U) + R_B(U)`. -/
theorem wilsonAction_splice (β : ℝ) (B : Finset (Link Site)) (U W : GaugeConfig Site) :
    wilsonAction β (B.piecewise W U) = blockEnergy β B U W + blockRest β B U := by
  unfold wilsonAction blockEnergy blockRest plaqsMeet
  rw [← mul_add]
  refine congrArg (β * ·) ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p => (plaqLinkSet p ∩ B).Nonempty)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun p hp =>
    plaqTerm_splice_of_not_meet (Finset.mem_filter.1 hp).2 U W)

/-- `S_B(W; U)` does not depend on `U_B`. -/
theorem blockEnergy_splice (β : ℝ) (B : Finset (Link Site)) (U W' W : GaugeConfig Site) :
    blockEnergy β B (B.piecewise W' U) W = blockEnergy β B U W := by
  simp only [blockEnergy, Finset.piecewise_idem_right]

/-- `R_B(U)` does not depend on `U_B`. -/
theorem blockRest_splice (β : ℝ) (B : Finset (Link Site)) (U W : GaugeConfig Site) :
    blockRest β B (B.piecewise W U) = blockRest β B U := by
  unfold blockRest
  exact congrArg (β * ·) (Finset.sum_congr rfl fun p hp =>
    plaqTerm_splice_of_not_meet (Finset.mem_filter.1 hp).2 U W)

/-- **Locality of the block energy**: it depends on the exterior `U` only through the links outside
`B` of the plaquettes meeting `B` (the collar of `B`). -/
theorem blockEnergy_congr (β : ℝ) (B : Finset (Link Site)) {U V : GaugeConfig Site}
    (h : ∀ p ∈ plaqsMeet B, ∀ ℓ ∈ plaqLinkSet p, ℓ ∉ B → U ℓ = V ℓ) (W : GaugeConfig Site) :
    blockEnergy β B U W = blockEnergy β B V W := by
  unfold blockEnergy
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => plaqTerm_congr fun ℓ hℓ => ?_)
  by_cases hB : ℓ ∈ B
  · rw [Finset.piecewise_eq_of_mem _ _ _ hB, Finset.piecewise_eq_of_mem _ _ _ hB]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hB, Finset.piecewise_eq_of_notMem _ _ _ hB]
    exact h p hp ℓ hℓ hB

theorem boltz_splice (β : ℝ) (B : Finset (Link Site)) (U W : GaugeConfig Site) :
    boltz β (B.piecewise W U) =
      Real.exp (-blockEnergy β B U W) * Real.exp (-blockRest β B U) := by
  rw [boltz, wilsonAction_splice, neg_add, Real.exp_add]

theorem blockEnergy_nonneg {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    (U W : GaugeConfig Site) : 0 ≤ blockEnergy β B U W :=
  mul_nonneg hβ (Finset.sum_nonneg fun p _ => plaqTerm_nonneg _ p)

theorem blockEnergy_le {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site)) (U W : GaugeConfig Site) :
    blockEnergy β B U W ≤ 2 * β * (plaqsMeet B).card := by
  have hs : ∑ p ∈ plaqsMeet B, plaqTerm (B.piecewise W U) p ≤ ∑ _p ∈ plaqsMeet B, (2 : ℝ) :=
    Finset.sum_le_sum fun p _ => plaqTerm_le_two _ p
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  unfold blockEnergy
  calc β * ∑ p ∈ plaqsMeet B, plaqTerm (B.piecewise W U) p
      ≤ β * ((plaqsMeet B).card * 2) := mul_le_mul_of_nonneg_left hs hβ
    _ = 2 * β * (plaqsMeet B).card := by ring

theorem exp_neg_blockEnergy_le_one {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    (U W : GaugeConfig Site) : Real.exp (-blockEnergy β B U W) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (blockEnergy_nonneg hβ B U W))

/-! ## Measurability -/

omit [Lattice4D Site] [Fintype Site] in
theorem measurable_splice (B : Finset (Link Site)) :
    Measurable fun q : GaugeConfig Site × GaugeConfig Site => B.piecewise q.2 q.1 := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : i ∈ B
  · have he : (fun q : GaugeConfig Site × GaugeConfig Site => B.piecewise q.2 q.1 i) =
        fun q => q.2 i := funext fun q => Finset.piecewise_eq_of_mem _ _ _ h
    rw [he]
    exact (measurable_pi_apply i).comp measurable_snd
  · have he : (fun q : GaugeConfig Site × GaugeConfig Site => B.piecewise q.2 q.1 i) =
        fun q => q.1 i := funext fun q => Finset.piecewise_eq_of_notMem _ _ _ h
    rw [he]
    exact (measurable_pi_apply i).comp measurable_fst

theorem measurable_blockEnergy (β : ℝ) (B : Finset (Link Site)) :
    Measurable fun q : GaugeConfig Site × GaugeConfig Site => blockEnergy β B q.1 q.2 := by
  unfold blockEnergy
  exact Measurable.const_mul (Finset.measurable_sum (plaqsMeet B) fun p _ =>
    (continuous_plaqTerm p).measurable.comp (measurable_splice B)) β

theorem measurable_blockEnergy_left (β : ℝ) (B : Finset (Link Site)) (U : GaugeConfig Site) :
    Measurable (blockEnergy β B U) := by
  have hs : Measurable fun W : GaugeConfig Site => B.piecewise W U :=
    (measurable_splice B).comp (measurable_prodMk_left (x := U))
  have hU : blockEnergy β B U = fun W => β * ∑ p ∈ plaqsMeet B, plaqTerm (B.piecewise W U) p := rfl
  rw [hU]
  exact Measurable.const_mul (Finset.measurable_sum (plaqsMeet B) fun p _ =>
    (continuous_plaqTerm p).measurable.comp hs) β

theorem measurable_blockIntegrand (β : ℝ) (B : Finset (Link Site)) {F : GaugeConfig Site → ℝ}
    (hF : Measurable F) :
    Measurable fun q : GaugeConfig Site × GaugeConfig Site =>
      Real.exp (-blockEnergy β B q.1 q.2) * F (B.piecewise q.2 q.1) :=
  (Real.measurable_exp.comp (measurable_blockEnergy β B).neg).mul
    (hF.comp (measurable_splice B))

theorem abs_blockIntegrand_le_mul {β : ℝ} (B : Finset (Link Site)) {F : GaugeConfig Site → ℝ}
    {C : ℝ} (hC : ∀ V, |F V| ≤ C) (U W : GaugeConfig Site) :
    |Real.exp (-blockEnergy β B U W) * F (B.piecewise W U)| ≤
      C * Real.exp (-blockEnergy β B U W) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le

theorem abs_blockIntegrand_le {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    {F : GaugeConfig Site → ℝ} {C : ℝ} (hC : ∀ V, |F V| ≤ C) (U W : GaugeConfig Site) :
    |Real.exp (-blockEnergy β B U W) * F (B.piecewise W U)| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC U)
  calc |Real.exp (-blockEnergy β B U W) * F (B.piecewise W U)|
      ≤ C * Real.exp (-blockEnergy β B U W) := abs_blockIntegrand_le_mul B hC U W
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left (exp_neg_blockEnergy_le_one hβ B U W) hC0
    _ = C := mul_one C

theorem integrable_blockIntegrand {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    {F : GaugeConfig Site → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ V, |F V| ≤ C)
    (U : GaugeConfig Site) :
    Integrable (fun W => Real.exp (-blockEnergy β B U W) * F (B.piecewise W U))
      (haarConfig (Site := Site)) :=
  Integrable.of_bound
    ((measurable_blockIntegrand β B hF).comp (measurable_prodMk_left (x := U))).aestronglyMeasurable
    C (Filter.Eventually.of_forall fun W => by
      rw [Real.norm_eq_abs]
      exact abs_blockIntegrand_le hβ B hC U W)

theorem integrable_expBlock {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    (U : GaugeConfig Site) :
    Integrable (fun W => Real.exp (-blockEnergy β B U W)) (haarConfig (Site := Site)) :=
  Integrable.of_bound
    (Real.measurable_exp.comp (measurable_blockEnergy_left β B U).neg).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun W => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_neg_blockEnergy_le_one hβ B U W)

/-! ## Block partition function and block conditional expectation -/

/-- `∫ e^{−S_B(W;U)} F(B.piecewise W U) dν(W)`. -/
def blockNum (β : ℝ) (B : Finset (Link Site)) (F : GaugeConfig Site → ℝ)
    (U : GaugeConfig Site) : ℝ :=
  ∫ W, Real.exp (-blockEnergy β B U W) * F (B.piecewise W U) ∂(haarConfig (Site := Site))

/-- **Block partition function** `Z_B(U) = ∫ e^{−S_B(W;U)} dν(W)`. -/
def Zblock (β : ℝ) (B : Finset (Link Site)) (U : GaugeConfig Site) : ℝ :=
  ∫ W, Real.exp (-blockEnergy β B U W) ∂(haarConfig (Site := Site))

/-- **Block conditional expectation** `E_B F (U) = Z_B(U)⁻¹ ∫ e^{−S_B(W;U)} F(B.piecewise W U) dν`. -/
def blockExp (β : ℝ) (B : Finset (Link Site)) (F : GaugeConfig Site → ℝ)
    (U : GaugeConfig Site) : ℝ :=
  blockNum β B F U / Zblock β B U

theorem Zblock_eq_blockNum_one (β : ℝ) (B : Finset (Link Site)) :
    Zblock β B = blockNum (Site := Site) β B (fun _ => 1) := by
  funext U
  simp only [Zblock, blockNum, mul_one]

theorem Zblock_nonneg (β : ℝ) (B : Finset (Link Site)) (U : GaugeConfig Site) :
    0 ≤ Zblock β B U :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- **`e^{−2β|P(B)|} ≤ Z_B(U) ≤ 1`**. -/
theorem Zblock_bounds {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site)) (U : GaugeConfig Site) :
    Real.exp (-(2 * β * (plaqsMeet B).card)) ≤ Zblock β B U ∧ Zblock β B U ≤ 1 := by
  have hint := integrable_expBlock hβ B U
  constructor
  · calc Real.exp (-(2 * β * (plaqsMeet B).card))
        = ∫ _W, Real.exp (-(2 * β * (plaqsMeet B).card)) ∂(haarConfig (Site := Site)) := by
          simp
      _ ≤ Zblock β B U :=
        integral_mono (integrable_const _) hint fun W =>
          Real.exp_le_exp.2 (neg_le_neg (blockEnergy_le hβ B U W))
  · calc Zblock β B U ≤ ∫ _W, (1 : ℝ) ∂(haarConfig (Site := Site)) :=
          integral_mono hint (integrable_const _) fun W => exp_neg_blockEnergy_le_one hβ B U W
      _ = 1 := by simp

theorem Zblock_pos {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site)) (U : GaugeConfig Site) :
    0 < Zblock β B U :=
  (Real.exp_pos _).trans_le (Zblock_bounds hβ B U).1

theorem blockNum_splice (β : ℝ) (B : Finset (Link Site)) (F : GaugeConfig Site → ℝ)
    (U W : GaugeConfig Site) : blockNum β B F (B.piecewise W U) = blockNum β B F U := by
  simp only [blockNum, blockEnergy_splice, Finset.piecewise_idem_right]

theorem Zblock_splice (β : ℝ) (B : Finset (Link Site)) (U W : GaugeConfig Site) :
    Zblock β B (B.piecewise W U) = Zblock β B U := by
  simp only [Zblock, blockEnergy_splice]

/-- The block conditional expectation does not depend on `U_B`. -/
theorem blockExp_splice (β : ℝ) (B : Finset (Link Site)) (F : GaugeConfig Site → ℝ)
    (U W : GaugeConfig Site) : blockExp β B F (B.piecewise W U) = blockExp β B F U := by
  rw [blockExp, blockExp, blockNum_splice, Zblock_splice]

theorem measurable_blockNum (β : ℝ) (B : Finset (Link Site)) {F : GaugeConfig Site → ℝ}
    (hF : Measurable F) : Measurable (blockNum β B F) := by
  have h := (measurable_blockIntegrand β B hF).stronglyMeasurable.integral_prod_right'
    (ν := haarConfig (Site := Site))
  exact h.measurable

theorem measurable_Zblock (β : ℝ) (B : Finset (Link Site)) :
    Measurable (Zblock (Site := Site) β B) := by
  rw [Zblock_eq_blockNum_one]
  exact measurable_blockNum β B measurable_const

theorem measurable_blockExp (β : ℝ) (B : Finset (Link Site)) {F : GaugeConfig Site → ℝ}
    (hF : Measurable F) : Measurable (blockExp β B F) :=
  (measurable_blockNum β B hF).div (measurable_Zblock β B)

theorem abs_blockNum_le {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    {F : GaugeConfig Site → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ V, |F V| ≤ C)
    (U : GaugeConfig Site) : |blockNum β B F U| ≤ C * Zblock β B U := by
  calc |blockNum β B F U|
      ≤ ∫ W, |Real.exp (-blockEnergy β B U W) * F (B.piecewise W U)|
          ∂(haarConfig (Site := Site)) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ W, C * Real.exp (-blockEnergy β B U W) ∂(haarConfig (Site := Site)) :=
        integral_mono (integrable_blockIntegrand hβ B hF hC U).abs
          ((integrable_expBlock hβ B U).const_mul C) fun W => abs_blockIntegrand_le_mul B hC U W
    _ = C * Zblock β B U := integral_const_mul C _

theorem abs_blockExp_le {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    {F : GaugeConfig Site → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ V, |F V| ≤ C)
    (U : GaugeConfig Site) : |blockExp β B F U| ≤ C := by
  have hZ := Zblock_pos hβ B U
  rw [blockExp, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  exact abs_blockNum_le hβ B hF hC U

theorem blockNum_blockExp {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    (F : GaugeConfig Site → ℝ) (U : GaugeConfig Site) :
    blockNum β B (blockExp β B F) U = blockNum β B F U := by
  have hZ := (Zblock_pos hβ B U).ne'
  calc blockNum β B (blockExp β B F) U
      = ∫ W, Real.exp (-blockEnergy β B U W) * blockExp β B F U
          ∂(haarConfig (Site := Site)) := by
        unfold blockNum
        simp only [blockExp_splice]
    _ = Zblock β B U * blockExp β B F U := integral_mul_const _ _
    _ = blockNum β B F U := by rw [blockExp, mul_comm, div_mul_cancel₀ _ hZ]

/-! ## Resampling a block under the product Haar measure -/

omit [Lattice4D Site] in
/-- **Block resampling**: `(U, W) ↦ B.piecewise W U` pushes `ν ⊗ ν` to `ν`. -/
theorem haarConfig_resample_block (B : Finset (Link Site)) :
    ((haarConfig (Site := Site)).prod haarConfig).map
      (fun q : GaugeConfig Site × GaugeConfig Site => B.piecewise q.2 q.1) = haarConfig := by
  symm
  show Measure.pi (fun _ : Link Site => haarSU2) = _
  refine Measure.pi_eq fun s hs => ?_
  have hpre : (fun q : GaugeConfig Site × GaugeConfig Site => B.piecewise q.2 q.1) ⁻¹'
      Set.univ.pi s =
      Set.univ.pi (fun i => if i ∈ B then Set.univ else s i) ×ˢ
        Set.univ.pi (fun i => if i ∈ B then s i else Set.univ) := by
    ext ⟨U, W⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      constructor
      · intro i
        by_cases hi : i ∈ B
        · rw [if_pos hi]
          exact Set.mem_univ _
        · rw [if_neg hi]
          have := h i
          rwa [Finset.piecewise_eq_of_notMem _ _ _ hi] at this
      · intro i
        by_cases hi : i ∈ B
        · rw [if_pos hi]
          have := h i
          rwa [Finset.piecewise_eq_of_mem _ _ _ hi] at this
        · rw [if_neg hi]
          exact Set.mem_univ _
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ B
      · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
        have := h2 i
        rwa [if_pos hi] at this
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
        have := h1 i
        rwa [if_neg hi] at this
  have hprod : (∏ i, haarSU2 (if i ∈ B then Set.univ else s i)) *
      ∏ i, haarSU2 (if i ∈ B then s i else Set.univ) = ∏ i, haarSU2 (s i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B
    · rw [if_pos hi, if_pos hi, measure_univ, one_mul]
    · rw [if_neg hi, if_neg hi, measure_univ, mul_one]
  rw [Measure.map_apply (measurable_splice B) (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, haarConfig, Measure.pi_pi, Measure.pi_pi, hprod]

omit [Lattice4D Site] in
/-- **Block resampling, integral form**: `∫ f dν = ∫∫ f(B.piecewise W U) dν(W) dν(U)`. -/
theorem integral_resample_block (B : Finset (Link Site)) {f : GaugeConfig Site → ℝ}
    (hf : Integrable f haarConfig) :
    ∫ U, f U ∂haarConfig =
      ∫ U, ∫ W, f (B.piecewise W U) ∂(haarConfig (Site := Site)) ∂haarConfig := by
  have hm := measurable_splice (Site := Site) B
  have hf' : Integrable f (((haarConfig (Site := Site)).prod haarConfig).map
      fun q : GaugeConfig Site × GaugeConfig Site => B.piecewise q.2 q.1) := by
    rw [haarConfig_resample_block]
    exact hf
  calc ∫ U, f U ∂haarConfig
      = ∫ U, f U ∂(((haarConfig (Site := Site)).prod haarConfig).map
          fun q : GaugeConfig Site × GaugeConfig Site => B.piecewise q.2 q.1) := by
        rw [haarConfig_resample_block]
    _ = ∫ q, f (B.piecewise q.2 q.1) ∂((haarConfig (Site := Site)).prod haarConfig) :=
        integral_map hm.aemeasurable hf'.aestronglyMeasurable
    _ = ∫ U, ∫ W, f (B.piecewise W U) ∂(haarConfig (Site := Site)) ∂haarConfig :=
        integral_prod _ ((integrable_map_measure hf'.aestronglyMeasurable hm.aemeasurable).1 hf')

/-! ## The block DLR identity -/

/-- Both sides of the block DLR identity reduce to `∫ e^{−R_B(U)} ∫ e^{−S_B(W;U)} Φ(B.piecewise W U)`. -/
theorem integral_mul_boltz_eq_block {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    {Φ : GaugeConfig Site → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ V, |Φ V| ≤ C) :
    ∫ U, Φ U * boltz β U ∂haarConfig =
      ∫ U, Real.exp (-blockRest β B U) * blockNum β B Φ U ∂haarConfig := by
  have hint : Integrable (fun U => Φ U * boltz β U) (haarConfig (Site := Site)) :=
    Integrable.of_bound (hΦ.mul (continuous_boltz β).measurable).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun U => by
        have hb : 0 ≤ boltz β U := (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb]
        calc |Φ U| * boltz β U ≤ C * 1 :=
              mul_le_mul (hC U) (boltz_le_one hβ U) hb ((abs_nonneg _).trans (hC U))
          _ = C := mul_one C)
  rw [integral_resample_block B hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show ∫ W, Φ (B.piecewise W U) * boltz β (B.piecewise W U) ∂(haarConfig (Site := Site)) =
    Real.exp (-blockRest β B U) * blockNum β B Φ U
  rw [blockNum, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  simp only [boltz_splice]
  ring

/-- **Block DLR identity against the Boltzmann weight**. -/
theorem dlr_block_boltz {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    {F : GaugeConfig Site → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ V, |F V| ≤ C) :
    ∫ U, blockExp β B F U * boltz β U ∂haarConfig = ∫ U, F U * boltz β U ∂haarConfig := by
  rw [integral_mul_boltz_eq_block hβ B (measurable_blockExp β B hF) (abs_blockExp_le hβ B hF hC),
    integral_mul_boltz_eq_block hβ B hF hC]
  simp_rw [blockNum_blockExp hβ B F]

/-- **Finite-volume block DLR identity**: `E_β[E_B F] = E_β[F]`. -/
theorem dlr_block {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site)) {F : GaugeConfig Site → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ V, |F V| ≤ C) :
    ∫ U, blockExp β B F U ∂(ymMeasure (Site := Site) β) =
      ∫ U, F U ∂(ymMeasure (Site := Site) β) := by
  rw [G5C5.integral_ymMeasure_eq hβ, G5C5.integral_ymMeasure_eq hβ, dlr_block_boltz hβ B hF hC]

theorem blockExp_mul_of_invariant (β : ℝ) (B : Finset (Link Site)) (F : GaugeConfig Site → ℝ)
    {Φ : GaugeConfig Site → ℝ} (hΦ : ∀ U W, Φ (B.piecewise W U) = Φ U) (U : GaugeConfig Site) :
    blockExp β B (fun V => F V * Φ V) U = blockExp β B F U * Φ U := by
  have hN : blockNum β B (fun V => F V * Φ V) U = blockNum β B F U * Φ U := by
    unfold blockNum
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    simp only [hΦ]
    ring
  rw [blockExp, blockExp, hN, mul_div_right_comm]

/-- **`E_B F` is the conditional expectation of `F` given the links outside `B`**: for every
bounded measurable `Φ` not depending on `U_B`, `E_β[E_B F · Φ] = E_β[F · Φ]`. -/
theorem dlr_block_mul {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site)) {F Φ : GaugeConfig Site → ℝ}
    (hF : Measurable F) (hΦm : Measurable Φ) {C D : ℝ} (hC : ∀ V, |F V| ≤ C)
    (hD : ∀ V, |Φ V| ≤ D) (hΦ : ∀ U W, Φ (B.piecewise W U) = Φ U) :
    ∫ U, blockExp β B F U * Φ U ∂(ymMeasure (Site := Site) β) =
      ∫ U, F U * Φ U ∂(ymMeasure (Site := Site) β) := by
  have h := dlr_block hβ B (F := fun V => F V * Φ V) (hF.mul hΦm) (C := C * D) fun V => by
    rw [abs_mul]
    exact mul_le_mul (hC V) (hD V) (abs_nonneg _) ((abs_nonneg _).trans (hC V))
  simp_rw [blockExp_mul_of_invariant β B F hΦ] at h
  exact h

/-! ## The block conditional law as a probability measure -/

/-- Density of the block conditional law, `e^{−S_B(W;U)} / Z_B(U)`. -/
def blockDensity (β : ℝ) (B : Finset (Link Site)) (U W : GaugeConfig Site) : ℝ :=
  Real.exp (-blockEnergy β B U W) / Zblock β B U

/-- **Block conditional law** `γ_B(dW | U) = e^{−S_B(W;U)} / Z_B(U) · ν(dW)`; only the values of
`W` on `B` matter. -/
def blockLaw (β : ℝ) (B : Finset (Link Site)) (U : GaugeConfig Site) :
    Measure (GaugeConfig Site) :=
  (haarConfig (Site := Site)).withDensity fun W => ENNReal.ofReal (blockDensity β B U W)

theorem blockDensity_nonneg (β : ℝ) (B : Finset (Link Site)) (U W : GaugeConfig Site) :
    0 ≤ blockDensity β B U W :=
  div_nonneg (Real.exp_pos _).le (Zblock_nonneg β B U)

theorem measurable_blockDensity (β : ℝ) (B : Finset (Link Site)) (U : GaugeConfig Site) :
    Measurable (blockDensity β B U) :=
  (Real.measurable_exp.comp (measurable_blockEnergy_left β B U).neg).div_const _

/-- **Density bounds**: `e^{−2β|P(B)|} ≤ e^{−S_B(W;U)} / Z_B(U) ≤ e^{2β|P(B)|}`. -/
theorem blockDensity_bounds {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    (U W : GaugeConfig Site) :
    Real.exp (-(2 * β * (plaqsMeet B).card)) ≤ blockDensity β B U W ∧
      blockDensity β B U W ≤ Real.exp (2 * β * (plaqsMeet B).card) := by
  obtain ⟨hZl, hZu⟩ := Zblock_bounds hβ B U
  have hZ := Zblock_pos hβ B U
  have he1 : Real.exp (-(2 * β * (plaqsMeet B).card)) ≤ Real.exp (-blockEnergy β B U W) :=
    Real.exp_le_exp.2 (neg_le_neg (blockEnergy_le hβ B U W))
  constructor
  · rw [blockDensity, le_div_iff₀ hZ]
    calc Real.exp (-(2 * β * (plaqsMeet B).card)) * Zblock β B U
        ≤ Real.exp (-(2 * β * (plaqsMeet B).card)) :=
          mul_le_of_le_one_right (Real.exp_pos _).le hZu
      _ ≤ Real.exp (-blockEnergy β B U W) := he1
  · rw [blockDensity, div_le_iff₀ hZ]
    calc Real.exp (-blockEnergy β B U W) ≤ 1 := exp_neg_blockEnergy_le_one hβ B U W
      _ = Real.exp (2 * β * (plaqsMeet B).card) * Real.exp (-(2 * β * (plaqsMeet B).card)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp (2 * β * (plaqsMeet B).card) * Zblock β B U :=
        mul_le_mul_of_nonneg_left hZl (Real.exp_pos _).le

theorem integral_blockLaw (β : ℝ) (B : Finset (Link Site)) (U : GaugeConfig Site)
    (φ : GaugeConfig Site → ℝ) :
    ∫ W, φ W ∂blockLaw β B U =
      (∫ W, Real.exp (-blockEnergy β B U W) * φ W ∂(haarConfig (Site := Site))) /
        Zblock β B U := by
  have hw : Measurable fun W => ENNReal.ofReal (blockDensity β B U W) :=
    ENNReal.measurable_ofReal.comp (measurable_blockDensity β B U)
  rw [blockLaw, integral_withDensity_eq_integral_toReal_smul hw
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  show (ENNReal.ofReal (blockDensity β B U W)).toReal • φ W =
    Real.exp (-blockEnergy β B U W) * φ W / Zblock β B U
  rw [ENNReal.toReal_ofReal (blockDensity_nonneg β B U W), smul_eq_mul, blockDensity]
  ring

/-- The block conditional expectation is the integral against the block conditional law. -/
theorem blockExp_eq_integral_blockLaw (β : ℝ) (B : Finset (Link Site))
    (F : GaugeConfig Site → ℝ) (U : GaugeConfig Site) :
    blockExp β B F U = ∫ W, F (B.piecewise W U) ∂blockLaw β B U :=
  (integral_blockLaw β B U _).symm

theorem isProbabilityMeasure_blockLaw {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    (U : GaugeConfig Site) : IsProbabilityMeasure (blockLaw β B U) := by
  constructor
  have hZ := (Zblock_pos hβ B U).ne'
  have hint : Integrable (blockDensity β B U) (haarConfig (Site := Site)) :=
    (integrable_expBlock hβ B U).div_const _
  have h1 : ∫ W, blockDensity β B U W ∂(haarConfig (Site := Site)) = 1 := by
    unfold blockDensity
    rw [integral_div]
    exact div_self hZ
  rw [blockLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun W => blockDensity_nonneg β B U W), h1, ENNReal.ofReal_one]

theorem Zblock_congr (β : ℝ) (B : Finset (Link Site)) {U V : GaugeConfig Site}
    (h : ∀ p ∈ plaqsMeet B, ∀ ℓ ∈ plaqLinkSet p, ℓ ∉ B → U ℓ = V ℓ) :
    Zblock β B U = Zblock β B V := by
  simp only [Zblock, blockEnergy_congr β B h]

/-- **Locality of the block conditional law**: two exteriors that agree on the collar of `B` give
the same conditional law. -/
theorem blockLaw_congr (β : ℝ) (B : Finset (Link Site)) {U V : GaugeConfig Site}
    (h : ∀ p ∈ plaqsMeet B, ∀ ℓ ∈ plaqLinkSet p, ℓ ∉ B → U ℓ = V ℓ) :
    blockLaw β B U = blockLaw β B V := by
  simp only [blockLaw, blockDensity, blockEnergy_congr β B h, Zblock_congr β B h]

end YangMillsMassGap.G6
