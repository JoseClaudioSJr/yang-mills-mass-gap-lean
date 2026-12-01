import YangMillsMassGap.G6_Concentration
import YangMillsMassGap.G6_BlockDLR

/-!
# G6.2c: conditional large-field bound for a block, uniform in the exterior volume

Setting: a finite lattice, the SU(2) Wilson measure, and the block conditional law
`γ_B(dW | η) = e^{−S_B(W;η)}/Z_B(η) · ν(dW)` of G6.2b (`blockLaw`, `blockExp`), for a finite set of
links `B` and an exterior configuration `η`. `P(B)` = plaquettes with a link in `B` (`plaqsMeet`).

* **G6.2c-A** (`haarSU2_ballAt`): Haar balls `{V : ‖V − g‖_F < ρ}` have the same measure for every
  centre `g ∈ SU(2)`: the ball around `g` is the preimage of the ball around `1` under `V ↦ g⁻¹V`,
  and the Frobenius norm is invariant under multiplication by a unitary.
* **G6.2c-B** (`norm_prod4_sub_prod4_le`, `norm_hol_sub_hol_le`): for unitary factors,
  `‖X₁X₂X₃X₄ − Y₁Y₂Y₃Y₄‖_F ≤ Σ ‖X_i − Y_i‖_F`; hence if every link of `U` is within `ρ` of the
  corresponding link of `V`, every plaquette holonomy of `U` is within `4ρ` of that of `V`.
* **Admissible boundary condition.** `η` is `δ`-admissible for `B` if there is a reference
  extension `W*` on `B` such that every plaquette of `P(B)` at the spliced configuration
  `(W* on B, η off B)` has `‖U_p − 1‖_F ≤ δ`. This is a hypothesis of the theorem, not a
  consequence: a general exterior may be frustrated.
* **G6.2c-C** (`Zblock_ge`): for `δ`-admissible `η` and `ρ > 0`,
  `Z_B(η) ≥ ν₁(B_ρ)^{|B|} · exp(−β |P(B)| (δ + 4ρ)² / 4)`, with `ν₁(B_ρ)` the Haar measure of the
  ball of radius `ρ` around `1`.
* **G6.2c-D** (`block_bad_le`): the conditional probability, given `η`, that some plaquette of
  `P(B)` has `‖U_p − 1‖_F ≥ ε` satisfies
  `γ_B(bad | η) ≤ ν₁(B_ρ)^{−|B|} · exp(−(β/4)(ε² − |P(B)|(δ + 4ρ)²))`;
  under `|P(B)|(δ + 4ρ)² ≤ ε²/2` this is `≤ ν₁(B_ρ)^{−|B|} e^{−βε²/8}` (`block_bad_le'`).
  By G6.2b, `blockExp β B 1_bad` is the conditional expectation of `1_bad` given the links off `B`.

**What is uniform, what is not.** Nothing in the bound depends on the lattice outside `B`: the
constants involve only `|B|`, `|P(B)|`, `ρ`, `δ`, `ε`, `β`. The constant `C_B = ν₁(B_ρ)^{−|B|}`
still depends on the block size and the radius; this is **not** uniformity across scales. The
bound controls the plaquettes of `P(B)` only, and only for admissible `η`; controlling the
non-admissible boundary conditions is a separate problem (relevant to G6.3).
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C5 MeasureTheory
open scoped Matrix

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-! ## G6.2c-A: Haar balls around any centre -/

/-- The ball `{V : ‖V − g‖²_F < ρ²}` around `g ∈ SU(2)`. -/
def ballAt (g : SU2) (ρ : ℝ) : Set SU2 := {V | fro2 ((V : M2) - (g : M2)) < ρ ^ 2}

theorem fro2_inv_mul_sub_one (g V : SU2) :
    fro2 (((g⁻¹ * V : SU2) : M2) - 1) = fro2 ((V : M2) - (g : M2)) := by
  have hc : ((g⁻¹ * V : SU2) : M2) = star (g : M2) * (V : M2) := rfl
  have hg : star (g : M2) * (g : M2) = 1 := Matrix.mem_unitaryGroup_iff'.1 (SU2_unitary g)
  have he : star (g : M2) * (V : M2) - 1 = star (g : M2) * ((V : M2) - (g : M2)) := by
    rw [mul_sub, hg]
  rw [hc, he, fro2_eq_norm_sq, fro2_eq_norm_sq, norm_star_mul_of_unitary (SU2_unitary g)]

theorem ballAt_eq_preimage (g : SU2) (ρ : ℝ) :
    ballAt g ρ = (fun u => g⁻¹ * u) ⁻¹' linkBall ρ := by
  ext V
  show fro2 ((V : M2) - (g : M2)) < ρ ^ 2 ↔ fro2 (((g⁻¹ * V : SU2) : M2) - 1) < ρ ^ 2
  rw [fro2_inv_mul_sub_one]

/-- **G6.2c-A**: `ν₁(ball(g, ρ)) = ν₁(ball(1, ρ))` for every `g ∈ SU(2)`. -/
theorem haarSU2_ballAt (g : SU2) (ρ : ℝ) : haarSU2 (ballAt g ρ) = haarSU2 (linkBall ρ) := by
  rw [ballAt_eq_preimage]
  exact measure_preimage_mul haarSU2 g⁻¹ (linkBall ρ)

theorem isOpen_ballAt (g : SU2) (ρ : ℝ) : IsOpen (ballAt g ρ) :=
  isOpen_lt (continuous_fro2.comp (continuous_subtype_val.sub continuous_const))
    continuous_const

/-! ## G6.2c-B: plaquettes move by at most `4ρ` -/

theorem norm_mul_unitary {W : M2} (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (X : M2) :
    ‖X * W‖ = ‖X‖ := by
  have hWs : star W ∈ Matrix.unitaryGroup (Fin 2) ℂ := Unitary.star_mem hW
  have := norm_mul_star_of_unitary hWs X
  rwa [star_star] at this

theorem norm_star_sub_star (a b : M2) : ‖star a - star b‖ = ‖a - b‖ := by
  rw [← star_sub, Matrix.star_eq_conjTranspose]
  exact Matrix.frobenius_norm_conjTranspose (a - b)

/-- `‖X₁X₂X₃X₄ − Y₁Y₂Y₃Y₄‖_F ≤ Σ ‖X_i − Y_i‖_F` for unitary factors. -/
theorem norm_prod4_sub_prod4_le {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : M2}
    (hX₂ : X₂ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hX₃ : X₃ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hX₄ : X₄ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hY₁ : Y₁ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hY₂ : Y₂ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hY₃ : Y₃ ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖X₁ * X₂ * X₃ * X₄ - Y₁ * Y₂ * Y₃ * Y₄‖ ≤
      ‖X₁ - Y₁‖ + ‖X₂ - Y₂‖ + ‖X₃ - Y₃‖ + ‖X₄ - Y₄‖ := by
  have h34 : X₃ * X₄ ∈ Matrix.unitaryGroup (Fin 2) ℂ := Submonoid.mul_mem _ hX₃ hX₄
  have h234 : X₂ * X₃ * X₄ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hX₂ hX₃) hX₄
  have h12 : Y₁ * Y₂ ∈ Matrix.unitaryGroup (Fin 2) ℂ := Submonoid.mul_mem _ hY₁ hY₂
  have h123 : Y₁ * Y₂ * Y₃ ∈ Matrix.unitaryGroup (Fin 2) ℂ := Submonoid.mul_mem _ h12 hY₃
  have hdec : X₁ * X₂ * X₃ * X₄ - Y₁ * Y₂ * Y₃ * Y₄ =
      (X₁ - Y₁) * (X₂ * X₃ * X₄) + Y₁ * (X₂ - Y₂) * (X₃ * X₄) + Y₁ * Y₂ * (X₃ - Y₃) * X₄ +
        Y₁ * Y₂ * Y₃ * (X₄ - Y₄) := by
    noncomm_ring
  have n1 : ‖(X₁ - Y₁) * (X₂ * X₃ * X₄)‖ = ‖X₁ - Y₁‖ := norm_mul_unitary h234 _
  have n2 : ‖Y₁ * (X₂ - Y₂) * (X₃ * X₄)‖ = ‖X₂ - Y₂‖ := by
    rw [norm_mul_unitary h34, norm_unitary_mul hY₁]
  have n3 : ‖Y₁ * Y₂ * (X₃ - Y₃) * X₄‖ = ‖X₃ - Y₃‖ := by
    rw [norm_mul_unitary hX₄, norm_unitary_mul h12]
  have n4 : ‖Y₁ * Y₂ * Y₃ * (X₄ - Y₄)‖ = ‖X₄ - Y₄‖ := norm_unitary_mul h123 _
  rw [hdec]
  have e1 := norm_add_le ((X₁ - Y₁) * (X₂ * X₃ * X₄) + Y₁ * (X₂ - Y₂) * (X₃ * X₄) +
    Y₁ * Y₂ * (X₃ - Y₃) * X₄) (Y₁ * Y₂ * Y₃ * (X₄ - Y₄))
  have e2 := norm_add_le ((X₁ - Y₁) * (X₂ * X₃ * X₄) + Y₁ * (X₂ - Y₂) * (X₃ * X₄))
    (Y₁ * Y₂ * (X₃ - Y₃) * X₄)
  have e3 := norm_add_le ((X₁ - Y₁) * (X₂ * X₃ * X₄)) (Y₁ * (X₂ - Y₂) * (X₃ * X₄))
  linarith

/-- **G6.2c-B**: if every link of `U` is within `ρ` of the corresponding link of `V`, every plaquette
holonomy of `U` is within `4ρ` of that of `V`. -/
theorem norm_hol_sub_hol_le {Site : Type*} [Lattice4D Site] (U V : GaugeConfig Site)
    (p : Plaquette Site) {ρ : ℝ}
    (h : ∀ ℓ, ‖((U ℓ : SU2) : M2) - ((V ℓ : SU2) : M2)‖ ≤ ρ) :
    ‖((plaquetteHolonomy U p : SU2) : M2) - ((plaquetteHolonomy V p : SU2) : M2)‖ ≤ 4 * ρ := by
  have hcU : ((plaquetteHolonomy U p : SU2) : M2) =
      ((U ⟨p.site, p.dir1⟩ : SU2) : M2) *
        ((U ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ : SU2) : M2) *
        star (U ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ : SU2).1 *
        star (U ⟨p.site, p.dir2⟩ : SU2).1 := rfl
  have hcV : ((plaquetteHolonomy V p : SU2) : M2) =
      ((V ⟨p.site, p.dir1⟩ : SU2) : M2) *
        ((V ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ : SU2) : M2) *
        star (V ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ : SU2).1 *
        star (V ⟨p.site, p.dir2⟩ : SU2).1 := rfl
  rw [hcU, hcV]
  refine (norm_prod4_sub_prod4_le (SU2_unitary _) (Unitary.star_mem (SU2_unitary _))
    (Unitary.star_mem (SU2_unitary _)) (SU2_unitary _) (SU2_unitary _)
    (Unitary.star_mem (SU2_unitary _))).trans ?_
  rw [norm_star_sub_star, norm_star_sub_star]
  linarith [h ⟨p.site, p.dir1⟩, h ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩,
    h ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩, h ⟨p.site, p.dir2⟩]

/-! ## Events for a block -/

variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]

/-- Some plaquette of `P(B)` has `‖U_p − 1‖²_F ≥ ε²`. -/
def blockBad (B : Finset (Link Site)) (ε : ℝ) : Set (GaugeConfig Site) :=
  ⋃ p ∈ plaqsMeet B, {U | ε ^ 2 ≤ fro2 (((plaquetteHolonomy U p : SU2) : M2) - 1)}

theorem measurableSet_blockBad (B : Finset (Link Site)) (ε : ℝ) :
    MeasurableSet (blockBad B ε) :=
  Finset.measurableSet_biUnion _ fun p _ => measurableSet_le measurable_const
    (continuous_fro2.comp ((continuous_subtype_val.comp (continuous_holonomy p)).sub
      continuous_const)).measurable

/-- Configurations whose links on `B` are within `ρ` of the reference extension `W*`
(no condition off `B`). -/
def blockGood (B : Finset (Link Site)) (Wst : GaugeConfig Site) (ρ : ℝ) :
    Set (GaugeConfig Site) :=
  Set.univ.pi fun ℓ => if ℓ ∈ B then ballAt (Wst ℓ) ρ else Set.univ

omit [Lattice4D Site] in
theorem measurableSet_blockGood (B : Finset (Link Site)) (Wst : GaugeConfig Site) (ρ : ℝ) :
    MeasurableSet (blockGood B Wst ρ) :=
  MeasurableSet.univ_pi fun ℓ => by
    by_cases h : ℓ ∈ B
    · rw [if_pos h]
      exact (isOpen_ballAt _ _).measurableSet
    · rw [if_neg h]
      exact MeasurableSet.univ

omit [Lattice4D Site] in
/-- `ν(blockGood) = ν₁(B_ρ)^{|B|}`, whatever the reference extension. -/
theorem haarConfig_blockGood (B : Finset (Link Site)) (Wst : GaugeConfig Site) (ρ : ℝ) :
    haarConfig (blockGood B Wst ρ) = haarSU2 (linkBall ρ) ^ B.card := by
  rw [blockGood, haarConfig, Measure.pi_pi]
  have h : ∀ ℓ, haarSU2 (if ℓ ∈ B then ballAt (Wst ℓ) ρ else Set.univ) =
      if ℓ ∈ B then haarSU2 (linkBall ρ) else 1 := fun ℓ => by
    by_cases hℓ : ℓ ∈ B
    · rw [if_pos hℓ, if_pos hℓ, haarSU2_ballAt]
    · rw [if_neg hℓ, if_neg hℓ, measure_univ]
  simp_rw [h]
  rw [Fintype.prod_ite_mem, Finset.prod_const]

omit [Lattice4D Site] in
theorem haarConfig_real_blockGood (B : Finset (Link Site)) (Wst : GaugeConfig Site) (ρ : ℝ) :
    (haarConfig (Site := Site)).real (blockGood B Wst ρ) = haarSU2.real (linkBall ρ) ^ B.card := by
  rw [measureReal_def, haarConfig_blockGood, ENNReal.toReal_pow, measureReal_def]

theorem haarSU2_real_linkBall_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < haarSU2.real (linkBall ρ) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (haarSU2_linkBall_pos hρ).ne' (measure_ne_top _ _)

/-! ## Energy bounds -/

/-- One bad plaquette of `P(B)` forces `S_B ≥ βε²/4`. -/
theorem blockEnergy_ge_of_bad {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    (η W : GaugeConfig Site) {ε : ℝ} (h : B.piecewise W η ∈ blockBad B ε) :
    β * (ε ^ 2 / 4) ≤ blockEnergy β B η W := by
  simp only [blockBad, Set.mem_iUnion, Set.mem_setOf_eq] at h
  obtain ⟨p, hp, hε⟩ := h
  have h1 : ε ^ 2 / 4 ≤ plaqTerm (B.piecewise W η) p := by
    rw [plaqTerm_eq_fro2]
    linarith
  have h2 : plaqTerm (B.piecewise W η) p ≤ ∑ q ∈ plaqsMeet B, plaqTerm (B.piecewise W η) q :=
    Finset.single_le_sum (fun q _ => plaqTerm_nonneg _ q) hp
  unfold blockEnergy
  exact mul_le_mul_of_nonneg_left (h1.trans h2) hβ

/-- On `blockGood`, for a `δ`-admissible exterior, `S_B ≤ β|P(B)|(δ + 4ρ)²/4`. -/
theorem blockEnergy_le_of_good {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site))
    (η Wst : GaugeConfig Site) {δ ρ : ℝ} (hδ0 : 0 ≤ δ) (hρ0 : 0 < ρ)
    (hδ : ∀ p ∈ plaqsMeet B,
      ‖((plaquetteHolonomy (B.piecewise Wst η) p : SU2) : M2) - 1‖ ≤ δ)
    {W : GaugeConfig Site} (hW : W ∈ blockGood B Wst ρ) :
    blockEnergy β B η W ≤ β * ((plaqsMeet B).card : ℝ) * (δ + 4 * ρ) ^ 2 / 4 := by
  have hlink : ∀ ℓ, ‖(((B.piecewise W η) ℓ : SU2) : M2) -
      (((B.piecewise Wst η) ℓ : SU2) : M2)‖ ≤ ρ := by
    intro ℓ
    by_cases hℓ : ℓ ∈ B
    · rw [Finset.piecewise_eq_of_mem _ _ _ hℓ, Finset.piecewise_eq_of_mem _ _ _ hℓ]
      have h1 : W ℓ ∈ (if ℓ ∈ B then ballAt (Wst ℓ) ρ else Set.univ) := hW ℓ (Set.mem_univ ℓ)
      rw [if_pos hℓ] at h1
      have h2 : ‖((W ℓ : SU2) : M2) - ((Wst ℓ : SU2) : M2)‖ ^ 2 < ρ ^ 2 := by
        rw [← fro2_eq_norm_sq]
        exact h1
      nlinarith [norm_nonneg (((W ℓ : SU2) : M2) - ((Wst ℓ : SU2) : M2))]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hℓ, Finset.piecewise_eq_of_notMem _ _ _ hℓ,
        sub_self, norm_zero]
      exact hρ0.le
  have hp : ∀ p ∈ plaqsMeet B, plaqTerm (B.piecewise W η) p ≤ (δ + 4 * ρ) ^ 2 / 4 := by
    intro p hp
    have hd := norm_hol_sub_hol_le (B.piecewise W η) (B.piecewise Wst η) p hlink
    have htri := norm_sub_le_norm_sub_add_norm_sub
      ((plaquetteHolonomy (B.piecewise W η) p : SU2) : M2)
      ((plaquetteHolonomy (B.piecewise Wst η) p : SU2) : M2) 1
    have hn : ‖((plaquetteHolonomy (B.piecewise W η) p : SU2) : M2) - 1‖ ≤ δ + 4 * ρ := by
      linarith [hδ p hp]
    have h0 := norm_nonneg (((plaquetteHolonomy (B.piecewise W η) p : SU2) : M2) - 1)
    rw [plaqTerm_eq_fro2, fro2_eq_norm_sq]
    nlinarith
  have hs : ∑ p ∈ plaqsMeet B, plaqTerm (B.piecewise W η) p ≤
      ∑ _p ∈ plaqsMeet B, (δ + 4 * ρ) ^ 2 / 4 := Finset.sum_le_sum hp
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  unfold blockEnergy
  calc β * ∑ p ∈ plaqsMeet B, plaqTerm (B.piecewise W η) p
      ≤ β * (((plaqsMeet B).card : ℝ) * ((δ + 4 * ρ) ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left hs hβ
    _ = β * ((plaqsMeet B).card : ℝ) * (δ + 4 * ρ) ^ 2 / 4 := by ring

/-! ## G6.2c-C: lower bound on the block partition function -/

/-- **G6.2c-C**: for a `δ`-admissible exterior,
`Z_B(η) ≥ ν₁(B_ρ)^{|B|} · exp(−β|P(B)|(δ + 4ρ)²/4)`. -/
theorem Zblock_ge {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site)) (η Wst : GaugeConfig Site)
    {δ ρ : ℝ} (hδ0 : 0 ≤ δ) (hρ0 : 0 < ρ)
    (hδ : ∀ p ∈ plaqsMeet B,
      ‖((plaquetteHolonomy (B.piecewise Wst η) p : SU2) : M2) - 1‖ ≤ δ) :
    haarSU2.real (linkBall ρ) ^ B.card *
        Real.exp (-(β * ((plaqsMeet B).card : ℝ) * (δ + 4 * ρ) ^ 2 / 4)) ≤ Zblock β B η := by
  have hGm := measurableSet_blockGood (Site := Site) B Wst ρ
  have hi : ∫ W, (blockGood B Wst ρ).indicator
      (fun _ => Real.exp (-(β * ((plaqsMeet B).card : ℝ) * (δ + 4 * ρ) ^ 2 / 4))) W
        ∂(haarConfig (Site := Site)) =
      haarSU2.real (linkBall ρ) ^ B.card *
        Real.exp (-(β * ((plaqsMeet B).card : ℝ) * (δ + 4 * ρ) ^ 2 / 4)) := by
    rw [integral_indicator_const _ hGm, smul_eq_mul, haarConfig_real_blockGood]
  rw [← hi, Zblock]
  exact integral_mono ((integrable_const _).indicator hGm) (integrable_expBlock hβ B η)
    fun W => by
      by_cases h : W ∈ blockGood B Wst ρ
      · rw [Set.indicator_of_mem h]
        exact Real.exp_le_exp.2 (neg_le_neg (blockEnergy_le_of_good hβ B η Wst hδ0 hρ0 hδ h))
      · rw [Set.indicator_of_notMem h]
        exact (Real.exp_pos _).le

/-! ## G6.2c-D: the conditional large-field bound -/

/-- **G6.2c-D, conditional large-field bound.** For a `δ`-admissible exterior `η` (reference
extension `W*`), the conditional probability given `η` that some plaquette of `P(B)` has
`‖U_p − 1‖_F ≥ ε` is at most `ν₁(B_ρ)^{−|B|} · exp(−(β/4)(ε² − |P(B)|(δ + 4ρ)²))`. No quantity
attached to the lattice outside `B` appears. -/
theorem block_bad_le {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site)) (η Wst : GaugeConfig Site)
    {ε δ ρ : ℝ} (hδ0 : 0 ≤ δ) (hρ0 : 0 < ρ)
    (hδ : ∀ p ∈ plaqsMeet B,
      ‖((plaquetteHolonomy (B.piecewise Wst η) p : SU2) : M2) - 1‖ ≤ δ) :
    blockExp β B ((blockBad B ε).indicator fun _ => (1 : ℝ)) η ≤
      Real.exp (-(β / 4 * (ε ^ 2 - ((plaqsMeet B).card : ℝ) * (δ + 4 * ρ) ^ 2))) /
        haarSU2.real (linkBall ρ) ^ B.card := by
  have hBm := measurableSet_blockBad B ε
  have hm : 0 < haarSU2.real (linkBall ρ) ^ B.card := pow_pos (haarSU2_real_linkBall_pos hρ0) _
  have hZpos := Zblock_pos hβ B η
  -- numerator: the weight is `≤ e^{−βε²/4}` on the bad event
  have hN : blockNum β B ((blockBad B ε).indicator fun _ => (1 : ℝ)) η ≤
      Real.exp (-(β * (ε ^ 2 / 4))) := by
    have hint := integrable_blockIntegrand hβ B
      (F := (blockBad B ε).indicator fun _ => (1 : ℝ)) (measurable_const.indicator hBm) (C := 1)
      (fun V => by by_cases h : V ∈ blockBad B ε <;> simp [h]) η
    calc blockNum β B ((blockBad B ε).indicator fun _ => (1 : ℝ)) η
        ≤ ∫ _W, Real.exp (-(β * (ε ^ 2 / 4))) ∂(haarConfig (Site := Site)) :=
          integral_mono hint (integrable_const _) fun W => by
            show Real.exp (-blockEnergy β B η W) *
                (blockBad B ε).indicator (fun _ => (1 : ℝ)) (B.piecewise W η) ≤
              Real.exp (-(β * (ε ^ 2 / 4)))
            by_cases h : B.piecewise W η ∈ blockBad B ε
            · rw [Set.indicator_of_mem h, mul_one]
              exact Real.exp_le_exp.2 (neg_le_neg (blockEnergy_ge_of_bad hβ B η W h))
            · rw [Set.indicator_of_notMem h, mul_zero]
              exact (Real.exp_pos _).le
      _ = Real.exp (-(β * (ε ^ 2 / 4))) := by simp
  have hZ := Zblock_ge hβ B η Wst hδ0 hρ0 hδ
  have he : Real.exp (-(β / 4 * (ε ^ 2 - ((plaqsMeet B).card : ℝ) * (δ + 4 * ρ) ^ 2))) *
      Real.exp (-(β * ((plaqsMeet B).card : ℝ) * (δ + 4 * ρ) ^ 2 / 4)) =
      Real.exp (-(β * (ε ^ 2 / 4))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [blockExp, div_le_div_iff₀ hZpos hm]
  calc blockNum β B ((blockBad B ε).indicator fun _ => (1 : ℝ)) η *
        haarSU2.real (linkBall ρ) ^ B.card
      ≤ Real.exp (-(β * (ε ^ 2 / 4))) * haarSU2.real (linkBall ρ) ^ B.card :=
        mul_le_mul_of_nonneg_right hN hm.le
    _ = Real.exp (-(β / 4 * (ε ^ 2 - ((plaqsMeet B).card : ℝ) * (δ + 4 * ρ) ^ 2))) *
          (haarSU2.real (linkBall ρ) ^ B.card *
            Real.exp (-(β * ((plaqsMeet B).card : ℝ) * (δ + 4 * ρ) ^ 2 / 4))) := by
        rw [← he]
        ring
    _ ≤ Real.exp (-(β / 4 * (ε ^ 2 - ((plaqsMeet B).card : ℝ) * (δ + 4 * ρ) ^ 2))) *
          Zblock β B η :=
        mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le

/-- **G6.2c-D with the exponent `βε²/8`**: if `|P(B)|(δ + 4ρ)² ≤ ε²/2`, then
`γ_B(bad | η) ≤ ν₁(B_ρ)^{−|B|} e^{−βε²/8}` for every `δ`-admissible exterior `η`. -/
theorem block_bad_le' {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Link Site)) (η Wst : GaugeConfig Site)
    {ε δ ρ : ℝ} (hδ0 : 0 ≤ δ) (hρ0 : 0 < ρ)
    (hK : ((plaqsMeet B).card : ℝ) * (δ + 4 * ρ) ^ 2 ≤ ε ^ 2 / 2)
    (hδ : ∀ p ∈ plaqsMeet B,
      ‖((plaquetteHolonomy (B.piecewise Wst η) p : SU2) : M2) - 1‖ ≤ δ) :
    blockExp β B ((blockBad B ε).indicator fun _ => (1 : ℝ)) η ≤
      Real.exp (-(β * (ε ^ 2 / 8))) / haarSU2.real (linkBall ρ) ^ B.card := by
  have hm : 0 < haarSU2.real (linkBall ρ) ^ B.card := pow_pos (haarSU2_real_linkBall_pos hρ0) _
  refine (block_bad_le hβ B η Wst hδ0 hρ0 hδ).trans ((div_le_div_iff_of_pos_right hm).2 ?_)
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_nonneg hβ (sub_nonneg.2 hK)]

end YangMillsMassGap.G6
