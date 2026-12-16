import YangMillsMassGap.G5C_Doubling

/-!
# G5-C1-E (part 5): reflection positivity of the finite-volume Wilson measure

**Theorem** (`reflection_positivity`). Let `L = 2N`, `β ≥ 0`, and let `F` be a bounded measurable
real function of the gauge configuration which depends only on the links of
`Λ₊ = {0 ≤ t < N}`. Then

  `∫ F(ΘU) F(U) dμ_β(U) ≥ 0`.

Proof. Write `U = W(x, y)` with `x, y` independent Haar configurations (`haarConfig_map_doubled`).
Then `F(U) = F(x)`, `F(ΘU) = F(y)`, `S₊(U) = S₊(x)`, `S₋(U) = S₊(ΘU) = S₊(y)`, and for each
boundary plaquette `p`

  `Re tr U_p = Re tr(X_p(x) X_p(y)ᴴ)`     (`plaqTerm_doubled_bdry`),

with `X_p` the same function of `x` and of `y` (`bdryVar`). Hence

  `F(ΘU) F(U) e^{−β S(U)} = e^{−β|B|} · G(x) G(y) · exp((β/d) Σ_{p∈B} Re tr(X_p(x) X_p(y)ᴴ))`,

`G = F e^{−β S₊}`, and the integral of the right-hand side over `haar ⊗ haar` is `≥ 0` by the
exponential kernel lemma (`integral_exp_frob_nonneg`, from C1-E part 3).
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B

noncomputable section

namespace YangMillsMassGap.G5C

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "haarConfig" => YangMillsMassGap.G5B.haarConfigG G

local notation "ymMeasure" => YangMillsMassGap.G5B.ymMeasureG G

local notation "doubled" => YangMillsMassGap.G5C.doubledG G

local notation "psi" => YangMillsMassGap.G5C.psiG G


/-! ## The kernel lemma in matrix form -/

theorem frob_comm (A B : Matrix (Fin d) (Fin d) ℂ) : frob A B = frob B A := by
  rw [frob_eq, frob_eq]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

variable (G) in
/-- Real coordinates of a matrix entry: `(k, l, true) ↦ Re A_kl`, `(k, l, false) ↦ Im A_kl`. -/
def coordG (i : Fin d × Fin d × Bool) : SU2 → ℝ :=
  if i.2.2 then fun A => ((A : Matrix (Fin d) (Fin d) ℂ) i.1 i.2.1).re
  else fun A => ((A : Matrix (Fin d) (Fin d) ℂ) i.1 i.2.1).im

local notation "coord" => coordG G

theorem continuous_coord (i : Fin d × Fin d × Bool) : Continuous (coord i) := by
  unfold coordG
  split_ifs
  · exact Complex.continuous_re.comp (continuous_subtype_val.matrix_elem _ _)
  · exact Complex.continuous_im.comp (continuous_subtype_val.matrix_elem _ _)

theorem abs_coord_le (i : Fin d × Fin d × Bool) (A : SU2) : |coord i A| ≤ 1 := by
  have hA : (A : Matrix (Fin d) (Fin d) ℂ) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    G.le_unitary A.prop
  unfold coordG
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (entry_norm_bound_of_unitary hA _ _)
  · exact (Complex.abs_im_le_norm _).trans (entry_norm_bound_of_unitary hA _ _)

/-- **Positivity of the exponential Frobenius kernel**: for `γ ≥ 0`,
`∫∫ G(x) G(y) exp(γ Σ_{p∈s} Re tr(V_p(x) V_p(y)ᴴ)) dν(x) dν(y) ≥ 0`. -/
theorem integral_exp_frob_nonneg {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {κ : Type*} (s : Finset κ) (V : κ → X → SU2)
    (hV : ∀ p, Measurable (V p)) {γ : ℝ} (hγ : 0 ≤ γ) (G : X → ℝ) (hG : Measurable G) {C : ℝ}
    (hC : ∀ x, |G x| ≤ C) :
    0 ≤ ∫ q, G q.1 * G q.2 *
      Real.exp (γ * ∑ p ∈ s, frob (V p q.1 : Matrix (Fin d) (Fin d) ℂ) (V p q.2)) ∂(ν.prod ν) := by
  let u : (s × Fin d × Fin d × Bool) → X → ℝ := fun i x => coord i.2 (V i.1 x)
  have hsum : ∀ a b : X, ∑ p ∈ s, frob (V p a : Matrix (Fin d) (Fin d) ℂ) (V p b) =
      ∑ i, u i a * u i b := by
    intro a b
    rw [← Finset.sum_coe_sort s, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [frob_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_bool]
    rfl
  have key := integral_exp_inner_nonneg ν u
    (fun i => (continuous_coord i.2).measurable.comp (hV i.1)) (M := 1)
    (fun i x => abs_coord_le _ _) hγ G hG hC
  simp_rw [hsum]
  exact key

/-! ## Links of a boundary plaquette -/

theorem swap_form (a b v v' w w' : SU2) :
    (v * w⁻¹)⁻¹ * b * ((v' * w'⁻¹)⁻¹)⁻¹ * a⁻¹ = (w * v⁻¹) * b * (w' * v'⁻¹)⁻¹ * a⁻¹ := by
  group

variable {L : ℕ} [NeZero L] {N : ℕ}

omit [NeZero L] in
theorem isPosLink_mk (x : Torus4D L) (μ : Fin 4) :
    IsPosLink N (⟨x, μ⟩ : Link (Torus4D L)) ↔
      if μ = 0 then (x 0).val + 1 < N else (x 0).val < N :=
  Iff.rfl

omit [NeZero L] in
theorem isBdry_iff (p : Plaquette (Torus4D L)) :
    IsBdry N p ↔ p.dir1 = 0 ∧ ((p.site 0).val + 1 = N ∨ (p.site 0).val + 1 = L) := by
  unfold IsBdry
  by_cases h0 : p.dir1 = 0
  · rw [if_pos h0]
    exact ⟨fun h => ⟨h0, h⟩, fun h => h.2⟩
  · rw [if_neg h0]
    exact ⟨False.elim, fun h => absurd h.1 h0⟩

omit [NeZero L] in
theorem doubled_of_not (z : GaugeConfig G (Torus4D L) × GaugeConfig G (Torus4D L))
    {ℓ : Link (Torus4D L)} (h1 : ¬IsPosLink N ℓ) (h2 : ¬IsCrossN N ℓ) (h3 : ¬IsCrossL ℓ) :
    doubled N z ℓ = reflConfig z.2 ℓ := by
  show psi N ℓ (z.1 ℓ, reflConfig z.2 ℓ) = reflConfig z.2 ℓ
  unfold psiG
  rw [if_neg h1, if_neg h2, if_neg h3]

omit [NeZero L] in
theorem doubled_spatial_pos (z : GaugeConfig G (Torus4D L) × GaugeConfig G (Torus4D L))
    (x : Torus4D L) {k : Fin 4} (hk : k ≠ 0) (ht : (x 0).val < N) :
    doubled N z ⟨x, k⟩ = z.1 ⟨x, k⟩ :=
  doubled_pos z ((isPosLink_mk x k).2 (by rw [if_neg hk]; exact ht))

omit [NeZero L] in
theorem doubled_spatial_neg (z : GaugeConfig G (Torus4D L) × GaugeConfig G (Torus4D L))
    (x : Torus4D L) {k : Fin 4} (hk : k ≠ 0) (ht : N ≤ (x 0).val) :
    doubled N z ⟨x, k⟩ = reflConfig z.2 ⟨x, k⟩ :=
  doubled_of_not z (fun h => by rw [isPosLink_mk, if_neg hk] at h; omega)
    (fun h => hk h.1) (fun h => hk h.1)

omit [NeZero L] in
theorem doubled_crossN (z : GaugeConfig G (Torus4D L) × GaugeConfig G (Torus4D L))
    (x : Torus4D L) (h : (x 0).val + 1 = N) :
    doubled N z ⟨x, 0⟩ = z.1 ⟨x, 0⟩ * reflConfig z.2 ⟨x, 0⟩ := by
  have h1 : ¬IsPosLink N (⟨x, 0⟩ : Link (Torus4D L)) := by
    rw [isPosLink_mk, if_pos rfl]
    omega
  have h2 : IsCrossN N (⟨x, 0⟩ : Link (Torus4D L)) := ⟨rfl, h⟩
  show psi N ⟨x, 0⟩ (z.1 ⟨x, 0⟩, reflConfig z.2 ⟨x, 0⟩) = _
  unfold psiG
  rw [if_neg h1, if_pos h2]

omit [NeZero L] in
theorem doubled_crossL (hLN : L = 2 * N)
    (z : GaugeConfig G (Torus4D L) × GaugeConfig G (Torus4D L))
    (x : Torus4D L) (h : (x 0).val + 1 = L) :
    doubled N z ⟨x, 0⟩ = (z.1 ⟨x, 0⟩ * reflConfig z.2 ⟨x, 0⟩)⁻¹ := by
  have h1 : ¬IsPosLink N (⟨x, 0⟩ : Link (Torus4D L)) := by
    rw [isPosLink_mk, if_pos rfl]
    omega
  have h2 : ¬IsCrossN N (⟨x, 0⟩ : Link (Torus4D L)) := fun h' => by
    have h'' : (x 0).val + 1 = N := h'.2
    omega
  have h3 : IsCrossL (⟨x, 0⟩ : Link (Torus4D L)) := ⟨rfl, h⟩
  show psi N ⟨x, 0⟩ (z.1 ⟨x, 0⟩, reflConfig z.2 ⟨x, 0⟩) = _
  unfold psiG
  rw [if_neg h1, if_neg h2, if_pos h3]

/-- The reflection of the spatial link above a crossing plane is the link below it. -/
theorem reflConfig_spatial_up (hLN : L = 2 * N) (U : GaugeConfig G (Torus4D L))
    (x : Torus4D L) (hx : (x 0).val + 1 = N ∨ (x 0).val + 1 = L) {k : Fin 4} (hk : k ≠ 0) :
    reflConfig U ⟨torusShift x 0, k⟩ = U ⟨x, k⟩ := by
  simp only [reflConfig, reflLink, hk, ↓reduceIte, trefl_shift0_crossing hLN x hx]

/-! ## The boundary variables `X_p` -/

variable (N) in
variable (G) in
/-- `X_p(z) = z_{c'}⁻¹ z_s⁻¹ z_c`, where `c, c'` are the two crossing links of the boundary
plaquette `p` and `s` is its spatial link inside `Λ₊`. -/
def bdryVarG (p : Plaquette (Torus4D L)) : GaugeConfig G (Torus4D L) → SU2 :=
  if (p.site 0).val + 1 = N then
    fun z => (z ⟨torusShift p.site p.dir2, 0⟩)⁻¹ * (z ⟨p.site, p.dir2⟩)⁻¹ * z ⟨p.site, 0⟩
  else
    fun z => (z ⟨torusShift p.site p.dir2, 0⟩)⁻¹ * (z ⟨torusShift p.site 0, p.dir2⟩)⁻¹ *
      z ⟨p.site, 0⟩

local notation "bdryVar" => bdryVarG G

omit [NeZero L] in
theorem continuous_triple (a b c : Link (Torus4D L)) :
    Continuous fun z : GaugeConfig G (Torus4D L) => (z a)⁻¹ * (z b)⁻¹ * z c := by
  fun_prop

omit [NeZero L] in
theorem continuous_bdryVar (p : Plaquette (Torus4D L)) : Continuous (bdryVar N p) := by
  unfold bdryVarG
  split_ifs
  · exact continuous_triple _ _ _
  · exact continuous_triple _ _ _

omit [NeZero L] in
theorem bdryVar_N {s : Torus4D L} {k : Fin 4} (h : (0 : Fin 4) < k) (z : GaugeConfig G (Torus4D L))
    (hs : (s 0).val + 1 = N) :
    bdryVar N ⟨s, 0, k, h⟩ z = (z ⟨torusShift s k, 0⟩)⁻¹ * (z ⟨s, k⟩)⁻¹ * z ⟨s, 0⟩ := by
  unfold bdryVarG
  exact congrFun (if_pos hs) z

omit [NeZero L] in
theorem bdryVar_L {s : Torus4D L} {k : Fin 4} (h : (0 : Fin 4) < k) (z : GaugeConfig G (Torus4D L))
    (hs : (s 0).val + 1 ≠ N) :
    bdryVar N ⟨s, 0, k, h⟩ z =
      (z ⟨torusShift s k, 0⟩)⁻¹ * (z ⟨torusShift s 0, k⟩)⁻¹ * z ⟨s, 0⟩ := by
  unfold bdryVarG
  exact congrFun (if_neg hs) z

/-- **Boundary plaquettes of the doubled configuration**:
`1 − (1/d) Re tr U_p = 1 − (1/d) Re tr(X_p(x) X_p(y)ᴴ)`. -/
theorem plaqTerm_doubled_bdry (hLN : L = 2 * N) (hN : 1 ≤ N)
    (z : GaugeConfig G (Torus4D L) × GaugeConfig G (Torus4D L)) {p : Plaquette (Torus4D L)}
    (hp : IsBdry N p) :
    plaqTerm (doubled N z) p =
      1 - frob (bdryVar N p z.1 : Matrix (Fin d) (Fin d) ℂ) (bdryVar N p z.2) / (d : ℝ) := by
  obtain ⟨h0, hc⟩ := (isBdry_iff p).1 hp
  obtain ⟨s, μ, k, hμk⟩ := p
  replace h0 : μ = 0 := h0
  replace hc : (s 0).val + 1 = N ∨ (s 0).val + 1 = L := hc
  subst h0
  have hk : k ≠ 0 := hμk.ne'
  have hx := ZMod.val_lt (s 0)
  have hsk : torusShift s k 0 = s 0 := by simp [torusShift, hk.symm]
  have hs0 : torusShift s 0 0 = s 0 + 1 := by simp [torusShift]
  have hck : (torusShift s k 0).val + 1 = N ∨ (torusShift s k 0).val + 1 = L := by
    rw [hsk]
    exact hc
  unfold plaqTerm
  rw [holonomy_crossing _ s hμk]
  rcases hc with hcN | hcL
  · have eC : doubled N z ⟨s, 0⟩ = z.1 ⟨s, 0⟩ * (z.2 ⟨s, 0⟩)⁻¹ := by
      rw [doubled_crossN z s hcN, reflConfig_crossing hLN z.2 s (Or.inl hcN)]
    have eC' : doubled N z ⟨torusShift s k, 0⟩ =
        z.1 ⟨torusShift s k, 0⟩ * (z.2 ⟨torusShift s k, 0⟩)⁻¹ := by
      rw [doubled_crossN z (torusShift s k) (by rw [hsk]; exact hcN),
        reflConfig_crossing hLN z.2 (torusShift s k) hck]
    have eA : doubled N z ⟨s, k⟩ = z.1 ⟨s, k⟩ := doubled_spatial_pos z s hk (by omega)
    have eB : doubled N z ⟨torusShift s 0, k⟩ = z.2 ⟨s, k⟩ := by
      rw [doubled_spatial_neg z (torusShift s 0) hk
          (by rw [hs0, val_add_one _ (by omega), if_pos (by omega)]; omega),
        reflConfig_spatial_up hLN z.2 s (Or.inl hcN) hk]
    rw [eC, eB, eC', eA, bdryVar_N hμk z.1 hcN, bdryVar_N hμk z.2 hcN, bdry_identity]
  · have hne : (s 0).val + 1 ≠ N := by omega
    have eC : doubled N z ⟨s, 0⟩ = (z.1 ⟨s, 0⟩ * (z.2 ⟨s, 0⟩)⁻¹)⁻¹ := by
      rw [doubled_crossL hLN z s hcL, reflConfig_crossing hLN z.2 s (Or.inr hcL)]
    have eC' : doubled N z ⟨torusShift s k, 0⟩ =
        (z.1 ⟨torusShift s k, 0⟩ * (z.2 ⟨torusShift s k, 0⟩)⁻¹)⁻¹ := by
      rw [doubled_crossL hLN z (torusShift s k) (by rw [hsk]; exact hcL),
        reflConfig_crossing hLN z.2 (torusShift s k) hck]
    have eA : doubled N z ⟨s, k⟩ = z.2 ⟨torusShift s 0, k⟩ := by
      rw [doubled_spatial_neg z s hk (by omega),
        reflConfig_spatial_crossing hLN z.2 s (Or.inr hcL) hk]
    have eB : doubled N z ⟨torusShift s 0, k⟩ = z.1 ⟨torusShift s 0, k⟩ :=
      doubled_spatial_pos z (torusShift s 0) hk
        (by rw [hs0, val_add_one _ (by omega), if_neg (by omega)]; omega)
    rw [eC, eB, eC', eA, bdryVar_L hμk z.1 hne, bdryVar_L hμk z.2 hne, swap_form, bdry_identity]
    exact congrArg (fun t => 1 - t / (d : ℝ)) (frob_comm _ _)

/-- **Boundary sum**: `S_B(W(x, y)) = |B| − (1/d) Σ_{p∈B} Re tr(X_p(x) X_p(y)ᴴ)`. -/
theorem sumBdry_doubled (hLN : L = 2 * N) (hN : 1 ≤ N)
    (z : GaugeConfig G (Torus4D L) × GaugeConfig G (Torus4D L)) :
    ∑ p ∈ Finset.univ.filter (IsBdry N), plaqTerm (doubled N z) p =
      ((Finset.univ.filter (IsBdry (L := L) N)).card : ℝ) -
        (∑ p ∈ Finset.univ.filter (IsBdry N),
          frob (bdryVar N p z.1 : Matrix (Fin d) (Fin d) ℂ) (bdryVar N p z.2)) / (d : ℝ) := by
  have h : ∀ p ∈ Finset.univ.filter (IsBdry (L := L) N), plaqTerm (doubled N z) p =
      1 - frob (bdryVar N p z.1 : Matrix (Fin d) (Fin d) ℂ) (bdryVar N p z.2) / (d : ℝ) :=
    fun p hp => plaqTerm_doubled_bdry hLN hN z (Finset.mem_filter.1 hp).2
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_div]

/-! ## Reflection positivity -/

variable (N) in
/-- `S₊(U) = Σ_{p ⊂ Λ₊} (1 − (1/d) Re tr U_p)`. -/
def sPos (U : GaugeConfig G (Torus4D L)) : ℝ := ∑ p ∈ Finset.univ.filter (IsPos N), plaqTerm U p

theorem exp_split_rp (β a b n S : ℝ) :
    Real.exp (-(β * (a + b + (n - S / (d : ℝ))))) =
      Real.exp (-(β * n)) * (Real.exp (-(β * a)) * Real.exp (-(β * b)) * Real.exp (β / (d : ℝ) * S)) := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- **Reflection positivity of the finite-volume SU(2) Wilson measure.** For `L = 2N`, `β ≥ 0`
and every bounded measurable `F` depending only on the links of `Λ₊`,
`∫ F(ΘU) F(U) dμ_β(U) ≥ 0`. -/
theorem reflection_positivity (hLN : L = 2 * N) (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (F : GaugeConfig G (Torus4D L) → ℝ) (hF : Measurable F) {C : ℝ} (hC : ∀ U, |F U| ≤ C)
    (hloc : ∀ U U' : GaugeConfig G (Torus4D L), (∀ ℓ, IsPosLink N ℓ → U ℓ = U' ℓ) → F U = F U') :
    0 ≤ ∫ U, F (reflConfig U) * F U ∂((YangMillsMassGap.G5B.ymMeasureG G (Site := Torus4D L)) β) := by
  have hw : Measurable fun U : GaugeConfig G (Torus4D L) => ENNReal.ofReal (boltz β U) :=
    ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable
  rw [ymMeasureG, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hw
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine smul_nonneg ENNReal.toReal_nonneg ?_
  have hh : Measurable fun U : GaugeConfig G (Torus4D L) =>
      (ENNReal.ofReal (boltz β U)).toReal • (F (reflConfig U) * F U) :=
    (ENNReal.measurable_toReal.comp hw).smul ((hF.comp measurable_reflConfig).mul hF)
  have hmap : ∫ U, (ENNReal.ofReal (boltz β U)).toReal • (F (reflConfig U) * F U)
        ∂((((YangMillsMassGap.G5B.haarConfigG G (Site := Torus4D L))).prod haarConfig).map (doubled N)) =
      ∫ z, (ENNReal.ofReal (boltz β (doubled N z))).toReal •
        (F (reflConfig (doubled N z)) * F (doubled N z))
        ∂(((YangMillsMassGap.G5B.haarConfigG G (Site := Torus4D L))).prod haarConfig) :=
    integral_map measurable_doubled.aemeasurable hh.aestronglyMeasurable
  rw [haarConfig_map_doubled] at hmap
  rw [hmap]
  have hpt : ∀ z : GaugeConfig G (Torus4D L) × GaugeConfig G (Torus4D L),
      (ENNReal.ofReal (boltz β (doubled N z))).toReal •
        (F (reflConfig (doubled N z)) * F (doubled N z)) =
      Real.exp (-(β * (Finset.univ.filter (IsBdry (L := L) N)).card)) *
        ((F z.1 * Real.exp (-(β * sPos N z.1))) * (F z.2 * Real.exp (-(β * sPos N z.2))) *
          Real.exp (β / (d : ℝ) * ∑ p ∈ Finset.univ.filter (IsBdry N),
            frob (bdryVar N p z.1 : Matrix (Fin d) (Fin d) ℂ) (bdryVar N p z.2))) := by
    intro z
    have hW1 : ∀ ℓ, IsPosLink N ℓ → doubled N z ℓ = z.1 ℓ := fun ℓ hℓ => doubled_pos z hℓ
    have hW2 : ∀ ℓ, IsPosLink N ℓ → reflConfig (doubled N z) ℓ = z.2 ℓ :=
      fun ℓ hℓ => refl_doubled_pos hLN hN z hℓ
    have hS1 : ∑ p ∈ Finset.univ.filter (IsPos N), plaqTerm (doubled N z) p = sPos N z.1 :=
      sumPos_local hLN hN hW1
    have hS2 : ∑ p ∈ Finset.univ.filter (IsPos N), plaqTerm (reflConfig (doubled N z)) p =
        sPos N z.2 :=
      sumPos_local hLN hN hW2
    rw [ENNReal.toReal_ofReal (show 0 ≤ boltz β (doubled N z) from (Real.exp_pos _).le), hloc _ _ hW1, hloc _ _ hW2, smul_eq_mul]
    unfold boltz wilsonAction
    rw [plaqSum_decomp hLN, sumNeg_eq_sumPos_refl hLN hN, hS1, hS2, sumBdry_doubled hLN hN z,
      exp_split_rp]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
  refine mul_nonneg (Real.exp_pos _).le ?_
  have hSc : Continuous fun U : GaugeConfig G (Torus4D L) => sPos N U := by
    show Continuous fun U => ∑ p ∈ Finset.univ.filter (IsPos N), plaqTerm U p
    exact continuous_finsetSum _ fun p _ => continuous_plaqTerm p
  have hG : Measurable fun U : GaugeConfig G (Torus4D L) => F U * Real.exp (-(β * sPos N U)) :=
    hF.mul (Real.continuous_exp.comp (continuous_const.mul hSc).neg).measurable
  have hGC : ∀ U : GaugeConfig G (Torus4D L), |F U * Real.exp (-(β * sPos N U))| ≤ C := by
    intro U
    have hS : 0 ≤ sPos N U := Finset.sum_nonneg fun p _ => plaqTerm_nonneg U p
    have he : Real.exp (-(β * sPos N U)) ≤ 1 :=
      (Real.exp_le_exp.2 (neg_nonpos.2 (mul_nonneg hβ hS))).trans_eq Real.exp_zero
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |F U| * Real.exp (-(β * sPos N U)) ≤ |F U| * 1 :=
          mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ = |F U| := mul_one _
      _ ≤ C := hC U
  exact integral_exp_frob_nonneg _ (Finset.univ.filter (IsBdry N)) (bdryVar N)
    (fun p => (continuous_bdryVar p).measurable) (div_nonneg hβ (Nat.cast_nonneg d)) _ hG hGC

end YangMillsMassGap.G5C
