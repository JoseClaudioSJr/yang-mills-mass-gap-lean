import YangMillsMassGap.G5C5_Contraction

/-!
# G5-C5.4.5: iteration, the DLR covariance step, and the covariance inequality

Notation: `μ = ymMeasure β` (finite-volume Wilson measure), `π_i = linkExp β i`,
`P = avgExp β = m⁻¹ Σ_i π_i`, `Pᵏ = iterP β k`, `Q = Qop β` and `Qᵏ = iterQ β k`.

* **C5.4.5-A — iteration and uniform convergence.**
  `Pᵏ f` stays measurable and bounded by `C`, and `δ(Pᵏ f) ≤ Qᵏ δ(f)` with `Qᵏ δ(f) ≥ 0`
  (`osc_iterP`, `iterQ_nonneg`). If the weighted contraction
  `Σ w (Q v) ≤ q Σ w v` (`v ≥ 0`) holds, then `Σ w Qᵏ d ≤ qᵏ Σ w d` (`weighted_iterQ_le`).
  The path lemma `osc_path` (`|h U − h V| ≤ Σ_{j∈s} δ_j` when `U`, `V` agree off `s`), the
  invariance `E_μ[P f] = E_μ[f]` (`integral_avgExp`, from `dlr`) and `w ≥ 1` give
  `|Pᴷ f − E_μ f| ≤ qᴷ Σ w δ(f)` (inside `cov_bound`).
* **C5.4.5-B — the DLR step** (`integral_sub_linkExp_mul_eq`): one application of `dlr_mul`
  with the test function `π_i g` gives `E[(h − π_i h) g] = E[(h − π_i h)(g − π_i g)]`; with
  `|h − π_i h| ≤ δ_i(h)` (`abs_sub_linkExp_le`) this is `≤ δ_i(h) δ_i(g)`
  (`abs_integral_sub_linkExp_mul_le`), and for the average
  `|E[(h − P h) g]| ≤ m⁻¹ Σ_i δ_i(h) δ_i(g)` (`abs_integral_sub_avgExp_mul_le`).
* **C5.4.5-C — telescope and limit** (`cov_bound`): if `δ_i(g) ≤ γ w_i`, `w ≥ 1`, `0 ≤ q < 1`,
  then `|Cov_μ(f, g)| ≤ γ Σ_j w_j δ_j(f) / (m (1 − q))`.
* **On the cylinder** (`cyl_cov_bound`): for `0 ≤ β ≤ 1/100`, with `w_ℓ = (100/99)^{d_N(t(ℓ),0)}`
  and `q = 1 − 1/(99 m)`: **`|Cov_μ(f, g)| ≤ 99 γ Σ_j w_j δ_j(f)`**, uniformly in `L` and `N`.

Scope: the covariance inequality for the finite-volume Wilson measure on the cylinder torus.
Its application to slice observables (C5.4.6) and to the spectral bridge of G5-C4 is not here.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

noncomputable section

namespace YangMillsMassGap.G5C5

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C2 YangMillsMassGap.G5C4

/-! ## Elementary bounds -/

theorem abs_integral_le_of_abs_le' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → ℝ} {d : ℝ} (hd : ∀ x, |h x| ≤ d)
    (hint : Integrable h μ) : |∫ x, h x ∂μ| ≤ d := by
  calc |∫ x, h x ∂μ| ≤ ∫ x, |h x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _x, d ∂μ := integral_mono hint.abs (integrable_const d) hd
    _ = d := by simp

theorem abs_mul_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem abs_sub_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem abs_sub_le_sum_range (a b : ℕ → ℝ) (h : ∀ k, |a k - a (k + 1)| ≤ b k) (K : ℕ) :
    |a 0 - a K| ≤ ∑ k ∈ Finset.range K, b k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    calc |a 0 - a (K + 1)| ≤ |a 0 - a K| + |a K - a (K + 1)| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add ih (h K)

theorem geom_sum_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, q ^ k ≤ (1 - q)⁻¹ := by
  have h1 := geom_sum_mul q K
  have h2 := pow_nonneg hq0 K
  rw [← one_div, le_div_iff₀ (sub_pos.2 hq1)]
  nlinarith

section Generic

variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]

omit [DecidableEq Site] in
theorem integrable_ym {β : ℝ} (hβ : 0 ≤ β) {f : GaugeConfig Site → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ U, |f U| ≤ C) : Integrable f (ymMeasure (Site := Site) β) := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Site) hβ
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun U => by
    rw [Real.norm_eq_abs]
    exact hC U)

/-! ## C5.4.5-A: iteration -/

/-- `Pᵏ f`. -/
def iterP (β : ℝ) (k : ℕ) (f : GaugeConfig Site → ℝ) : GaugeConfig Site → ℝ :=
  (avgExp β)^[k] f

/-- `Qᵏ d`. -/
def iterQ (β : ℝ) (k : ℕ) (d : Link Site → ℝ) : Link Site → ℝ := (Qop β)^[k] d

theorem iterP_succ (β : ℝ) (k : ℕ) (f : GaugeConfig Site → ℝ) :
    iterP β (k + 1) f = avgExp β (iterP β k f) :=
  Function.iterate_succ_apply' _ _ _

theorem iterQ_succ (β : ℝ) (k : ℕ) (d : Link Site → ℝ) :
    iterQ β (k + 1) d = Qop β (iterQ β k d) :=
  Function.iterate_succ_apply' _ _ _

theorem measurable_iterP (β : ℝ) {f : GaugeConfig Site → ℝ} (hf : Measurable f) :
    ∀ k, Measurable (iterP β k f)
  | 0 => hf
  | k + 1 => by
    rw [iterP_succ]
    exact measurable_avgExp β (measurable_iterP β hf k)

theorem abs_iterP_le {β : ℝ} (hβ : 0 ≤ β) {f : GaugeConfig Site → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ V, |f V| ≤ C) : ∀ k U, |iterP β k f U| ≤ C
  | 0 => hC
  | k + 1 => by
    rw [iterP_succ]
    exact abs_avgExp_le hβ (measurable_iterP β hf k) (abs_iterP_le hβ hf hC k)

theorem Qop_nonneg [Nonempty (Link Site)] {β : ℝ} (hβ : 0 ≤ β) {d : Link Site → ℝ}
    (hd : ∀ j, 0 ≤ d j) (j : Link Site) : 0 ≤ Qop β d j := by
  have hm : (1 : ℝ) ≤ Fintype.card (Link Site) := Nat.one_le_cast.2 Fintype.card_pos
  unfold Qop
  exact mul_nonneg (inv_nonneg.2 (by linarith))
    (add_nonneg (mul_nonneg (by linarith) (hd j))
      (Finset.sum_nonneg fun i _ => mul_nonneg (offDiag_nonneg hβ i j) (hd i)))

theorem iterQ_nonneg [Nonempty (Link Site)] {β : ℝ} (hβ : 0 ≤ β) {d : Link Site → ℝ}
    (hd : ∀ j, 0 ≤ d j) : ∀ k j, 0 ≤ iterQ β k d j
  | 0 => hd
  | k + 1 => by
    rw [iterQ_succ]
    exact Qop_nonneg hβ (iterQ_nonneg hβ hd k)

theorem osc_iterP {β : ℝ} (hβ : 0 ≤ β) {f : GaugeConfig Site → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ V, |f V| ≤ C) {d : Link Site → ℝ} (hosc : OscBound f d) :
    ∀ k, OscBound (iterP β k f) (iterQ β k d)
  | 0 => hosc
  | k + 1 => by
    rw [iterP_succ, iterQ_succ]
    exact osc_average hβ (measurable_iterP β hf k) (abs_iterP_le hβ hf hC k)
      (osc_iterP hβ hf hC hosc k)

theorem weighted_iterQ_le [Nonempty (Link Site)] {β : ℝ} (hβ : 0 ≤ β) (w : Link Site → ℝ)
    {q : ℝ} (hq0 : 0 ≤ q)
    (hcontr : ∀ v : Link Site → ℝ, (∀ j, 0 ≤ v j) →
      ∑ j, w j * Qop β v j ≤ q * ∑ j, w j * v j)
    {d : Link Site → ℝ} (hd : ∀ j, 0 ≤ d j) :
    ∀ k, ∑ j, w j * iterQ β k d j ≤ q ^ k * ∑ j, w j * d j
  | 0 => by
    show ∑ j, w j * d j ≤ q ^ 0 * ∑ j, w j * d j
    rw [pow_zero, one_mul]
  | k + 1 => by
    rw [iterQ_succ]
    calc ∑ j, w j * Qop β (iterQ β k d) j ≤ q * ∑ j, w j * iterQ β k d j :=
          hcontr _ (iterQ_nonneg hβ hd k)
      _ ≤ q * (q ^ k * ∑ j, w j * d j) :=
          mul_le_mul_of_nonneg_left (weighted_iterQ_le hβ w hq0 hcontr hd k) hq0
      _ = q ^ (k + 1) * ∑ j, w j * d j := by ring

omit [Lattice4D Site] [Fintype Site] in
/-- **Path lemma**: if `U` and `V` agree off `s`, then `|h U − h V| ≤ Σ_{j ∈ s} d j`. -/
theorem osc_path {h : GaugeConfig Site → ℝ} {d : Link Site → ℝ} (hosc : OscBound h d)
    (s : Finset (Link Site)) :
    ∀ U V : GaugeConfig Site, (∀ k, k ∉ s → U k = V k) → |h U - h V| ≤ ∑ j ∈ s, d j := by
  induction s using Finset.induction_on with
  | empty =>
    intro U V hUV
    have hUV' : U = V := funext fun k => hUV k (Finset.notMem_empty k)
    rw [hUV', sub_self, abs_zero, Finset.sum_empty]
  | insert a s ha ih =>
    intro U V hUV
    rw [Finset.sum_insert ha]
    have h1 : |h U - h (Function.update U a (V a))| ≤ d a :=
      hosc a _ _ fun k hk => (Function.update_of_ne hk _ _).symm
    have h2 : |h (Function.update U a (V a)) - h V| ≤ ∑ j ∈ s, d j := ih _ _ fun k hk => by
      by_cases hka : k = a
      · rw [hka, Function.update_self]
      · rw [Function.update_of_ne hka]
        exact hUV k (by simp [hka, hk])
    calc |h U - h V| ≤ |h U - h (Function.update U a (V a))| +
          |h (Function.update U a (V a)) - h V| := abs_sub_le _ _ _
      _ ≤ d a + ∑ j ∈ s, d j := add_le_add h1 h2

omit [Lattice4D Site] in
theorem osc_global {h : GaugeConfig Site → ℝ} {d : Link Site → ℝ} (hosc : OscBound h d)
    (U V : GaugeConfig Site) : |h U - h V| ≤ ∑ j, d j :=
  osc_path hosc Finset.univ U V fun k hk => absurd (Finset.mem_univ k) hk

/-- `E_μ[P f] = E_μ[f]`. -/
theorem integral_avgExp [Nonempty (Link Site)] {β : ℝ} (hβ : 0 ≤ β)
    {f : GaugeConfig Site → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ V, |f V| ≤ C) :
    ∫ U, avgExp β f U ∂(ymMeasure (Site := Site) β) = ∫ U, f U ∂(ymMeasure (Site := Site) β) := by
  have hm : (Fintype.card (Link Site) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold avgExp
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
      integrable_ym hβ (measurable_linkExp β i hf) (abs_linkExp_le hβ i hf hC),
    Finset.sum_congr rfl fun i _ => dlr hβ i hf hC, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]

theorem integral_iterP [Nonempty (Link Site)] {β : ℝ} (hβ : 0 ≤ β)
    {f : GaugeConfig Site → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ V, |f V| ≤ C) :
    ∀ k, ∫ U, iterP β k f U ∂(ymMeasure (Site := Site) β) =
      ∫ U, f U ∂(ymMeasure (Site := Site) β)
  | 0 => rfl
  | k + 1 => by
    rw [iterP_succ, integral_avgExp hβ (measurable_iterP β hf k) (abs_iterP_le hβ hf hC k)]
    exact integral_iterP hβ hf hC k

/-! ## C5.4.5-B: the DLR step -/

/-- `|h U − π_i h U| ≤ δ_i(h)`. -/
theorem abs_sub_linkExp_le {β : ℝ} (hβ : 0 ≤ β) (i : Link Site) {h : GaugeConfig Site → ℝ}
    (hh : Measurable h) {C : ℝ} (hC : ∀ V, |h V| ≤ C) {d : Link Site → ℝ}
    (hosc : OscBound h d) (U : GaugeConfig Site) : |h U - linkExp β i h U| ≤ d i := by
  haveI := isProbabilityMeasure_condLaw hβ i U
  have hint : Integrable (fun x => h (Function.update U i x)) (condLaw β i U) :=
    Integrable.of_bound (hh.comp (measurable_update (a := i) U)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hC _)
  rw [linkExp_eq_integral_condLaw]
  have heq : h U - ∫ x, h (Function.update U i x) ∂condLaw β i U =
      ∫ x, (h U - h (Function.update U i x)) ∂condLaw β i U := by
    rw [integral_sub (integrable_const _) hint]
    simp
  rw [heq]
  exact abs_integral_le_of_abs_le'
    (fun x => hosc i _ _ fun k hk => (Function.update_of_ne hk _ _).symm)
    ((integrable_const _).sub hint)

/-- **DLR step** (one application of `dlr_mul`, test function `π_i g`):
`E[(h − π_i h) g] = E[(h − π_i h)(g − π_i g)]`. -/
theorem integral_sub_linkExp_mul_eq {β : ℝ} (hβ : 0 ≤ β) (i : Link Site)
    {h g : GaugeConfig Site → ℝ} (hh : Measurable h) {Ch : ℝ} (hhC : ∀ V, |h V| ≤ Ch)
    (hg : Measurable g) {Cg : ℝ} (hgC : ∀ V, |g V| ≤ Cg) :
    ∫ U, (h U - linkExp β i h U) * g U ∂(ymMeasure (Site := Site) β) =
      ∫ U, (h U - linkExp β i h U) * (g U - linkExp β i g U) ∂(ymMeasure (Site := Site) β) := by
  have hπh := measurable_linkExp β i hh
  have hπg := measurable_linkExp β i hg
  have bπh := abs_linkExp_le hβ i hh hhC
  have bπg := abs_linkExp_le hβ i hg hgC
  have hd := dlr_mul hβ i hh hπg hhC bπg (linkExp_update β i g)
  have i1 : Integrable (fun U => h U * linkExp β i g U) (ymMeasure (Site := Site) β) :=
    integrable_ym hβ (hh.mul hπg) fun U => abs_mul_le_of (hhC U) (bπg U)
  have i2 : Integrable (fun U => linkExp β i h U * linkExp β i g U)
      (ymMeasure (Site := Site) β) :=
    integrable_ym hβ (hπh.mul hπg) fun U => abs_mul_le_of (bπh U) (bπg U)
  have i3 : Integrable (fun U => (h U - linkExp β i h U) * g U) (ymMeasure (Site := Site) β) :=
    integrable_ym hβ ((hh.sub hπh).mul hg) fun U =>
      abs_mul_le_of (abs_sub_le_of (hhC U) (bπh U)) (hgC U)
  have i4 : Integrable (fun U => h U * linkExp β i g U - linkExp β i h U * linkExp β i g U)
      (ymMeasure (Site := Site) β) := i1.sub i2
  have h0 : ∫ U, (h U * linkExp β i g U - linkExp β i h U * linkExp β i g U)
      ∂(ymMeasure (Site := Site) β) = 0 := by
    rw [integral_sub i1 i2, hd, sub_self]
  have hsplit : ∫ U, (h U - linkExp β i h U) * (g U - linkExp β i g U)
      ∂(ymMeasure (Site := Site) β) =
      ∫ U, (h U - linkExp β i h U) * g U ∂(ymMeasure (Site := Site) β) -
        ∫ U, (h U * linkExp β i g U - linkExp β i h U * linkExp β i g U)
          ∂(ymMeasure (Site := Site) β) := by
    rw [← integral_sub i3 i4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    ring
  rw [hsplit, h0, sub_zero]

/-- `|E[(h − π_i h) g]| ≤ δ_i(h) δ_i(g)`. -/
theorem abs_integral_sub_linkExp_mul_le {β : ℝ} (hβ : 0 ≤ β) (i : Link Site)
    {h g : GaugeConfig Site → ℝ} (hh : Measurable h) {Ch : ℝ} (hhC : ∀ V, |h V| ≤ Ch)
    {dh : Link Site → ℝ} (hdh : OscBound h dh) (hg : Measurable g) {Cg : ℝ}
    (hgC : ∀ V, |g V| ≤ Cg) {dg : Link Site → ℝ} (hdg : OscBound g dg) :
    |∫ U, (h U - linkExp β i h U) * g U ∂(ymMeasure (Site := Site) β)| ≤ dh i * dg i := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Site) hβ
  rw [integral_sub_linkExp_mul_eq hβ i hh hhC hg hgC]
  have hpt : ∀ U, |(h U - linkExp β i h U) * (g U - linkExp β i g U)| ≤ dh i * dg i :=
    fun U => abs_mul_le_of (abs_sub_linkExp_le hβ i hh hhC hdh U)
      (abs_sub_linkExp_le hβ i hg hgC hdg U)
  exact abs_integral_le_of_abs_le' hpt (integrable_ym hβ
    ((hh.sub (measurable_linkExp β i hh)).mul (hg.sub (measurable_linkExp β i hg))) hpt)

/-- For the averaged update: `|E[(h − P h) g]| ≤ m⁻¹ Σ_i δ_i(h) δ_i(g)`. -/
theorem abs_integral_sub_avgExp_mul_le [Nonempty (Link Site)] {β : ℝ} (hβ : 0 ≤ β)
    {h g : GaugeConfig Site → ℝ} (hh : Measurable h) {Ch : ℝ} (hhC : ∀ V, |h V| ≤ Ch)
    {dh : Link Site → ℝ} (hdh : OscBound h dh) (hg : Measurable g) {Cg : ℝ}
    (hgC : ∀ V, |g V| ≤ Cg) {dg : Link Site → ℝ} (hdg : OscBound g dg) :
    |∫ U, (h U - avgExp β h U) * g U ∂(ymMeasure (Site := Site) β)| ≤
      (Fintype.card (Link Site) : ℝ)⁻¹ * ∑ i, dh i * dg i := by
  have hm : (Fintype.card (Link Site) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hmm : (Fintype.card (Link Site) : ℝ)⁻¹ * Fintype.card (Link Site) = 1 :=
    inv_mul_cancel₀ hm
  have hmI : (0 : ℝ) ≤ (Fintype.card (Link Site) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hpt : ∀ U, (h U - avgExp β h U) * g U =
      (Fintype.card (Link Site) : ℝ)⁻¹ * ∑ i, (h U - linkExp β i h U) * g U := fun U => by
    unfold avgExp
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    linear_combination (-(h U * g U)) * hmm
  have hint : ∀ i, Integrable (fun U => (h U - linkExp β i h U) * g U)
      (ymMeasure (Site := Site) β) := fun i =>
    integrable_ym hβ ((hh.sub (measurable_linkExp β i hh)).mul hg) fun U =>
      abs_mul_le_of (abs_sub_le_of (hhC U) (abs_linkExp_le hβ i hh hhC U)) (hgC U)
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    integral_finsetSum _ fun i _ => hint i, abs_mul, abs_of_nonneg hmI]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ =>
      abs_integral_sub_linkExp_mul_le hβ i hh hhC hdh hg hgC hdg)) hmI

/-! ## C5.4.5-C: telescope and limit -/

/-- One step of the telescope:
`|E[Pᵏ f · g] − E[Pᵏ⁺¹ f · g]| ≤ m⁻¹ γ qᵏ Σ w δ(f)`. -/
theorem cov_step [Nonempty (Link Site)] {β : ℝ} (hβ : 0 ≤ β) {f g : GaugeConfig Site → ℝ}
    (hf : Measurable f) {Cf : ℝ} (hfC : ∀ V, |f V| ≤ Cf) (hg : Measurable g) {Cg : ℝ}
    (hgC : ∀ V, |g V| ≤ Cg) {d e : Link Site → ℝ} (hd : ∀ j, 0 ≤ d j) (hdf : OscBound f d)
    (hdg : OscBound g e) (w : Link Site → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (heγ : ∀ j, e j ≤ γ * w j) {q : ℝ} (hq0 : 0 ≤ q)
    (hcontr : ∀ v : Link Site → ℝ, (∀ j, 0 ≤ v j) →
      ∑ j, w j * Qop β v j ≤ q * ∑ j, w j * v j) (k : ℕ) :
    |∫ U, iterP β k f U * g U ∂(ymMeasure (Site := Site) β) -
        ∫ U, iterP β (k + 1) f U * g U ∂(ymMeasure (Site := Site) β)| ≤
      (Fintype.card (Link Site) : ℝ)⁻¹ * γ * (∑ j, w j * d j) * q ^ k := by
  have hk := measurable_iterP β hf k
  have bk := abs_iterP_le hβ hf hfC k
  have ok := osc_iterP hβ hf hfC hdf k
  have hmI : (0 : ℝ) ≤ (Fintype.card (Link Site) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have i1 : Integrable (fun U => iterP β k f U * g U) (ymMeasure (Site := Site) β) :=
    integrable_ym hβ (hk.mul hg) fun U => abs_mul_le_of (bk U) (hgC U)
  have i2 : Integrable (fun U => iterP β (k + 1) f U * g U) (ymMeasure (Site := Site) β) :=
    integrable_ym hβ ((measurable_iterP β hf (k + 1)).mul hg) fun U =>
      abs_mul_le_of (abs_iterP_le hβ hf hfC (k + 1) U) (hgC U)
  rw [← integral_sub i1 i2]
  have heq : ∫ U, (iterP β k f U * g U - iterP β (k + 1) f U * g U)
      ∂(ymMeasure (Site := Site) β) =
      ∫ U, (iterP β k f U - avgExp β (iterP β k f) U) * g U ∂(ymMeasure (Site := Site) β) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by
      rw [iterP_succ]
      ring)
  rw [heq]
  have hsum : ∑ i, iterQ β k d i * e i ≤ γ * ∑ j, w j * iterQ β k d j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (heγ i) (iterQ_nonneg hβ hd k i)).trans_eq (by ring)
  calc _ ≤ (Fintype.card (Link Site) : ℝ)⁻¹ * ∑ i, iterQ β k d i * e i :=
        abs_integral_sub_avgExp_mul_le hβ hk bk ok hg hgC hdg
    _ ≤ (Fintype.card (Link Site) : ℝ)⁻¹ * (γ * (q ^ k * ∑ j, w j * d j)) :=
        mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left
          (weighted_iterQ_le hβ w hq0 hcontr hd k) hγ)) hmI
    _ = (Fintype.card (Link Site) : ℝ)⁻¹ * γ * (∑ j, w j * d j) * q ^ k := by ring

/-- **Covariance inequality** (generic form): if `δ_i(g) ≤ γ w_i`, `w ≥ 1` and the weighted
contraction holds with `0 ≤ q < 1`, then
`|Cov_μ(f, g)| ≤ γ Σ_j w_j δ_j(f) / (m (1 − q))`. -/
theorem cov_bound [Nonempty (Link Site)] {β : ℝ} (hβ : 0 ≤ β) {f g : GaugeConfig Site → ℝ}
    (hf : Measurable f) {Cf : ℝ} (hfC : ∀ V, |f V| ≤ Cf) (hg : Measurable g) {Cg : ℝ}
    (hgC : ∀ V, |g V| ≤ Cg) {d e : Link Site → ℝ} (hd : ∀ j, 0 ≤ d j) (hdf : OscBound f d)
    (hdg : OscBound g e) (w : Link Site → ℝ) (hw : ∀ j, 1 ≤ w j) {γ : ℝ} (hγ : 0 ≤ γ)
    (heγ : ∀ j, e j ≤ γ * w j) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcontr : ∀ v : Link Site → ℝ, (∀ j, 0 ≤ v j) →
      ∑ j, w j * Qop β v j ≤ q * ∑ j, w j * v j) :
    |∫ U, f U * g U ∂(ymMeasure (Site := Site) β) -
        (∫ U, f U ∂(ymMeasure (Site := Site) β)) * ∫ U, g U ∂(ymMeasure (Site := Site) β)| ≤
      γ * (∑ j, w j * d j) / (Fintype.card (Link Site) * (1 - q)) := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Site) hβ
  have hmI : (0 : ℝ) ≤ (Fintype.card (Link Site) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hW : 0 ≤ ∑ j, w j * d j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by linarith [hw j]) (hd j)
  -- the telescope
  have htel : ∀ K, |∫ U, f U * g U ∂(ymMeasure (Site := Site) β) -
      ∫ U, iterP β K f U * g U ∂(ymMeasure (Site := Site) β)| ≤
      ∑ k ∈ Finset.range K,
        (Fintype.card (Link Site) : ℝ)⁻¹ * γ * (∑ j, w j * d j) * q ^ k := fun K =>
    abs_sub_le_sum_range (fun k => ∫ U, iterP β k f U * g U ∂(ymMeasure (Site := Site) β))
      (fun k => (Fintype.card (Link Site) : ℝ)⁻¹ * γ * (∑ j, w j * d j) * q ^ k)
      (cov_step hβ hf hfC hg hgC hd hdf hdg w hγ heγ hq0 hcontr) K
  -- the remainder: `Pᴷ f` is uniformly close to `E f`
  have hrem : ∀ K, |∫ U, iterP β K f U * g U ∂(ymMeasure (Site := Site) β) -
      (∫ U, f U ∂(ymMeasure (Site := Site) β)) * ∫ U, g U ∂(ymMeasure (Site := Site) β)| ≤
      q ^ K * (∑ j, w j * d j) * Cg := fun K => by
    have hKm := measurable_iterP β hf K
    have bK := abs_iterP_le hβ hf hfC K
    have oK := osc_iterP hβ hf hfC hdf K
    have hpt : ∀ U, |iterP β K f U - ∫ V, f V ∂(ymMeasure (Site := Site) β)| ≤
        q ^ K * ∑ j, w j * d j := fun U => by
      rw [← integral_iterP hβ hf hfC K]
      have hint := integrable_ym hβ hKm bK
      have heq : iterP β K f U - ∫ V, iterP β K f V ∂(ymMeasure (Site := Site) β) =
          ∫ V, (iterP β K f U - iterP β K f V) ∂(ymMeasure (Site := Site) β) := by
        rw [integral_sub (integrable_const _) hint]
        simp
      rw [heq]
      refine abs_integral_le_of_abs_le' (fun V => ?_) ((integrable_const _).sub hint)
      calc |iterP β K f U - iterP β K f V| ≤ ∑ j, iterQ β K d j := osc_global oK U V
        _ ≤ ∑ j, w j * iterQ β K d j := Finset.sum_le_sum fun j _ =>
            le_mul_of_one_le_left (iterQ_nonneg hβ hd K j) (hw j)
        _ ≤ q ^ K * ∑ j, w j * d j := weighted_iterQ_le hβ w hq0 hcontr hd K
    have i1 : Integrable (fun U => iterP β K f U * g U) (ymMeasure (Site := Site) β) :=
      integrable_ym hβ (hKm.mul hg) fun U => abs_mul_le_of (bK U) (hgC U)
    have i2 : Integrable (fun U => (∫ V, f V ∂(ymMeasure (Site := Site) β)) * g U)
        (ymMeasure (Site := Site) β) :=
      (integrable_ym hβ hg hgC).const_mul _
    have heq : ∫ U, iterP β K f U * g U ∂(ymMeasure (Site := Site) β) -
        (∫ U, f U ∂(ymMeasure (Site := Site) β)) * ∫ U, g U ∂(ymMeasure (Site := Site) β) =
        ∫ U, (iterP β K f U - ∫ V, f V ∂(ymMeasure (Site := Site) β)) * g U
          ∂(ymMeasure (Site := Site) β) := by
      rw [← integral_const_mul, ← integral_sub i1 i2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
    rw [heq]
    have hpt2 : ∀ U, |(iterP β K f U - ∫ V, f V ∂(ymMeasure (Site := Site) β)) * g U| ≤
        q ^ K * (∑ j, w j * d j) * Cg := fun U => abs_mul_le_of (hpt U) (hgC U)
    exact abs_integral_le_of_abs_le' hpt2
      (integrable_ym hβ ((hKm.sub measurable_const).mul hg) hpt2)
  -- assemble, for every `K`
  have hK : ∀ K : ℕ, |∫ U, f U * g U ∂(ymMeasure (Site := Site) β) -
      (∫ U, f U ∂(ymMeasure (Site := Site) β)) * ∫ U, g U ∂(ymMeasure (Site := Site) β)| ≤
      (Fintype.card (Link Site) : ℝ)⁻¹ * γ * (∑ j, w j * d j) * (1 - q)⁻¹ +
        q ^ K * (∑ j, w j * d j) * Cg := fun K => by
    have h1 := htel K
    have h2 : ∑ k ∈ Finset.range K,
        (Fintype.card (Link Site) : ℝ)⁻¹ * γ * (∑ j, w j * d j) * q ^ k ≤
        (Fintype.card (Link Site) : ℝ)⁻¹ * γ * (∑ j, w j * d j) * (1 - q)⁻¹ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_sum_le_inv hq0 hq1 K)
        (mul_nonneg (mul_nonneg hmI hγ) hW)
    have h3 := hrem K
    have h4 := abs_sub_le (∫ U, f U * g U ∂(ymMeasure (Site := Site) β))
      (∫ U, iterP β K f U * g U ∂(ymMeasure (Site := Site) β))
      ((∫ U, f U ∂(ymMeasure (Site := Site) β)) * ∫ U, g U ∂(ymMeasure (Site := Site) β))
    linarith
  -- the limit `K → ∞`
  have hT : Tendsto (fun K : ℕ =>
      (Fintype.card (Link Site) : ℝ)⁻¹ * γ * (∑ j, w j * d j) * (1 - q)⁻¹ +
        q ^ K * (∑ j, w j * d j) * Cg) atTop
      (𝓝 ((Fintype.card (Link Site) : ℝ)⁻¹ * γ * (∑ j, w j * d j) * (1 - q)⁻¹ +
        0 * (∑ j, w j * d j) * Cg)) :=
    tendsto_const_nhds.add
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _).mul_const _)
  have hlim := ge_of_tendsto' hT hK
  rw [zero_mul, zero_mul, add_zero] at hlim
  calc _ ≤ (Fintype.card (Link Site) : ℝ)⁻¹ * γ * (∑ j, w j * d j) * (1 - q)⁻¹ := hlim
    _ = γ * (∑ j, w j * d j) / (Fintype.card (Link Site) * (1 - q)) := by
        rw [div_eq_mul_inv, mul_inv]
        ring

end Generic

/-! ## The covariance inequality on the cylinder torus -/

/-- **Covariance inequality on `(ℤ/L)^3 × ℤ/N`**, for `0 ≤ β ≤ 1/100` and uniformly in `L, N`:
if `δ_i(g) ≤ γ (100/99)^{d_N(t(i),0)}`, then `|Cov_μ(f, g)| ≤ 99 γ Σ_j w_j δ_j(f)`. -/
theorem cyl_cov_bound {L N : ℕ} [NeZero L] [NeZero N] {β : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β ≤ 1 / 100) {f g : GaugeConfig (CSite L N) → ℝ} (hf : Measurable f) {Cf : ℝ}
    (hfC : ∀ V, |f V| ≤ Cf) (hg : Measurable g) {Cg : ℝ} (hgC : ∀ V, |g V| ≤ Cg)
    {d e : Link (CSite L N) → ℝ} (hd : ∀ j, 0 ≤ d j) (hdf : OscBound f d)
    (hdg : OscBound g e) {γ : ℝ} (hγ : 0 ≤ γ) (heγ : ∀ j, e j ≤ γ * cw j) :
    |∫ U, f U * g U ∂(ymMeasure (Site := CSite L N) β) -
        (∫ U, f U ∂(ymMeasure (Site := CSite L N) β)) *
          ∫ U, g U ∂(ymMeasure (Site := CSite L N) β)| ≤
      99 * γ * ∑ j, cw j * d j := by
  haveI : Nonempty (Link (CSite L N)) := ⟨⟨0, 0⟩⟩
  have hm : (0 : ℝ) < Fintype.card (Link (CSite L N)) := Nat.cast_pos.2 Fintype.card_pos
  have hm1 : (1 : ℝ) ≤ Fintype.card (Link (CSite L N)) := Nat.one_le_cast.2 Fintype.card_pos
  have h99 : (0 : ℝ) < 99 * Fintype.card (Link (CSite L N)) := mul_pos (by norm_num) hm
  have hq0 : 0 ≤ 1 - 1 / (99 * (Fintype.card (Link (CSite L N)) : ℝ)) :=
    sub_nonneg.2 ((div_le_one h99).2 (by linarith))
  have hq1 : 1 - 1 / (99 * (Fintype.card (Link (CSite L N)) : ℝ)) < 1 :=
    sub_lt_self _ (one_div_pos.2 h99)
  have h := cov_bound hβ hf hfC hg hgC hd hdf hdg cw
    (fun j => one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 100 / 99)) hγ heγ hq0 hq1
    (fun v hv => cyl_weighted_contract hβ hβ1 v hv)
  have hc : (Fintype.card (Link (CSite L N)) : ℝ) *
      (1 - (1 - 1 / (99 * (Fintype.card (Link (CSite L N)) : ℝ)))) = 1 / 99 := by
    rw [sub_sub_cancel, mul_one_div, mul_comm (99 : ℝ), ← div_div, div_self hm.ne']
  rw [hc] at h
  calc _ ≤ γ * (∑ j, cw j * d j) / (1 / 99) := h
    _ = 99 * γ * ∑ j, cw j * d j := by ring

end YangMillsMassGap.G5C5
