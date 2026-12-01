import YangMillsMassGap.G5C4_CylLimit
import YangMillsMassGap.G5C4_GapCriterion

/-!
# G5-C4 (part 5): cylinder clustering ⇒ spectral ratio, for local slice observables

Fix the spatial size `L`, `β ≥ 0`, and the positive ground state `e` of `T = T_L`
(`‖e‖ = 1`, `T e = λ₀ e`, `e > 0` a.e.). For a bounded measurable real slice observable `F`,
`v_F = M_F e − ⟨F⟩ e` with `⟨F⟩ = ⟪e, M_F e⟫ = ∫ F |e|²`.

* `cyl_connected_tendsto`: on `(ℤ/L)^3 × (ℤ/(p + r + 2))`, the connected correlation
  `E[F(V₀) G(V_{p+1})] − E[F(V₀)] E[G(V_{p+1})] → Re ⟪v_F, T^{p+1} v_G⟫ / λ₀^{p+1}` as `r → ∞`:
  the connected correlation of the infinite time cylinder.
* `total_vF`: the vectors `v_F` span a dense subspace of `e^⊥`. Proof: if `h ⊥ M_F e` for every
  bounded measurable `F` (indicators suffice), then `ē h = 0` a.e., and `e > 0` a.e. gives `h = 0`;
  so the span of the `M_F e` is dense, and `v_F` is its image under the projection onto `e^⊥`.
* `gap_of_cylinder_clustering` (operator form) and `gap_of_torus_clustering` (lattice form): if for
  every `F` there is `K_F` with, for all `n ≥ 1`, the cylinder connected autocorrelation of `F` at
  distance `n` bounded by `K_F qⁿ` (lattice form: eventually in the time extent, for the torus
  correlations), then `λ₁ ≤ q λ₀`. This is the criterion of `deflate_le_of_inner_decay` with the
  total family `{v_F}`.

The constants `K_F` may depend on `F` and on `L`; uniformity in `L` is only needed for the rate `q`.
Nothing here proves such a bound: that is the strong-coupling (Dobrushin) step.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
  YangMillsMassGap.G5C2 YangMillsMassGap.G5C3
open scoped ComplexConjugate

noncomputable section

namespace YangMillsMassGap.G5C4

variable {L : ℕ} [NeZero L]

/-! ## The constant observable -/

omit [NeZero L] in
theorem abs_one_le : ∀ _V : SConfig L, |(fun _ => (1 : ℝ)) _V| ≤ 1 := fun _ => by simp

theorem mulOp_one (f : SliceHilbert L) :
    mulOp (measurable_const : Measurable fun _ : SConfig L => (1 : ℝ)) abs_one_le f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulOp (measurable_const : Measurable fun _ : SConfig L => (1 : ℝ))
    abs_one_le f] with a ha
  rw [ha]
  simp

/-! ## Correlations on the cylinder -/

/-- `E_{L,p+r+2}[F(V₀) G(V_{p+1})]`. -/
def cylE (β : ℝ) (F G : SConfig L → ℝ) (p r : ℕ) : ℝ :=
  ∫ U, F (cSliceV U 0) * G (cSliceV U ((p + 1 : ℕ) : ZMod (p + r + 1 + 1)))
    ∂(ymMeasure (Site := CSite L (p + r + 1 + 1)) β)

/-- The connected correlation `E[F(V₀) G(V_{p+1})] − E[F(V₀)] E[G(V_{p+1})]`. -/
def cylConn (β : ℝ) (F G : SConfig L → ℝ) (p r : ℕ) : ℝ :=
  cylE β F G p r - cylE β F (fun _ => 1) p r * cylE β (fun _ => 1) G p r

/-- `v_F = M_F e − ⟪e, M_F e⟫ e`. -/
def vF (e : SliceHilbert L) {F : SConfig L → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ V, |F V| ≤ C) : SliceHilbert L :=
  perp e (mulOp hF hC e)

/-- `⟪e, T^n f⟫ = λ₀ⁿ ⟪e, f⟫`. -/
theorem inner_e_pow {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L}
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) (n : ℕ) (f : SliceHilbert L) :
    inner ℂ e (((transferOp hβ) ^ n) f) = (‖transferOp (L := L) hβ‖ : ℂ) ^ n * inner ℂ e f := by
  rw [← inner_pow_symm hβ n e f, pow_apply_e hβ he n, inner_smul_left, conj_ofReal_pow]

theorem re_inner_mulOp_e (e : SliceHilbert L) {F : SConfig L → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ V, |F V| ≤ C) :
    RCLike.re (inner ℂ (mulOp hF hC e) e) = ∫ a, F a * ‖e a‖ ^ 2 ∂(sHaar (L := L)) := by
  rw [← inner_conj_symm, RCLike.conj_re, inner_mulOp_self, RCLike.re_to_complex, Complex.ofReal_re]

/-- **`Re ⟪v_F, Tⁿ v_G⟫ = Re ⟪M_F e, Tⁿ M_G e⟫ − λ₀ⁿ ⟨F⟩⟨G⟩`.** -/
theorem re_inner_vF_pow {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) {F G : SConfig L → ℝ}
    (hF : Measurable F) (hG : Measurable G) {CF CG : ℝ} (hCF : ∀ V, |F V| ≤ CF)
    (hCG : ∀ V, |G V| ≤ CG) (n : ℕ) :
    RCLike.re (inner ℂ (vF e hF hCF) (((transferOp hβ) ^ n) (vF e hG hCG))) =
      RCLike.re (inner ℂ (mulOp hF hCF e) (((transferOp hβ) ^ n) (mulOp hG hCG e))) -
        ‖transferOp (L := L) hβ‖ ^ n * (∫ a, F a * ‖e a‖ ^ 2 ∂(sHaar (L := L))) *
          (∫ a, G a * ‖e a‖ ^ 2 ∂(sHaar (L := L))) := by
  obtain ⟨gF, hgF⟩ : ∃ x : ℝ, x = ∫ a, F a * ‖e a‖ ^ 2 ∂(sHaar (L := L)) := ⟨_, rfl⟩
  obtain ⟨gG, hgG⟩ : ∃ x : ℝ, x = ∫ a, G a * ‖e a‖ ^ 2 ∂(sHaar (L := L)) := ⟨_, rfl⟩
  have hF' : inner ℂ e (mulOp hF hCF e) = (gF : ℂ) := by rw [inner_mulOp_self, hgF]
  have hG' : inner ℂ e (mulOp hG hCG e) = (gG : ℂ) := by rw [inner_mulOp_self, hgG]
  have hF'' : inner ℂ (mulOp hF hCF e) e = (gF : ℂ) := by
    rw [← inner_conj_symm, hF', Complex.conj_ofReal]
  have hpe := pow_apply_e hβ he n
  have hpG := inner_e_pow hβ he n (mulOp hG hCG e)
  have hpF : inner ℂ (mulOp hF hCF e) (((transferOp hβ) ^ n) e) =
      (‖transferOp (L := L) hβ‖ : ℂ) ^ n * gF := by
    rw [hpe, inner_smul_right, hF'']
  have hee : inner ℂ e (((transferOp hβ) ^ n) e) = (‖transferOp (L := L) hβ‖ : ℂ) ^ n := by
    rw [hpe, inner_smul_right, inner_self_one he1, mul_one]
  have hexp : inner ℂ (vF e hF hCF) (((transferOp hβ) ^ n) (vF e hG hCG)) =
      inner ℂ (mulOp hF hCF e) (((transferOp hβ) ^ n) (mulOp hG hCG e)) -
        (((‖transferOp (L := L) hβ‖ ^ n * gF * gG : ℝ)) : ℂ) := by
    unfold vF perp
    rw [hF', hG']
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right]
    rw [hpG, hpF, hee, hG', Complex.conj_ofReal]
    push_cast
    ring
  rw [hexp, map_sub]
  congr 1
  rw [RCLike.re_to_complex, Complex.ofReal_re, hgF, hgG]

/-- `E[F(V₀)] → ⟨F⟩` and `E[G(V_{p+1})] → ⟨G⟩`, and the connected correlation converges to the
cylinder correlation `Re ⟪v_F, T^{p+1} v_G⟫ / λ₀^{p+1}`. -/
theorem cyl_connected_tendsto {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e)
    (hgap : ‖deflate hβ e‖ < ‖transferOp (L := L) hβ‖) {F G : SConfig L → ℝ}
    (hF : Measurable F) (hG : Measurable G) {CF CG : ℝ} (hCF : ∀ V, |F V| ≤ CF)
    (hCG : ∀ V, |G V| ≤ CG) (p : ℕ) :
    Tendsto (fun r => cylConn β F G p r) atTop
      (𝓝 (RCLike.re (inner ℂ (vF e hF hCF) (((transferOp hβ) ^ (p + 1)) (vF e hG hCG))) /
        ‖transferOp (L := L) hβ‖ ^ (p + 1))) := by
  have hlam0 : 0 < ‖transferOp (L := L) hβ‖ := norm_pos_iff.2 (transferOp_ne_zero hβ)
  have hlp : (‖transferOp (L := L) hβ‖ : ℝ) ^ (p + 1) ≠ 0 := (pow_pos hlam0 _).ne'
  have h1 := cyl_two_point_tendsto hβ he1 he hgap hF hG hCF hCG p
  have h2 := cyl_two_point_tendsto hβ he1 he hgap hF measurable_const hCF abs_one_le p
  have h3 := cyl_two_point_tendsto hβ he1 he hgap measurable_const hG abs_one_le hCG p
  have hv2 : RCLike.re (inner ℂ (mulOp hF hCF e) (((transferOp hβ) ^ (p + 1))
      (mulOp (measurable_const : Measurable fun _ : SConfig L => (1 : ℝ)) abs_one_le e))) /
        ‖transferOp (L := L) hβ‖ ^ (p + 1) = ∫ a, F a * ‖e a‖ ^ 2 ∂(sHaar (L := L)) := by
    rw [mulOp_one, pow_apply_e hβ he, inner_smul_right, ← Complex.ofReal_pow,
      RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex, re_inner_mulOp_e,
      mul_div_cancel_left₀ _ hlp]
  have hv3 : RCLike.re (inner ℂ
      (mulOp (measurable_const : Measurable fun _ : SConfig L => (1 : ℝ)) abs_one_le e)
      (((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e))) /
        ‖transferOp (L := L) hβ‖ ^ (p + 1) = ∫ a, G a * ‖e a‖ ^ 2 ∂(sHaar (L := L)) := by
    rw [mulOp_one, inner_e_pow hβ he, inner_mulOp_self, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re, mul_div_cancel_left₀ _ hlp]
  rw [hv2] at h2
  rw [hv3] at h3
  have hlim := h1.sub (h2.mul h3)
  have hv1 : RCLike.re (inner ℂ (vF e hF hCF) (((transferOp hβ) ^ (p + 1)) (vF e hG hCG))) /
      ‖transferOp (L := L) hβ‖ ^ (p + 1) =
        RCLike.re (inner ℂ (mulOp hF hCF e) (((transferOp hβ) ^ (p + 1)) (mulOp hG hCG e))) /
          ‖transferOp (L := L) hβ‖ ^ (p + 1) -
          (∫ a, F a * ‖e a‖ ^ 2 ∂(sHaar (L := L))) * ∫ a, G a * ‖e a‖ ^ 2 ∂(sHaar (L := L)) := by
    rw [re_inner_vF_pow hβ he1 he hF hG hCF hCG (p + 1), sub_div, mul_assoc,
      mul_div_cancel_left₀ _ hlp]
  rw [hv1]
  exact hlim

/-! ## Totality of the vectors `v_F` -/

/-- The vectors `M_F e`. -/
def mulVecs (e : SliceHilbert L) : Set (SliceHilbert L) :=
  {x | ∃ (F : SConfig L → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ V, |F V| ≤ C), x = mulOp hF hC e}

/-- The vectors `v_F`. -/
def vecsF (e : SliceHilbert L) : Set (SliceHilbert L) :=
  {x | ∃ (F : SConfig L → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ V, |F V| ≤ C), x = vF e hF hC}

omit [NeZero L] in
theorem abs_indicator_le {s : Set (SConfig L)} :
    ∀ V, |s.indicator (fun _ => (1 : ℝ)) V| ≤ 1 := fun V => by
  by_cases hV : V ∈ s <;> simp [hV]

/-- **If `e > 0` a.e., the span of the `M_F e` has trivial orthogonal complement.** -/
theorem orthogonal_mulVecs_eq_bot {e : SliceHilbert L}
    (hepos : ∀ᵐ V ∂(sHaar (L := L)), 0 < (e V).re ∧ (e V).im = 0) :
    (Submodule.span ℂ (mulVecs e))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun h hh => ?_
  rw [Submodule.mem_orthogonal] at hh
  have hset : ∀ s : Set (SConfig L), MeasurableSet s →
      ∫ a in s, inner ℂ (e a) (h a) ∂(sHaar (L := L)) = 0 := by
    intro s hs
    have hmem : mulOp (measurable_const.indicator hs) abs_indicator_le e ∈
        Submodule.span ℂ (mulVecs e) :=
      Submodule.subset_span ⟨_, measurable_const.indicator hs, 1, abs_indicator_le, rfl⟩
    have h0 := hh _ hmem
    rw [MeasureTheory.L2.inner_def] at h0
    rw [← h0, ← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulOp (measurable_const.indicator hs) abs_indicator_le e] with a ha
    rw [ha]
    by_cases has : a ∈ s <;> simp [has]
  have hz := (L2.integrable_inner (𝕜 := ℂ) e h).ae_eq_zero_of_forall_setIntegral_eq_zero
    (fun s hs _ => hset s hs)
  have hh0 : ⇑h =ᵐ[sHaar (L := L)] 0 := by
    filter_upwards [hz, hepos] with a ha hpos
    rw [Pi.zero_apply, RCLike.inner_apply'] at ha
    have hea : starRingEnd ℂ (e a) ≠ 0 := by
      intro h0
      rw [map_eq_zero] at h0
      rw [h0, Complex.zero_re] at hpos
      exact lt_irrefl _ hpos.1
    exact (mul_eq_zero.1 ha).resolve_left hea
  exact (Lp.eq_zero_iff_ae_eq_zero).2 hh0

theorem mem_closure_span_mulVecs {e : SliceHilbert L}
    (hepos : ∀ᵐ V ∂(sHaar (L := L)), 0 < (e V).re ∧ (e V).im = 0) (w : SliceHilbert L) :
    w ∈ closure (Submodule.span ℂ (mulVecs e) : Set (SliceHilbert L)) := by
  have htop : (Submodule.span ℂ (mulVecs e)).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, orthogonal_mulVecs_eq_bot hepos,
      Submodule.bot_orthogonal_eq_top]
  rw [← Submodule.topologicalClosure_coe, htop]
  exact Submodule.mem_top

/-- **The vectors `v_F` are total in `e^⊥`.** -/
theorem total_vF {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (hepos : ∀ᵐ V ∂(sHaar (L := L)), 0 < (e V).re ∧ (e V).im = 0) (w : SliceHilbert L)
    (hw : inner ℂ e w = 0) :
    w ∈ closure (Submodule.span ℂ (vecsF e) : Set (SliceHilbert L)) := by
  let P : SliceHilbert L →L[ℂ] SliceHilbert L :=
    ContinuousLinearMap.id ℂ _ - (innerSL ℂ e).smulRight e
  have hP : ∀ x, P x = perp e x := fun x => by
    simp [P, perp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hPw : P w = w := by rw [hP, perp, hw, zero_smul, sub_zero]
  have h1 := mem_closure_span_mulVecs hepos w
  have h2 : P w ∈ closure (P '' (Submodule.span ℂ (mulVecs e) : Set _)) :=
    image_closure_subset_closure_image P.continuous ⟨w, h1, rfl⟩
  have h3 : P '' (Submodule.span ℂ (mulVecs e) : Set _) ⊆
      (Submodule.span ℂ (vecsF e) : Set _) := by
    refine (Submodule.image_span_subset_span (P : SliceHilbert L →ₗ[ℂ] SliceHilbert L)
      (mulVecs e)).trans ?_
    refine Submodule.span_mono ?_
    rintro _ ⟨x, ⟨F, hF, C, hC, rfl⟩, rfl⟩
    exact ⟨F, hF, C, hC, hP _⟩
  rw [← hPw]
  exact closure_mono h3 h2

/-! ## The bridge -/

/-- **Cylinder clustering at rate `q` for every local observable gives `λ₁ ≤ q λ₀`.** -/
theorem gap_of_cylinder_clustering {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e)
    (hepos : ∀ᵐ V ∂(sHaar (L := L)), 0 < (e V).re ∧ (e V).im = 0) {q : ℝ} (hq : 0 ≤ q)
    (hclust : ∀ (F : SConfig L → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ V, |F V| ≤ C),
      ∃ K : ℝ, ∀ p : ℕ,
        RCLike.re (inner ℂ (vF e hF hC) (((transferOp hβ) ^ (p + 1)) (vF e hF hC))) /
          ‖transferOp (L := L) hβ‖ ^ (p + 1) ≤ K * q ^ (p + 1)) :
    ‖deflate hβ e‖ ≤ q * ‖transferOp (L := L) hβ‖ := by
  have hlam0 : 0 < ‖transferOp (L := L) hβ‖ := norm_pos_iff.2 (transferOp_ne_zero hβ)
  refine deflate_le_of_inner_decay hβ he1 he hq (vecsF e) (fun w hw => total_vF he1 hepos w hw)
    fun v hv => ?_
  obtain ⟨F, hF, C, hC, rfl⟩ := hv
  obtain ⟨K, hK⟩ := hclust F hF C hC
  refine ⟨max K (‖vF e hF hC‖ ^ 2), fun n => ?_⟩
  have hqn : 0 ≤ (q * ‖transferOp (L := L) hβ‖) ^ n := pow_nonneg (mul_nonneg hq hlam0.le) n
  rcases n with _ | p
  · simp only [pow_zero, mul_one]
    show RCLike.re (inner ℂ (vF e hF hC) (vF e hF hC)) ≤ max K (‖vF e hF hC‖ ^ 2)
    rw [inner_self_eq_norm_sq]
    exact le_max_right _ _
  · have h := hK p
    have hlp : 0 < ‖transferOp (L := L) hβ‖ ^ (p + 1) := pow_pos hlam0 _
    rw [div_le_iff₀ hlp] at h
    calc RCLike.re (inner ℂ (vF e hF hC) (((transferOp hβ) ^ (p + 1)) (vF e hF hC)))
        ≤ K * q ^ (p + 1) * ‖transferOp (L := L) hβ‖ ^ (p + 1) := h
      _ = K * (q * ‖transferOp (L := L) hβ‖) ^ (p + 1) := by ring
      _ ≤ max K (‖vF e hF hC‖ ^ 2) * (q * ‖transferOp (L := L) hβ‖) ^ (p + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hqn

/-- **Lattice form of the bridge.** If for every bounded measurable slice observable `F` there is
`K_F` such that, for every distance `n = p + 1 ≥ 1`, the connected correlation of `F(V₀)` and
`F(V_n)` on the tori `(ℤ/L)^3 × (ℤ/(p + r + 2))` is eventually (in `r`) at most `K_F qⁿ`, then the
spectral ratio of `T_L` is at most `q`: `λ₁ ≤ q λ₀`. -/
theorem gap_of_torus_clustering {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e)
    (hepos : ∀ᵐ V ∂(sHaar (L := L)), 0 < (e V).re ∧ (e V).im = 0) {q : ℝ} (hq : 0 ≤ q)
    (hclust : ∀ (F : SConfig L → ℝ), Measurable F → ∀ C : ℝ, (∀ V, |F V| ≤ C) →
      ∃ K : ℝ, ∀ p : ℕ, ∀ᶠ r in atTop, cylConn β F F p r ≤ K * q ^ (p + 1)) :
    ‖deflate hβ e‖ ≤ q * ‖transferOp (L := L) hβ‖ := by
  have hgap := deflate_norm_lt hβ he1 he hepos
  refine gap_of_cylinder_clustering hβ he1 he hepos hq fun F hF C hC => ?_
  obtain ⟨K, hK⟩ := hclust F hF C hC
  exact ⟨K, fun p => le_of_tendsto (cyl_connected_tendsto hβ he1 he hgap hF hF hC hC p) (hK p)⟩

/-- **Uniform-in-volume form.** If the rate `q` of the lattice hypothesis does not depend on the
spatial size `L`, then `λ₁(L) ≤ q λ₀(L)` for every `L`. -/
theorem uniform_gap_of_uniform_torus_clustering {β : ℝ} (hβ : 0 ≤ β) {q : ℝ} (hq : 0 ≤ q)
    (hclust : ∀ (L : ℕ) [NeZero L] (F : SConfig L → ℝ), Measurable F → ∀ C : ℝ,
      (∀ V, |F V| ≤ C) → ∃ K : ℝ, ∀ p : ℕ, ∀ᶠ r in atTop, cylConn β F F p r ≤ K * q ^ (p + 1))
    (L : ℕ) [NeZero L] :
    ∃ e : SliceHilbert L, ‖e‖ = 1 ∧
      transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e ∧
      (∀ᵐ V ∂(sHaar (L := L)), 0 < (e V).re ∧ (e V).im = 0) ∧
      ‖deflate hβ e‖ ≤ q * ‖transferOp (L := L) hβ‖ := by
  obtain ⟨e, he1, he, hepos⟩ := exists_pos_eigen (L := L) hβ
  exact ⟨e, he1, he, hepos, gap_of_torus_clustering hβ he1 he hepos hq (hclust L)⟩

end YangMillsMassGap.G5C4
