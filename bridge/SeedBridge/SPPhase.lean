import SPLat

/-! # Single phase, step 3: zero variance between phases, then from smears to points -/

set_option autoImplicit false
noncomputable section

namespace SPhase

open MeasureTheory Filter Topology YangMills YangMills.Wilson YangMills.Hierarchy MassGapBridge
  YangMillsMassGap MassGapBridge.Tube MassGapBridge.Euclid ScratchR4 ScratchR4E R4C R4H R4P R4V
  R4F R4G R4D R4Final R4Min HB08 HB092 HB097 HB114 Set
open scoped InnerProductSpace

/-! ## 1. Zero variance of the vacuum overlaps -/

section Variance

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (hR : T.Reconstructed)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)
  (P : Reconstruction.Phases T) (hTL : Reconstruction.TableLaws T)
  (G : (Fin (m + 1) → ℝ) → ℂ) (h : ℝ → ℂ)

/-- The vacuum overlap in phase `i`. -/
def ov (i : T.Character) : ℂ :=
  inner ℂ (P.phaseTheory i).2.fields.vacuum.1 (Psi (P.phaseTheory i).2 u m G)

include hR hTL in
theorem integral_var_le (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) (hFc : HasCompactSupport (Fj u hl))
    (hF1c : HasCompactSupport (F1 u hl)) {s : ℝ} (hs : 0 < s) :
    Integrable (fun i => ‖ov u P G i - Mv hR u hl G‖ ^ 2) T.phaseMeasure ∧
    ∫ i, ‖ov u P G i - Mv hR u hl G‖ ^ 2 ∂T.phaseMeasure ≤
      (Jh hR u hl G h s).re - ‖Mv hR u hl G‖ ^ 2 := by
  haveI := hR.normalized
  obtain ⟨hqi, hqe⟩ := integral_heat_phases hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hs
  obtain ⟨hmi, hme⟩ := integral_vac_phases hR u hl P G hG hGc hGg hF1c
  set q : T.Character → ℝ := fun i => heat (P.phaseTheory i).2 (Psi (P.phaseTheory i).2 u m G) s
    with hqdef
  set mm : T.Character → ℂ := fun i =>
    inner ℂ (P.phaseTheory i).2.fields.vacuum.1 (Psi (P.phaseTheory i).2 u m G) with hmdef
  set qc : T.Character → ℝ := fun i => heat (P.phaseTheory i).2 (PsiC u P G i) s with hqcdef
  have hinner : ∀ i, inner ℂ (Psi (P.phaseTheory i).2 u m G)
      (heatOp (P.phaseTheory i).2 s (Psi (P.phaseTheory i).2 u m G)) = (q i : ℂ) :=
    fun i => inner_heatOp (P.source i).axioms.w0 hs _
  have hq : Integrable q T.phaseMeasure :=
    hqi.re.congr (Eventually.of_forall fun i => by simp only [hinner, RCLike.re_to_complex, Complex.ofReal_re, hqdef])
  have hcent : ∀ i, qc i = q i - ‖mm i‖ ^ 2 := fun i => heat_centerL (P.source i) _ hs
  have hqc0 : ∀ i, 0 ≤ qc i := fun i => heat_nonneg' (P.phaseTheory i).2 (PsiC u P G i) s
  have hm2 : Integrable (fun i => ‖mm i‖ ^ 2) T.phaseMeasure :=
    hq.mono' (hmi.aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        linarith [hcent i, hqc0 i])
  have hR5 := ScratchR1.trunc_eq_cent_add_var T.phaseMeasure q qc mm hmi hm2 hq hcent
  have hJ : ∫ i, q i ∂T.phaseMeasure = (Jh hR u hl G h s).re := by
    have hre := integral_re hqi
    simp only [RCLike.re_to_complex] at hre
    rw [Jh, ← hqe, ← hre]
    exact integral_congr_ae (Eventually.of_forall fun i => by simp only [hinner, Complex.ofReal_re])
  have hM : ∫ i, mm i ∂T.phaseMeasure = Mv hR u hl G := hme
  rw [hJ, hM] at hR5
  have hqcn : 0 ≤ ∫ i, qc i ∂T.phaseMeasure := integral_nonneg hqc0
  refine ⟨?_, ?_⟩
  · have hd : AEStronglyMeasurable (fun i => ‖mm i - Mv hR u hl G‖ ^ 2) T.phaseMeasure :=
      ((hmi.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
    refine ((hm2.const_mul 2).add (integrable_const (2 * ‖Mv hR u hl G‖ ^ 2))).mono' hd
      (Eventually.of_forall fun i => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := norm_sub_le (mm i) (Mv hR u hl G)
    have h2 : ‖mm i - Mv hR u hl G‖ ^ 2 ≤ (‖mm i‖ + ‖Mv hR u hl G‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    simp only [Pi.add_apply]
    change ‖mm i - Mv hR u hl G‖ ^ 2 ≤ _
    nlinarith [sq_nonneg (‖mm i‖ - ‖Mv hR u hl G‖)]
  · change ∫ i, ‖mm i - Mv hR u hl G‖ ^ 2 ∂T.phaseMeasure ≤ _
    linarith

include hR hTL in
/-- If the unselected heat form is `≤ ‖M‖² + A e^{−Δ(s−1)}`, the overlaps are a.e. constant. -/
theorem ov_ae_const (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) (hFc : HasCompactSupport (Fj u hl))
    (hF1c : HasCompactSupport (F1 u hl)) {Δ A : ℝ} (hΔ : 0 < Δ)
    (hJ : ∀ s : ℕ, 1 ≤ s → (Jh hR u hl G h s).re ≤
      ‖Mv hR u hl G‖ ^ 2 + Real.exp (-(Δ * ((s : ℝ) - 1))) * A) :
    ∀ᵐ i ∂T.phaseMeasure, ov u P G i = Mv hR u hl G := by
  have hv := fun (s : ℕ) (hs : 1 ≤ s) => integral_var_le hR u hl P hTL G h hh hhc hhpos h1 hG hGc
    hGg hFc hF1c (s := s) (by exact_mod_cast hs)
  have hle : ∫ i, ‖ov u P G i - Mv hR u hl G‖ ^ 2 ∂T.phaseMeasure ≤ 0 := by
    have hlim : Tendsto (fun s : ℕ => Real.exp (-(Δ * ((s : ℝ) - 1))) * A) atTop (𝓝 0) := by
      have h2 : Tendsto (fun s : ℕ => Δ * ((s : ℝ) - 1)) atTop atTop :=
        (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop).const_mul_atTop hΔ
      have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h2)).mul_const A
      rwa [zero_mul] at this
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    have a := (hv s hs).2
    have b := hJ s hs
    linarith
  have h0 : ∫ i, ‖ov u P G i - Mv hR u hl G‖ ^ 2 ∂T.phaseMeasure = 0 :=
    le_antisymm hle (integral_nonneg fun i => by positivity)
  have hae := (integral_eq_zero_iff_of_nonneg (fun i => by positivity) (hv 1 le_rfl).1).1 h0
  filter_upwards [hae] with i hi
  have : ‖ov u P G i - Mv hR u hl G‖ ^ 2 = 0 := hi
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this))

include hR in
theorem ov_eq (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m)
    (hF1c : HasCompactSupport (F1 u hl)) (i : T.Character) :
    ov u P G i = ∫ x, tmFun G (F1 u hl) x * T.correlation (some i) (tg1 hR u hl) x := by
  have e : Fc1 u hl (P.phaseTheory i).2 = F1 u hl := Fc1_indep u hl _ _
  have h := vac_eq_tm (P.source i) u hl G hR hG hGc hGg (tgV hR u hl (P.phaseTheory i).2)
    (htgV hR u hl (P.phaseTheory i).2) (by rw [e]; exact hF1c)
  rw [e, tgc1_tgV] at h
  exact h

end Variance

/-! ## 2. The seed gives a.e. constant one-sided smears -/

section SeedSmear

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

theorem project_labR (hR : T.Reconstructed) (w : List (T.labels.carrier × TestFunction)) {m : ℕ}
    (hl : w.length = m + 1) : T.project ∘ labR hR w hl = tg1 hR w hl := by
  funext j
  have h := congrFun (project_tokJ hR w hl) (Fin.natAdd (m + 1) j)
  refine h.trans ?_
  simp only [tgJ, tg1, jlab, Fin.append_right]

/-- **Seed ⇒ the one-sided smears do not depend on the phase.** -/
theorem smear_ae_const (hT : WilsonTrajectory B C) (Sd : SeedPublic.SeedData C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T)
    (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
    (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) :
    ∀ᵐ i ∂T.phaseMeasure,
      ∫ x, tmFun G (F1 w hl) x * T.correlation (some i) (tg1 L.reconstruction w hl) x =
        ∫ x, tmFun G (F1 w hl) x * T.correlation none (tg1 L.reconstruction w hl) x := by
  obtain ⟨P⟩ := L.vacuumSectors
  have hF1c := hasCompactSupport_F1 (T := T) w hl hw
  have key := ov_ae_const L.reconstruction w hl P L.fieldSpace G hBump contDiff_hBump
    hasCompactSupport_hBump tsupport_hBump integral_hBump hG hGc hGg (hasCompactSupport_Fj w hl hw)
    hF1c (gapTarget_pos Sd.ell_pos) (A := _) (fun s hs => by
      have h := heat_le_vac_sq hT Sd hvolS L w m hl hw G hG hGc hGg
        (tmTest G (F1 w hl) hG hGc hGg (contDiff_F1 w hl) hF1c) (fun x => rfl) s hs
      rw [project_labR, ← Jh_eq_integral_phi L P w hl hw hBump contDiff_hBump
        hasCompactSupport_hBump integral_hBump G hG hGc hGg s] at h
      exact h)
  filter_upwards [key] with i hi
  rw [← ov_eq L.reconstruction w hl P G hG hGc hGg hF1c i, hi]
  rfl

end SeedSmear

/-! ## 3. Localisation: tests concentrating at a point -/

theorem eq_zero_of_tests {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {U : Set X} (hU : IsOpen U) {D : X → ℂ}
    (hD : ContinuousOn D U) {x0 : X} (hx0 : x0 ∈ U) {t : ℕ → X → ℝ} (htc : ∀ n, Continuous (t n))
    (ht0 : ∀ n x, 0 ≤ t n x) (htp : ∀ n, 0 < t n x0)
    (hsupp : ∀ V ∈ 𝓝 x0, ∃ n, Function.support (t n) ⊆ V)
    (hint : ∀ n, Integrable (fun x => ((t n x : ℝ) : ℂ) * D x) μ)
    (hz : ∀ n, ∫ x, ((t n x : ℝ) : ℂ) * D x ∂μ = 0) : D x0 = 0 := by
  by_contra hne
  set z := (starRingEnd ℂ) (D x0) with hzdef
  set f : X → ℝ := fun x => (z * D x).re with hf
  have hfc : ContinuousOn f U := Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hD)
  have hf0 : 0 < f x0 := by
    have : f x0 = Complex.normSq (D x0) := by
      simp only [hf, hzdef, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    rw [this]; exact Complex.normSq_pos.2 hne
  have hV : {x | x ∈ U ∧ 0 < f x} ∈ 𝓝 x0 :=
    by
    filter_upwards [hU.mem_nhds hx0, (hfc.continuousAt (hU.mem_nhds hx0)).eventually
      (lt_mem_nhds hf0)] with x h1 h2 using ⟨h1, h2⟩
  obtain ⟨n, hn⟩ := hsupp _ hV
  have hg : ∀ x, (z * (((t n x : ℝ) : ℂ) * D x)).re = t n x * f x := fun x => by
    rw [mul_left_comm, Complex.re_ofReal_mul]
  have hgi : Integrable (fun x => t n x * f x) μ := by
    have := ((hint n).const_mul z).re
    refine this.congr (Eventually.of_forall fun x => ?_)
    exact hg x
  have hg0 : ∀ x, 0 ≤ t n x * f x := fun x => by
    by_cases hx : t n x = 0
    · rw [hx, zero_mul]
    · exact mul_nonneg (ht0 n x) (hn hx).2.le
  have hI : ∫ x, t n x * f x ∂μ = 0 := by
    have h1 := integral_re ((hint n).const_mul z)
    simp only [RCLike.re_to_complex, hg] at h1
    rw [h1, integral_const_mul, hz n, mul_zero]; rfl
  have hae := (integral_eq_zero_iff_of_nonneg hg0 hgi).1 hI
  have hW : {x | x ∈ U ∧ 0 < f x} ∩ {x | 0 < t n x} ∈ 𝓝 x0 :=
    inter_mem hV ((htc n).continuousAt.eventually (lt_mem_nhds (htp n)))
  have hpos := Measure.measure_pos_of_mem_nhds μ hW
  have hnull : μ ({x | x ∈ U ∧ 0 < f x} ∩ {x | 0 < t n x}) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae)
    exact (mul_pos hx.2 hx.1.2).ne'
  exact hpos.ne' hnull

/-- The concentrating tests. -/
def bT (c : Spacetime) {δ : ℝ} (hδ : 0 < δ) : ContDiffBump c := ⟨δ / 2, δ, by positivity, by linarith⟩

theorem bT_cs (c : Spacetime) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (fun x => ((bT c hδ x : ℝ) : ℂ)) :=
  (bT c hδ).hasCompactSupport.comp_left Complex.ofReal_zero

def fT (c : Spacetime) {δ : ℝ} (hδ : 0 < δ) : TestFunction :=
  (bT_cs c hδ).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (bT c hδ).contDiff)

theorem fT_apply (c : Spacetime) {δ : ℝ} (hδ : 0 < δ) (x : Spacetime) :
    fT c hδ x = ((bT c hδ x : ℝ) : ℂ) := rfl

def gB {m : ℕ} (σ : Fin (m + 1) → ℝ) {δ : ℝ} (hδ : 0 < δ) : ContDiffBump σ :=
  ⟨δ / 2, δ, by positivity, by linarith⟩

def mB (c : Spacetime) {δ : ℝ} (hδ : 0 < δ) (q : Spacetime) : ℝ :=
  ∫ t : ℝ, bT c hδ (q - EuclideanSpace.single timeAxis t)

theorem mfac_fT (c : Spacetime) {δ : ℝ} (hδ : 0 < δ) (q : Spacetime) :
    mfac (fT c hδ) q = ((mB c hδ q : ℝ) : ℂ) := by
  unfold mfac mB
  simp only [fT_apply]
  exact integral_ofReal

theorem mB_nonneg (c : Spacetime) {δ : ℝ} (hδ : 0 < δ) (q : Spacetime) : 0 ≤ mB c hδ q :=
  integral_nonneg fun _ => (bT c hδ).nonneg

theorem mB_pos (c : Spacetime) {δ : ℝ} (hδ : 0 < δ) : 0 < mB c hδ c := by
  have hc : Continuous fun t : ℝ => c - (EuclideanSpace.single timeAxis t : Spacetime) :=
    continuous_const.sub (by
      have : (fun t : ℝ => (EuclideanSpace.single timeAxis t : Spacetime)) =
          fun t => t • EuclideanSpace.single timeAxis (1 : ℝ) := by
        funext t; ext i; simp [EuclideanSpace.single_apply]
      have h2 : Continuous fun t : ℝ => t • (EuclideanSpace.single timeAxis (1 : ℝ) : Spacetime) := by
        fun_prop
      rwa [← this] at h2)
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    ((bT c hδ).continuous.comp hc) ?_ (fun t => (bT c hδ).nonneg) ?_
  · refine HasCompactSupport.intro (isCompact_Icc (a := -δ) (b := δ)) fun t ht => ?_
    refine (bT c hδ).zero_of_le_dist ?_
    have e : dist (c - (EuclideanSpace.single timeAxis t : Spacetime)) c = |t| := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, EuclideanSpace.norm_single, Real.norm_eq_abs]
    show δ ≤ _
    rw [e]
    by_contra hlt
    exact ht (abs_le.1 (not_le.1 hlt).le)
  · have : c - (EuclideanSpace.single timeAxis (0 : ℝ) : Spacetime) = c := by
      ext i; simp [EuclideanSpace.single_apply]
    show bT c hδ (c - EuclideanSpace.single timeAxis 0) ≠ 0
    rw [this, (bT c hδ).one_of_mem_closedBall (Metric.mem_closedBall_self (by
      show (0 : ℝ) ≤ δ / 2; positivity))]
    exact one_ne_zero

end SPhase
