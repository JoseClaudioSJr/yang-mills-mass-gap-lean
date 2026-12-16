import MassGapBridge.OSEuclid

/-!
# Phase 2.5, step 3 (part 4): sharp-time limit to the public Euclidean field

Time-rescaled tests `h^a(y) = a⁻¹ h(t/a, y⃗)` concentrate in time. After the linear change of
variables `t ↦ a t` on configuration space (determinant `∏ a_j`, no coordinates split),
`∫ Φ(x) ∏ h_j^{a_j}(x_j) dx = ∫ Φ(scale_a y) ∏ h_j(y_j) dy`, and dominated convergence sends
`a → 0`. For the OS heat matrix element, `Φ` is the public `wave` on the strictly ordered
imaginary times, so the limit is the `wave` at **purely imaginary** times, i.e. the public
`euclidean` field `T.correlation (some χ)` of the phase `χ` (the selected one if
`χ = T.selected`), smeared in space and integrated against the time profiles.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set Real YangMills YangMills.Hierarchy
  YangMillsMassGap MassGapBridge.Tube

/-! ## A. Time scaling -/

section Scaling

/-- Axis weights: `a` on the time axis, `1` on space axes. -/
def axW (a : ℝ) (k : Axis) : ℝ := if k = timeAxis then a else 1

/-- Diagonal map on coordinates. -/
def axD (a : ℝ) : (Axis → ℝ) →ₗ[ℝ] (Axis → ℝ) :=
  LinearMap.pi fun k => (axW a k • LinearMap.id).comp (LinearMap.proj k)

/-- Time scaling of one spacetime point. -/
def tscL (a : ℝ) : Spacetime →ₗ[ℝ] Spacetime :=
  ((WithLp.linearEquiv 2 ℝ (Axis → ℝ)).symm : (Axis → ℝ) →ₗ[ℝ] Spacetime) ∘ₗ axD a ∘ₗ
    ((WithLp.linearEquiv 2 ℝ (Axis → ℝ)).symm.symm : Spacetime →ₗ[ℝ] (Axis → ℝ))

theorem tscL_apply (a : ℝ) (x : Spacetime) (k : Axis) : tscL a x k = axW a k * x k := by
  simp [tscL, axD]

theorem det_tscL (a : ℝ) : LinearMap.det (tscL a) = a := by
  rw [tscL, LinearMap.det_conj, axD, LinearMap.det_pi]
  simp only [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
  simp [axW, Finset.prod_ite_eq']

theorem time_tscL (a : ℝ) (x : Spacetime) : time (tscL a x) = a * time x := by
  simp [time, tscL_apply, axW]

theorem spatial_tscL (a : ℝ) (x : Spacetime) : spatial (tscL a x) = spatial x := by
  ext i
  simp only [spatial, tscL_apply, axW]
  have : (i.castSucc : Axis) ≠ timeAxis := Fin.castSucc_ne_last i
  simp [this]

theorem tscL_tscL {a b : ℝ} (x : Spacetime) : tscL a (tscL b x) = tscL (a * b) x := by
  ext k
  simp only [tscL_apply, axW]
  split_ifs <;> ring

theorem tscL_one (x : Spacetime) : tscL 1 x = x := by
  ext k; simp [tscL_apply, axW]

/-- Time scaling of a configuration, point by point. -/
def scaleL (N : ℕ) (c : Fin N → ℝ) : Points N →ₗ[ℝ] Points N :=
  ((WithLp.linearEquiv 2 ℝ (Fin N → Spacetime)).symm : (Fin N → Spacetime) →ₗ[ℝ] Points N) ∘ₗ
    (LinearMap.pi fun j => (tscL (c j)).comp (LinearMap.proj j)) ∘ₗ
    ((WithLp.linearEquiv 2 ℝ (Fin N → Spacetime)).symm.symm : Points N →ₗ[ℝ] (Fin N → Spacetime))

theorem scaleL_apply {N : ℕ} (c : Fin N → ℝ) (x : Points N) (j : Fin N) :
    (scaleL N c x).ofLp j = tscL (c j) (x.ofLp j) := by
  simp [scaleL]

theorem det_scaleL {N : ℕ} (c : Fin N → ℝ) : LinearMap.det (scaleL N c) = ∏ j, c j := by
  rw [scaleL, LinearMap.det_conj, LinearMap.det_pi]
  simp [det_tscL]

theorem scaleL_inv {N : ℕ} {c : Fin N → ℝ} (hc : ∀ j, c j ≠ 0) (x : Points N) :
    scaleL N c⁻¹ (scaleL N c x) = x := by
  ext j : 1
  rw [scaleL_apply, scaleL_apply, tscL_tscL]
  simp [inv_mul_cancel₀ (hc j), tscL_one]

theorem injective_scaleL {N : ℕ} {c : Fin N → ℝ} (hc : ∀ j, c j ≠ 0) :
    Function.Injective (scaleL N c) :=
  Function.LeftInverse.injective (g := scaleL N c⁻¹) (scaleL_inv hc)

/-- **Linear change of variables.** -/
theorem integral_comp_scaleL {N : ℕ} {c : Fin N → ℝ} (hc : ∀ j, c j ≠ 0) (h : Points N → ℂ) :
    ∫ y : Points N, h (scaleL N c y) = |(∏ j, c j)⁻¹| • ∫ x : Points N, h x := by
  haveI : ContinuousSMul ℝ (Points N) := IsBoundedSMul.continuousSMul
  have hdet : LinearMap.det (scaleL N c) ≠ 0 := by
    rw [det_scaleL]; exact Finset.prod_ne_zero_iff.2 fun j _ => hc j
  have hemb := (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 (injective_scaleL hc))).measurableEmbedding
  rw [← hemb.integral_map, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
    integral_smul_measure, det_scaleL, ENNReal.toReal_ofReal (abs_nonneg _)]

theorem continuous_scaleL_param {N : ℕ} (y : Points N) :
    Continuous fun c : Fin N → ℝ => scaleL N c y := by
  have : (fun c : Fin N → ℝ => scaleL N c y) = fun c => WithLp.toLp 2 fun j =>
      (WithLp.toLp 2 fun k => axW (c j) k * y.ofLp j k : Spacetime) := by
    funext c; ext j k
    simp [scaleL_apply, tscL_apply]
  rw [this]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  simp only [axW]
  split_ifs
  · exact (continuous_apply j).mul continuous_const
  · exact continuous_const

/-- **Sharp-time limit (abstract).** For `Φ` bounded and continuous and `G` integrable,
`∫ Φ(scale_c y) G(y) dy → ∫ Φ(scale_0 y) G(y) dy` as `c → 0`. -/
theorem tendsto_integral_scaleL {N : ℕ} {Φ : Points N → ℂ} (hΦ : Continuous Φ) {B : ℝ}
    (hB : ∀ x, ‖Φ x‖ ≤ B) {G : Points N → ℂ} (hG : Integrable G) :
    Tendsto (fun c : Fin N → ℝ => ∫ y : Points N, Φ (scaleL N c y) * G y) (𝓝 0)
      (𝓝 (∫ y : Points N, Φ (scaleL N 0 y) * G y)) := by
  haveI : ContinuousSMul ℝ (Points N) := IsBoundedSMul.continuousSMul
  refine tendsto_integral_filter_of_dominated_convergence (fun y => B * ‖G y‖) ?_ ?_
    (hG.norm.const_mul B) ?_
  · refine Eventually.of_forall fun c => ?_
    exact ((hΦ.comp (LinearMap.continuous_of_finiteDimensional _)).aestronglyMeasurable).mul
      hG.aestronglyMeasurable
  · refine Eventually.of_forall fun c => Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  · refine Eventually.of_forall fun y => ?_
    exact ((hΦ.comp (continuous_scaleL_param y)).tendsto 0).mul_const _

end Scaling

/-! ## B. Rescaled tests -/

section Tests

/-- Time scaling as a continuous linear equivalence (identity at `a = 0`). -/
def tscE (a : ℝ) : Spacetime ≃L[ℝ] Spacetime :=
  if ha : a = 0 then ContinuousLinearEquiv.refl ℝ Spacetime else
    (LinearEquiv.ofLinear (tscL a) (tscL a⁻¹)
      (LinearMap.ext fun x => by
        show tscL a (tscL a⁻¹ x) = x
        rw [tscL_tscL, mul_inv_cancel₀ ha, tscL_one])
      (LinearMap.ext fun x => by
        show tscL a⁻¹ (tscL a x) = x
        rw [tscL_tscL, inv_mul_cancel₀ ha, tscL_one])).toContinuousLinearEquiv

theorem tscE_apply {a : ℝ} (ha : a ≠ 0) (x : Spacetime) : tscE a x = tscL a x := by
  simp [tscE, ha]

/-- The time-rescaled test `h^a(y) = a⁻¹ h(t / a, y⃗)`. -/
def rsc (a : ℝ) (h : TestFunction) : TestFunction :=
  ((a⁻¹ : ℝ) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (tscE a⁻¹) h

theorem rsc_apply {a : ℝ} (ha : a ≠ 0) (h : TestFunction) (y : Spacetime) :
    rsc a h y = ((a⁻¹ : ℝ) : ℂ) * h (tscL a⁻¹ y) := by
  simp [rsc, tscE_apply (inv_ne_zero ha)]

theorem conjugateTest_rsc (a : ℝ) (h : TestFunction) :
    conjugateTest (rsc a h) = rsc a (conjugateTest h) := by
  ext y
  simp [rsc, conjugateTest]

/-- Tensor of rescaled tests = rescaled tensor. -/
theorem tensorTest_rsc {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, w j ≠ 0) (k : Fin N → TestFunction)
    (x : Points N) :
    tensorTest (fun j => rsc (w j) (k j)) x =
      (((∏ j, w j)⁻¹ : ℝ) : ℂ) * tensorTest k (scaleL N w⁻¹ x) := by
  simp only [tensorTest, rsc_apply (hw _), Finset.prod_mul_distrib, scaleL_apply, Pi.inv_apply]
  congr 1
  push_cast
  rw [Finset.prod_inv_distrib]

end Tests

/-! ## C. The tube integral and its sharp-time limit -/

section Tube

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) {n : ℕ} (v : Fin n → T.labels.carrier)

/-- The strict-tube integral of the public `wave` against a tensor test. -/
def tubeInt (k : Fin n → TestFunction) (o : Fin n → ℂ) : ℂ :=
  ∫ x : Points n, S.wave n (cfg x 0 o) (spatialPoints x) v * tensorTest k x

theorem tubeInt_cast {n n' : ℕ} (h : n = n') (v : Fin n' → T.labels.carrier)
    (k : Fin n' → TestFunction) (o : Fin n' → ℂ) :
    tubeInt S v k o = tubeInt S (v ∘ Fin.cast h) (k ∘ Fin.cast h) (o ∘ Fin.cast h) := by
  subst h; rfl

theorem exists_wave_sep_bound {o : Fin n → ℂ} {δ : ℝ} (h : Separated o δ) :
    ∃ B, ∀ x : Points n, ‖S.wave n (cfg x 0 o) (spatialPoints x) v‖ ≤ B := by
  obtain ⟨m, K, -, hb⟩ := S.sliceGrowth n v
  have hγ1 : min δ 1 ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min h.1 one_pos, min_le_right _ _⟩
  refine ⟨K * (min δ 1)⁻¹ ^ m, fun x => ?_⟩
  have hg := hb (cfgHeight 0 o) (min δ 1) hγ1 (fun a b hab => by
      have h1 := h.2 a b hab
      simp only [cfgHeight, zero_im, zero_mul, zero_add]
      linarith [min_le_left δ 1])
    (x + timeShift (cfgShift 0 o))
  rwa [← cfg_eq_complexShift, spatialPoints_add_timeShift] at hg

theorem continuous_wave_sep {o : Fin n → ℂ} {δ : ℝ} (h : Separated o δ) :
    Continuous fun x : Points n => S.wave n (cfg x 0 o) (spatialPoints x) v := by
  have hc := S.continuous n v
  refine hc.comp_continuous (f := fun x : Points n => (cfg x 0 o, spatialPoints x)) ?_
    fun x => ⟨cfg_zero_mem_orderedTube x h, trivial⟩
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun j => ?_
    simp only [cfg, time]
    fun_prop
  · refine continuous_pi fun j => ?_
    simp only [spatialPoints, spatial]
    fun_prop

/-- **Rescaled tube integral.** For positive time scales `w`, the tube integral against the
rescaled tests is the tube integral of the time-compressed configuration. -/
theorem tubeInt_rsc {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) (k : Fin n → TestFunction)
    (o : Fin n → ℂ) :
    tubeInt S v (fun j => rsc (w j) (k j)) o =
      ∫ y : Points n, S.wave n (cfg (scaleL n w y) 0 o) (spatialPoints (scaleL n w y)) v *
        tensorTest k y := by
  have hw0 : ∀ j, w j ≠ 0 := fun j => (hw j).ne'
  have hP : 0 < ∏ j, w j := Finset.prod_pos fun j _ => hw j
  set Φ : Points n → ℂ := fun x => S.wave n (cfg x 0 o) (spatialPoints x) v
  have hcv := integral_comp_scaleL hw0 (fun x => Φ x * tensorTest k (scaleL n w⁻¹ x))
  simp only [scaleL_inv hw0] at hcv
  unfold tubeInt
  simp_rw [tensorTest_rsc hw0]
  change ∫ x, Φ x * ((((∏ j, w j)⁻¹ : ℝ) : ℂ) * tensorTest k (scaleL n w⁻¹ x)) =
    ∫ y, Φ (scaleL n w y) * tensorTest k y
  rw [hcv]
  simp_rw [mul_left_comm (Φ _)]
  rw [integral_const_mul, abs_of_pos (inv_pos.2 hP), Complex.real_smul]

/-- Admissible scale filter: `w → 0` with all `w_j > 0`. -/
abbrev scaleFilter (n : ℕ) : Filter (Fin n → ℝ) := 𝓝[{w | ∀ j, 0 < w j}] 0

/-- **Sharp-time limit of the tube integral.** -/
theorem tendsto_tubeInt_rsc {o : Fin n → ℂ} {δ : ℝ} (h : Separated o δ)
    (k : Fin n → TestFunction) :
    Tendsto (fun w : Fin n → ℝ => tubeInt S v (fun j => rsc (w j) (k j)) o) (scaleFilter n)
      (𝓝 (∫ y : Points n, S.wave n (cfg (scaleL n 0 y) 0 o) (spatialPoints (scaleL n 0 y)) v *
        tensorTest k y)) := by
  obtain ⟨B, hB⟩ := exists_wave_sep_bound S v h
  have hint : Integrable (tensorTest k) := by
    obtain ⟨f, hf, -⟩ := S.tensor n v k
    have : tensorTest k = f := funext fun x => (hf x).symm
    rw [this]; exact f.integrable
  have ht := tendsto_integral_scaleL (continuous_wave_sep S v h) hB hint
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (tubeInt_rsc S v hw k o).symm

end Tube

/-! ## D. Scale zero: purely imaginary times and the public Euclidean field -/

section Sharp

theorem cfg_scaleL_zero {n : ℕ} (y : Points n) (o : Fin n → ℂ) :
    cfg (scaleL n 0 y) 0 o = o := by
  funext j
  simp [cfg, scaleL_apply, time_tscL]

theorem spatialPoints_scaleL {n : ℕ} (c : Fin n → ℝ) (y : Points n) :
    spatialPoints (scaleL n c y) = spatialPoints y := by
  funext j
  simp [spatialPoints, scaleL_apply, spatial_tscL]

/-- The Euclidean configuration with times `τ` and the spatial points of `y`. -/
def eucPt {n : ℕ} (τ : Fin n → ℝ) (y : Points n) : Points n :=
  WithLp.toLp 2 fun j => tscL 0 (y.ofLp j) + EuclideanSpace.single timeAxis (τ j)

theorem time_eucPt {n : ℕ} (τ : Fin n → ℝ) (y : Points n) (j : Fin n) :
    time ((eucPt τ y).ofLp j) = τ j := by
  simp [eucPt, time, tscL_apply, axW]

theorem spatialPoints_eucPt {n : ℕ} (τ : Fin n → ℝ) (y : Points n) :
    spatialPoints (eucPt τ y) = spatialPoints y := by
  funext j
  ext i
  simp [spatialPoints, spatial, eucPt, tscL_apply, axW]

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- **Purely imaginary times = public Euclidean field.** For tag labels and strictly
ordered Euclidean times `τ`, the public `wave` at `iτ` is the Euclidean correlation of the
phase `χ` at the configuration `(τ, y⃗)` (`S.euclidean`). -/
theorem wave_imag_eq_correlation {n : ℕ} (tg : Fin n → T.Tag) {τ : Fin n → ℝ}
    (hτ : StrictMono τ) (y : Points n) :
    S.wave n (fun j => (τ j : ℂ) * I) (spatialPoints y)
        (fun k => T.toLabel (tg k).1 (tg k).2) =
      T.correlation (some χ) tg (eucPt τ y) := by
  have hord : StrictMono fun k => time ((eucPt τ y) k) := by
    intro a b hab
    simpa [time_eucPt] using hτ hab
  have he := S.euclidean n tg (eucPt τ y) hord
  have hi : imaginaryTimes (eucPt τ y) = fun j => (τ j : ℂ) * I := by
    funext j; simp only [imaginaryTimes, time_eucPt]
  rw [hi, spatialPoints_eucPt] at he
  exact he

end Sharp


/-! ## E. Rescaled words and the OS heat matrix element -/

section Words

/-- Time-rescale every letter of a word by `a`. -/
def scW {L : FieldLabels} (a : ℝ) (u : List (L.carrier × TestFunction)) :
    List (L.carrier × TestFunction) :=
  u.map fun p => (p.1, rsc a p.2)

theorem length_scW {L : FieldLabels} (a : ℝ) (u : List (L.carrier × TestFunction)) :
    (scW a u).length = u.length := by simp [scW]

/-- Left/right scale profile of a joint word. -/
def wt (m : ℕ) (a b : ℝ) (j : ℕ) : ℝ := if j < m then a else b

theorem gapOff_cast {n n' : ℕ} (h : n = n') (l : List (ℕ × ℂ)) (j : Fin n) :
    gapOff (n := n') l (Fin.cast h j) = gapOff (n := n) l j := by
  subst h; rfl

theorem re_gapOff_imagL {n : ℕ} (l : List (ℕ × ℝ)) (j : Fin n) :
    (gapOff (imagL l) j).re = 0 := by
  induction l with
  | nil => simp [gapOff, imagL]
  | cons p l ih =>
    simp only [imagL, List.map_cons] at ih ⊢
    simp only [gapOff, Pi.add_apply, add_re, blockOff]
    rw [ih]
    simp

theorem gapOff_imagL_eq {n : ℕ} (l : List (ℕ × ℝ)) :
    gapOff (n := n) (imagL l) = fun j => (((gapOff (n := n) (imagL l) j).im : ℝ) : ℂ) * I := by
  funext j
  apply Complex.ext <;> simp [re_gapOff_imagL]

theorem Separated.strictMono_im {n : ℕ} {o : Fin n → ℂ} {δ : ℝ} (h : Separated o δ) :
    StrictMono fun j => (o j).im := by
  intro a b hab
  have := h.2 a b hab
  have := h.1
  show (o a).im < (o b).im
  linarith

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (u u' : List (T.labels.carrier × TestFunction))

theorem leftWord_scW (a : ℝ) : leftWord A (scW a u) = scW a (leftWord A u) := by
  simp [leftWord, adjWord, scW, List.map_reverse, conjugateTest_rsc]

theorem wTest_eq_tensor (W : List (T.labels.carrier × TestFunction)) (x : Points W.length) :
    wTest S W x = tensorTest (wTests W) x :=
  (S.tensor _ (wLabels W) (wTests W)).choose_spec.1 x

theorem length_jWord_scW (a b : ℝ) :
    (jWord u u' (A := A)).length = (jWord (scW a u) (scW b u') (A := A)).length := by
  simp [leftWord, adjWord, scW]

/-- **Transfer.** The tube integral of the rescaled joint word is the tube integral of the
joint word with rescaled tests (scale `a` on the left block, `b` on the right block). -/
theorem tubeInt_scW (a b : ℝ) (l : List (ℕ × ℝ)) :
    tubeInt S (wLabels (jWord (scW a u) (scW b u') (A := A)))
        (wTests (jWord (scW a u) (scW b u') (A := A))) (gapOff (imagL l)) =
      tubeInt S (wLabels (jWord u u' (A := A)))
        (fun j => rsc (wt u.length a b j) (wTests (jWord u u' (A := A)) j))
        (gapOff (imagL l)) := by
  rw [tubeInt_cast S (length_jWord_scW u u' a b)]
  have hl : (leftWord A u).length = u.length := by simp [leftWord, adjWord]
  congr 1
  · funext j
    simp only [Function.comp, wLabels, List.get_eq_getElem, Fin.val_cast, leftWord, adjWord,
      List.getElem_append, scW, List.getElem_map, List.length_map, List.getElem_reverse,
      List.length_reverse]
    split_ifs <;> rfl
  · funext j
    simp only [Function.comp, wTests, List.get_eq_getElem, Fin.val_cast, leftWord, adjWord,
      List.getElem_append, scW, List.getElem_map, List.length_map, List.getElem_reverse,
      List.length_reverse, wt]
    split_ifs <;> simp [conjugateTest_rsc]
  · funext j
    exact gapOff_cast _ _ j

theorem tendsto_wt_scaleFilter (m N : ℕ) :
    Tendsto (fun p : ℝ × ℝ => fun j : Fin N => wt m p.1 p.2 j) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (scaleFilter N) := by
  rw [scaleFilter, tendsto_nhdsWithin_iff]
  constructor
  · rw [tendsto_pi_nhds]
    intro j
    by_cases hj : (j : ℕ) < m
    · simp only [wt, hj, if_true, Pi.zero_apply]
      exact tendsto_fst.mono_right nhdsWithin_le_nhds
    · simp only [wt, hj, if_false, Pi.zero_apply]
      exact tendsto_snd.mono_right nhdsWithin_le_nhds
  · filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    intro j
    by_cases hj : (j : ℕ) < m
    · simp only [wt, hj, if_true]; exact hp.1
    · simp only [wt, hj, if_false]; exact hp.2

/-- **Sharp-time limit of the OS heat matrix element.** Rescaling the letters of the left
and right words in time by `a, b → 0⁺`, the heat matrix element converges to the public
`wave` at the **purely imaginary** times `osCuts`, smeared in space only (the time profiles
enter through `∫ tensor`, the configuration being compressed to time zero). -/
theorem tendsto_osVec_heat_sharp (as as' : List ℝ) (hlen : as.length = u.length)
    (hlen' : as'.length = u'.length) (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun p : ℝ × ℝ =>
        inner ℂ (osVec A (scW p.1 u) as) (heatOp A s (osVec A (scW p.2 u') as')))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (∫ y : Points (jWord u u' (A := A)).length,
        S.wave _ (gapOff (imagL (osCuts u.length as as' s))) (spatialPoints y)
          (wLabels (jWord u u' (A := A))) * tensorTest (wTests (jWord u u' (A := A))) y)) := by
  obtain ⟨δ, hδ⟩ := osCuts_separated (n := (jWord u u' (A := A)).length) hlen hlen' has has' hs
    (length_jWord u u')
  have hlim := tendsto_tubeInt_rsc S (wLabels (jWord u u' (A := A))) hδ
    (wTests (jWord u u' (A := A)))
  simp only [cfg_scaleL_zero, spatialPoints_scaleL] at hlim
  refine (hlim.comp (tendsto_wt_scaleFilter u.length _)).congr' ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  have h := inner_osVec_heat_wave S (scW p.1 u) (scW p.2 u') as as'
    (by rw [length_scW]; exact hlen) (by rw [length_scW]; exact hlen') has has' hs
  simp_rw [wTest_eq_tensor S] at h
  change _ = tubeInt S _ _ _ at h
  rw [h, tubeInt_scW, length_scW]
  rfl

/-- Same for the Gram element (no heat). -/
theorem tendsto_osVec_sharp (as as' : List ℝ) (hlen : as.length = u.length)
    (hlen' : as'.length = u'.length) (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a) :
    Tendsto (fun p : ℝ × ℝ => inner ℂ (osVec A (scW p.1 u) as) (osVec A (scW p.2 u') as'))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (∫ y : Points (jWord u u' (A := A)).length,
        S.wave _ (gapOff (imagL (osCuts0 u.length as as'))) (spatialPoints y)
          (wLabels (jWord u u' (A := A))) * tensorTest (wTests (jWord u u' (A := A))) y)) := by
  obtain ⟨δ, hδ⟩ := osCuts0_separated (n := (jWord u u' (A := A)).length) hlen hlen' has has'
    (length_jWord u u')
  have hlim := tendsto_tubeInt_rsc S (wLabels (jWord u u' (A := A))) hδ
    (wTests (jWord u u' (A := A)))
  simp only [cfg_scaleL_zero, spatialPoints_scaleL] at hlim
  refine (hlim.comp (tendsto_wt_scaleFilter u.length _)).congr' ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  have h := inner_osVec_wave S (scW p.1 u) (scW p.2 u') as as'
    (by rw [length_scW]; exact hlen) (by rw [length_scW]; exact hlen') has has'
  simp_rw [wTest_eq_tensor S] at h
  change _ = tubeInt S _ _ _ at h
  rw [h, tubeInt_scW, length_scW]
  rfl

end Words

/-! ## F. Sharp OS vectors -/

section Vectors

/-- **Hilbert-space Cauchy criterion from a Gram limit.** If `⟨f p₁, f p₂⟩ → L` jointly, then
`f` converges. -/
theorem exists_tendsto_of_gram {β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {l : Filter β} [NeBot l] (f : β → E) {L : ℂ}
    (hG : Tendsto (fun p : β × β => inner ℂ (f p.1) (f p.2)) (l ×ˢ l) (𝓝 L)) :
    ∃ x, Tendsto f l (𝓝 x) := by
  have h11 := hG.comp ((tendsto_fst (f := l) (g := l)).prodMk (tendsto_fst (f := l) (g := l)))
  have h22 := hG.comp ((tendsto_snd (f := l) (g := l)).prodMk (tendsto_snd (f := l) (g := l)))
  have h12 := hG
  have hre : ∀ {g : β × β → ℂ}, Tendsto g (l ×ˢ l) (𝓝 L) →
      Tendsto (fun p => (g p).re) (l ×ˢ l) (𝓝 L.re) := fun hg =>
    (Complex.continuous_re.tendsto L).comp hg
  have hsq : Tendsto (fun p : β × β => ‖f p.1 - f p.2‖ ^ 2) (l ×ˢ l) (𝓝 0) := by
    have := ((hre h11).sub ((hre h12).const_mul 2)).add (hre h22)
    have h0 : L.re - 2 * L.re + L.re = 0 := by ring
    rw [h0] at this
    refine this.congr fun p => ?_
    simp only [Function.comp]
    rw [@norm_sub_sq ℂ, @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ]
    rfl
  have hn : Tendsto (fun p : β × β => ‖f p.1 - f p.2‖) (l ×ˢ l) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero] at this
    refine this.congr fun p => ?_
    simp [Real.sqrt_sq (norm_nonneg _)]
  have hc : Cauchy (l.map f) := by
    rw [cauchy_map_iff', Metric.uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
    simpa [Function.comp_def, dist_eq_norm] using hn
  exact cauchy_map_iff_exists_tendsto.1 hc

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (u u' : List (T.labels.carrier × TestFunction))

/-- **The sharp-time OS vector** `χ = lim_{a → 0⁺} osVec (u rescaled by a) as`. -/
def osSharp (A : WightmanTheory H T.labels) (u : List (T.labels.carrier × TestFunction))
    (as : List ℝ) : H.carrier :=
  limUnder (𝓝[>] (0 : ℝ)) fun a => osVec A (scW a u) as

include S in
/-- **Existence of the sharp OS vector** (no hypothesis beyond the public source). -/
theorem tendsto_osSharp (as : List ℝ) (hlen : as.length = u.length) (has : ∀ a ∈ as, 0 < a) :
    Tendsto (fun a => osVec A (scW a u) as) (𝓝[>] 0) (𝓝 (osSharp A u as)) := by
  obtain ⟨x, hx⟩ := exists_tendsto_of_gram (fun a => osVec A (scW a u) as)
    (tendsto_osVec_sharp S u u as as hlen hlen has has)
  rw [osSharp, hx.limUnder_eq]
  exact hx

/-- **Central identity (heat form).** `⟨χ_u, e^{-sH} χ_{u'}⟩` is the public `wave` at the
strictly ordered purely imaginary times `osCuts`, integrated against the tensor test of
`adj(u)ʳᵉᵛ ++ u'` (time profiles and spatial smearing). -/
theorem inner_osSharp_heat (as as' : List ℝ) (hlen : as.length = u.length)
    (hlen' : as'.length = u'.length) (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a)
    {s : ℝ} (hs : 0 < s) :
    inner ℂ (osSharp A u as) (heatOp A s (osSharp A u' as')) =
      ∫ y : Points (jWord u u' (A := A)).length,
        S.wave _ (gapOff (imagL (osCuts u.length as as' s))) (spatialPoints y)
          (wLabels (jWord u u' (A := A))) * tensorTest (wTests (jWord u u' (A := A))) y := by
  have h1 := (tendsto_osSharp S u as hlen has).comp
    (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have h2 := ((heatCLM A hs).continuous.tendsto _).comp
    ((tendsto_osSharp S u' as' hlen' has').comp
      (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ))))
  have hlim := Filter.Tendsto.inner (𝕜 := ℂ) h1 h2
  simp only [Function.comp_def, heatCLM_apply] at hlim
  exact tendsto_nhds_unique hlim (tendsto_osVec_heat_sharp S u u' as as' hlen hlen' has has' hs)

/-- **Central identity (Gram form).** In particular `‖χ_u‖²` is the sharp Euclidean value of
`adj(u)ʳᵉᵛ ++ u`: the OS Gram kernel is positive because it **is** a Gram matrix of
vectors. -/
theorem inner_osSharp (as as' : List ℝ) (hlen : as.length = u.length)
    (hlen' : as'.length = u'.length) (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a) :
    inner ℂ (osSharp A u as) (osSharp A u' as') =
      ∫ y : Points (jWord u u' (A := A)).length,
        S.wave _ (gapOff (imagL (osCuts0 u.length as as'))) (spatialPoints y)
          (wLabels (jWord u u' (A := A))) * tensorTest (wTests (jWord u u' (A := A))) y := by
  have h1 := (tendsto_osSharp S u as hlen has).comp
    (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have h2 := (tendsto_osSharp S u' as' hlen' has').comp
      (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have hlim := Filter.Tendsto.inner (𝕜 := ℂ) h1 h2
  simp only [Function.comp_def] at hlim
  exact tendsto_nhds_unique hlim (tendsto_osVec_sharp S u u' as as' hlen hlen' has has')

end Vectors

/-! ## G. Identification with the public Euclidean correlation -/

section Correlation

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (u u' : List (T.labels.carrier × TestFunction))

/-- Euclidean times of the OS heat configuration. -/
def osTimes (n m : ℕ) (as as' : List ℝ) (s : ℝ) : Fin n → ℝ :=
  fun j => (gapOff (n := n) (imagL (osCuts m as as' s)) j).im

include S in
/-- **Euclidean correlation = heat matrix element (success criterion B).** If the labels of
`adj(u)ʳᵉᵛ ++ u'` are tag labels `tg`, then `⟨χ_u, e^{-sH} χ_{u'}⟩` is the public Euclidean
correlation `T.correlation (some χ) tg` of the phase `χ` at the configurations with the
strictly ordered times `osTimes` and spatial points `y⃗`, integrated against the tensor test.
For `χ = T.selected` this is the selected phase. -/
theorem inner_osSharp_heat_correlation (as as' : List ℝ) (hlen : as.length = u.length)
    (hlen' : as'.length = u'.length) (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a)
    {s : ℝ} (hs : 0 < s) (tg : Fin (jWord u u' (A := A)).length → T.Tag)
    (htg : wLabels (jWord u u' (A := A)) = fun k => T.toLabel (tg k).1 (tg k).2) :
    inner ℂ (osSharp A u as) (heatOp A s (osSharp A u' as')) =
      ∫ y : Points (jWord u u' (A := A)).length,
        T.correlation (some χ) tg (eucPt (osTimes _ u.length as as' s) y) *
          tensorTest (wTests (jWord u u' (A := A))) y := by
  obtain ⟨δ, hδ⟩ := osCuts_separated (n := (jWord u u' (A := A)).length) hlen hlen' has has' hs
    (length_jWord u u')
  rw [inner_osSharp_heat S u u' as as' hlen hlen' has has' hs]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [gapOff_imagL_eq, htg, wave_imag_eq_correlation S tg hδ.strictMono_im y]
  rfl

include S in
/-- The joint word of two stress-trace words has only stress-trace labels (public
`traceAdjoint`). -/
theorem wLabels_jWord_trace
    (hu : ∀ p ∈ u, p.1 = T.toLabel 4 T.stressTrace)
    (hu' : ∀ p ∈ u', p.1 = T.toLabel 4 T.stressTrace) :
    wLabels (jWord u u' (A := A)) = fun _ => T.toLabel 4 T.stressTrace := by
  funext j
  simp only [wLabels, List.get_eq_getElem, jWord, leftWord, adjWord, List.getElem_append,
    List.getElem_reverse, List.getElem_map, List.length_reverse, List.length_map]
  split_ifs
  · rw [hu _ (List.getElem_mem _), S.traceAdjoint]
  · exact hu' _ (List.getElem_mem _)

include S in
/-- **Concrete instance (stress-trace words).** For words of stress-trace fields
`Θ = Σ_μ T_μμ` the heat matrix element is the public Euclidean correlation of `Θ`, with no
extra hypothesis. -/
theorem inner_osSharp_heat_trace (as as' : List ℝ) (hlen : as.length = u.length)
    (hlen' : as'.length = u'.length) (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a)
    {s : ℝ} (hs : 0 < s)
    (hu : ∀ p ∈ u, p.1 = T.toLabel 4 T.stressTrace)
    (hu' : ∀ p ∈ u', p.1 = T.toLabel 4 T.stressTrace) :
    inner ℂ (osSharp A u as) (heatOp A s (osSharp A u' as')) =
      ∫ y : Points (jWord u u' (A := A)).length,
        T.correlation (some χ) (fun _ => ⟨4, T.stressTrace⟩)
          (eucPt (osTimes _ u.length as as' s) y) *
          tensorTest (wTests (jWord u u' (A := A))) y :=
  inner_osSharp_heat_correlation S u u' as as' hlen hlen' has has' hs _
    (wLabels_jWord_trace S u u' hu hu')

end Correlation

/-! ## H. Centered (truncated) form -/

section Centered

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (u u' : List (T.labels.carrier × TestFunction))

theorem osVec_nil : osVec A [] [] = A.fields.vacuum.1 := rfl

theorem osSharp_nil : osSharp A [] [] = A.fields.vacuum.1 :=
  (tendsto_const_nhds (x := A.fields.vacuum.1) (f := 𝓝[>] (0 : ℝ))).limUnder_eq

include S in
/-- `e^{-sH} Ω = Ω` (vacuum invariance, `∫ K_s = 1`). -/
theorem heatOp_vacuum {s : ℝ} (hs : 0 < s) : heatOp A s A.fields.vacuum.1 = A.fields.vacuum.1 := by
  have h : ∀ w, heatIntegrand A s A.fields.vacuum.1 w = (cauchyK s w : ℂ) • A.fields.vacuum.1 := by
    intro w
    rw [heatIntegrand, translate_vacuum A S.axioms.w2]
  rw [heatOp]
  simp_rw [h]
  rw [integral_smul_const, integral_complex_ofReal, integral_cauchyK hs, ofReal_one, one_smul]

/-- The centered sharp OS vector `χ − ⟨Ω, χ⟩ Ω`. -/
def osCent (A : WightmanTheory H T.labels) (u : List (T.labels.carrier × TestFunction))
    (as : List ℝ) : H.carrier :=
  osSharp A u as - inner ℂ A.fields.vacuum.1 (osSharp A u as) • A.fields.vacuum.1

include S in
theorem inner_vacuum_osCent (as : List ℝ) : inner ℂ A.fields.vacuum.1 (osCent A u as) = 0 := by
  have hΩ : inner ℂ A.fields.vacuum.1 A.fields.vacuum.1 = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, S.axioms.w1.domain.normalizedVacuum]; simp
  rw [osCent, inner_sub_right, inner_smul_right, hΩ, mul_one, sub_self]

include S in
/-- **Truncation.** `⟨χᶜ_u, e^{-sH} χᶜ_{u'}⟩ = ⟨χ_u, e^{-sH} χ_{u'}⟩ − conj⟨Ω, χ_u⟩ ⟨Ω, χ_{u'}⟩`. -/
theorem inner_osCent_heat (as as' : List ℝ) {s : ℝ} (hs : 0 < s) :
    inner ℂ (osCent A u as) (heatOp A s (osCent A u' as')) =
      inner ℂ (osSharp A u as) (heatOp A s (osSharp A u' as')) -
        (starRingEnd ℂ) (inner ℂ A.fields.vacuum.1 (osSharp A u as)) *
          inner ℂ A.fields.vacuum.1 (osSharp A u' as') := by
  have hΩ1 : inner ℂ A.fields.vacuum.1 A.fields.vacuum.1 = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, S.axioms.w1.domain.normalizedVacuum]; simp
  have hEΩ1 := heatOp_vacuum S hs
  have hsym : ∀ v w : H.carrier, inner ℂ (heatOp A s v) w = inner ℂ v (heatOp A s w) := by
    intro v w
    have := heatCLM_isSymmetric S.axioms.w0 hs v w
    simpa [heatCLM_apply] using this
  rw [osCent, osCent]
  generalize A.fields.vacuum.1 = Ω at hΩ1 hEΩ1 ⊢
  generalize osSharp A u as = x
  generalize osSharp A u' as' = y
  have hlin : heatOp A s (y - inner ℂ Ω y • Ω) = heatOp A s y - inner ℂ Ω y • Ω := by
    rw [← heatCLM_apply hs, map_sub, map_smul, heatCLM_apply, heatCLM_apply, hEΩ1]
  have hΩy : inner ℂ Ω (heatOp A s y) = inner ℂ Ω y := by rw [← hsym, hEΩ1]
  have hxΩ : inner ℂ x Ω = (starRingEnd ℂ) (inner ℂ Ω x) := (inner_conj_symm x Ω).symm
  rw [hlin]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hΩ1, hΩy, hxΩ]
  ring

include S in
/-- The one-sided sharp value `⟨Ω, χ_u⟩` is the sharp Gram element of the empty word with
`u`. -/
theorem inner_vacuum_osSharp (as : List ℝ) (hlen : as.length = u.length)
    (has : ∀ a ∈ as, 0 < a) :
    inner ℂ A.fields.vacuum.1 (osSharp A u as) =
      ∫ y : Points (jWord [] u (A := A)).length,
        S.wave _ (gapOff (imagL (osCuts0 0 [] as))) (spatialPoints y)
          (wLabels (jWord [] u (A := A))) * tensorTest (wTests (jWord [] u (A := A))) y := by
  rw [← osSharp_nil (A := A)]
  exact inner_osSharp S [] u [] as rfl hlen (by simp) has

end Centered

end MassGapBridge.Euclid
