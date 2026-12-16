import MassGapBridge.PartialBoundary

/-!
# Partial boundary values of the public continuation (Block 9E infrastructure, part 2)

For a phase source `S` (public `PhaseSource`), labels `v`, an offset `o : Fin n → ℂ` with
monotone imaginary parts and a Schwartz test `f` on `Points n`, put

`A_f(ζ) = ∫ wave(time(x_j) + ζ·j + o_j ; spatial x) f(x) dx`.

For `Im ζ > 0` the configuration lies in the ordered tube. This file proves:

* geometry: the configuration is a public `complexShift` of a translated real configuration;
* the `sliceGrowth` bound **uniform in `x` and in `o`**, integrability, and
  `‖A_f(ζ)‖ ≤ K (Im ζ)^{-m} ‖f‖₁` on the strip `0 < Im ζ ≤ 1`;
* holomorphy of `A_f` on the upper half-plane (differentiation under the integral with a
  Cauchy estimate);
* the derivative identity `A_f' = A_{D f}`, `D f = -∂_e f`, `e` the step direction
  (real translation of `ζ` is translation of the test);
* `exists_partialLimit_waveInt`: the vertical limit `L` exists with
  `‖A_f(x + i y) - L x‖ ≤ M y`, `M` **independent of the offset `o`**.

Not proved here: identification of `L` with the public `surface`/`boundary` data, the
offset-holomorphic family, or any statement about decay. Nothing here is uniform in `N` or `p`.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Tube

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy
open scoped LineDeriv SchwartzMap

/-! ## Geometry -/

section Geometry

variable {n : ℕ}

/-- The ordered tube is open. -/
theorem isOpen_orderedTube : IsOpen (orderedTube n) := by
  have : orderedTube n = ⋂ a : Fin n, ⋂ b : Fin n, ⋂ (_ : a < b),
      {z : ComplexTimes n | (z a).im < (z b).im} := by
    ext z; simp [orderedTube, StrictMono]
  rw [this]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
    isOpen_iInter_of_finite fun _ => isOpen_lt ?_ ?_ <;> fun_prop

/-- The configuration `time(x_j) + ζ j + o_j`. -/
def cfg (x : Points n) (ζ : ℂ) (o : Fin n → ℂ) : ComplexTimes n :=
  fun j => (time (x.ofLp j) : ℂ) + ζ * (j : ℕ) + o j

/-- Real translation of every point in time. -/
def timeShift (c : Fin n → ℝ) : Points n :=
  WithLp.toLp 2 fun j => EuclideanSpace.single timeAxis (c j)

theorem time_add_timeShift (x : Points n) (c : Fin n → ℝ) (j : Fin n) :
    time ((x + timeShift c).ofLp j) = time (x.ofLp j) + c j := by
  simp [timeShift, time]

theorem spatialPoints_add_timeShift (x : Points n) (c : Fin n → ℝ) :
    spatialPoints (x + timeShift c) = spatialPoints x := by
  funext j
  ext k
  simp [spatialPoints, spatial, timeShift, timeAxis]
  intro h
  exact absurd h (Fin.castSucc_lt_last k).ne

/-- Heights of the configuration. -/
def cfgHeight (ζ : ℂ) (o : Fin n → ℂ) : Fin n → ℝ := fun j => ζ.im * (j : ℕ) + (o j).im

/-- Real shift of the configuration. -/
def cfgShift (ζ : ℂ) (o : Fin n → ℂ) : Fin n → ℝ := fun j => ζ.re * (j : ℕ) + (o j).re

/-- The configuration is a public `complexShift` of a translated real configuration. -/
theorem cfg_eq_complexShift (x : Points n) (ζ : ℂ) (o : Fin n → ℂ) :
    cfg x ζ o = complexShift 1 (cfgHeight ζ o) (x + timeShift (cfgShift ζ o)) := by
  funext j
  simp only [cfg, complexShift, time_add_timeShift, cfgHeight, cfgShift]
  apply Complex.ext <;> simp; ring

/-- Monotone imaginary parts of the offset. -/
def MonoIm (o : Fin n → ℂ) : Prop := Monotone fun j => (o j).im

theorem cfgHeight_gap {ζ : ℂ} {o : Fin n → ℂ} (ho : MonoIm o) {a b : Fin n} (hab : a < b)
    (hz : 0 ≤ ζ.im) : ζ.im ≤ cfgHeight ζ o b - cfgHeight ζ o a := by
  simp only [cfgHeight]
  have h1 : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hab
  have h2 : (o a).im ≤ (o b).im := ho hab.le
  nlinarith

theorem cfg_mem_orderedTube (x : Points n) {ζ : ℂ} (hz : 0 < ζ.im) {o : Fin n → ℂ}
    (ho : MonoIm o) : cfg x ζ o ∈ orderedTube n := by
  intro a b hab
  have := cfgHeight_gap ho hab hz.le
  simp only [cfg, cfgHeight] at this ⊢
  simp
  linarith

end Geometry

/-! ## Uniform bounds from `sliceGrowth` -/

section Bounds

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) {n : ℕ} (v : Fin n → T.labels.carrier)

/-- **Uniform bound.** For `0 < Im ζ ≤ 1` and monotone offset imaginary parts, the
continued function at the configuration is bounded by `K (Im ζ)^{-m}`, uniformly in `x`
and `o`. -/
theorem exists_wave_bound : ∃ K : ℝ, 0 ≤ K ∧ ∃ m : ℕ, ∀ (x : Points n) (ζ : ℂ)
    (o : Fin n → ℂ), MonoIm o → 0 < ζ.im → ζ.im ≤ 1 →
    ‖S.wave n (cfg x ζ o) (spatialPoints x) v‖ ≤ K * ζ.im⁻¹ ^ m := by
  obtain ⟨m, K, hK, hb⟩ := S.sliceGrowth n v
  refine ⟨K, hK, m, fun x ζ o ho hz hz1 => ?_⟩
  have h := hb (cfgHeight ζ o) ζ.im ⟨hz, hz1⟩ (fun a b hab => cfgHeight_gap ho hab hz.le)
    (x + timeShift (cfgShift ζ o))
  rwa [← cfg_eq_complexShift, spatialPoints_add_timeShift] at h

/-- **Uniform bound on the whole half-plane**: `K (min(Im ζ, 1))^{-m}`. -/
theorem exists_wave_bound' : ∃ K : ℝ, 0 ≤ K ∧ ∃ m : ℕ, ∀ (x : Points n) (ζ : ℂ)
    (o : Fin n → ℂ), MonoIm o → 0 < ζ.im →
    ‖S.wave n (cfg x ζ o) (spatialPoints x) v‖ ≤ K * (min ζ.im 1)⁻¹ ^ m := by
  obtain ⟨m, K, hK, hb⟩ := S.sliceGrowth n v
  refine ⟨K, hK, m, fun x ζ o ho hz => ?_⟩
  have hg : min ζ.im 1 ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min hz one_pos, min_le_right _ _⟩
  have h := hb (cfgHeight ζ o) (min ζ.im 1) hg
    (fun a b hab => (min_le_left _ _).trans (cfgHeight_gap ho hab hz.le))
    (x + timeShift (cfgShift ζ o))
  rwa [← cfg_eq_complexShift, spatialPoints_add_timeShift] at h

theorem continuous_wave_cfg {ζ : ℂ} (hz : 0 < ζ.im) {o : Fin n → ℂ} (ho : MonoIm o) :
    Continuous fun x : Points n => S.wave n (cfg x ζ o) (spatialPoints x) v := by
  have hc := S.continuous n v
  refine hc.comp_continuous (f := fun x : Points n => (cfg x ζ o, spatialPoints x)) ?_
    fun x => ⟨cfg_mem_orderedTube x hz ho, trivial⟩
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun j => ?_
    simp only [cfg, time]
    fun_prop
  · refine continuous_pi fun j => ?_
    simp only [spatialPoints, spatial]
    fun_prop

/-- The smeared continuation `A_f(ζ)`. -/
def waveInt (o : Fin n → ℂ) (f : Reconstruction.JointTest n) (ζ : ℂ) : ℂ :=
  ∫ x : Points n, S.wave n (cfg x ζ o) (spatialPoints x) v * f x

theorem integrable_waveInt {ζ : ℂ} (hz : 0 < ζ.im) (hz1 : ζ.im ≤ 1) {o : Fin n → ℂ}
    (ho : MonoIm o) (f : Reconstruction.JointTest n) :
    Integrable fun x : Points n => S.wave n (cfg x ζ o) (spatialPoints x) v * f x := by
  obtain ⟨K, -, m, hb⟩ := exists_wave_bound S v
  exact f.integrable.bdd_mul (continuous_wave_cfg S v hz ho).aestronglyMeasurable
    (c := K * ζ.im⁻¹ ^ m) (Eventually.of_forall fun x => hb x ζ o ho hz hz1)

/-- `‖A_f(ζ)‖ ≤ K (Im ζ)^{-m} ‖f‖₁` on the strip. -/
theorem norm_waveInt_le {K : ℝ} {m : ℕ} (hb : ∀ (x : Points n) (ζ : ℂ)
    (o : Fin n → ℂ), MonoIm o → 0 < ζ.im → ζ.im ≤ 1 →
    ‖S.wave n (cfg x ζ o) (spatialPoints x) v‖ ≤ K * ζ.im⁻¹ ^ m)
    {ζ : ℂ} (hz : 0 < ζ.im) (hz1 : ζ.im ≤ 1) {o : Fin n → ℂ} (ho : MonoIm o)
    (f : Reconstruction.JointTest n) :
    ‖waveInt S v o f ζ‖ ≤ K * ζ.im⁻¹ ^ m * ∫ x, ‖f x‖ := by
  unfold waveInt
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (f.integrable.norm.const_mul _)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x ζ o ho hz hz1) (norm_nonneg _)

theorem integrable_waveInt' {ζ : ℂ} (hz : 0 < ζ.im) {o : Fin n → ℂ}
    (ho : MonoIm o) (f : Reconstruction.JointTest n) :
    Integrable fun x : Points n => S.wave n (cfg x ζ o) (spatialPoints x) v * f x := by
  obtain ⟨K, -, m, hb⟩ := exists_wave_bound' S v
  exact f.integrable.bdd_mul (continuous_wave_cfg S v hz ho).aestronglyMeasurable
    (c := K * (min ζ.im 1)⁻¹ ^ m) (Eventually.of_forall fun x => hb x ζ o ho hz)

/-! ## Holomorphy in `ζ` -/

theorem differentiableAt_wave_cfg (x : Points n) {ζ : ℂ} (hz : 0 < ζ.im) {o : Fin n → ℂ}
    (ho : MonoIm o) :
    DifferentiableAt ℂ (fun w : ℂ => S.wave n (cfg x w o) (spatialPoints x) v) ζ := by
  have hW := (S.holomorphic n v (spatialPoints x)).differentiableAt
    (isOpen_orderedTube.mem_nhds (cfg_mem_orderedTube x hz ho))
  have hc : DifferentiableAt ℂ (fun w : ℂ => cfg x w o) ζ := by
    refine differentiableAt_pi.2 fun j => ?_
    simp only [cfg]
    fun_prop
  exact hW.comp ζ hc

/-- Cauchy estimate for the `ζ`-derivative, uniform in `x` and `o`. -/
theorem norm_deriv_wave_le {K : ℝ} {m : ℕ} (hK : 0 ≤ K) (hb : ∀ (x : Points n) (ζ : ℂ)
    (o : Fin n → ℂ), MonoIm o → 0 < ζ.im →
    ‖S.wave n (cfg x ζ o) (spatialPoints x) v‖ ≤ K * (min ζ.im 1)⁻¹ ^ m)
    (x : Points n) {o : Fin n → ℂ} (ho : MonoIm o) {δ : ℝ} (hδ : 0 < δ) {ζ : ℂ}
    (hz : δ ≤ ζ.im) :
    ‖deriv (fun w : ℂ => S.wave n (cfg x w o) (spatialPoints x) v) ζ‖ ≤
      K * (min (δ / 2) 1)⁻¹ ^ m / (δ / 2) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have him : ∀ u ∈ Metric.closedBall ζ (δ / 2), δ / 2 ≤ u.im := by
    intro u hu
    have h1 : |u.im - ζ.im| ≤ ‖u - ζ‖ := by rw [← sub_im]; exact abs_im_le_norm _
    have h2 : ‖u - ζ‖ ≤ δ / 2 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hu
    have := neg_abs_le (u.im - ζ.im)
    linarith
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ2 ?_ ?_
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball ζ hδ2.ne']
    intro u hu
    exact (differentiableAt_wave_cfg S v x (hδ2.trans_le (him u hu)) ho).differentiableWithinAt
  · intro u hu
    have hu' : δ / 2 ≤ u.im := him u (Metric.sphere_subset_closedBall hu)
    refine (hb x u o ho (hδ2.trans_le hu')).trans ?_
    have hmin : min (δ / 2) 1 ≤ min u.im 1 := min_le_min_right _ hu'
    have hpos : 0 < min (δ / 2) 1 := lt_min hδ2 one_pos
    have : (min u.im 1)⁻¹ ≤ (min (δ / 2) 1)⁻¹ := inv_anti₀ hpos hmin
    have h0 : 0 ≤ (min u.im 1)⁻¹ := inv_nonneg.2 (hpos.le.trans hmin)
    gcongr

/-- Measurability of `x ↦ ∂_ζ wave(cfg x ζ o) · f(x)` (limit of continuous slopes). -/
theorem aestronglyMeasurable_deriv_wave {ζ : ℂ} (hz : 0 < ζ.im) {o : Fin n → ℂ}
    (ho : MonoIm o) (f : Reconstruction.JointTest n) :
    AEStronglyMeasurable (fun x : Points n =>
      deriv (fun w : ℂ => S.wave n (cfg x w o) (spatialPoints x) v) ζ * f x) := by
  set b : ℕ → ℂ := fun k => ζ + ((k : ℂ) + 1)⁻¹
  have hbim : ∀ k, (b k).im = ζ.im := by
    intro k; simp only [b, add_im]
    have : (((k : ℂ) + 1)⁻¹).im = 0 := by
      rw [show (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) by push_cast; ring, ← ofReal_inv, ofReal_im]
    rw [this, add_zero]
  have hbt : Tendsto b atTop (𝓝[≠] ζ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have h0 : Tendsto (fun k : ℕ => ((k : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
        simpa [one_div] using this
      simpa [b] using (tendsto_const_nhds (x := ζ)).add h0
    · show b k ≠ ζ
      simp only [b, ne_eq, add_eq_left, inv_eq_zero]
      exact_mod_cast Nat.succ_ne_zero k
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun k x => slope (fun w : ℂ => S.wave n (cfg x w o) (spatialPoints x) v) ζ (b k) * f x)
    (fun k => ?_) (Eventually.of_forall fun x => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    simp only [slope_def_field]
    refine Continuous.mul (Continuous.div_const ?_ _) f.continuous
    exact (continuous_wave_cfg S v (by rw [hbim]; exact hz) ho).sub
      (continuous_wave_cfg S v hz ho)
  · have hd := (differentiableAt_wave_cfg S v x hz ho).hasDerivAt
    exact ((hasDerivAt_iff_tendsto_slope.1 hd).comp hbt).mul_const _

/-- **Holomorphy of `A_f` in `ζ`** with derivative `∫ ∂_ζ wave · f`. -/
theorem hasDerivAt_waveInt_aux {o : Fin n → ℂ} (ho : MonoIm o)
    (f : Reconstruction.JointTest n) {ζ₀ : ℂ} (hz₀ : 0 < ζ₀.im) :
    HasDerivAt (waveInt S v o f)
      (∫ x, deriv (fun w : ℂ => S.wave n (cfg x w o) (spatialPoints x) v) ζ₀ * f x) ζ₀ := by
  obtain ⟨K, hK, m, hb⟩ := exists_wave_bound' S v
  set δ : ℝ := ζ₀.im / 2
  have hδ : 0 < δ := half_pos hz₀
  have him : ∀ ζ ∈ Metric.ball ζ₀ δ, δ ≤ ζ.im := by
    intro ζ hζ
    have h1 : |ζ.im - ζ₀.im| ≤ ‖ζ - ζ₀‖ := by rw [← sub_im]; exact abs_im_le_norm _
    have h2 : ‖ζ - ζ₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hζ
    have := neg_abs_le (ζ.im - ζ₀.im)
    simp only [δ] at *
    linarith
  set Dc : ℝ := K * (min (δ / 2) 1)⁻¹ ^ m / (δ / 2)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun ζ x => S.wave n (cfg x ζ o) (spatialPoints x) v * f x)
    (F' := fun ζ x => deriv (fun w : ℂ => S.wave n (cfg x w o) (spatialPoints x) v) ζ * f x)
    (bound := fun x => Dc * ‖f x‖) (x₀ := ζ₀) (Metric.ball_mem_nhds ζ₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds ζ₀ hδ) fun ζ hζ =>
      (integrable_waveInt' S v (hδ.trans_le (him ζ hζ)) ho f).aestronglyMeasurable)
    (integrable_waveInt' S v hz₀ ho f)
    (aestronglyMeasurable_deriv_wave S v hz₀ ho f)
    (Eventually.of_forall fun x ζ hζ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_deriv_wave_le S v hK hb x ho hδ (him ζ hζ))
        (norm_nonneg _))
    (f.integrable.norm.const_mul _)
    (Eventually.of_forall fun x ζ hζ =>
      ((differentiableAt_wave_cfg S v x (hδ.trans_le (him ζ hζ)) ho).hasDerivAt).mul_const _)
  exact hd.2

end Bounds

/-! ## Real translations and the derivative identity `A_f' = -A_{∂_e f}` -/

section Translation

variable {n : ℕ}

/-- The step direction `e`: point `j` is moved by `j` in time. -/
def stepDir : Points n := timeShift fun j => ((j : ℕ) : ℝ)

theorem smul_stepDir (s : ℝ) :
    s • (stepDir : Points n) = timeShift fun j => s * ((j : ℕ) : ℝ) := by
  ext j k
  simp [stepDir, timeShift]

theorem cfg_add_ofReal (x : Points n) (ζ : ℂ) (o : Fin n → ℂ) (s : ℝ) :
    cfg x (ζ + s) o = cfg (x + s • stepDir) ζ o := by
  funext j
  simp only [cfg, smul_stepDir, time_add_timeShift]
  push_cast; ring

theorem spatialPoints_add_smul_stepDir (x : Points n) (s : ℝ) :
    spatialPoints (x + s • stepDir) = spatialPoints x := by
  rw [smul_stepDir, spatialPoints_add_timeShift]

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Schwartz decay is uniform under bounded translations. -/
theorem schwartz_translate_bound (g : 𝓢(E, ℂ)) (e : E) :
    ∃ C : ℝ, ∀ (y : E) (s : ℝ), |s| ≤ 1 →
      ‖g (y - s • e)‖ ≤
        C * (1 + ‖y‖) ^ (-(((Module.finrank ℝ E + 1 : ℕ)) : ℝ)) := by
  set N : ℕ := Module.finrank ℝ E + 1
  set B : ℝ := 2 ^ N * (Finset.Iic (N, 0)).sup
    (fun m => SchwartzMap.seminorm ℂ m.1 m.2) g
  refine ⟨(1 + ‖e‖) ^ N * B, fun y s hs => ?_⟩
  set z := y - s • e
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0))
    (k := N) (n := 0) le_rfl le_rfl g z
  rw [norm_iteratedFDeriv_zero] at h1
  have hy : 1 + ‖y‖ ≤ (1 + ‖e‖) * (1 + ‖z‖) := by
    have ha : ‖y‖ ≤ ‖z‖ + ‖s • e‖ := by
      calc ‖y‖ = ‖z + s • e‖ := by rw [sub_add_cancel]
        _ ≤ ‖z‖ + ‖s • e‖ := norm_add_le _ _
    have hb : ‖s • e‖ ≤ ‖e‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hs
    nlinarith [norm_nonneg e, norm_nonneg z]
  have hpos : 0 < 1 + ‖y‖ := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  calc ‖g z‖ * (1 + ‖y‖) ^ N ≤ ‖g z‖ * ((1 + ‖e‖) * (1 + ‖z‖)) ^ N := by gcongr
    _ = (1 + ‖e‖) ^ N * ((1 + ‖z‖) ^ N * ‖g z‖) := by rw [mul_pow]; ring
    _ ≤ (1 + ‖e‖) ^ N * B := by gcongr

/-- Differentiation of a bounded weight against a translated Schwartz test. -/
theorem hasDerivAt_translate_integral (W : E → ℂ) (hW : AEStronglyMeasurable W μ)
    {Bw : ℝ} (hb : ∀ y, ‖W y‖ ≤ Bw) (f : 𝓢(E, ℂ)) (e : E) :
    HasDerivAt (fun s : ℝ => ∫ y, W y * f (y - s • e) ∂μ)
      (-∫ y, W y * (∂_{e} f) y ∂μ) 0 := by
  obtain ⟨g, hg⟩ : ∃ g : 𝓢(E, ℂ), g = ∂_{e} f := ⟨_, rfl⟩
  have hgx : ∀ x, g x = fderiv ℝ f x e := fun x => by
    rw [hg, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [← hg]
  obtain ⟨C, hC⟩ := schwartz_translate_bound g e
  set r : ℝ := (((Module.finrank ℝ E + 1 : ℕ)) : ℝ)
  have hr : (Module.finrank ℝ E : ℝ) < r := by simp only [r]; push_cast; linarith
  have hcont : ∀ (g : 𝓢(E, ℂ)) (s : ℝ),
      Continuous fun y : E => g (y - s • e) :=
    fun g s => g.continuous.comp (continuous_id.sub continuous_const)
  have hdiff : ∀ y : E, ∀ s : ℝ, HasDerivAt (fun s : ℝ => W y * f (y - s • e))
      (-(W y * g (y - s • e))) s := by
    intro y s
    have hl : HasDerivAt (fun s : ℝ => y - s • e) (-((1 : ℝ) • e)) s :=
      ((hasDerivAt_id' s).smul_const e).const_sub y
    have h3 := ((f.hasFDerivAt (y - s • e)).comp_hasDerivAt s hl).const_mul (W y)
    refine h3.congr_deriv ?_
    rw [one_smul, map_neg, hgx, mul_neg]
  have hbound : ∀ y : E, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      ‖-(W y * g (y - s • e))‖ ≤ Bw * (C * (1 + ‖y‖) ^ (-r)) := by
    intro y s hs
    rw [norm_neg, norm_mul]
    have hs' : |s| ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs; exact hs.le
    exact mul_le_mul (hb y) (hC y s hs') (norm_nonneg _) ((norm_nonneg _).trans (hb y))
  have hint0 : Integrable (fun y : E => W y * f (y - (0 : ℝ) • e)) μ := by
    simpa using (f.integrable (μ := μ)).bdd_mul hW (c := Bw) (Eventually.of_forall hb)
  have hbi : Integrable (fun y : E => Bw * (C * (1 + ‖y‖) ^ (-r))) μ :=
    ((integrable_one_add_norm (μ := μ) hr).const_mul C).const_mul Bw
  have hmeas : ∀ s : ℝ, AEStronglyMeasurable (fun y : E => W y * f (y - s • e)) μ :=
    fun s => hW.mul (hcont f s).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable
      (fun y : E => -(W y * g (y - (0 : ℝ) • e))) μ :=
    (hW.mul (hcont g 0).aestronglyMeasurable).neg
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun (s : ℝ) (y : E) => W y * f (y - s • e))
    (F' := fun (s : ℝ) (y : E) => -(W y * g (y - s • e)))
    (bound := fun y => Bw * (C * (1 + ‖y‖) ^ (-r))) (x₀ := (0 : ℝ))
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall hmeas) hint0 hmeas'
    (Eventually.of_forall hbound) hbi
    (Eventually.of_forall fun y s _ => hdiff y s)
  refine hd.2.congr_deriv ?_
  rw [integral_neg]
  simp

end Generic

end Translation

section Derivative

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) {n : ℕ} (v : Fin n → T.labels.carrier)

/-- Real translation of `ζ` is translation of the test. -/
theorem waveInt_add_ofReal (o : Fin n → ℂ) (f : Reconstruction.JointTest n) (ζ : ℂ)
    (s : ℝ) :
    waveInt S v o f (ζ + s) =
      ∫ y, S.wave n (cfg y ζ o) (spatialPoints y) v * f (y - s • stepDir) := by
  unfold waveInt
  rw [← integral_add_right_eq_self
    (fun y => S.wave n (cfg y ζ o) (spatialPoints y) v * f (y - s • stepDir)) (s • stepDir)]
  congr 1
  funext x
  simp only [cfg_add_ofReal, spatialPoints_add_smul_stepDir, add_sub_cancel_right]

/-- **Derivative identity.** `A_f'(ζ) = -A_{∂_e f}(ζ)` on the upper half-plane. -/
theorem hasDerivAt_waveInt {o : Fin n → ℂ} (ho : MonoIm o)
    (f : Reconstruction.JointTest n) {ζ : ℂ} (hz : 0 < ζ.im) :
    HasDerivAt (waveInt S v o f) (-waveInt S v o (∂_{(stepDir : Points n)} f) ζ) ζ := by
  have hA := hasDerivAt_waveInt_aux S v ho f hz
  have h1 : HasDerivAt (fun s : ℝ => waveInt S v o f (ζ + s))
      (∫ x, deriv (fun w : ℂ => S.wave n (cfg x w o) (spatialPoints x) v) ζ * f x) 0 := by
    have h0 : HasDerivAt (fun w : ℂ => waveInt S v o f (ζ + w))
        (∫ x, deriv (fun w : ℂ => S.wave n (cfg x w o) (spatialPoints x) v) ζ * f x)
        ((0 : ℝ) : ℂ) := by
      refine HasDerivAt.comp_const_add ζ _ ?_
      simpa using hA
    exact h0.comp_ofReal
  obtain ⟨K, -, m, hb⟩ := exists_wave_bound' S v
  have h2 := hasDerivAt_translate_integral (μ := volume)
    (fun y => S.wave n (cfg y ζ o) (spatialPoints y) v)
    (continuous_wave_cfg S v hz ho).aestronglyMeasurable
    (fun y => hb y ζ o ho hz) f stepDir
  have h2' : HasDerivAt (fun s : ℝ => waveInt S v o f (ζ + s))
      (-waveInt S v o (∂_{(stepDir : Points n)} f) ζ) 0 := by
    have hfun : (fun s : ℝ => waveInt S v o f (ζ + s)) = fun s : ℝ =>
        ∫ y, S.wave n (cfg y ζ o) (spatialPoints y) v * f (y - s • stepDir) := by
      funext s; exact waveInt_add_ofReal S v o f ζ s
    rw [hfun]; exact h2
  exact hA.congr_deriv (h1.unique h2')

/-- The derivative operator on tests: `D f = -∂_e f`. -/
def stepD (f : Reconstruction.JointTest n) : Reconstruction.JointTest n :=
  -(∂_{(stepDir : Points n)} f)

theorem hasDerivAt_waveInt_stepD {o : Fin n → ℂ} (ho : MonoIm o)
    (f : Reconstruction.JointTest n) {ζ : ℂ} (hz : 0 < ζ.im) :
    HasDerivAt (waveInt S v o f) (waveInt S v o (stepD f) ζ) ζ := by
  refine (hasDerivAt_waveInt S v ho f hz).congr_deriv ?_
  simp only [stepD, waveInt, neg_apply, mul_neg, integral_neg]

/-- **Partial boundary value of the smeared continuation.** For a Schwartz test `f` there is
a constant `M`, independent of the offset `o`, such that for every monotone offset the
vertical limit `L` exists and `‖A_f(x + i y) - L x‖ ≤ M y` for `0 < y ≤ 1`. -/
theorem exists_partialLimit_waveInt (f : Reconstruction.JointTest n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ o : Fin n → ℂ, MonoIm o → ∃ L : ℝ → ℂ, ∀ x y : ℝ, 0 < y → y ≤ 1 →
      ‖waveInt S v o f ((x : ℂ) + y * I) - L x‖ ≤ M * y := by
  obtain ⟨K, hK, m, hb⟩ := exists_wave_bound S v
  set c : ℝ := K * ∑ j ∈ Finset.range (2 * m + 2), ∫ x, ‖(stepD^[j] f) x‖
  have hc0 : 0 ≤ c :=
    mul_nonneg hK (Finset.sum_nonneg fun j _ => integral_nonneg fun x => norm_nonneg _)
  have hIj : ∀ j ≤ 2 * m + 1, ∫ x, ‖(stepD^[j] f) x‖ ≤
      ∑ j ∈ Finset.range (2 * m + 2), ∫ x, ‖(stepD^[j] f) x‖ := fun j hj =>
    Finset.single_le_sum (f := fun j => ∫ x, ‖(stepD^[j] f) x‖)
      (fun j _ => integral_nonneg fun x => norm_nonneg _)
      (Finset.mem_range.2 (by omega))
  refine ⟨3 ^ (2 * m) * (c + c), by positivity, fun o ho => ?_⟩
  have hbase : ∀ j ≤ 2 * m + 1, ∀ ζ : ℂ, 0 < ζ.im → ζ.im ≤ 1 →
      ‖waveInt S v o (stepD^[j] f) ζ‖ ≤ c * ζ.im ^ (-(m : ℝ)) := by
    intro j hj ζ hz hz1
    rw [Real.rpow_neg hz.le, Real.rpow_natCast, ← inv_pow]
    have h := norm_waveInt_le S v hb hz hz1 ho (stepD^[j] f)
    have hp : 0 ≤ K * ζ.im⁻¹ ^ m := by positivity
    calc _ ≤ _ := h
      _ ≤ K * ζ.im⁻¹ ^ m * ∑ j ∈ Finset.range (2 * m + 2), ∫ x, ‖(stepD^[j] f) x‖ :=
          mul_le_mul_of_nonneg_left (hIj j hj) hp
      _ = c * ζ.im⁻¹ ^ m := by simp only [c]; ring
  have hanchor : ∀ j ≤ 2 * m + 1, ∀ x : ℝ,
      ‖waveInt S v o (stepD^[j] f) ((x : ℂ) + I)‖ ≤ c := by
    intro j hj x
    have him : ((x : ℂ) + I).im = 1 := by simp
    have h := norm_waveInt_le S v hb (by rw [him]; exact one_pos) him.le ho (stepD^[j] f)
    rw [him, inv_one, one_pow, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hIj j hj) hK)
  exact exists_partialLimit (fun f => waveInt S v o f) stepD
    (fun f ζ hz => hasDerivAt_waveInt_stepD S v ho f hz) hc0 hc0 f hbase hanchor

end Derivative

end MassGapBridge.Tube
