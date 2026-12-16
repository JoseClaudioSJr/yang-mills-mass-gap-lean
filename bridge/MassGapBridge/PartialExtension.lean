import MassGapBridge.PartialWave

/-!
# The one-variable extension `G` from partial boundary values (Block 9E, part 3)

Fix a phase source `S`, labels `v`, a block index `k` and a Schwartz test `f`. For the
block offset `o_z = z · 1_{j ≥ k}` put

`approx y z = A_f^{o_z}(i y) = ∫ wave(time(x_j) + i y j + z 1_{j ≥ k}; spatial x) f(x) dx`.

By `exists_partialLimit_waveInt` the vertical limit `G(z) = lim_{y → 0⁺} approx y z` exists
with rate `M y`, **uniformly in `z`**. Hence:

* `G` is holomorphic on the upper half-plane (locally uniform limit of holomorphic functions);
* `G` is continuous on the closed upper half-plane and bounded there;
* for real `t`, `G(t)` is the public `surface` value of the test translated by `t` on the
  right block (`S.boundary` with heights `j`).

For a word `w`, with left block `adj(w)ʳᵉᵛ`, right block `w` and joint test `f_w` from the
public `tensor` field, `G_w = G - |⟨Ω, vector w⟩|²` satisfies `G_w(t) = truncW w t` on `ℝ`
(`wordExt_real`). Hence `hasGapsAt_of_extensions` applies (`hasGapsAt_of_wordExt`,
`hasGapsAt_selected_of_wordExt`).

**What remains open.** The hypothesis of the reduction is the decay
`‖G_w(i s)‖ ≤ C_w e^{-Δ s}`. `G_w(i s)` is a **mixed** object: real times smeared by `f_w`
inside each block, Euclidean separation `s` between the blocks. Nothing here proves this
decay, and nothing is uniform in `N` or `p`.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Tube

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy
open scoped LineDeriv SchwartzMap

/-! ## Holomorphy under the integral (generic) -/

section GenericHolo

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- A uniformly bounded family, holomorphic in the parameter, integrated against an
integrable weight, is holomorphic. -/
theorem differentiableOn_integral_of_bounded {U : Set ℂ} (hU : IsOpen U)
    (Φ : ℂ → E → ℂ) (hΦ : ∀ x, DifferentiableOn ℂ (fun w => Φ w x) U)
    (hm : ∀ w ∈ U, AEStronglyMeasurable (Φ w) μ) {B : ℝ}
    (hB : ∀ w ∈ U, ∀ x, ‖Φ w x‖ ≤ B) {g : E → ℂ} (hg : Integrable g μ) :
    DifferentiableOn ℂ (fun w => ∫ x, Φ w x * g x ∂μ) U := by
  intro w₀ hw₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU w₀ hw₀
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  have hsub : ∀ w ∈ Metric.ball w₀ δ, Metric.closedBall w δ ⊆ U := by
    intro w hw u hu
    apply hball
    rw [Metric.mem_ball] at hw ⊢
    rw [Metric.mem_closedBall] at hu
    calc dist u w₀ ≤ dist u w + dist w w₀ := dist_triangle _ _ _
      _ < ε := by simp only [δ] at hu hw; linarith
  have hwU : ∀ w ∈ Metric.ball w₀ δ, w ∈ U := fun w hw =>
    hsub w hw (Metric.mem_closedBall_self hδ.le)
  have hderiv : ∀ x, ∀ w ∈ Metric.ball w₀ δ, ‖deriv (fun u => Φ u x) w‖ ≤ B / δ := by
    intro x w hw
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ ?_ ?_
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball w hδ.ne']
      exact (hΦ x).mono (hsub w hw)
    · intro u hu
      exact hB u (hsub w hw (Metric.sphere_subset_closedBall hu)) x
  -- measurability of the derivative, as a limit of slopes
  set b : ℕ → ℂ := fun j => w₀ + ((δ / ((j : ℝ) + 2) : ℝ) : ℂ)
  have hbpos : ∀ j : ℕ, 0 < δ / ((j : ℝ) + 2) := fun j => by positivity
  have hbball : ∀ j, b j ∈ Metric.ball w₀ δ := by
    intro j
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [b, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hbpos j)]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hbt : Tendsto b atTop (𝓝[≠] w₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => ?_⟩
    · have h0 : Tendsto (fun j : ℕ => δ / ((j : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        exact h1.const_div_atTop δ
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp h0
      simpa [b] using (tendsto_const_nhds (x := w₀)).add h2
    · show b j ≠ w₀
      simp only [b, ne_eq, add_eq_left, Complex.ofReal_eq_zero]
      exact (hbpos j).ne'
  have hmeas' : AEStronglyMeasurable (fun x => deriv (fun u => Φ u x) w₀ * g x) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun j x => slope (fun u => Φ u x) w₀ (b j) * g x)
      (fun j => ?_) (Eventually.of_forall fun x => ?_)
    · simp only [slope_def_field, div_eq_mul_inv]
      exact (((hm _ (hwU _ (hbball j))).sub (hm _ hw₀)).mul_const _).mul
        hg.aestronglyMeasurable
    · have hd := ((hΦ x).differentiableAt (hU.mem_nhds hw₀)).hasDerivAt
      exact ((hasDerivAt_iff_tendsto_slope.1 hd).comp hbt).mul_const _
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun w x => Φ w x * g x)
    (F' := fun w x => deriv (fun u => Φ u x) w * g x)
    (bound := fun x => B / δ * ‖g x‖) (x₀ := w₀)
    (Metric.ball_mem_nhds w₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ hδ) fun w hw =>
      (hm w (hwU w hw)).mul hg.aestronglyMeasurable)
    (hg.bdd_mul (hm w₀ hw₀) (c := B) (Eventually.of_forall (hB w₀ hw₀)))
    hmeas'
    (Eventually.of_forall fun x w hw => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hderiv x w hw) (norm_nonneg _))
    (hg.norm.const_mul _)
    (Eventually.of_forall fun x w hw =>
      (((hΦ x).differentiableAt (hU.mem_nhds (hwU w hw))).hasDerivAt).mul_const _)
  exact hd.2.differentiableAt.differentiableWithinAt

end GenericHolo

/-! ## Block offsets -/

section Block

variable {n : ℕ}

/-- Indicator of the right block `{j | k ≤ j}`. -/
def rightInd (k : ℕ) (j : Fin n) : ℝ := if k ≤ (j : ℕ) then 1 else 0

theorem rightInd_mono (k : ℕ) : Monotone (rightInd (n := n) k) := by
  intro a b hab
  simp only [rightInd]
  split_ifs with h1 h2 <;> try norm_num
  exact absurd (h1.trans (Fin.le_def.1 hab)) h2

theorem rightInd_nonneg (k : ℕ) (j : Fin n) : 0 ≤ rightInd k j := by
  unfold rightInd; split_ifs <;> norm_num

/-- The block offset `o_z = z 1_{j ≥ k}`. -/
def blockOff (k : ℕ) (z : ℂ) : Fin n → ℂ := fun j => z * (rightInd k j : ℂ)

theorem monoIm_blockOff (k : ℕ) {z : ℂ} (hz : 0 ≤ z.im) : MonoIm (blockOff (n := n) k z) := by
  intro a b hab
  simp only [blockOff, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
  exact mul_le_mul_of_nonneg_left (rightInd_mono k hab) hz

/-- Configuration identity on the real line: `cfg` with a real block offset is a public
`complexShift` (heights `j`) of a translated configuration. -/
theorem cfg_blockOff_real (k : ℕ) (x : Points n) (y t : ℝ) :
    cfg x ((y : ℂ) * I) (blockOff k (t : ℂ)) =
      complexShift y (fun j => ((j : ℕ) : ℝ))
        (x + timeShift fun j => t * rightInd k j) := by
  funext j
  simp only [cfg, complexShift, time_add_timeShift, blockOff]
  apply Complex.ext <;> simp

theorem strictMono_natCast_fin : StrictMono fun j : Fin n => ((j : ℕ) : ℝ) :=
  fun a b hab => by
    show ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ)
    exact_mod_cast hab

end Block

/-! ## Approximants and the extension -/

section Extension

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) {n : ℕ} (v : Fin n → T.labels.carrier)
  (k : ℕ) (f : Reconstruction.JointTest n)

/-- The approximant `approx y z = A_f^{o_z}(i y)`. -/
def approx (y : ℝ) (z : ℂ) : ℂ := waveInt S v (blockOff k z) f ((y : ℂ) * I)

theorem continuous_cfg_param (x : Points n) (y : ℝ) :
    Continuous fun z : ℂ => cfg x ((y : ℂ) * I) (blockOff k z) := by
  refine continuous_pi fun j => ?_
  simp only [cfg, blockOff]
  fun_prop

theorem differentiable_cfg_param (x : Points n) (y : ℝ) :
    Differentiable ℂ fun z : ℂ => cfg x ((y : ℂ) * I) (blockOff k z) := by
  intro z
  refine differentiableAt_pi.2 fun j => ?_
  simp only [cfg, blockOff]
  fun_prop

theorem approx_differentiableOn {y : ℝ} (hy : 0 < y) :
    DifferentiableOn ℂ (approx S v k f y) {z : ℂ | 0 < z.im} := by
  obtain ⟨K, -, m, hb⟩ := exists_wave_bound' S v
  have hyim : 0 < ((y : ℂ) * I).im := by simpa using hy
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  refine differentiableOn_integral_of_bounded hU
    (fun w x => S.wave n (cfg x ((y : ℂ) * I) (blockOff k w)) (spatialPoints x) v)
    (fun x => ?_) (fun w hw => ?_) (B := K * (min ((y : ℂ) * I).im 1)⁻¹ ^ m)
    (fun w hw x => hb x _ _ (monoIm_blockOff k (le_of_lt hw)) hyim) f.integrable
  · have hW := S.holomorphic n v (spatialPoints x)
    refine hW.comp (differentiable_cfg_param k x y).differentiableOn fun w hw => ?_
    exact cfg_mem_orderedTube x hyim (monoIm_blockOff k (le_of_lt hw))
  · exact (continuous_wave_cfg S v hyim (monoIm_blockOff k (le_of_lt hw))).aestronglyMeasurable

theorem approx_continuousOn {y : ℝ} (hy : 0 < y) :
    ContinuousOn (approx S v k f y) {z : ℂ | 0 ≤ z.im} := by
  obtain ⟨K, -, m, hb⟩ := exists_wave_bound' S v
  have hyim : 0 < ((y : ℂ) * I).im := by simpa using hy
  refine continuousOn_of_dominated (bound := fun x => K * (min ((y : ℂ) * I).im 1)⁻¹ ^ m * ‖f x‖)
    (fun z hz => ((continuous_wave_cfg S v hyim (monoIm_blockOff k hz)).mul
      f.continuous).aestronglyMeasurable)
    (fun z hz => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb x _ _ (monoIm_blockOff k hz) hyim) (norm_nonneg _))
    (f.integrable.norm.const_mul _) (Eventually.of_forall fun x => ?_)
  refine ContinuousOn.mul ?_ continuousOn_const
  have hc := S.continuous n v
  refine hc.comp (f := fun z : ℂ => (cfg x ((y : ℂ) * I) (blockOff k z), spatialPoints x))
    ((continuous_cfg_param k x y).prodMk continuous_const).continuousOn fun z hz => ?_
  exact ⟨cfg_mem_orderedTube x hyim (monoIm_blockOff k hz), trivial⟩

/-- The extension `G(z) = lim_{y → 0⁺} approx y z`. -/
def ext (z : ℂ) : ℂ := limUnder (𝓝[>] (0 : ℝ)) fun y => approx S v k f y z

/-- **Uniform rate.** `‖approx y z - G z‖ ≤ M y` for `0 < y ≤ 1`, uniformly in `Im z ≥ 0`. -/
theorem exists_ext_rate : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 0 ≤ z.im → ∀ y : ℝ, 0 < y → y ≤ 1 →
    ‖approx S v k f y z - ext S v k f z‖ ≤ M * y := by
  obtain ⟨M, hM, hL⟩ := exists_partialLimit_waveInt S v f
  refine ⟨M, hM, fun z hz => ?_⟩
  obtain ⟨L, hLb⟩ := hL _ (monoIm_blockOff k hz)
  have hb : ∀ y : ℝ, 0 < y → y ≤ 1 → ‖approx S v k f y z - L 0‖ ≤ M * y := by
    intro y hy hy1
    have := hLb 0 y hy hy1
    simpa [approx] using this
  have ht : Tendsto (fun y => approx S v k f y z) (𝓝[>] (0 : ℝ)) (𝓝 (L 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hMy : Tendsto (fun y : ℝ => M * y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have : Tendsto (fun y : ℝ => M * y) (𝓝 (0 : ℝ)) (𝓝 (M * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hMy
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with y hy
    exact hb y hy.1 hy.2.le
  have he : ext S v k f z = L 0 := ht.limUnder_eq
  intro y hy hy1
  rw [he]
  exact hb y hy hy1

/-- `G(z)` is the vertical limit of the approximants (closed upper half-plane). -/
theorem tendsto_approx_ext {z : ℂ} (hz : 0 ≤ z.im) :
    Tendsto (fun y => approx S v k f y z) (𝓝[>] (0 : ℝ)) (𝓝 (ext S v k f z)) := by
  obtain ⟨M, -, hr⟩ := exists_ext_rate S v k f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hMy : Tendsto (fun y : ℝ => M * y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have : Tendsto (fun y : ℝ => M * y) (𝓝 (0 : ℝ)) (𝓝 (M * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hMy
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with y hy
  exact hr z hz y hy.1 hy.2.le

/-- Approximants along `y_j = 1/(j+1)`. -/
theorem tendstoUniformlyOn_approx :
    TendstoUniformlyOn (fun j : ℕ => approx S v k f (1 / ((j : ℝ) + 1)))
      (ext S v k f) atTop {z : ℂ | 0 ≤ z.im} := by
  obtain ⟨M, hM, hr⟩ := exists_ext_rate S v k f
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h0 : Tendsto (fun j : ℕ => M * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul M
  filter_upwards [h0.eventually (gt_mem_nhds hε)] with j hj z hz
  have hy : 0 < 1 / ((j : ℝ) + 1) := by positivity
  have hy1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  rw [dist_comm, dist_eq_norm]
  exact (hr z hz _ hy hy1).trans_lt hj

/-- **Holomorphy** of `G` on the upper half-plane. -/
theorem ext_differentiableOn : DifferentiableOn ℂ (ext S v k f) {z : ℂ | 0 < z.im} := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  refine ((tendstoUniformlyOn_approx S v k f).mono fun z (hz : 0 < z.im) =>
    (le_of_lt hz : 0 ≤ z.im)).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun j => approx_differentiableOn S v k f (by positivity)) hU

/-- **Continuity** of `G` on the closed upper half-plane. -/
theorem ext_continuousOn : ContinuousOn (ext S v k f) {z : ℂ | 0 ≤ z.im} :=
  (tendstoUniformlyOn_approx S v k f).continuousOn
    (Eventually.of_forall fun j => approx_continuousOn S v k f (by positivity)).frequently

theorem ext_diffContOnCl : DiffContOnCl ℂ (ext S v k f) {z : ℂ | 0 < z.im} := by
  refine ⟨ext_differentiableOn S v k f, ?_⟩
  rw [closure_setOf_lt_im]
  exact ext_continuousOn S v k f

/-- **Boundedness** of `G` on the closed upper half-plane. -/
theorem ext_bounded : ∃ N : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖ext S v k f z‖ ≤ N := by
  obtain ⟨M, -, hr⟩ := exists_ext_rate S v k f
  obtain ⟨K, -, m, hb⟩ := exists_wave_bound S v
  refine ⟨K * (∫ x, ‖f x‖) + M, fun z hz => ?_⟩
  have h1 := hr z hz 1 one_pos le_rfl
  have h2 := norm_waveInt_le S v hb (ζ := ((1 : ℝ) : ℂ) * I) (by simp) (by simp)
    (monoIm_blockOff k hz) f
  have him : (((1 : ℝ) : ℂ) * I).im = 1 := by simp
  rw [him, inv_one, one_pow, mul_one] at h2
  have h3 : ‖ext S v k f z‖ ≤ ‖approx S v k f 1 z‖ + M * 1 := by
    have := norm_sub_norm_le (ext S v k f z) (approx S v k f 1 z)
    rw [norm_sub_rev] at this
    linarith [h1]
  rw [mul_one] at h3
  have h4 : approx S v k f 1 z = waveInt S v (blockOff k z) f (((1 : ℝ) : ℂ) * I) := rfl
  rw [h4] at h3
  exact h3.trans (add_le_add_left h2 _)

/-- **Real values.** For real `t`, `G(t)` is the public `surface` value of the test
translated by `t` on the right block. -/
theorem ext_real (t : ℝ) :
    ext S v k f t = S.surface n v
      (SchwartzMap.compSubConstCLM ℂ (timeShift fun j => t * rightInd k j) f) := by
  obtain ⟨M, hM, hr⟩ := exists_ext_rate S v k f
  set c : Points n := timeShift fun j => t * rightInd k j
  set fc := SchwartzMap.compSubConstCLM ℂ c f
  have hz : (0 : ℝ) ≤ (t : ℂ).im := by simp
  have hrw : ∀ y : ℝ, approx S v k f y t = ∫ x : Points n,
      S.wave n (complexShift y (fun j => ((j : ℕ) : ℝ)) x) (spatialPoints x) v * fc x := by
    intro y
    unfold approx waveInt
    simp_rw [cfg_blockOff_real]
    rw [← integral_add_right_eq_self (fun x : Points n =>
      S.wave n (complexShift y (fun j => ((j : ℕ) : ℝ)) x) (spatialPoints x) v * fc x) c]
    congr 1
    funext x
    simp only [fc, SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right, c,
      spatialPoints_add_timeShift]
  have hb := S.boundary n v _ strictMono_natCast_fin fc
  have ht : Tendsto (fun y => approx S v k f y t) (𝓝[>] (0 : ℝ))
      (𝓝 (ext S v k f t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hMy : Tendsto (fun y : ℝ => M * y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have : Tendsto (fun y : ℝ => M * y) (𝓝 (0 : ℝ)) (𝓝 (M * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hMy
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with y hy
    exact hr _ hz y hy.1 hy.2.le
  simp_rw [hrw] at ht
  exact tendsto_nhds_unique ht hb

end Extension

/-! ## Words: block data and the truncated Wightman function -/

section WordData

variable {H : HilbertSpace} {Labels : FieldLabels} (B : WightmanTheory H Labels)
  (w : List (Labels.carrier × TestFunction))

/-- W-pullback of tests under pure translations. -/
theorem onTests_translation (x y : Spacetime) (f : TestFunction) :
    B.poincare.onTests (B.poincare.pureTranslation x) f y = f (y - x) := by
  rw [B.poincare.pullback, (B.poincare.translationCoordinates x).1,
    (B.poincare.translationCoordinates x).2]
  simp

/-- The left block `adj(w)ʳᵉᵛ`. -/
def leftWord : List (Labels.carrier × TestFunction) := (adjWord B w).reverse

/-- Labels of the concatenated word `adj(w)ʳᵉᵛ ++ w`. -/
def wordLabels : Fin ((leftWord B w).length + w.length) → Labels.carrier :=
  Fin.append (fun i => ((leftWord B w).get i).1) (fun i => (w.get i).1)

/-- Tests of `adj(w)ʳᵉᵛ ++ (w translated by t e₀)`. -/
def wordTests (t : ℝ) : Fin ((leftWord B w).length + w.length) → TestFunction :=
  Fin.append (fun i => ((leftWord B w).get i).2)
    (fun i => B.poincare.onTests
      (B.poincare.pureTranslation (EuclideanSpace.single timeAxis t)) (w.get i).2)

theorem ofFn_word (hlab : ∀ (x : Spacetime) (l : Labels.carrier),
      B.poincare.onLabels (B.poincare.pureTranslation x) l = l) (t : ℝ) :
    List.ofFn (fun i => (wordLabels B w i, wordTests B w t i)) =
      leftWord B w ++ transWord B (EuclideanSpace.single timeAxis t) w := by
  have hfun : (fun i => (wordLabels B w i, wordTests B w t i)) =
      Fin.append (fun i => (leftWord B w).get i)
        (fun i : Fin w.length => ((w.get i).1, B.poincare.onTests
          (B.poincare.pureTranslation (EuclideanSpace.single timeAxis t)) (w.get i).2)) := by
    funext j
    induction j using Fin.addCases with
    | left i => simp [wordLabels, wordTests]
    | right i => simp [wordLabels, wordTests]
  rw [hfun, List.ofFn_fin_append, List.ofFn_get]
  congr 1
  apply List.ext_getElem
  · simp [transWord]
  · intro i h1 h2
    simp [transWord, hlab]

theorem tensorTest_wordTests (t : ℝ) (x : Points ((leftWord B w).length + w.length)) :
    tensorTest (wordTests B w t) x = tensorTest (wordTests B w 0)
      (x - timeShift fun j => t * rightInd (leftWord B w).length j) := by
  unfold tensorTest
  refine Finset.prod_congr rfl fun j _ => ?_
  induction j using Fin.addCases with
  | left i =>
    have hi : ¬ (leftWord B w).length ≤ (i : ℕ) := not_le.2 i.isLt
    have h0 : EuclideanSpace.single timeAxis (0 : ℝ) = 0 :=
      (PiLp.single_eq_zero_iff 2 timeAxis).2 rfl
    simp [wordTests, timeShift, rightInd, hi, h0]
  | right i =>
    have h0 : EuclideanSpace.single timeAxis (0 : ℝ) = 0 :=
      (PiLp.single_eq_zero_iff 2 timeAxis).2 rfl
    simp [wordTests, timeShift, rightInd, onTests_translation, h0]

end WordData

section WordExt

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (w : List (T.labels.carrier × TestFunction))

/-- The joint test of a word (public `tensor` at `t = 0`). -/
def wordTest : Reconstruction.JointTest ((leftWord A w).length + w.length) :=
  (S.tensor _ (wordLabels A w) (wordTests A w 0)).choose

/-- `surface` of the right-block translate is the Wightman value of the word. -/
theorem surface_word (t : ℝ) :
    S.surface _ (wordLabels A w) (SchwartzMap.compSubConstCLM ℂ
        (timeShift fun j => t * rightInd (leftWord A w).length j) (wordTest S w)) =
      inner ℂ A.fields.vacuum.1
        (A.fields.vector (leftWord A w ++ transWord A (EuclideanSpace.single timeAxis t) w)).1 := by
  obtain ⟨f', hf', hs⟩ := S.tensor _ (wordLabels A w) (wordTests A w t)
  have h0 := (S.tensor _ (wordLabels A w) (wordTests A w 0)).choose_spec.1
  have heq : SchwartzMap.compSubConstCLM ℂ
      (timeShift fun j => t * rightInd (leftWord A w).length j) (wordTest S w) = f' := by
    ext x
    rw [SchwartzMap.compSubConstCLM_apply, hf', tensorTest_wordTests A w t x]
    exact h0 _
  rw [heq, hs, FieldSystem.vacuumExpectation, ofFn_word A w S.translations t]

/-- The disconnected part `|⟨Ω, vector w⟩|²`. -/
def wordDisc : ℂ :=
  (starRingEnd ℂ) (inner ℂ A.fields.vacuum.1 (A.fields.vector w).1) *
    inner ℂ A.fields.vacuum.1 (A.fields.vector w).1

/-- **The extension of a word.** `G_w(z) = lim_{y→0⁺} ∫ wave(time(x_j) + i y j +
z 1_R(j); spatial x) f_w(x) dx - |⟨Ω, vector w⟩|²`. -/
def wordExt (z : ℂ) : ℂ :=
  ext S (wordLabels A w) (leftWord A w).length (wordTest S w) z - wordDisc w (A := A)

theorem wordExt_real (t : ℝ) : wordExt S w t = truncW A w t := by
  rw [wordExt, ext_real, surface_word, truncW, wordDisc]
  rfl

theorem wordExt_diffContOnCl : DiffContOnCl ℂ (wordExt S w) {z : ℂ | 0 < z.im} :=
  (ext_diffContOnCl S _ _ _).sub diffContOnCl_const

theorem wordExt_bounded : ∃ N : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖wordExt S w z‖ ≤ N := by
  obtain ⟨N, hN⟩ := ext_bounded S (wordLabels A w) (leftWord A w).length (wordTest S w)
  exact ⟨N + ‖wordDisc w (A := A)‖, fun z hz =>
    (norm_sub_le _ _).trans (add_le_add_left (hN z hz) _)⟩

/-- `G_w(z)` as an explicit vertical limit of smeared public continuations. -/
theorem tendsto_wordExt {z : ℂ} (hz : 0 ≤ z.im) :
    Tendsto (fun y => approx S (wordLabels A w) (leftWord A w).length (wordTest S w) y z -
      wordDisc w (A := A)) (𝓝[>] (0 : ℝ)) (𝓝 (wordExt S w z)) :=
  (tendsto_approx_ext S _ _ _ hz).sub_const _

/-- **Reduction of the gap to the mixed correlations.** If for every word the extension
`G_w` decays like `e^{-Δ s}` on the imaginary axis, the theory of the phase source has the
contract energy and mass gaps at `Δ`. -/
theorem hasGapsAt_of_wordExt {Δ : ℝ} (hΔ : 0 < Δ)
    (hdecay : ∀ w : List (T.labels.carrier × TestFunction), ∃ Cw : ℝ, ∀ s : ℝ, 0 ≤ s →
      ‖wordExt S w ((s : ℂ) * I)‖ ≤ Cw * Real.exp (-(Δ * s))) :
    HasEnergyGapAt A Δ ∧ HasMassGapAt A Δ :=
  hasGapsAt_of_extensions S.axioms hΔ fun w =>
    ⟨wordExt S w, wordExt_diffContOnCl S w, wordExt_bounded S w, wordExt_real S w, hdecay w⟩

end WordExt

/-! ## The selected phase -/

theorem gaps_of_sigma_eq {Labels : FieldLabels} {p : Σ H : HilbertSpace, WightmanTheory H Labels}
    {H₀ : HilbertSpace} {A₀ : WightmanTheory H₀ Labels} (hp : p = ⟨H₀, A₀⟩) {Δ : ℝ}
    (h : HasEnergyGapAt p.2 Δ ∧ HasMassGapAt p.2 Δ) :
    HasEnergyGapAt A₀ Δ ∧ HasMassGapAt A₀ Δ := by
  subst hp; exact h

/-- **Selected phase.** Decay of the mixed correlations of the selected phase source gives
the contract gaps for the selected theory `T.theory`. -/
theorem hasGapsAt_selected_of_wordExt {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (P : Reconstruction.Phases T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hdecay : ∀ w : List (T.labels.carrier × TestFunction), ∃ Cw : ℝ, ∀ s : ℝ, 0 ≤ s →
      ‖wordExt (P.source T.selected) w ((s : ℂ) * I)‖ ≤ Cw * Real.exp (-(Δ * s))) :
    HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ :=
  gaps_of_sigma_eq P.selectedTheory (hasGapsAt_of_wordExt (P.source T.selected) hΔ hdecay)

end MassGapBridge.Tube
