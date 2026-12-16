import MassGapBridge.PoissonHalfPlane

/-!
# Multi-gap extension and iterated Poisson representation (seed-independent)

`PartialExtension.lean` built the extension in **one** block offset. The partial-limit
rate of `PartialWave.lean` (`exists_partialLimit_waveInt`) is uniform over **all** offsets
`o` with monotone imaginary parts, so the extension can be taken as a function of the
whole offset vector:

`extO o = lim_{y → 0⁺} ∫ wave(time(x_j) + i y j + o_j; spatial x) f(x) dx`.

* `exists_extO_rate`, `extO_bounded`: rate and bound uniform in `o` (`MonoIm o`).
* `extO_real`: for real offsets `o = c`, `extO c` is the public `surface` value of the test
  translated in time by `c` (`S.boundary`).
* `extO_section_diffContOnCl`, `extO_section_bounded`: for every base offset `b`
  (`MonoIm b`) and cut `k`, `z ↦ extO (b + z 1_{j ≥ k})` is holomorphic on the upper
  half-plane, continuous on its closure, and bounded. So `extO` is separately holomorphic
  in every relative time.
* `extO_gap_poisson`, `extO_gap_real`: for cuts `k_1, …, k_m` and separations
  `s_1, …, s_m > 0`, the multi-gap mixed object
  `extO (Σ_i i s_i 1_{j ≥ k_i})` equals the **iterated Cauchy average**
  `∫⋯∫ ∏ K_{s_i}(u_i) · surface(f translated by Σ_i 2π u_i 1_{j ≥ k_i}) du`
  of public real-time (Wightman) data.

This is the multi-gap scalar layer needed by the vector-level OS construction. It is
**not** a Euclidean (Wilson) identity: inside each block the real times are still
smeared by `f`. No decay, nothing uniform in `N` or `p`.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set Real YangMills YangMills.Hierarchy
  MassGapBridge.Tube

theorem monoIm_add {n : ℕ} {a b : Fin n → ℂ} (ha : MonoIm a) (hb : MonoIm b) :
    MonoIm (a + b) := by
  intro i j hij
  simp only [Pi.add_apply, add_im]
  exact add_le_add (ha hij) (hb hij)

theorem monoIm_zero {n : ℕ} : MonoIm (0 : Fin n → ℂ) := by
  intro i j _; simp

theorem monoIm_real {n : ℕ} (c : Fin n → ℝ) : MonoIm (fun j => (c j : ℂ)) := by
  intro i j _; simp

section Extension

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) {n : ℕ} (v : Fin n → T.labels.carrier)
  (f : Reconstruction.JointTest n)

/-- The extension as a function of the full offset vector. -/
def extO (o : Fin n → ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun y : ℝ => waveInt S v o f ((y : ℂ) * I)

/-- **Uniform rate** over all offsets with monotone imaginary parts. -/
theorem exists_extO_rate : ∃ M : ℝ, 0 ≤ M ∧ ∀ o : Fin n → ℂ, MonoIm o →
    ∀ y : ℝ, 0 < y → y ≤ 1 → ‖waveInt S v o f ((y : ℂ) * I) - extO S v f o‖ ≤ M * y := by
  obtain ⟨M, hM, hL⟩ := exists_partialLimit_waveInt S v f
  refine ⟨M, hM, fun o ho => ?_⟩
  obtain ⟨L, hLb⟩ := hL o ho
  have hb : ∀ y : ℝ, 0 < y → y ≤ 1 → ‖waveInt S v o f ((y : ℂ) * I) - L 0‖ ≤ M * y := by
    intro y hy hy1
    simpa using hLb 0 y hy hy1
  have ht : Tendsto (fun y : ℝ => waveInt S v o f ((y : ℂ) * I)) (𝓝[>] (0 : ℝ))
      (𝓝 (L 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hMy : Tendsto (fun y : ℝ => M * y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have : Tendsto (fun y : ℝ => M * y) (𝓝 (0 : ℝ)) (𝓝 (M * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hMy
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with y hy
    exact hb y hy.1 hy.2.le
  have he : extO S v f o = L 0 := ht.limUnder_eq
  intro y hy hy1
  rw [he]
  exact hb y hy hy1

/-- **Uniform bound** over all offsets with monotone imaginary parts. -/
theorem extO_bounded : ∃ N : ℝ, ∀ o : Fin n → ℂ, MonoIm o → ‖extO S v f o‖ ≤ N := by
  obtain ⟨M, -, hr⟩ := exists_extO_rate S v f
  obtain ⟨K, -, m, hb⟩ := exists_wave_bound S v
  refine ⟨K * (∫ x, ‖f x‖) + M, fun o ho => ?_⟩
  have h1 := hr o ho 1 one_pos le_rfl
  have h2 := norm_waveInt_le S v hb (ζ := ((1 : ℝ) : ℂ) * I) (by simp) (by simp) ho f
  have him : (((1 : ℝ) : ℂ) * I).im = 1 := by simp
  rw [him, inv_one, one_pow, mul_one] at h2
  have h3 : ‖extO S v f o‖ ≤ ‖waveInt S v o f (((1 : ℝ) : ℂ) * I)‖ + M * 1 := by
    have := norm_sub_norm_le (extO S v f o) (waveInt S v o f (((1 : ℝ) : ℂ) * I))
    rw [norm_sub_rev] at this
    linarith [h1]
  rw [mul_one] at h3
  exact h3.trans (add_le_add_left h2 _)

theorem cfg_real_offset (x : Points n) (y : ℝ) (c : Fin n → ℝ) :
    cfg x ((y : ℂ) * I) (fun j => (c j : ℂ)) =
      complexShift y (fun j => ((j : ℕ) : ℝ)) (x + timeShift c) := by
  funext j
  simp only [cfg, complexShift, time_add_timeShift]
  apply Complex.ext <;> simp

/-- **Real offsets.** `extO c` is the public `surface` value of the test translated in
time by `c`. -/
theorem extO_real (c : Fin n → ℝ) :
    extO S v f (fun j => (c j : ℂ)) =
      S.surface n v (SchwartzMap.compSubConstCLM ℂ (timeShift c) f) := by
  obtain ⟨M, hM, hr⟩ := exists_extO_rate S v f
  set fc := SchwartzMap.compSubConstCLM ℂ (timeShift c) f
  have hrw : ∀ y : ℝ, waveInt S v (fun j => (c j : ℂ)) f ((y : ℂ) * I) = ∫ x : Points n,
      S.wave n (complexShift y (fun j => ((j : ℕ) : ℝ)) x) (spatialPoints x) v * fc x := by
    intro y
    unfold waveInt
    simp_rw [cfg_real_offset]
    rw [← integral_add_right_eq_self (fun x : Points n =>
      S.wave n (complexShift y (fun j => ((j : ℕ) : ℝ)) x) (spatialPoints x) v * fc x)
      (timeShift c)]
    congr 1
    funext x
    simp only [fc, SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right,
      spatialPoints_add_timeShift]
  have hb := S.boundary n v _ strictMono_natCast_fin fc
  have ht : Tendsto (fun y : ℝ => waveInt S v (fun j => (c j : ℂ)) f ((y : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (extO S v f (fun j => (c j : ℂ)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hMy : Tendsto (fun y : ℝ => M * y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have : Tendsto (fun y : ℝ => M * y) (𝓝 (0 : ℝ)) (𝓝 (M * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hMy
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with y hy
    exact hr _ (monoIm_real c) y hy.1 hy.2.le
  simp_rw [hrw] at ht
  exact tendsto_nhds_unique ht hb

/-! ### Sections in one relative time -/

variable {b : Fin n → ℂ} (hb : MonoIm b) (k : ℕ)
include hb

theorem monoIm_section {z : ℂ} (hz : 0 ≤ z.im) : MonoIm (b + blockOff k z) :=
  monoIm_add hb (monoIm_blockOff k hz)

omit hb in
theorem differentiable_cfg_section (x : Points n) (y : ℝ) :
    Differentiable ℂ fun z : ℂ => cfg x ((y : ℂ) * I) (b + blockOff k z) := by
  intro z
  refine differentiableAt_pi.2 fun j => ?_
  simp only [cfg, blockOff, Pi.add_apply]
  fun_prop

omit hb in
theorem continuous_cfg_section (x : Points n) (y : ℝ) :
    Continuous fun z : ℂ => cfg x ((y : ℂ) * I) (b + blockOff k z) :=
  (differentiable_cfg_section k x y).continuous

theorem sectionApprox_differentiableOn {y : ℝ} (hy : 0 < y) :
    DifferentiableOn ℂ (fun z => waveInt S v (b + blockOff k z) f ((y : ℂ) * I))
      {z : ℂ | 0 < z.im} := by
  obtain ⟨K, -, m, hbd⟩ := exists_wave_bound' S v
  have hyim : 0 < ((y : ℂ) * I).im := by simpa using hy
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  refine differentiableOn_integral_of_bounded hU
    (fun w x => S.wave n (cfg x ((y : ℂ) * I) (b + blockOff k w)) (spatialPoints x) v)
    (fun x => ?_) (fun w hw => ?_) (B := K * (min ((y : ℂ) * I).im 1)⁻¹ ^ m)
    (fun w hw x => hbd x _ _ (monoIm_section hb k (le_of_lt hw)) hyim) f.integrable
  · have hW := S.holomorphic n v (spatialPoints x)
    refine hW.comp (differentiable_cfg_section k x y).differentiableOn fun w hw => ?_
    exact cfg_mem_orderedTube x hyim (monoIm_section hb k (le_of_lt hw))
  · exact (continuous_wave_cfg S v hyim
      (monoIm_section hb k (le_of_lt hw))).aestronglyMeasurable

theorem sectionApprox_continuousOn {y : ℝ} (hy : 0 < y) :
    ContinuousOn (fun z => waveInt S v (b + blockOff k z) f ((y : ℂ) * I))
      {z : ℂ | 0 ≤ z.im} := by
  obtain ⟨K, -, m, hbd⟩ := exists_wave_bound' S v
  have hyim : 0 < ((y : ℂ) * I).im := by simpa using hy
  refine continuousOn_of_dominated
    (bound := fun x => K * (min ((y : ℂ) * I).im 1)⁻¹ ^ m * ‖f x‖)
    (fun z hz => ((continuous_wave_cfg S v hyim (monoIm_section hb k hz)).mul
      f.continuous).aestronglyMeasurable)
    (fun z hz => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbd x _ _ (monoIm_section hb k hz) hyim)
        (norm_nonneg _))
    (f.integrable.norm.const_mul _) (Eventually.of_forall fun x => ?_)
  refine ContinuousOn.mul ?_ continuousOn_const
  have hc := S.continuous n v
  refine hc.comp
    (f := fun z : ℂ => (cfg x ((y : ℂ) * I) (b + blockOff k z), spatialPoints x))
    ((continuous_cfg_section k x y).prodMk continuous_const).continuousOn fun z hz => ?_
  exact ⟨cfg_mem_orderedTube x hyim (monoIm_section hb k hz), trivial⟩

theorem tendstoUniformlyOn_section :
    TendstoUniformlyOn
      (fun j : ℕ => fun z => waveInt S v (b + blockOff k z) f (((1 / ((j : ℝ) + 1)) : ℝ) * I))
      (fun z => extO S v f (b + blockOff k z)) atTop {z : ℂ | 0 ≤ z.im} := by
  obtain ⟨M, hM, hr⟩ := exists_extO_rate S v f
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h0 : Tendsto (fun j : ℕ => M * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul M
  filter_upwards [h0.eventually (gt_mem_nhds hε)] with j hj z hz
  have hy : 0 < 1 / ((j : ℝ) + 1) := by positivity
  have hy1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  rw [dist_comm, dist_eq_norm]
  exact (hr _ (monoIm_section hb k hz) _ hy hy1).trans_lt hj

/-- **Separate holomorphy.** Every one-variable section of `extO` is holomorphic on the
upper half-plane and continuous on its closure. -/
theorem extO_section_diffContOnCl :
    DiffContOnCl ℂ (fun z => extO S v f (b + blockOff k z)) {z : ℂ | 0 < z.im} := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  refine ⟨?_, ?_⟩
  · exact ((tendstoUniformlyOn_section S v f hb k).mono fun z (hz : 0 < z.im) =>
      (le_of_lt hz : 0 ≤ z.im)).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun j => sectionApprox_differentiableOn S v f hb k (by positivity))
      hU
  · rw [closure_setOf_lt_im]
    exact (tendstoUniformlyOn_section S v f hb k).continuousOn
      (Eventually.of_forall fun j =>
        sectionApprox_continuousOn S v f hb k (by positivity)).frequently

theorem extO_section_bounded :
    ∃ N : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖extO S v f (b + blockOff k z)‖ ≤ N := by
  obtain ⟨N, hN⟩ := extO_bounded S v f
  exact ⟨N, fun z hz => hN _ (monoIm_section hb k hz)⟩

/-- **One-gap Poisson step** for a section. -/
theorem extO_section_poisson {s : ℝ} (hs : 0 < s) :
    extO S v f (b + blockOff k ((s : ℂ) * I)) =
      ∫ u : ℝ, (cauchyK s u : ℂ) * extO S v f (b + blockOff k (2 * π * u)) := by
  obtain ⟨N, hN⟩ := extO_section_bounded S v f hb k
  have h := poisson_halfPlane (extO_section_diffContOnCl S v f hb k) hN 0 hs
  simpa using h

end Extension

/-! ## Iterated Poisson representation -/

section Iterated

variable {n : ℕ}

/-- `Σ_i z_i 1_{j ≥ k_i}` for a list of cuts and complex relative times. -/
def gapOff : List (ℕ × ℂ) → Fin n → ℂ
  | [] => 0
  | p :: l => blockOff p.1 p.2 + gapOff l

/-- Purely imaginary separations `i s_i`. -/
def imagL (l : List (ℕ × ℝ)) : List (ℕ × ℂ) := l.map fun p => (p.1, (p.2 : ℂ) * I)

theorem monoIm_gapOff (l : List (ℕ × ℂ)) (hl : ∀ p ∈ l, 0 ≤ p.2.im) :
    MonoIm (gapOff (n := n) l) := by
  induction l with
  | nil => exact monoIm_zero
  | cons p l ih =>
    exact monoIm_add (monoIm_blockOff p.1 (hl p (by simp)))
      (ih fun q hq => hl q (by simp [hq]))

theorem monoIm_gapOff_imag (l : List (ℕ × ℝ)) (hl : ∀ p ∈ l, 0 < p.2) :
    MonoIm (gapOff (n := n) (imagL l)) := by
  refine monoIm_gapOff _ fun p hp => ?_
  simp only [imagL, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  simpa using (hl q hq).le

/-- Iterated Cauchy average over a list of cuts and separations, starting from the base
offset `b`. -/
def cauchyAvg (Φ : (Fin n → ℂ) → ℂ) : List (ℕ × ℝ) → (Fin n → ℂ) → ℂ
  | [], b => Φ b
  | p :: l, b => ∫ u : ℝ, (cauchyK p.2 u : ℂ) * cauchyAvg Φ l (b + blockOff p.1 (2 * π * u))

/-- The same average with real offsets. -/
def cauchyAvgR (Ψ : (Fin n → ℝ) → ℂ) : List (ℕ × ℝ) → (Fin n → ℝ) → ℂ
  | [], c => Ψ c
  | p :: l, c => ∫ u : ℝ, (cauchyK p.2 u : ℂ) *
      cauchyAvgR Ψ l (c + fun j => 2 * π * u * rightInd p.1 j)

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (v : Fin n → T.labels.carrier)
  (f : Reconstruction.JointTest n)

/-- **Iterated Poisson representation.** For a base offset `b` with monotone imaginary
parts and separations `s_i > 0`, the multi-gap value is the iterated Cauchy average. -/
theorem extO_gap_poisson (l : List (ℕ × ℝ)) (hl : ∀ p ∈ l, 0 < p.2) (b : Fin n → ℂ)
    (hb : MonoIm b) :
    extO S v f (b + gapOff (imagL l)) = cauchyAvg (extO S v f) l b := by
  induction l generalizing b with
  | nil => simp [gapOff, imagL, cauchyAvg]
  | cons p l ih =>
    have hl' : ∀ q ∈ l, 0 < q.2 := fun q hq => hl q (by simp [hq])
    have hbase : MonoIm (b + gapOff (imagL l)) := monoIm_add hb (monoIm_gapOff_imag l hl')
    have hstep := extO_section_poisson S v f hbase p.1 (hl p (by simp))
    have hlhs : b + gapOff (imagL (p :: l)) =
        b + gapOff (imagL l) + blockOff p.1 ((p.2 : ℂ) * I) := by
      simp only [imagL, List.map_cons, gapOff]
      abel
    rw [hlhs, hstep, cauchyAvg]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    congr 1
    have hb' : MonoIm (b + blockOff p.1 (2 * π * u)) :=
      monoIm_add hb (monoIm_blockOff p.1 (by simp))
    rw [← ih hl' _ hb']
    congr 1
    abel

theorem blockOff_real_add (c : Fin n → ℝ) (k : ℕ) (u : ℝ) :
    ((fun j => (c j : ℂ)) + blockOff k (2 * π * u)) =
      fun j => ((((c + fun j => 2 * π * u * rightInd k j) : Fin n → ℝ) j : ℝ) : ℂ) := by
  funext j
  simp [blockOff]

/-- On real base offsets the iterated average of `extO` is the iterated average of
public real-time `surface` values. -/
theorem cauchyAvg_extO_real (l : List (ℕ × ℝ)) (c : Fin n → ℝ) :
    cauchyAvg (extO S v f) l (fun j => (c j : ℂ)) =
      cauchyAvgR (fun c => S.surface n v (SchwartzMap.compSubConstCLM ℂ (timeShift c) f))
        l c := by
  induction l generalizing c with
  | nil => exact extO_real S v f c
  | cons p l ih =>
    simp only [cauchyAvg, cauchyAvgR]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    rw [blockOff_real_add, ih]

/-- **Multi-gap mixed object = iterated Cauchy average of Wightman data.** For cuts
`k_i` and separations `s_i > 0`,
`extO (Σ_i i s_i 1_{j ≥ k_i}) = ∫⋯∫ ∏ K_{s_i}(u_i) surface(f(· − Σ 2π u_i 1_{j ≥ k_i})) du`. -/
theorem extO_gap_real (l : List (ℕ × ℝ)) (hl : ∀ p ∈ l, 0 < p.2) :
    extO S v f (gapOff (imagL l)) =
      cauchyAvgR (fun c => S.surface n v (SchwartzMap.compSubConstCLM ℂ (timeShift c) f))
        l 0 := by
  have h := extO_gap_poisson S v f l hl 0 monoIm_zero
  rw [zero_add] at h
  rw [h, ← cauchyAvg_extO_real]
  congr 1

end Iterated

end MassGapBridge.Euclid
