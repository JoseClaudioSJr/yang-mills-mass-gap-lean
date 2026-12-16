import MassGapBridge.VectorTube

/-!
# Boundary uniqueness with distributional boundary values (Block 9D, part 2)

Let `H` be holomorphic on the upper half-plane `U = {Im z > 0}` with polynomial blow-up at
the real axis, `‖H z‖ ≤ K (1 + (Im z)^{-m})`, and with **distributional** boundary value
zero: for every smooth compactly supported real `g`,
`∫ g(t) H(t + i y) dt → 0` as `y → 0⁺`. Then `H = 0` on `U` (`eq_zero_of_distBoundary`).

Proof:
1. For a test `g`, `A_g(z) = ∫ g(t) H(z + t) dt` is holomorphic on `U` with
   `A_g' = -A_{g'}` (Cauchy estimates, differentiation under the integral, integration by
   parts on `ℝ`).
2. Integrating `A_g` along vertical segments lowers the exponent of the blow-up by `1/2`
   at a time, uniformly over all tests; after `2m` steps every `A_g` is bounded on the strip
   `0 < Im z ≤ 1`, hence on `U`, and `A_g` is Lipschitz on `U`.
3. `A_g` extended by `0` on `ℝ` is continuous on the closed half-plane (the boundary
   hypothesis plus the Lipschitz bound), so `A_g = 0` by Phragmén–Lindelöf
   (`eq_zero_upper_of_bounded`).
4. The fundamental lemma of the calculus of variations gives `H(z + ·) = 0`.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Tube

open Complex MeasureTheory Filter Topology Set Metric
open scoped ContDiff

/-- The upper half-plane as a set. -/
abbrev UHP : Set ℂ := {z : ℂ | 0 < z.im}

theorem isOpen_UHP : IsOpen UHP := isOpen_lt continuous_const continuous_im

section Smoothing

variable {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H UHP)

/-- Smoothing of `H` by a real test function. -/
def smooth (H : ℂ → ℂ) (g : ℝ → ℝ) (z : ℂ) : ℂ := ∫ t : ℝ, (g t : ℂ) * H (z + t)

theorem mem_UHP_add_real {z : ℂ} (hz : z ∈ UHP) (t : ℝ) : z + t ∈ UHP := by
  simpa [UHP] using hz

include hH

theorem continuous_shift {z : ℂ} (hz : z ∈ UHP) : Continuous fun t : ℝ => H (z + t) :=
  hH.continuousOn.comp_continuous (continuous_const.add continuous_ofReal)
    (fun t => mem_UHP_add_real hz t)

theorem integrable_test_mul {z : ℂ} (hz : z ∈ UHP) {g : ℝ → ℝ} (hgc : Continuous g)
    (hgs : HasCompactSupport g) : Integrable fun t : ℝ => (g t : ℂ) * H (z + t) :=
  ((continuous_ofReal.comp hgc).mul (continuous_shift hH hz)).integrable_of_hasCompactSupport
    ((hgs.comp_left (g := ofReal) ofReal_zero).mul_right)

/-- Cauchy estimate: on `Im w ≥ δ` the derivative of `H` is bounded. -/
theorem norm_deriv_le {K : ℝ} {m : ℕ}
    (hG : ∀ z : ℂ, 0 < z.im → ‖H z‖ ≤ K * (1 + z.im⁻¹ ^ m)) {δ : ℝ} (hδ : 0 < δ) {w : ℂ}
    (hw : δ ≤ w.im) : ‖deriv H w‖ ≤ K * (1 + (δ / 2)⁻¹ ^ m) / (δ / 2) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hball : closedBall w (δ / 2) ⊆ UHP := by
    intro u hu
    have h1 : |u.im - w.im| ≤ ‖u - w‖ := by rw [← sub_im]; exact abs_im_le_norm _
    have h2 : ‖u - w‖ ≤ δ / 2 := by rwa [mem_closedBall, dist_eq_norm] at hu
    show 0 < u.im
    have := neg_abs_le (u.im - w.im)
    linarith
  refine norm_deriv_le_of_forall_mem_sphere_norm_le hδ2 ?_ ?_
  · exact ⟨hH.mono (ball_subset_closedBall.trans hball), by
      rw [closure_ball w hδ2.ne']; exact (hH.mono hball).continuousOn⟩
  · intro u hu
    have h1 : |u.im - w.im| ≤ ‖u - w‖ := by rw [← sub_im]; exact abs_im_le_norm _
    have h2 : ‖u - w‖ = δ / 2 := by rwa [mem_sphere, dist_eq_norm] at hu
    have hu' : δ / 2 ≤ u.im := by
      have := neg_abs_le (u.im - w.im); linarith
    refine (hG u (hδ2.trans_le hu')).trans ?_
    have hui : 0 ≤ u.im⁻¹ := inv_nonneg.2 (hδ2.le.trans hu')
    have hK : 0 ≤ K := by
      have := (norm_nonneg _).trans (hG u (hδ2.trans_le hu'))
      have hpos : 0 < 1 + u.im⁻¹ ^ m := by positivity
      exact nonneg_of_mul_nonneg_left this hpos
    gcongr

theorem hasDerivAt_shift_real {z : ℂ} (hz : z ∈ UHP) (t : ℝ) :
    HasDerivAt (fun s : ℝ => H (z + s)) (deriv H (z + t)) t := by
  have h : HasDerivAt H (deriv H (z + t)) (z + t) :=
    (hH.differentiableAt (isOpen_UHP.mem_nhds (mem_UHP_add_real hz t))).hasDerivAt
  have h2 : HasDerivAt (fun w : ℂ => H (z + w)) (deriv H (z + t)) (t : ℂ) := by
    exact h.comp_const_add z (t : ℂ)
  exact h2.comp_ofReal

theorem continuousOn_deriv : ContinuousOn (deriv H) UHP :=
  (hH.deriv isOpen_UHP).continuousOn

theorem continuous_deriv_shift {z : ℂ} (hz : z ∈ UHP) :
    Continuous fun t : ℝ => deriv H (z + t) :=
  (continuousOn_deriv hH).comp_continuous (continuous_const.add continuous_ofReal)
    (fun t => mem_UHP_add_real hz t)

/-- Differentiation under the integral: `A_g' (z) = ∫ g(t) H'(z + t) dt`. -/
theorem hasDerivAt_smooth_aux {K : ℝ} {m : ℕ}
    (hG : ∀ z : ℂ, 0 < z.im → ‖H z‖ ≤ K * (1 + z.im⁻¹ ^ m)) {g : ℝ → ℝ} (hgc : Continuous g)
    (hgs : HasCompactSupport g) {z₀ : ℂ} (hz₀ : z₀ ∈ UHP) :
    HasDerivAt (smooth H g) (∫ t : ℝ, (g t : ℂ) * deriv H (z₀ + t)) z₀ := by
  have hz₀' : 0 < z₀.im := hz₀
  set δ : ℝ := z₀.im / 2 with hδdef
  have hδ : 0 < δ := half_pos hz₀'
  set D : ℝ := K * (1 + (δ / 2)⁻¹ ^ m) / (δ / 2)
  have him : ∀ z ∈ ball z₀ δ, δ ≤ z.im := by
    intro z hz
    have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by rw [← sub_im]; exact abs_im_le_norm _
    have h2 : ‖z - z₀‖ < δ := by rwa [mem_ball, dist_eq_norm] at hz
    have := neg_abs_le (z.im - z₀.im)
    linarith
  have hsub : ball z₀ δ ⊆ UHP := fun z hz => hδ.trans_le (him z hz)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => (g t : ℂ) * H (z + t))
    (F' := fun z t => (g t : ℂ) * deriv H (z + t))
    (bound := fun t => |g t| * D) (x₀ := z₀) (ball_mem_nhds z₀ hδ)
    (Filter.eventually_of_mem (isOpen_UHP.mem_nhds hz₀) fun z hz =>
      (integrable_test_mul hH hz hgc hgs).aestronglyMeasurable)
    (integrable_test_mul hH hz₀ hgc hgs)
    (((continuous_ofReal.comp hgc).mul (continuous_deriv_shift hH hz₀)).aestronglyMeasurable)
    (Eventually.of_forall fun t z hz => ?_)
    ((hgc.abs.integrable_of_hasCompactSupport hgs.abs).mul_const D)
    (Eventually.of_forall fun t z hz => ?_)
  · exact hd.2
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_deriv_le hH hG hδ (by simpa using him z hz)) (abs_nonneg _)
  · have h : HasDerivAt H (deriv H (z + t)) (z + t) :=
      (hH.differentiableAt (isOpen_UHP.mem_nhds (mem_UHP_add_real (hsub hz) t))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => H (w + t)) (deriv H (z + t)) z := by
      exact h.comp_add_const z (t : ℂ)
    exact h2.const_mul _

/-- Integration by parts: `∫ g H'(z + ·) = -∫ g' H(z + ·)` for a `C¹` test `g`. -/
theorem integral_test_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g)
    {z : ℂ} (hz : z ∈ UHP) :
    ∫ t : ℝ, (g t : ℂ) * deriv H (z + t) = -∫ t : ℝ, ((deriv g t : ℝ) : ℂ) * H (z + t) := by
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hgc' : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hgs' : HasCompactSupport (deriv g) := hgs.deriv
  have hcg : HasCompactSupport fun t => (g t : ℂ) := hgs.comp_left (g := ofReal) ofReal_zero
  have hcg' : HasCompactSupport fun t => ((deriv g t : ℝ) : ℂ) :=
    hgs'.comp_left (g := ofReal) ofReal_zero
  refine integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun t => (g t : ℂ)) (u' := fun t => ((deriv g t : ℝ) : ℂ))
    (v := fun t => H (z + t)) (v' := fun t => deriv H (z + t))
    (fun t _ => (hgd t).hasDerivAt.ofReal_comp)
    (fun t _ => hasDerivAt_shift_real hH hz t) ?_ ?_ ?_
  · exact ((continuous_ofReal.comp hgd.continuous).mul
      (continuous_deriv_shift hH hz)).integrable_of_hasCompactSupport hcg.mul_right
  · exact ((continuous_ofReal.comp hgc').mul
      (continuous_shift hH hz)).integrable_of_hasCompactSupport hcg'.mul_right
  · exact integrable_test_mul hH hz hgd.continuous hgs

/-- **`A_g' = -A_{g'}`.** -/
theorem hasDerivAt_smooth {K : ℝ} {m : ℕ}
    (hG : ∀ z : ℂ, 0 < z.im → ‖H z‖ ≤ K * (1 + z.im⁻¹ ^ m)) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgs : HasCompactSupport g) {z : ℂ} (hz : z ∈ UHP) :
    HasDerivAt (smooth H g) (-smooth H (deriv g) z) z := by
  have h := hasDerivAt_smooth_aux hH hG hg.continuous hgs hz
  rwa [integral_test_deriv hH hg hgs hz] at h

theorem differentiableOn_smooth {K : ℝ} {m : ℕ}
    (hG : ∀ z : ℂ, 0 < z.im → ‖H z‖ ≤ K * (1 + z.im⁻¹ ^ m)) {g : ℝ → ℝ} (hgc : Continuous g)
    (hgs : HasCompactSupport g) : DifferentiableOn ℂ (smooth H g) UHP := fun _ hz =>
  (hasDerivAt_smooth_aux hH hG hgc hgs hz).differentiableAt.differentiableWithinAt

end Smoothing

/-! ## Bounds on the strip `0 < Im z ≤ 1` -/

section Bounds

variable {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H UHP) {K : ℝ} {m : ℕ}
  (hG : ∀ z : ℂ, 0 < z.im → ‖H z‖ ≤ K * (1 + z.im⁻¹ ^ m))

/-- Smooth compactly supported real test functions. -/
def IsTest (g : ℝ → ℝ) : Prop := ContDiff ℝ ∞ g ∧ HasCompactSupport g

theorem IsTest.deriv {g : ℝ → ℝ} (hg : IsTest g) : IsTest (deriv g) :=
  ⟨by simpa using hg.1.iterate_deriv 1, hg.2.deriv⟩

theorem IsTest.c1 {g : ℝ → ℝ} (hg : IsTest g) : ContDiff ℝ 1 g := hg.1.of_le (by simp)

theorem IsTest.continuous {g : ℝ → ℝ} (hg : IsTest g) : Continuous g := hg.1.continuous

include hG in
theorem K_nonneg : 0 ≤ K := by
  have h := (norm_nonneg _).trans (hG I (by simp))
  have : (0 : ℝ) < 1 + I.im⁻¹ ^ m := by simp
  exact nonneg_of_mul_nonneg_left h this

/-- `‖g‖₁`. -/
def L1 (g : ℝ → ℝ) : ℝ := ∫ t, |g t|

theorem L1_nonneg (g : ℝ → ℝ) : 0 ≤ L1 g := integral_nonneg fun _ => abs_nonneg _

include hG in
/-- Global bound: `‖A_g z‖ ≤ ‖g‖₁ K (1 + (Im z)^{-m})`. -/
theorem norm_smooth_le {g : ℝ → ℝ} (hg : IsTest g) {z : ℂ} (hz : z ∈ UHP) :
    ‖smooth H g z‖ ≤ L1 g * (K * (1 + z.im⁻¹ ^ m)) := by
  unfold smooth L1
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((hg.continuous.abs.integrable_of_hasCompactSupport hg.2.abs).mul_const _)
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (by simpa using hG _ (mem_UHP_add_real hz t)) (abs_nonneg _)

/-- Strip bound with exponent `r`. -/
def StripBd (H : ℂ → ℂ) (r : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im → z.im ≤ 1 → ‖smooth H g z‖ ≤ C * z.im ^ (-r)

include hG in
theorem stripBd_base {g : ℝ → ℝ} (hg : IsTest g) : StripBd H m g := by
  have hK := K_nonneg hG
  refine ⟨L1 g * (K * 2), by have := L1_nonneg g; positivity, fun z hz hz1 => ?_⟩
  refine (norm_smooth_le hG hg hz).trans ?_
  have hy : 0 < z.im := hz
  have h1 : z.im⁻¹ ^ m = z.im ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg hy.le, Real.rpow_natCast, inv_pow]
  have h2 : 1 ≤ z.im ^ (-(m : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hz1 (by simp)
  rw [h1]
  have := L1_nonneg g
  calc L1 g * (K * (1 + z.im ^ (-(m : ℝ)))) ≤ L1 g * (K * (2 * z.im ^ (-(m : ℝ)))) := by
        gcongr; linarith
    _ = L1 g * (K * 2) * z.im ^ (-(m : ℝ)) := by ring

include hH hG in
/-- Vertical path `s ↦ A_g(x + i s)`. -/
theorem hasDerivAt_vertical {g : ℝ → ℝ} (hg : IsTest g) (x : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s : ℝ => smooth H g ((x : ℂ) + s * I))
      (-smooth H (deriv g) ((x : ℂ) + s * I) * I) s := by
  have hmem : (x : ℂ) + (s : ℂ) * I ∈ UHP := by simpa [UHP] using hs
  have hF := hasDerivAt_smooth hH hG hg.c1 hg.2 hmem
  have hin : HasDerivAt (fun w : ℂ => (x : ℂ) + w * I) I (s : ℂ) := by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const I).const_add (x : ℂ)
  exact (hF.comp (s : ℂ) hin).comp_ofReal

include hH hG in
/-- **Half-step.** If every test has strip exponent `r ≥ 1/2`, every test has exponent
`r - 1/2`. -/
theorem stripBd_step {r : ℝ} (hr : 1 / 2 ≤ r) (hall : ∀ g, IsTest g → StripBd H r g)
    {g : ℝ → ℝ} (hg : IsTest g) : StripBd H (r - 1 / 2) g := by
  obtain ⟨C', hC', hb'⟩ := hall _ hg.deriv
  have hK := K_nonneg hG
  set B1 := L1 g * (K * 2)
  have hB1 : 0 ≤ B1 := by have := L1_nonneg g; positivity
  refine ⟨B1 + 2 * C', by positivity, fun z hz hz1 => ?_⟩
  set x := z.re
  set y := z.im
  have hy : 0 < y := hz
  have hzxy : (x : ℂ) + (y : ℂ) * I = z := by simp [x, y, Complex.re_add_im]
  set φ : ℝ → ℂ := fun s => smooth H g ((x : ℂ) + s * I)
  set φ' : ℝ → ℂ := fun s => -smooth H (deriv g) ((x : ℂ) + s * I) * I
  have hcont : ContinuousOn φ' (Set.uIcc y 1) := by
    have hdiff := differentiableOn_smooth hH hG hg.deriv.continuous hg.deriv.2
    refine ((hdiff.continuousOn.comp (Continuous.continuousOn (by fun_prop)) ?_).neg).mul
      continuousOn_const
    intro s hs
    rw [Set.uIcc_of_le hz1] at hs
    show 0 < ((x : ℂ) + (s : ℂ) * I).im
    simpa using hy.trans_le hs.1
  have hftc : ∫ s in y..1, φ' s = φ 1 - φ y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => by
        rw [Set.uIcc_of_le hz1] at hs
        exact hasDerivAt_vertical hH hG hg x (hy.trans_le hs.1))
      (hcont.intervalIntegrable)
  set e : ℝ := r - 1 / 2
  have he : 0 ≤ e := by simp only [e]; linarith
  have hpt : ∀ s ∈ Set.Ioc y 1, ‖φ' s‖ ≤ C' * y ^ (-e) * s ^ (-(1 / 2 : ℝ)) := by
    intro s hs
    have hs0 : 0 < s := hy.trans hs.1
    have him : ((x : ℂ) + (s : ℂ) * I).im = s := by simp
    have h1 := hb' ((x : ℂ) + (s : ℂ) * I) (by rw [him]; exact hs0) (by rw [him]; exact hs.2)
    rw [him] at h1
    have h2 : s ^ (-r) = s ^ (-e) * s ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hs0]; congr 1; simp only [e]; ring
    have h3 : s ^ (-e) ≤ y ^ (-e) := Real.rpow_le_rpow_of_nonpos hy hs.1.le (by linarith)
    calc ‖φ' s‖ = ‖smooth H (deriv g) ((x : ℂ) + s * I)‖ := by simp [φ']
      _ ≤ C' * s ^ (-r) := h1
      _ = C' * (s ^ (-e) * s ^ (-(1 / 2 : ℝ))) := by rw [h2]
      _ ≤ C' * (y ^ (-e) * s ^ (-(1 / 2 : ℝ))) := by
        gcongr
      _ = C' * y ^ (-e) * s ^ (-(1 / 2 : ℝ)) := by ring
  have hint : IntervalIntegrable (fun s : ℝ => C' * y ^ (-e) * s ^ (-(1 / 2 : ℝ))) volume y 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hnorm : ‖φ 1 - φ y‖ ≤ 2 * C' * y ^ (-e) := by
    rw [← hftc]
    refine (intervalIntegral.norm_integral_le_of_norm_le hz1
      (Eventually.of_forall fun s hs => hpt s hs) hint).trans ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (by left; norm_num)]
    have hyr : 0 ≤ y ^ (-(1 / 2 : ℝ) + 1) := Real.rpow_nonneg hy.le _
    have hye : 0 ≤ y ^ (-e) := Real.rpow_nonneg hy.le _
    have : ((1 : ℝ) ^ (-(1 / 2 : ℝ) + 1) - y ^ (-(1 / 2 : ℝ) + 1)) / (-(1 / 2 : ℝ) + 1) ≤ 2 := by
      rw [Real.one_rpow]; norm_num; linarith
    calc C' * y ^ (-e) * (((1 : ℝ) ^ (-(1 / 2 : ℝ) + 1) - y ^ (-(1 / 2 : ℝ) + 1)) /
          (-(1 / 2 : ℝ) + 1)) ≤ C' * y ^ (-e) * 2 := by gcongr
      _ = 2 * C' * y ^ (-e) := by ring
  have hφ1 : ‖φ 1‖ ≤ B1 := by
    have hmem : (x : ℂ) + ((1 : ℝ) : ℂ) * I ∈ UHP := by simp [UHP]
    refine (norm_smooth_le hG hg hmem).trans (le_of_eq ?_)
    rw [show ((x : ℂ) + ((1 : ℝ) : ℂ) * I).im = 1 by simp]
    simp only [B1]; norm_num
  have hye1 : 1 ≤ y ^ (-e) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hz1 (by linarith)
  have hφy : φ y = smooth H g z := by simp only [φ]; rw [hzxy]
  rw [← hφy]
  calc ‖φ y‖ ≤ ‖φ 1‖ + ‖φ 1 - φ y‖ := by
        have := norm_sub_le (φ 1) (φ 1 - φ y); simpa using this
    _ ≤ B1 + 2 * C' * y ^ (-e) := add_le_add hφ1 hnorm
    _ ≤ B1 * y ^ (-e) + 2 * C' * y ^ (-e) := by
        gcongr; exact le_mul_of_one_le_right hB1 hye1
    _ = (B1 + 2 * C') * y ^ (-e) := by ring

include hH hG in
/-- After `k ≤ 2m` half-steps every test has strip exponent `m - k/2`. -/
theorem stripBd_iter : ∀ k : ℕ, k ≤ 2 * m → ∀ g, IsTest g → StripBd H ((m : ℝ) - k / 2) g
  | 0, _, g, hg => by simpa using stripBd_base hG hg
  | k + 1, hk, g, hg => by
    have hr : (1 : ℝ) / 2 ≤ (m : ℝ) - k / 2 := by
      have : ((k : ℝ) + 1) ≤ 2 * m := by exact_mod_cast hk
      linarith
    have h := stripBd_step hH hG hr (stripBd_iter k (by omega)) hg
    convert h using 1
    push_cast; ring

include hH hG in
/-- Every smoothing `A_g` is bounded on the upper half-plane. -/
theorem bounded_smooth {g : ℝ → ℝ} (hg : IsTest g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ UHP, ‖smooth H g z‖ ≤ M := by
  obtain ⟨C, hC, hb⟩ := stripBd_iter hH hG (2 * m) le_rfl g hg
  have hK := K_nonneg hG
  refine ⟨C + L1 g * (K * 2), by have := L1_nonneg g; positivity, fun z hz => ?_⟩
  have hz' : 0 < z.im := hz
  by_cases h1 : z.im ≤ 1
  · have := hb z hz' h1
    have e : (m : ℝ) - ((2 * m : ℕ) : ℝ) / 2 = 0 := by push_cast; ring
    rw [e, neg_zero, Real.rpow_zero, mul_one] at this
    have := L1_nonneg g
    nlinarith
  · rw [not_le] at h1
    have hinv : z.im⁻¹ ^ m ≤ 1 := pow_le_one₀ (inv_nonneg.2 hz'.le) (inv_le_one_of_one_le₀ h1.le)
    have := (norm_smooth_le hG hg hz).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith : 1 + z.im⁻¹ ^ m ≤ 2) hK)
        (L1_nonneg g))
    linarith

include hH hG in
/-- Every smoothing `A_g` is Lipschitz on the upper half-plane. -/
theorem lipschitz_smooth {g : ℝ → ℝ} (hg : IsTest g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ UHP, ∀ w ∈ UHP, ‖smooth H g w - smooth H g z‖ ≤ L * ‖w - z‖ := by
  obtain ⟨M, hM, hb⟩ := bounded_smooth hH hG hg.deriv
  refine ⟨M, hM, fun z hz w hw => ?_⟩
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun u => -smooth H (deriv g) u)
    (fun u hu => (hasDerivAt_smooth hH hG hg.c1 hg.2 hu).hasDerivWithinAt)
    (fun u hu => by rw [norm_neg]; exact hb u hu) (convex_halfSpace_im_gt (r := 0)) hz hw

end Bounds

/-! ## Boundary values and the conclusion -/

section Conclusion

variable {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H UHP) {K : ℝ} {m : ℕ}
  (hG : ∀ z : ℂ, 0 < z.im → ‖H z‖ ≤ K * (1 + z.im⁻¹ ^ m))
  (hbd : ∀ g : ℝ → ℝ, IsTest g →
    Tendsto (fun y : ℝ => ∫ t : ℝ, (g t : ℂ) * H (t + y * I)) (𝓝[>] 0) (𝓝 0))

theorem IsTest.translate {g : ℝ → ℝ} (hg : IsTest g) (a : ℝ) : IsTest fun t => g (t - a) :=
  ⟨hg.1.comp (contDiff_id.sub contDiff_const),
    hg.2.comp_homeomorph (Homeomorph.subRight a)⟩

include hbd in
/-- Along each vertical line, `A_g(x₀ + i y) → 0` as `y → 0⁺`. -/
theorem tendsto_smooth_vertical {g : ℝ → ℝ} (hg : IsTest g) (x₀ : ℝ) :
    Tendsto (fun y : ℝ => smooth H g ((x₀ : ℂ) + y * I)) (𝓝[>] 0) (𝓝 0) := by
  refine (hbd _ (hg.translate x₀)).congr fun y => ?_
  unfold smooth
  rw [← integral_add_right_eq_self _ x₀]
  congr 1
  funext t
  simp only [add_sub_cancel_right]
  congr 2
  push_cast
  ring

/-- `A_g` extended by `0` off the open half-plane. -/
def smoothExt (H : ℂ → ℂ) (g : ℝ → ℝ) (z : ℂ) : ℂ := if 0 < z.im then smooth H g z else 0

include hH hG hbd in
theorem diffContOnCl_smoothExt {g : ℝ → ℝ} (hg : IsTest g) :
    DiffContOnCl ℂ (smoothExt H g) UHP := by
  have hd := differentiableOn_smooth hH hG hg.continuous hg.2
  refine ⟨hd.congr fun z hz => if_pos hz, ?_⟩
  rw [closure_upper]
  intro z₀ hz₀
  by_cases hpos : 0 < z₀.im
  · have hca : ContinuousAt (smooth H g) z₀ :=
      hd.continuousOn.continuousAt (isOpen_UHP.mem_nhds hpos)
    have heq : smooth H g =ᶠ[𝓝 z₀] smoothExt H g :=
      Filter.eventually_of_mem (isOpen_UHP.mem_nhds hpos) fun z hz => (if_pos hz).symm
    exact (hca.congr heq).continuousWithinAt
  · have him0 : z₀.im = 0 := le_antisymm (not_lt.1 hpos) hz₀
    have hz₀eq : z₀ = (z₀.re : ℂ) := by
      apply Complex.ext <;> simp [him0]
    have hext0 : smoothExt H g z₀ = 0 := if_neg hpos
    obtain ⟨L, hL, hlip⟩ := lipschitz_smooth hH hG hg
    have ht := tendsto_smooth_vertical hbd hg z₀.re
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.tendsto_nhdsWithin_nhds.1 ht (ε / 2) (half_pos hε)
    refine ⟨min δ₁ (ε / (2 * (L + 1))), lt_min hδ₁ (by positivity), fun w hw hdist => ?_⟩
    rw [hext0, dist_zero_right]
    unfold smoothExt
    split_ifs with hwpos
    · have hd1 : |w.im| < δ₁ := by
        have : |w.im - z₀.im| ≤ ‖w - z₀‖ := by rw [← sub_im]; exact abs_im_le_norm _
        rw [him0, sub_zero] at this
        rw [dist_eq_norm] at hdist
        exact this.trans_lt (hdist.trans_le (min_le_left _ _))
      have hv : ‖smooth H g ((z₀.re : ℂ) + w.im * I)‖ < ε / 2 := by
        have := hδ₁' (show w.im ∈ Set.Ioi (0 : ℝ) from hwpos)
          (by rw [Real.dist_eq, sub_zero]; exact hd1)
        rwa [dist_zero_right] at this
      have hmem : (z₀.re : ℂ) + w.im * I ∈ UHP := by simpa [UHP] using hwpos
      have hlw := hlip _ hmem w hwpos
      have hdiff : ‖w - ((z₀.re : ℂ) + w.im * I)‖ = |w.re - z₀.re| := by
        have : w - ((z₀.re : ℂ) + w.im * I) = ((w.re - z₀.re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs]
      have hre : |w.re - z₀.re| < ε / (2 * (L + 1)) := by
        have : |w.re - z₀.re| ≤ ‖w - z₀‖ := by rw [← sub_re]; exact abs_re_le_norm _
        rw [dist_eq_norm] at hdist
        exact this.trans_lt (hdist.trans_le (min_le_right _ _))
      have hLre : L * |w.re - z₀.re| ≤ ε / 2 := by
        have h1 : L * |w.re - z₀.re| ≤ L * (ε / (2 * (L + 1))) :=
          mul_le_mul_of_nonneg_left hre.le hL
        have h2 : L * (ε / (2 * (L + 1))) ≤ ε / 2 := by
          rw [mul_div_assoc']
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
      calc ‖smooth H g w‖ ≤ ‖smooth H g w - smooth H g ((z₀.re : ℂ) + w.im * I)‖ +
            ‖smooth H g ((z₀.re : ℂ) + w.im * I)‖ := norm_le_norm_sub_add _ _
        _ ≤ L * |w.re - z₀.re| + ‖smooth H g ((z₀.re : ℂ) + w.im * I)‖ := by
            rw [← hdiff]; gcongr
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := add_halves ε
    · rw [norm_zero]; exact hε

include hH hG hbd in
theorem smooth_eq_zero {g : ℝ → ℝ} (hg : IsTest g) {z : ℂ} (hz : z ∈ UHP) :
    smooth H g z = 0 := by
  obtain ⟨M, -, hM⟩ := bounded_smooth hH hG hg
  have h := eq_zero_upper_of_bounded (diffContOnCl_smoothExt hH hG hbd hg) (M := M)
    (fun w _ => by
      unfold smoothExt
      split_ifs with hw
      · exact hM w hw
      · rw [norm_zero]; exact le_trans (norm_nonneg (smooth H g z)) (hM z hz))
    (fun t => by unfold smoothExt; simp) (le_of_lt hz)
  unfold smoothExt at h
  rwa [if_pos (show 0 < z.im from hz)] at h

include hH hG hbd in
/-- **Boundary uniqueness with distributional boundary values (9D, part 2).** -/
theorem eq_zero_of_distBoundary {z : ℂ} (hz : z ∈ UHP) : H z = 0 := by
  have hc := continuous_shift hH hz
  have hae : ∀ᵐ t : ℝ, H (z + t) = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable fun g hg hgs => ?_
    have := smooth_eq_zero hH hG hbd ⟨hg, hgs⟩ hz
    unfold smooth at this
    simpa [Complex.real_smul] using this
  have h0 : (fun t : ℝ => H (z + t)) = fun _ => 0 :=
    (Continuous.ae_eq_iff_eq volume hc continuous_const).1 hae
  simpa using congrFun h0 0

end Conclusion

/-! ## Application to the heat form and the gap -/

section Application

variable {H' : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
  {T : YangMills.WightmanTheory H' Labels}

/-- The bounded continuous `F_ψ` has its real-axis values as distributional boundary
values. -/
theorem tendsto_tubeFun_boundary (hT : T.W0) (ψ : H'.carrier) {g : ℝ → ℝ} (hg : IsTest g) :
    Tendsto (fun y : ℝ => ∫ t : ℝ, (g t : ℂ) * tubeFun T ψ (t + y * I)) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ, (g t : ℂ) * tubeFun T ψ t)) := by
  set c := (T.energyMomentum.diagonal ψ).real Set.univ
  have hcont := continuousOn_tubeFun hT ψ
  have hpt : ∀ t : ℝ, Tendsto (fun y : ℝ => tubeFun T ψ (t + y * I)) (𝓝[>] 0)
      (𝓝 (tubeFun T ψ t)) := by
    intro t
    have hin : Tendsto (fun y : ℝ => (t : ℂ) + y * I) (𝓝[>] 0)
        (𝓝[{z : ℂ | 0 ≤ z.im}] (t : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun y : ℝ => (t : ℂ) + y * I := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun y hy => by
          show 0 ≤ ((t : ℂ) + (y : ℂ) * I).im
          simpa using le_of_lt hy
    exact (hcont (t : ℂ) (by simp)).tendsto.comp hin
  refine tendsto_integral_filter_of_dominated_convergence (fun t => |g t| * c) ?_ ?_ ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun y hy => ?_
    have hmeas : Continuous fun t : ℝ => tubeFun T ψ (t + y * I) := by
      refine hcont.comp_continuous (by fun_prop) fun t => ?_
      show 0 ≤ ((t : ℂ) + (y : ℂ) * I).im
      simpa using le_of_lt hy
    exact ((continuous_ofReal.comp hg.continuous).mul hmeas).aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun y hy => Eventually.of_forall fun t => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_tubeFun_le hT ψ (by simpa using le_of_lt hy))
      (abs_nonneg _)
  · exact (hg.continuous.abs.integrable_of_hasCompactSupport hg.2.abs).mul_const _
  · exact Eventually.of_forall fun t => (hpt t).const_mul _

/-- **Heat from a distributional extension.** Let `G` be holomorphic on the upper
half-plane with blow-up at most `K (1 + (Im z)^{-m})`, whose distributional boundary values
are the real-axis values `⟨ψ, U(t e₀) ψ⟩`. Then `heat T ψ s = G(i s)` for `s > 0`. -/
theorem heat_eq_of_distExtension (hT : T.W0) (ψ : H'.carrier) {G : ℂ → ℂ}
    (hGd : DifferentiableOn ℂ G UHP) {K : ℝ} {m : ℕ}
    (hGg : ∀ z : ℂ, 0 < z.im → ‖G z‖ ≤ K * (1 + z.im⁻¹ ^ m))
    (hGb : ∀ g : ℝ → ℝ, IsTest g →
      Tendsto (fun y : ℝ => ∫ t : ℝ, (g t : ℂ) * G (t + y * I)) (𝓝[>] 0)
        (𝓝 (∫ t : ℝ, (g t : ℂ) * inner ℂ ψ
          (T.translations.operator (EuclideanSpace.single YangMills.timeAxis t) ψ))))
    {s : ℝ} (hs : 0 < s) : (YangMillsMassGap.heat T ψ s : ℂ) = G ((s : ℂ) * I) := by
  set c := (T.energyMomentum.diagonal ψ).real Set.univ
  have hc : 0 ≤ c := measureReal_nonneg
  have hK := K_nonneg hGg
  set D : ℂ → ℂ := fun z => tubeFun T ψ z - G z
  have hFd : DifferentiableOn ℂ (tubeFun T ψ) UHP := differentiableOn_tubeFun hT ψ
  have hDd : DifferentiableOn ℂ D UHP := hFd.sub hGd
  have hDg : ∀ z : ℂ, 0 < z.im → ‖D z‖ ≤ (c + K) * (1 + z.im⁻¹ ^ m) := by
    intro z hz
    have h1 : 1 ≤ 1 + z.im⁻¹ ^ m := by
      have : 0 ≤ z.im⁻¹ ^ m := pow_nonneg (inv_nonneg.2 hz.le) _
      linarith
    calc ‖D z‖ ≤ ‖tubeFun T ψ z‖ + ‖G z‖ := norm_sub_le _ _
      _ ≤ c + K * (1 + z.im⁻¹ ^ m) := add_le_add (norm_tubeFun_le hT ψ hz.le) (hGg z hz)
      _ ≤ c * (1 + z.im⁻¹ ^ m) + K * (1 + z.im⁻¹ ^ m) := by
          gcongr; exact le_mul_of_one_le_right hc h1
      _ = (c + K) * (1 + z.im⁻¹ ^ m) := by ring
  have hDb : ∀ g : ℝ → ℝ, IsTest g →
      Tendsto (fun y : ℝ => ∫ t : ℝ, (g t : ℂ) * D (t + y * I)) (𝓝[>] 0) (𝓝 0) := by
    intro g hg
    have hlim := (tendsto_tubeFun_boundary hT ψ hg).sub (hGb g hg)
    have heq : (∫ t : ℝ, (g t : ℂ) * tubeFun T ψ t) - ∫ t : ℝ, (g t : ℂ) * inner ℂ ψ
        (T.translations.operator (EuclideanSpace.single YangMills.timeAxis t) ψ) = 0 := by
      rw [sub_eq_zero]
      congr 1; funext t; rw [tubeFun_real hT ψ t]
    rw [heq] at hlim
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun y hy => ?_)
    have hmem : ((y : ℂ) * I) ∈ UHP := by simpa [UHP] using hy
    have hF := integrable_test_mul hFd hmem hg.continuous hg.2
    have hG := integrable_test_mul hGd hmem hg.continuous hg.2
    rw [← integral_sub (by simpa [add_comm] using hF) (by simpa [add_comm] using hG)]
    congr 1; funext t; simp only [D]; ring
  have hmem : (s : ℂ) * I ∈ UHP := by simpa [UHP] using hs
  have h0 := eq_zero_of_distBoundary hDd hDg hDb hmem
  rw [← tubeFun_imag]
  exact sub_eq_zero.1 h0

/-- **Reduction of the gap to distributional extensions of truncated Wightman functions.**
If, for every word `w`, the truncated Wightman function `truncW T w` is the distributional
boundary value of a holomorphic `G_w` on the upper half-plane with polynomial blow-up
`K_w (1 + (Im z)^{-m_w})` and `‖G_w(i s)‖ ≤ A_w e^{-Δ s}` for `s > 0`, then the theory has
the contract energy and mass gaps at `Δ`. -/
theorem hasGapsAt_of_distExtensions (hT : T.Axioms) {Δ : ℝ} (hΔ : 0 < Δ)
    (hext : ∀ w : List (Labels.carrier × YangMills.TestFunction), ∃ G : ℂ → ℂ, ∃ K : ℝ,
      ∃ m : ℕ, DifferentiableOn ℂ G UHP ∧
      (∀ z : ℂ, 0 < z.im → ‖G z‖ ≤ K * (1 + z.im⁻¹ ^ m)) ∧
      (∀ g : ℝ → ℝ, IsTest g →
        Tendsto (fun y : ℝ => ∫ t : ℝ, (g t : ℂ) * G (t + y * I)) (𝓝[>] 0)
          (𝓝 (∫ t : ℝ, (g t : ℂ) * truncW T w t))) ∧
      ∃ A : ℝ, ∀ s : ℝ, 0 < s → ‖G ((s : ℂ) * I)‖ ≤ A * Real.exp (-(Δ * s))) :
    HasEnergyGapAt T Δ ∧ HasMassGapAt T Δ := by
  refine hasGapsAt_of_wordDecay hT hΔ fun w => ?_
  obtain ⟨G, K, m, hGd, hGg, hGb, A, hA⟩ := hext w
  set ψ := centerL T.fields.vacuum.1 (T.fields.vector w).1
  have hreal : ∀ t : ℝ, truncW T w t = inner ℂ ψ
      (T.translations.operator (EuclideanSpace.single YangMills.timeAxis t) ψ) := by
    intro t
    rw [← tubeFun_real hT.w0, tubeFun_centered_real T hT]; rfl
  have hGb' : ∀ g : ℝ → ℝ, IsTest g →
      Tendsto (fun y : ℝ => ∫ t : ℝ, (g t : ℂ) * G (t + y * I)) (𝓝[>] 0)
        (𝓝 (∫ t : ℝ, (g t : ℂ) * inner ℂ ψ
          (T.translations.operator (EuclideanSpace.single YangMills.timeAxis t) ψ))) := by
    intro g hg
    have := hGb g hg
    simp_rw [hreal] at this
    exact this
  set c := (T.energyMomentum.diagonal ψ).real Set.univ
  refine ⟨max A c, fun s hs => ?_⟩
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0
    have : YangMillsMassGap.heat T ψ 0 = c := by
      simp [YangMillsMassGap.heat, c]
    rw [this]; simp
  · have h := heat_eq_of_distExtension hT.w0 ψ hGd hGg hGb' hpos
    have hre : YangMillsMassGap.heat T ψ s ≤ ‖G ((s : ℂ) * I)‖ := by
      rw [← h, Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    exact hre.trans ((hA s hpos).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))

end Application

end MassGapBridge.Tube
