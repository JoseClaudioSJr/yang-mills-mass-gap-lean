import MassGapBridge.BoundaryUniqueness

/-!
# Partial boundary values: quantitative core (Block 9E infrastructure, part 1)

Abstract setting: a family `A i : ℂ → ℂ` (`i : ι`), holomorphic on the upper half-plane,
closed under differentiation along a map `D : ι → ι` (`(A i)' = A (D i)`). If every
iterate `D^[j] i`, `j ≤ 2m + 1`, blows up at most like `c (Im ζ)^{-m}` on the strip
`0 < Im ζ ≤ 1` and is bounded by `b` on the line `Im ζ = 1`, then

* `A i` is bounded by `3^{2m} (b + c)` on the strip (`norm_le_of_iter`);
* `A i` has boundary values `L` with the **uniform rate**
  `‖A i (x + i y) - L x‖ ≤ 3^{2m} (b + c) · y` (`exists_partialLimit`).

The constants depend only on `b`, `c`, `m`: this is what gives uniformity in external
parameters when the family is built from the public continuation (part 2, not yet done).
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Tube

open Complex MeasureTheory Filter Topology Set Metric

/-! ## Quantitative half-step -/

/-- **Half-step, quantitative.** -/
theorem strip_half_step {F F' : ℂ → ℂ} (hd : ∀ ζ : ℂ, 0 < ζ.im → HasDerivAt F (F' ζ) ζ)
    (hcont : ContinuousOn F' UHP) {r c b : ℝ} (hr : 1 / 2 ≤ r) (hc : 0 ≤ c)
    (hF' : ∀ ζ : ℂ, 0 < ζ.im → ζ.im ≤ 1 → ‖F' ζ‖ ≤ c * ζ.im ^ (-r))
    (hb : ∀ x : ℝ, ‖F ((x : ℂ) + I)‖ ≤ b) {ζ : ℂ} (hz : 0 < ζ.im) (hz1 : ζ.im ≤ 1) :
    ‖F ζ‖ ≤ (b + 2 * c) * ζ.im ^ (-(r - 1 / 2)) := by
  set x := ζ.re
  set y := ζ.im
  have hy : 0 < y := hz
  have hB : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  have hzxy : (x : ℂ) + (y : ℂ) * I = ζ := by simp [x, y, Complex.re_add_im]
  set φ : ℝ → ℂ := fun s => F ((x : ℂ) + s * I)
  set φ' : ℝ → ℂ := fun s => F' ((x : ℂ) + s * I) * I
  have hcont' : ContinuousOn φ' (Set.uIcc y 1) := by
    refine (hcont.comp (Continuous.continuousOn (by fun_prop)) ?_).mul continuousOn_const
    intro s hs
    rw [Set.uIcc_of_le hz1] at hs
    show 0 < ((x : ℂ) + (s : ℂ) * I).im
    simpa using hy.trans_le hs.1
  have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt φ (φ' s) s := by
    intro s hs
    have hmem : 0 < ((x : ℂ) + (s : ℂ) * I).im := by simpa using hs
    have hin : HasDerivAt (fun w : ℂ => (x : ℂ) + w * I) I (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const I).const_add (x : ℂ)
    exact ((hd _ hmem).comp (s : ℂ) hin).comp_ofReal
  have hftc : ∫ s in y..1, φ' s = φ 1 - φ y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => by
        rw [Set.uIcc_of_le hz1] at hs
        exact hderiv s (hy.trans_le hs.1))
      hcont'.intervalIntegrable
  set e : ℝ := r - 1 / 2
  have hpt : ∀ s ∈ Set.Ioc y 1, ‖φ' s‖ ≤ c * y ^ (-e) * s ^ (-(1 / 2 : ℝ)) := by
    intro s hs
    have hs0 : 0 < s := hy.trans hs.1
    have him : ((x : ℂ) + (s : ℂ) * I).im = s := by simp
    have h1 := hF' ((x : ℂ) + (s : ℂ) * I) (by rw [him]; exact hs0) (by rw [him]; exact hs.2)
    rw [him] at h1
    have h2 : s ^ (-r) = s ^ (-e) * s ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hs0]; congr 1; simp only [e]; ring
    have h3 : s ^ (-e) ≤ y ^ (-e) := Real.rpow_le_rpow_of_nonpos hy hs.1.le (by simp only [e]; linarith)
    calc ‖φ' s‖ = ‖F' ((x : ℂ) + s * I)‖ := by simp [φ']
      _ ≤ c * s ^ (-r) := h1
      _ = c * (s ^ (-e) * s ^ (-(1 / 2 : ℝ))) := by rw [h2]
      _ ≤ c * (y ^ (-e) * s ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = c * y ^ (-e) * s ^ (-(1 / 2 : ℝ)) := by ring
  have hint : IntervalIntegrable (fun s : ℝ => c * y ^ (-e) * s ^ (-(1 / 2 : ℝ))) volume y 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hnorm : ‖φ 1 - φ y‖ ≤ 2 * c * y ^ (-e) := by
    rw [← hftc]
    refine (intervalIntegral.norm_integral_le_of_norm_le hz1
      (Eventually.of_forall fun s hs => hpt s hs) hint).trans ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (by left; norm_num)]
    have hyr : 0 ≤ y ^ (-(1 / 2 : ℝ) + 1) := Real.rpow_nonneg hy.le _
    have hye : 0 ≤ y ^ (-e) := Real.rpow_nonneg hy.le _
    have : ((1 : ℝ) ^ (-(1 / 2 : ℝ) + 1) - y ^ (-(1 / 2 : ℝ) + 1)) / (-(1 / 2 : ℝ) + 1) ≤ 2 := by
      rw [Real.one_rpow]; norm_num; linarith
    calc c * y ^ (-e) * (((1 : ℝ) ^ (-(1 / 2 : ℝ) + 1) - y ^ (-(1 / 2 : ℝ) + 1)) /
          (-(1 / 2 : ℝ) + 1)) ≤ c * y ^ (-e) * 2 := by gcongr
      _ = 2 * c * y ^ (-e) := by ring
  have hφ1 : ‖φ 1‖ ≤ b := by simpa [φ] using hb x
  have hye1 : 1 ≤ y ^ (-e) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hz1 (by simp only [e]; linarith)
  have hφy : φ y = F ζ := by simp only [φ]; rw [hzxy]
  rw [← hφy]
  calc ‖φ y‖ ≤ ‖φ 1‖ + ‖φ 1 - φ y‖ := by
        have := norm_sub_le (φ 1) (φ 1 - φ y); simpa using this
    _ ≤ b + 2 * c * y ^ (-e) := add_le_add hφ1 hnorm
    _ ≤ b * y ^ (-e) + 2 * c * y ^ (-e) := by
        gcongr; exact le_mul_of_one_le_right hB hye1
    _ = (b + 2 * c) * y ^ (-e) := by ring

/-! ## Iteration over a derivative-closed family -/

section Family

variable {ι : Type*} (A : ι → ℂ → ℂ) (D : ι → ι)
  (hd : ∀ (i : ι) (ζ : ℂ), 0 < ζ.im → HasDerivAt (A i) (A (D i) ζ) ζ)

include hd in
theorem continuousOn_family (i : ι) : ContinuousOn (A i) UHP := fun ζ hζ =>
  (hd i ζ hζ).continuousAt.continuousWithinAt

include hd in
/-- After `k` half-steps, every iterate `D^[j] i` with `j + k ≤ 2m` has exponent
`m - k/2`, with constant `3^k (b + c)`. -/
theorem strip_iter {m : ℕ} {b c : ℝ} (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (i : ι)
    (hbase : ∀ j ≤ 2 * m, ∀ ζ : ℂ, 0 < ζ.im → ζ.im ≤ 1 →
      ‖A (D^[j] i) ζ‖ ≤ c * ζ.im ^ (-(m : ℝ)))
    (hanchor : ∀ j ≤ 2 * m, ∀ x : ℝ, ‖A (D^[j] i) ((x : ℂ) + I)‖ ≤ b) :
    ∀ k : ℕ, k ≤ 2 * m → ∀ j : ℕ, j + k ≤ 2 * m → ∀ ζ : ℂ, 0 < ζ.im → ζ.im ≤ 1 →
      ‖A (D^[j] i) ζ‖ ≤ 3 ^ k * (b + c) * ζ.im ^ (-((m : ℝ) - k / 2))
  | 0, _, j, hj, ζ, hz, hz1 => by
    have := hbase j (by omega) ζ hz hz1
    have hle : c ≤ b + c := by linarith
    have hpos : 0 ≤ ζ.im ^ (-(m : ℝ)) := Real.rpow_nonneg hz.le _
    simp only [pow_zero, one_mul, CharP.cast_eq_zero, zero_div, sub_zero]
    exact this.trans (mul_le_mul_of_nonneg_right hle hpos)
  | k + 1, hk, j, hj, ζ, hz, hz1 => by
    have hr : (1 : ℝ) / 2 ≤ (m : ℝ) - k / 2 := by
      have : ((k : ℝ) + 1) ≤ 2 * m := by exact_mod_cast hk
      linarith
    have hE : 0 ≤ 3 ^ k * (b + c) := by positivity
    have hstep := strip_half_step (F := A (D^[j] i)) (F' := A (D^[j + 1] i))
      (fun w hw => by
        have := hd (D^[j] i) w hw
        rwa [← Function.iterate_succ_apply' D j i] at this)
      (continuousOn_family A D hd _) hr hE
      (fun w hw hw1 => strip_iter hb0 hc0 i hbase hanchor k (by omega) (j + 1) (by omega)
        w hw hw1)
      (hanchor j (by omega)) hz hz1
    have hb' : b + 2 * (3 ^ k * (b + c)) ≤ 3 ^ (k + 1) * (b + c) := by
      have : b ≤ 3 ^ k * (b + c) := by
        have h1 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      rw [pow_succ]; linarith
    have hpos : 0 ≤ ζ.im ^ (-((m : ℝ) - k / 2 - 1 / 2)) := Real.rpow_nonneg hz.le _
    have e : -((m : ℝ) - ((k + 1 : ℕ) : ℝ) / 2) = -((m : ℝ) - k / 2 - 1 / 2) := by
      push_cast; ring
    rw [e]
    exact hstep.trans (mul_le_mul_of_nonneg_right hb' hpos)

include hd in
/-- **Boundedness on the strip.** -/
theorem norm_le_of_iter {m : ℕ} {b c : ℝ} (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (i : ι)
    (hbase : ∀ j ≤ 2 * m, ∀ ζ : ℂ, 0 < ζ.im → ζ.im ≤ 1 →
      ‖A (D^[j] i) ζ‖ ≤ c * ζ.im ^ (-(m : ℝ)))
    (hanchor : ∀ j ≤ 2 * m, ∀ x : ℝ, ‖A (D^[j] i) ((x : ℂ) + I)‖ ≤ b)
    {ζ : ℂ} (hz : 0 < ζ.im) (hz1 : ζ.im ≤ 1) : ‖A i ζ‖ ≤ 3 ^ (2 * m) * (b + c) := by
  have h := strip_iter A D hd hb0 hc0 i hbase hanchor (2 * m) le_rfl 0 (by omega) ζ hz hz1
  have e : -((m : ℝ) - ((2 * m : ℕ) : ℝ) / 2) = 0 := by push_cast; ring
  rwa [e, Real.rpow_zero, mul_one, Function.iterate_zero_apply] at h

include hd in
/-- **Partial boundary value with a uniform rate.** If the iterates up to order `2m + 1`
satisfy the base and anchor bounds, then `A i (x + i y)` converges as `y → 0⁺`, and
`‖A i (x + i y) - L x‖ ≤ 3^{2m} (b + c) · y` for `0 < y ≤ 1`. -/
theorem exists_partialLimit {m : ℕ} {b c : ℝ} (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (i : ι)
    (hbase : ∀ j ≤ 2 * m + 1, ∀ ζ : ℂ, 0 < ζ.im → ζ.im ≤ 1 →
      ‖A (D^[j] i) ζ‖ ≤ c * ζ.im ^ (-(m : ℝ)))
    (hanchor : ∀ j ≤ 2 * m + 1, ∀ x : ℝ, ‖A (D^[j] i) ((x : ℂ) + I)‖ ≤ b) :
    ∃ L : ℝ → ℂ, ∀ x y : ℝ, 0 < y → y ≤ 1 →
      ‖A i ((x : ℂ) + y * I) - L x‖ ≤ 3 ^ (2 * m) * (b + c) * y := by
  set M : ℝ := 3 ^ (2 * m) * (b + c)
  -- the derivative `A (D i)` is bounded by `M` on the strip
  have hDb : ∀ ζ : ℂ, 0 < ζ.im → ζ.im ≤ 1 → ‖A (D i) ζ‖ ≤ M := by
    intro ζ hz hz1
    refine norm_le_of_iter A D hd hb0 hc0 (D i) (fun j hj w hw hw1 => ?_)
      (fun j hj x => ?_) hz hz1
    · have := hbase (j + 1) (by omega) w hw hw1
      rwa [Function.iterate_succ_apply] at this
    · have := hanchor (j + 1) (by omega) x
      rwa [Function.iterate_succ_apply] at this
  have hM : 0 ≤ M := by positivity
  -- vertical Lipschitz bound
  have hlip : ∀ x y y' : ℝ, 0 < y → y ≤ 1 → 0 < y' → y' ≤ 1 →
      ‖A i ((x : ℂ) + y * I) - A i ((x : ℂ) + y' * I)‖ ≤ M * |y - y'| := by
    intro x y y' hy hy1 hy' hy'1
    set S : Set ℂ := {w : ℂ | 0 < w.im ∧ w.im ≤ 1}
    have hS : Convex ℝ S :=
      (convex_halfSpace_im_gt (r := 0)).inter (convex_halfSpace_im_le (r := 1))
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := A i)
      (f' := fun w => A (D i) w) (s := S)
      (fun w hw => (hd i w hw.1).hasDerivWithinAt) (fun w hw => hDb w hw.1 hw.2) hS
      (x := (x : ℂ) + y' * I) (y := (x : ℂ) + y * I) (by simp [S, hy', hy'1])
      (by simp [S, hy, hy1])
    have e : (x : ℂ) + y * I - ((x : ℂ) + y' * I) = ((y - y' : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  -- Cauchy criterion along `y → 0⁺`
  have hcauchy : ∀ x : ℝ, ∃ l : ℂ,
      Tendsto (fun y : ℝ => A i ((x : ℂ) + y * I)) (𝓝[>] 0) (𝓝 l) := by
    intro x
    have hc : Cauchy (Filter.map (fun y : ℝ => A i ((x : ℂ) + y * I)) (𝓝[>] 0)) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
      have hpos : (0 : ℝ) < min 1 (ε / (2 * (M + 1))) := by positivity
      refine ⟨(fun y : ℝ => A i ((x : ℂ) + y * I)) '' Set.Ioo (0 : ℝ) (min 1 (ε / (2 * (M + 1)))),
        Filter.image_mem_map (Ioo_mem_nhdsGT hpos), ?_⟩
      rintro _ ⟨y, ⟨hy0, hy1⟩, rfl⟩ _ ⟨y', ⟨hy0', hy1'⟩, rfl⟩
      rw [dist_eq_norm]
      have hyle : y ≤ 1 := (hy1.trans_le (min_le_left _ _)).le
      have hyle' : y' ≤ 1 := (hy1'.trans_le (min_le_left _ _)).le
      have hab : |y - y'| < ε / (2 * (M + 1)) := by
        rw [abs_lt]
        constructor <;> linarith [hy1.trans_le (min_le_right _ _),
          hy1'.trans_le (min_le_right _ _)]
      calc ‖A i ((x : ℂ) + y * I) - A i ((x : ℂ) + y' * I)‖ ≤ M * |y - y'| :=
            hlip x y y' hy0 hyle hy0' hyle'
        _ ≤ M * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hab.le hM
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
    obtain ⟨l, hl⟩ := cauchy_map_iff_exists_tendsto.1 hc
    exact ⟨l, hl⟩
  choose L hL using hcauchy
  refine ⟨L, fun x y hy hy1 => ?_⟩
  -- pass to the limit `y' → 0⁺` in the Lipschitz bound
  have hlim : Tendsto (fun y' : ℝ => ‖A i ((x : ℂ) + y * I) - A i ((x : ℂ) + y' * I)‖)
      (𝓝[>] 0) (𝓝 ‖A i ((x : ℂ) + y * I) - L x‖) :=
    (tendsto_const_nhds.sub (hL x)).norm
  have hbnd : Tendsto (fun y' : ℝ => M * |y - y'|) (𝓝[>] 0) (𝓝 (M * |y - 0|)) :=
    ((continuous_const.mul ((continuous_const.sub continuous_id).abs)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ (y' : ℝ) in 𝓝[>] (0 : ℝ),
      ‖A i ((x : ℂ) + (y : ℂ) * I) - A i ((x : ℂ) + (y' : ℂ) * I)‖ ≤ M * |y - y'| := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y' hy'
    exact hlip x y y' hy hy1 hy'.1 hy'.2.le
  have := le_of_tendsto_of_tendsto hlim hbnd hev
  rwa [sub_zero, abs_of_pos hy] at this

end Family

end MassGapBridge.Tube
