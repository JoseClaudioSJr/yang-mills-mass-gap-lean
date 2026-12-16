import MassGapBridge.PhaseUniform

/-!
# Phase 2.7: continuity in the phase of the multi-gap extension (I1)

## 1. The division trick (one variable, a family of functions)

Let `F i` be holomorphic on the upper half-plane, continuous on its closure and bounded, for
every index `i` (the bound may depend on `i`). Suppose the boundary values grow at most
polynomially **uniformly in `i`**, `‖F i t‖ ≤ D (1 + |t|)^K`, and are continuous in `i`.
Divide by `(z + i)^{K+2}`: the quotient is bounded for each `i`, so it is the Poisson integral of
its boundary values (`poisson_halfPlane`), and those are bounded by `D 2^K` uniformly in `i`.
Hence:

* `halfPlane_uniform_bound`: `‖F i z‖ ≤ D 2^K (1 + ‖z‖)^{K+2}` on the closed half-plane, for all `i`;
* `halfPlane_continuous`: `i ↦ F i z` is continuous for every `z` with `Im z > 0`
  (dominated convergence in the Poisson integral).

## 2. Iteration over the cuts

Applied to the sections of `extO` (`extO_section_diffContOnCl`, `extO_section_bounded`), with the
uniform bound of `PhaseUniform` at real offsets, by induction over a list of cuts with positive
separations:

* `extO_gap_uniform`: `extO_i(c + gapOff(imagL l))` is bounded by `D (1 + ‖timeShift c‖)^K`
  **uniformly in the phase** and is **continuous in the phase**, for every real `c`.

Only the public API is used: no hypothesis is added.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set Real YangMills YangMills.Hierarchy
  MassGapBridge.Tube

/-! ## 1. The division trick -/

section Division

theorem one_le_norm_add_I {z : ℂ} (hz : 0 ≤ z.im) : 1 ≤ ‖z + I‖ := by
  have h := Complex.abs_im_le_norm (z + I)
  simp only [add_im, I_im] at h
  rw [abs_of_nonneg (by linarith)] at h
  linarith

theorem norm_add_I_le (z : ℂ) : ‖z + I‖ ≤ 1 + ‖z‖ := by
  have := norm_add_le z I
  rw [Complex.norm_I] at this
  linarith

theorem one_add_abs_le (t : ℝ) : 1 + |t| ≤ 2 * ‖(t : ℂ) + I‖ := by
  have h1 := one_le_norm_add_I (z := (t : ℂ)) (by simp)
  have h2 : |t| ≤ ‖(t : ℂ) + I‖ := by
    have := Complex.abs_re_le_norm ((t : ℂ) + I)
    simpa using this
  linarith

theorem diffContOnCl_mul {f g : ℂ → ℂ} {s : Set ℂ} (hf : DiffContOnCl ℂ f s)
    (hg : DiffContOnCl ℂ g s) : DiffContOnCl ℂ (fun z => f z * g z) s :=
  ⟨hf.differentiableOn.mul hg.differentiableOn, hf.continuousOn.mul hg.continuousOn⟩

variable {ι : Type*} [TopologicalSpace ι] (F : ι → ℂ → ℂ)
  (hF : ∀ i, DiffContOnCl ℂ (F i) {z : ℂ | 0 < z.im})
  (hbd : ∀ i, ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖F i z‖ ≤ M) {K : ℕ} {D : ℝ}
  (hgrow : ∀ i (t : ℝ), ‖F i t‖ ≤ D * (1 + |t|) ^ K)

/-- The weight `((z + i)^{K+2})⁻¹`. -/
def divW (K : ℕ) (z : ℂ) : ℂ := ((z + I) ^ (K + 2))⁻¹

theorem divW_ne {K : ℕ} {z : ℂ} (hz : 0 ≤ z.im) : (z + I) ^ (K + 2) ≠ 0 := by
  have := one_le_norm_add_I hz
  refine pow_ne_zero _ fun h => ?_
  rw [h, norm_zero] at this
  linarith

theorem diffContOnCl_divW (K : ℕ) : DiffContOnCl ℂ (divW K) {z : ℂ | 0 < z.im} := by
  refine DifferentiableOn.diffContOnCl fun z hz => ?_
  rw [closure_setOf_lt_im] at hz
  exact ((differentiableAt_id.add_const I).pow (K + 2)).inv (divW_ne hz) |>.differentiableWithinAt

theorem norm_divW_le {K : ℕ} {z : ℂ} (hz : 0 ≤ z.im) : ‖divW K z‖ ≤ 1 := by
  rw [divW, norm_inv, norm_pow]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_norm_add_I hz))

include hgrow in
theorem norm_boundary_div_le (hD : 0 ≤ D) (i : ι) (t : ℝ) :
    ‖F i t * divW K t‖ ≤ D * 2 ^ K := by
  have h1 := one_le_norm_add_I (z := (t : ℂ)) (by simp)
  set r := ‖(t : ℂ) + I‖
  have hr0 : 0 < r := by linarith
  rw [norm_mul, divW, norm_inv, norm_pow]
  have hg := hgrow i t
  have hk : (1 + |t|) ^ K ≤ (2 * r) ^ K :=
    pow_le_pow_left₀ (by positivity) (one_add_abs_le t) K
  have hrK : r ^ K ≤ r ^ (K + 2) := pow_le_pow_right₀ h1 (by omega)
  rw [mul_pow] at hk
  calc ‖F i t‖ * (r ^ (K + 2))⁻¹ ≤ D * (2 ^ K * r ^ K) * (r ^ (K + 2))⁻¹ :=
        mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left hk hD))
          (by positivity)
    _ = D * 2 ^ K * (r ^ K / r ^ (K + 2)) := by ring
    _ ≤ D * 2 ^ K * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by positivity)]
        exact hrK
    _ = D * 2 ^ K := mul_one _

include hF hbd in
theorem poisson_div (i : ι) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    F i (x + y * I) * divW K (x + y * I) =
      ∫ u : ℝ, (cauchyK y u : ℂ) * (F i ((x + 2 * π * u : ℝ) : ℂ) * divW K ((x + 2 * π * u : ℝ) : ℂ)) := by
  obtain ⟨M, hM⟩ := hbd i
  have hH : DiffContOnCl ℂ (fun z => F i z * divW K z) {z : ℂ | 0 < z.im} :=
    diffContOnCl_mul (hF i) (diffContOnCl_divW K)
  have hHM : ∀ z : ℂ, 0 ≤ z.im → ‖F i z * divW K z‖ ≤ M := by
    intro z hz
    rw [norm_mul]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hz)
    calc ‖F i z‖ * ‖divW K z‖ ≤ M * 1 :=
          mul_le_mul (hM z hz) (norm_divW_le hz) (norm_nonneg _) hM0
      _ = M := mul_one M
  have h := poisson_halfPlane hH hHM x hy
  rw [h]
  congr 1
  funext u
  push_cast
  ring_nf

include hF hbd hgrow in
/-- **Uniform polynomial bound** on the closed half-plane. -/
theorem halfPlane_uniform_bound (hD : 0 ≤ D) (i : ι) (z : ℂ) (hz : 0 ≤ z.im) :
    ‖F i z‖ ≤ D * 2 ^ K * (1 + ‖z‖) ^ (K + 2) := by
  have hw := divW_ne (K := K) hz
  have hz' : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
  have hdiv : ‖F i z * divW K z‖ ≤ D * 2 ^ K := by
    rcases eq_or_lt_of_le hz with h0 | hpos
    · have : z = (z.re : ℂ) := by
        conv_lhs => rw [hz']
        rw [← h0]; simp
      rw [this]
      exact norm_boundary_div_le F hgrow hD i z.re
    · rw [hz', poisson_div F hF hbd i z.re hpos]
      have hint : Integrable (fun u : ℝ => cauchyK z.im u * (D * 2 ^ K)) :=
        (integrable_cauchyK hpos).mul_const _
      refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun u => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cauchyK_nonneg hpos u)]
        exact mul_le_mul_of_nonneg_left (norm_boundary_div_le F hgrow hD i _)
          (cauchyK_nonneg hpos u)
      · rw [integral_mul_const, integral_cauchyK hpos, one_mul]
  have hFz : F i z = F i z * divW K z * (z + I) ^ (K + 2) := by
    rw [divW, mul_assoc, inv_mul_cancel₀ hw, mul_one]
  rw [hFz, norm_mul, norm_pow]
  calc ‖F i z * divW K z‖ * ‖z + I‖ ^ (K + 2) ≤ D * 2 ^ K * (1 + ‖z‖) ^ (K + 2) :=
        mul_le_mul hdiv (pow_le_pow_left₀ (norm_nonneg _) (norm_add_I_le z) _)
          (by positivity) (by positivity)

include hF hbd hgrow in
/-- **Continuity in the index** at interior points. -/
theorem halfPlane_continuous [FirstCountableTopology ι] (hD : 0 ≤ D) (hcont : ∀ t : ℝ, Continuous fun i => F i t)
    (z : ℂ) (hz : 0 < z.im) : Continuous fun i => F i z := by
  have hw := divW_ne (K := K) hz.le
  have hz' : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
  have hH : Continuous fun i => F i z * divW K z := by
    rw [hz']
    simp_rw [poisson_div F hF hbd _ z.re hz]
    refine continuous_of_dominated (bound := fun u => cauchyK z.im u * (D * 2 ^ K))
      (fun i => ?_) (fun i => Eventually.of_forall fun u => ?_)
      ((integrable_cauchyK hz).mul_const _) (Eventually.of_forall fun u => ?_)
    · have hcK : Continuous fun u : ℝ => (cauchyK z.im u : ℂ) := by
        refine Complex.continuous_ofReal.comp ?_
        unfold cauchyK
        refine continuous_const.div (by fun_prop) fun u => ?_
        positivity
      have hcH : ContinuousOn (fun w => F i w * divW K w) {w : ℂ | 0 ≤ w.im} := by
        rw [← closure_setOf_lt_im]
        exact (diffContOnCl_mul (hF i) (diffContOnCl_divW K)).continuousOn
      have hpath : Continuous fun u : ℝ => (((z.re + 2 * π * u : ℝ)) : ℂ) := by fun_prop
      exact (hcK.mul (hcH.comp_continuous hpath fun u => by simp)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cauchyK_nonneg hz u)]
      exact mul_le_mul_of_nonneg_left (norm_boundary_div_le F hgrow hD i _) (cauchyK_nonneg hz u)
    · exact continuous_const.mul ((hcont _).mul continuous_const)
  have hFz : (fun i => F i z) = fun i => F i z * divW K z * (z + I) ^ (K + 2) := by
    funext i
    rw [divW, mul_assoc, inv_mul_cancel₀ hw, mul_one]
  rw [hFz]
  exact hH.mul continuous_const

end Division

/-! ## 2. Iteration over the cuts -/

section Iterate

theorem timeShift_add' {n : ℕ} (c d : Fin n → ℝ) :
    timeShift (c + d) = timeShift c + timeShift d := by
  unfold timeShift
  ext j a
  by_cases ha : a = timeAxis <;> simp [EuclideanSpace.single_apply, ha]

theorem timeShift_smul' {n : ℕ} (t : ℝ) (c : Fin n → ℝ) :
    timeShift (t • c) = t • timeShift c := by
  unfold timeShift
  ext j a
  by_cases ha : a = timeAxis <;> simp [EuclideanSpace.single_apply, ha]

/-- The cut indicator as a real vector. -/
def rIndR {n : ℕ} (k : ℕ) : Fin n → ℝ := fun j => rightInd k j

theorem one_add_norm_timeShift_le {n : ℕ} (c r : Fin n → ℝ) (t : ℝ) :
    1 + ‖timeShift (c + t • r)‖ ≤ (1 + ‖timeShift c‖) * (1 + ‖timeShift r‖) * (1 + |t|) := by
  rw [timeShift_add', timeShift_smul']
  have h1 := norm_add_le (timeShift c) (t • timeShift r)
  rw [norm_smul, Real.norm_eq_abs] at h1
  have ha := norm_nonneg (timeShift c)
  have hb := norm_nonneg (timeShift r)
  have ht := abs_nonneg t
  nlinarith [mul_nonneg ha hb, mul_nonneg ha ht, mul_nonneg hb ht, mul_nonneg (mul_nonneg ha hb) ht]

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (P : Reconstruction.Phases T)

/-- One Poisson step along a section, uniformly in the phase. -/
theorem extO_section_step {n : ℕ} (v : Fin n → T.labels.carrier) (f : Reconstruction.JointTest n)
    (b : Fin n → ℂ) (hbm : MonoIm b) (k : ℕ) {K : ℕ} {Dc : ℝ} (hDc0 : 0 ≤ Dc)
    (hgrow : ∀ (i : T.Character) (t : ℝ),
      ‖extO (P.source i) v f (b + blockOff k (t : ℂ))‖ ≤ Dc * (1 + |t|) ^ K)
    (hcont : ∀ t : ℝ, Continuous fun i : T.Character => extO (P.source i) v f (b + blockOff k (t : ℂ)))
    {s : ℝ} (hs : 0 < s) :
    (∀ i : T.Character, ‖extO (P.source i) v f (b + blockOff k ((s : ℂ) * I))‖ ≤
      Dc * 2 ^ K * (1 + s) ^ (K + 2)) ∧
    Continuous fun i : T.Character => extO (P.source i) v f (b + blockOff k ((s : ℂ) * I)) := by
  have hF : ∀ i : T.Character, DiffContOnCl ℂ (fun z => extO (P.source i) v f (b + blockOff k z))
      {z : ℂ | 0 < z.im} := fun i => extO_section_diffContOnCl (P.source i) v f hbm k
  have hbd : ∀ i : T.Character, ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im →
      ‖extO (P.source i) v f (b + blockOff k z)‖ ≤ M := fun i =>
    extO_section_bounded (P.source i) v f hbm k
  have hzim : 0 < ((s : ℂ) * I).im := by simpa using hs
  refine ⟨fun i => ?_, halfPlane_continuous (fun i z => extO (P.source i) v f (b + blockOff k z))
    hF hbd hgrow hDc0 hcont _ hzim⟩
  refine (halfPlane_uniform_bound (fun i z => extO (P.source i) v f (b + blockOff k z))
    hF hbd hgrow hDc0 i _ hzim.le).trans (le_of_eq ?_)
  have hn : ‖(s : ℂ) * I‖ = s := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [hn]

theorem gapOff_imagL_cons {n : ℕ} (p : ℕ × ℝ) (l : List (ℕ × ℝ)) (c : Fin n → ℂ) :
    c + gapOff (imagL (p :: l)) = (c + gapOff (imagL l)) + blockOff p.1 ((p.2 : ℂ) * I) := by
  simp only [imagL, List.map_cons, gapOff]
  abel

theorem section_real_offset {n : ℕ} (c : Fin n → ℝ) (r : Fin n → ℂ) (k : ℕ) (t : ℝ) :
    ((fun j => (c j : ℂ)) + r) + blockOff k (t : ℂ) =
      (fun j => (((c + t • rIndR (n := n) k) : Fin n → ℝ) j : ℂ)) + r := by
  funext j
  simp only [blockOff, rIndR, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **Uniform bound and continuity in the phase of the multi-gap extension**, at offsets
`c + Σ_i i s_i 1_{j ≥ k_i}` (`c` real, `s_i > 0`). -/
theorem extO_gap_uniform {n : ℕ} (v : Fin n → T.labels.carrier) (f : Reconstruction.JointTest n)
    (l : List (ℕ × ℝ)) (hl : ∀ p ∈ l, 0 < p.2) :
    ∃ K : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      (∀ (i : T.Character) (c : Fin n → ℝ),
        ‖extO (P.source i) v f ((fun j => (c j : ℂ)) + gapOff (imagL l))‖ ≤
          D * (1 + ‖timeShift c‖) ^ K) ∧
      (∀ c : Fin n → ℝ,
        Continuous fun i : T.Character =>
          extO (P.source i) v f ((fun j => (c j : ℂ)) + gapOff (imagL l))) := by
  induction l with
  | nil =>
    obtain ⟨K, D, hD, hb⟩ := exists_extO_real_bound P n v f
    refine ⟨K, D, hD, fun i c => ?_, fun c => ?_⟩
    · simpa [imagL, gapOff] using hb i c
    · simpa [imagL, gapOff] using continuous_extO_real_phase P n v f c
  | cons p l ih =>
    have hl' : ∀ q ∈ l, 0 < q.2 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hs : 0 < p.2 := hl p List.mem_cons_self
    obtain ⟨K, D, hD, hb, hc⟩ := ih hl'
    have hR0 : 0 ≤ ‖timeShift (rIndR (n := n) p.1)‖ := norm_nonneg _
    refine ⟨K, D * (1 + ‖timeShift (rIndR (n := n) p.1)‖) ^ K * 2 ^ K * (1 + p.2) ^ (K + 2),
      by positivity, ?_⟩
    have key : ∀ c : Fin n → ℝ,
        (∀ i : T.Character, ‖extO (P.source i) v f
          (((fun j => (c j : ℂ)) + gapOff (imagL l)) + blockOff p.1 ((p.2 : ℂ) * I))‖ ≤
            D * (1 + ‖timeShift c‖) ^ K * (1 + ‖timeShift (rIndR (n := n) p.1)‖) ^ K *
              2 ^ K * (1 + p.2) ^ (K + 2)) ∧
        Continuous fun i : T.Character => extO (P.source i) v f
          (((fun j => (c j : ℂ)) + gapOff (imagL l)) + blockOff p.1 ((p.2 : ℂ) * I)) := by
      intro c
      refine extO_section_step P v f _ (monoIm_add (monoIm_real c) (monoIm_gapOff_imag l hl'))
        p.1 (by positivity) (fun i t => ?_) (fun t => ?_) hs
      · rw [section_real_offset]
        refine (hb i _).trans ?_
        have h1 := one_add_norm_timeShift_le c (rIndR (n := n) p.1) t
        calc D * (1 + ‖timeShift (c + t • rIndR p.1)‖) ^ K ≤
              D * ((1 + ‖timeShift c‖) * (1 + ‖timeShift (rIndR (n := n) p.1)‖) * (1 + |t|)) ^ K :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 K) hD
          _ = D * (1 + ‖timeShift c‖) ^ K * (1 + ‖timeShift (rIndR (n := n) p.1)‖) ^ K *
                (1 + |t|) ^ K := by rw [mul_pow, mul_pow]; ring
      · rw [section_real_offset]
        exact hc _
    refine ⟨fun i c => ?_, fun c => ?_⟩
    · rw [gapOff_imagL_cons]
      refine ((key c).1 i).trans (le_of_eq ?_)
      ring
    · simp_rw [gapOff_imagL_cons]
      exact (key c).2

end Iterate

end MassGapBridge.Euclid
