import Mathlib

/-!
# Clustering on a total family ⇒ gap of a self-adjoint transfer operator

Abstract lattice statement. `T` is a bounded self-adjoint operator on a complex
Hilbert space (for Wilson lattice gauge theory: the transfer matrix given by
reflection positivity, `0 ≤ T ≤ 1`, `T Ω = Ω`). If every vector `v` of a family
`D` whose closed span contains `Ω^⊥` decays at one common rate `r`,

  `‖Tⁿ v‖ ≤ C_v rⁿ`   (equivalently `⟨v, T²ⁿ v⟩ ≤ C_v² r²ⁿ`),

then `‖T w‖ ≤ r ‖w‖` on `Ω^⊥`, and `‖Tⁿ w‖ ≤ rⁿ ‖w‖` when `T Ω = Ω`: a lattice
mass gap `m_lat ≥ -log r` per time step.

Mathlib has no spectral measure for a general bounded self-adjoint operator,
so the proof avoids it: for self-adjoint `T`,
`‖T v‖^(2^k) ≤ ‖v‖^(2^k - 1) ‖T^(2^k) v‖` (iterating `‖T^j v‖² ≤ ‖v‖ ‖T^(2j) v‖`),
which turns decay of the orbit of `v` into `‖T v‖ ≤ r ‖v‖`. The bound
`‖Tⁿ v‖ ≤ C rⁿ` is subadditive, so it passes to the span for free, and
`{w | ‖T w‖ ≤ r ‖w‖}` is closed.

The family `D` must consist of vectors the clustering estimate really
controls; totality of a larger algebra does not help.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.Transfer

open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {T : E →L[ℂ] E}

/-- `‖T^j v‖² ≤ ‖v‖ ‖T^(2j) v‖` for self-adjoint `T`. -/
theorem norm_pow_sq_le (hT : IsSelfAdjoint T) (j : ℕ) (v : E) :
    ‖(T ^ j) v‖ ^ 2 ≤ ‖v‖ * ‖(T ^ (2 * j)) v‖ := by
  have h2 : inner ℂ ((T ^ j) v) ((T ^ j) v) = inner ℂ v ((T ^ (2 * j)) v) := by
    have h := (hT.pow j).isSymmetric v ((T ^ j) v)
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [h, two_mul, pow_add]
    rfl
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), h2]
  exact re_inner_le_norm _ _

/-- `‖T v‖^(2^k) ≤ ‖v‖^(2^k - 1) ‖T^(2^k) v‖` for self-adjoint `T`. -/
theorem norm_apply_pow_le (hT : IsSelfAdjoint T) (v : E) (k : ℕ) :
    ‖T v‖ ^ (2 ^ k) ≤ ‖v‖ ^ (2 ^ k - 1) * ‖(T ^ (2 ^ k)) v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := norm_pow_sq_le hT (2 ^ k) v
    have hN : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    calc ‖T v‖ ^ (2 ^ (k + 1)) = (‖T v‖ ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (‖v‖ ^ (2 ^ k - 1) * ‖(T ^ (2 ^ k)) v‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ih 2
      _ = (‖v‖ ^ (2 ^ k - 1)) ^ 2 * ‖(T ^ (2 ^ k)) v‖ ^ 2 := by ring
      _ ≤ (‖v‖ ^ (2 ^ k - 1)) ^ 2 * (‖v‖ * ‖(T ^ (2 * 2 ^ k)) v‖) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = ‖v‖ ^ (2 ^ (k + 1) - 1) * ‖(T ^ (2 ^ (k + 1))) v‖ := by
          have e1 : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
            rw [pow_succ]
            generalize 2 ^ k = x at hN ⊢
            omega
          have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
          rw [e1, e2]
          ring

/-- Decay of the orbit of a single vector gives `‖T v‖ ≤ r ‖v‖`. -/
theorem norm_apply_le_of_decay (hT : IsSelfAdjoint T) {r C : ℝ} (hr : 0 ≤ r) (v : E)
    (h : ∀ n : ℕ, ‖(T ^ n) v‖ ≤ C * r ^ n) : ‖T v‖ ≤ r * ‖v‖ := by
  by_contra hcon
  rw [not_le] at hcon
  have hv : 0 < ‖v‖ := by
    rcases (norm_nonneg v).lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      have hv0 : v = 0 := norm_eq_zero.1 hzero.symm
      simp only [hv0, map_zero, norm_zero, mul_zero] at hcon
      exact lt_irrefl _ hcon
  have hk : ∀ k : ℕ, ‖v‖ * ‖T v‖ ^ (2 ^ k) ≤ C * (r * ‖v‖) ^ (2 ^ k) := by
    intro k
    have h1 := norm_apply_pow_le hT v k
    have h2 := h (2 ^ k)
    have hN : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e : ‖v‖ * ‖v‖ ^ (2 ^ k - 1) = ‖v‖ ^ (2 ^ k) := by
      rw [← pow_succ', Nat.sub_add_cancel hN]
    calc ‖v‖ * ‖T v‖ ^ (2 ^ k) ≤ ‖v‖ * (‖v‖ ^ (2 ^ k - 1) * ‖(T ^ (2 ^ k)) v‖) :=
          mul_le_mul_of_nonneg_left h1 hv.le
      _ ≤ ‖v‖ * (‖v‖ ^ (2 ^ k - 1) * (C * r ^ (2 ^ k))) := by gcongr
      _ = C * (r * ‖v‖) ^ (2 ^ k) := by
          rw [mul_pow, show ‖v‖ * (‖v‖ ^ (2 ^ k - 1) * (C * r ^ (2 ^ k))) =
            (‖v‖ * ‖v‖ ^ (2 ^ k - 1)) * (C * r ^ (2 ^ k)) by ring, e]
          ring
  rcases (mul_nonneg hr hv.le).lt_or_eq with hy | hy0
  · -- `r ‖v‖ > 0`: the ratio `q = ‖T v‖ / (r ‖v‖) > 1` cannot satisfy `‖v‖ q^(2^k) ≤ C`.
    have hq : 1 < ‖T v‖ / (r * ‖v‖) := (one_lt_div hy).2 hcon
    have hxq : ‖T v‖ = ‖T v‖ / (r * ‖v‖) * (r * ‖v‖) := (div_mul_cancel₀ _ hy.ne').symm
    obtain ⟨k, hk'⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop (C / ‖v‖)).exists
    have hle : (‖T v‖ / (r * ‖v‖)) ^ k ≤ (‖T v‖ / (r * ‖v‖)) ^ (2 ^ k) :=
      pow_le_pow_right₀ hq.le (by
        first
        | exact Nat.lt_two_pow_self.le
        | exact (Nat.lt_two_pow_self k).le
        | exact (Nat.lt_two_pow k).le)
    have h3 := hk k
    rw [hxq, mul_pow, ← mul_assoc] at h3
    have h4 : ‖v‖ * (‖T v‖ / (r * ‖v‖)) ^ (2 ^ k) ≤ C :=
      le_of_mul_le_mul_right h3 (pow_pos hy _)
    have h5 : C < ‖v‖ * (‖T v‖ / (r * ‖v‖)) ^ k := by
      rw [div_lt_iff₀ hv] at hk'
      linarith [mul_comm ((‖T v‖ / (r * ‖v‖)) ^ k) ‖v‖]
    have h6 := mul_le_mul_of_nonneg_left hle hv.le
    linarith
  · -- `r ‖v‖ = 0`: then `‖v‖ ‖T v‖ ≤ 0`, impossible.
    have h0 := hk 0
    simp only [pow_zero, pow_one] at h0
    rw [← hy0, mul_zero] at h0
    have hx : 0 < ‖T v‖ := lt_of_eq_of_lt hy0 hcon
    nlinarith [mul_pos hv hx]

omit [CompleteSpace E] in
/-- The decay bound passes to the span. -/
theorem decay_of_mem_span {r : ℝ} {D : Set E}
    (hdecay : ∀ v ∈ D, ∃ C : ℝ, ∀ n : ℕ, ‖(T ^ n) v‖ ≤ C * r ^ n) {v : E}
    (hv : v ∈ Submodule.span ℂ D) : ∃ C : ℝ, ∀ n : ℕ, ‖(T ^ n) v‖ ≤ C * r ^ n := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hdecay x hx
  | zero => exact ⟨0, fun n => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨C₁, h₁⟩ := hx
    obtain ⟨C₂, h₂⟩ := hy
    refine ⟨C₁ + C₂, fun n => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ n) (h₂ n))
  | smul a x _ hx =>
    obtain ⟨C, hC⟩ := hx
    refine ⟨‖a‖ * C, fun n => ?_⟩
    rw [map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg a)

/-- **Clustering on a total family gives a gap.** If the closed span of `D`
contains `Ω^⊥` and every `v ∈ D` satisfies `‖Tⁿ v‖ ≤ C_v rⁿ`, then
`‖T w‖ ≤ r ‖w‖` for every `w ⊥ Ω`. -/
theorem norm_apply_le_of_clustering (hT : IsSelfAdjoint T) (Ω : E) (D : Set E)
    (hD : ∀ w : E, inner ℂ Ω w = 0 → w ∈ closure (Submodule.span ℂ D : Set E))
    {r : ℝ} (hr : 0 ≤ r)
    (hdecay : ∀ v ∈ D, ∃ C : ℝ, ∀ n : ℕ, ‖(T ^ n) v‖ ≤ C * r ^ n) :
    ∀ w : E, inner ℂ Ω w = 0 → ‖T w‖ ≤ r * ‖w‖ := by
  have hclosed : IsClosed {w : E | ‖T w‖ ≤ r * ‖w‖} :=
    isClosed_le (continuous_norm.comp T.continuous) (continuous_const.mul continuous_norm)
  have hspan : (Submodule.span ℂ D : Set E) ⊆ {w : E | ‖T w‖ ≤ r * ‖w‖} := by
    intro w hw
    obtain ⟨C, hC⟩ := decay_of_mem_span hdecay hw
    exact norm_apply_le_of_decay hT hr w hC
  exact fun w hw => closure_minimal hspan hclosed (hD w hw)

/-- If moreover `T Ω = Ω`, then `Ω^⊥` is invariant and `‖Tⁿ w‖ ≤ rⁿ ‖w‖` on it:
decay at rate `-log r` per lattice time step. -/
theorem norm_pow_le_of_clustering (hT : IsSelfAdjoint T) (Ω : E) (hTΩ : T Ω = Ω)
    (D : Set E)
    (hD : ∀ w : E, inner ℂ Ω w = 0 → w ∈ closure (Submodule.span ℂ D : Set E))
    {r : ℝ} (hr : 0 ≤ r)
    (hdecay : ∀ v ∈ D, ∃ C : ℝ, ∀ n : ℕ, ‖(T ^ n) v‖ ≤ C * r ^ n)
    (n : ℕ) {w : E} (hw : inner ℂ Ω w = 0) : ‖(T ^ n) w‖ ≤ r ^ n * ‖w‖ := by
  have hstep := norm_apply_le_of_clustering hT Ω D hD hr hdecay
  have hinv : ∀ u : E, inner ℂ Ω u = 0 → inner ℂ Ω (T u) = 0 := by
    intro u hu
    have h := hT.isSymmetric Ω u
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [← h, hTΩ, hu]
  induction n with
  | zero => simp
  | succ n ih =>
    have hwn : inner ℂ Ω ((T ^ n) w) = 0 := by
      clear ih
      induction n with
      | zero => simpa using hw
      | succ m ihm =>
        rw [pow_succ' T m]
        exact hinv _ ihm
    rw [pow_succ' T n, pow_succ' r n, mul_assoc]
    exact (hstep _ hwn).trans (mul_le_mul_of_nonneg_left ih hr)

/-- The reviewer's form of the hypothesis: `⟨v, Tⁿ v⟩ ≤ C_v rⁿ` for all `n`
(only even `n` are used). -/
theorem norm_apply_le_of_inner_clustering (hT : IsSelfAdjoint T) (Ω : E) (D : Set E)
    (hD : ∀ w : E, inner ℂ Ω w = 0 → w ∈ closure (Submodule.span ℂ D : Set E))
    {r : ℝ} (hr : 0 ≤ r)
    (hdecay : ∀ v ∈ D, ∃ C : ℝ, ∀ n : ℕ, RCLike.re (inner ℂ v ((T ^ n) v)) ≤ C * r ^ n) :
    ∀ w : E, inner ℂ Ω w = 0 → ‖T w‖ ≤ r * ‖w‖ := by
  refine norm_apply_le_of_clustering hT Ω D hD hr fun v hv => ?_
  obtain ⟨C, hC⟩ := hdecay v hv
  have hsq : ∀ m : ℕ, ‖(T ^ m) v‖ ^ 2 ≤ C * (r ^ m) ^ 2 := by
    intro m
    have h2 : ‖(T ^ m) v‖ ^ 2 = RCLike.re (inner ℂ v ((T ^ (2 * m)) v)) := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      have h3 := (hT.pow m).isSymmetric v ((T ^ m) v)
      simp only [ContinuousLinearMap.coe_coe] at h3
      rw [h3, two_mul, pow_add]
      rfl
    rw [h2, ← pow_mul, mul_comm m 2]
    exact hC (2 * m)
  have hC0 : 0 ≤ C := by
    have h0 := hsq 0
    simp only [pow_zero, one_pow, mul_one] at h0
    exact (sq_nonneg _).trans h0
  refine ⟨Real.sqrt C, fun m => ?_⟩
  have hb : 0 ≤ Real.sqrt C * r ^ m := by positivity
  have hsq' : ‖(T ^ m) v‖ ^ 2 ≤ (Real.sqrt C * r ^ m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC0]
    exact hsq m
  nlinarith [norm_nonneg ((T ^ m) v)]

end YangMillsMassGap.Transfer
