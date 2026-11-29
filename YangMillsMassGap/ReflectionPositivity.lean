import Mathlib

/-!
# Reflection positivity: transfer-matrix contraction and gap from clustering

Abstract Osterwalder–Seiler layer, written directly on the semi-definite OS
form, without passing to the quotient by the null space or to its completion.

Data (`OSData`): a real vector space `V` (observables supported in `t ≥ 0`), a
symmetric bilinear form `B` with `B x x ≥ 0` (reflection positivity,
`B F G = E[θ(F) G]`), and a linear map `τ` (unit time translation) that is
`B`-symmetric (from `θ ∘ τ_n = τ_{-n} ∘ θ` and invariance of `μ`).

Write `q x n = B (τⁿ x) (τⁿ x)`. Cauchy–Schwarz for `B` and symmetry give
`q x j ^ 2 ≤ q x 0 · q x (2j)`, and the sequence lemma `le_of_seq_bound` turns
bounds on `q x n` into a one-step estimate:

* `contraction`: if `q x n` is bounded (`B(τⁿF, τⁿF) ≤ ‖F‖²_{L²}` by measure
  invariance), then `B(τx, τx) ≤ B(x, x)`, i.e. `‖T‖ ≤ 1`;
* `null_preserved`: `τ` maps the null space of `B` into itself, so `T` is
  well defined on the quotient;
* `gap_of_clustering`: if `B(x, τⁿ x) ≤ C rⁿ`, then `B(τx, τx) ≤ r² B(x, x)`,
  i.e. `‖T x‖ ≤ r ‖x‖` in the OS norm.

For a centered observable (`E[F] = 0`, i.e. `[F] ⊥ Ω`) the hypothesis of
`gap_of_clustering` is `Cov_μ(θF, τ_n F) ≤ C_F rⁿ`, which is what
`RG.abs_cov_le_of_RG_bounds` produces from distance-decay of covariances.
Positivity `T ≥ 0` is not needed. Applied to all centered `F` in `V`, the
estimate holds on a dense subspace of the OS Hilbert space, hence on all of it.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap

/-! ## A sequence lemma -/

/-- If `a j ^ 2 ≤ a 0 · a (2j)` then `a 1 ^ (2^k) ≤ a 0 ^ (2^k - 1) · a (2^k)`. -/
theorem seq_pow_le (a : ℕ → ℝ) (h0 : ∀ j, 0 ≤ a j) (h : ∀ j, a j ^ 2 ≤ a 0 * a (2 * j))
    (k : ℕ) : a 1 ^ (2 ^ k) ≤ a 0 ^ (2 ^ k - 1) * a (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hN : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    calc a 1 ^ (2 ^ (k + 1)) = (a 1 ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (a 0 ^ (2 ^ k - 1) * a (2 ^ k)) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg (h0 1) _) ih 2
      _ = (a 0 ^ (2 ^ k - 1)) ^ 2 * a (2 ^ k) ^ 2 := by ring
      _ ≤ (a 0 ^ (2 ^ k - 1)) ^ 2 * (a 0 * a (2 * 2 ^ k)) :=
          mul_le_mul_of_nonneg_left (h _) (by positivity)
      _ = a 0 ^ (2 ^ (k + 1) - 1) * a (2 ^ (k + 1)) := by
          have e1 : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
            rw [pow_succ]
            generalize 2 ^ k = x at hN ⊢
            omega
          have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
          rw [e1, e2]
          ring

/-- If `a j ^ 2 ≤ a 0 · a (2j)` and `a n ≤ C rⁿ`, then `a 1 ≤ r · a 0`. -/
theorem le_of_seq_bound (a : ℕ → ℝ) (h0 : ∀ j, 0 ≤ a j)
    (h : ∀ j, a j ^ 2 ≤ a 0 * a (2 * j)) {C r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ n, a n ≤ C * r ^ n) : a 1 ≤ r * a 0 := by
  by_contra hcon
  rw [not_le] at hcon
  rcases (h0 0).lt_or_eq with ha | ha
  swap
  · have h1 := h 1
    rw [← ha, zero_mul] at h1
    have : a 1 = 0 := by nlinarith [h0 1]
    rw [this, ← ha, mul_zero] at hcon
    exact lt_irrefl _ hcon
  have hk : ∀ k : ℕ, a 0 * a 1 ^ (2 ^ k) ≤ C * (r * a 0) ^ (2 ^ k) := by
    intro k
    have h1 := seq_pow_le a h0 h k
    have hN : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e : a 0 * a 0 ^ (2 ^ k - 1) = a 0 ^ (2 ^ k) := by
      rw [← pow_succ', Nat.sub_add_cancel hN]
    calc a 0 * a 1 ^ (2 ^ k) ≤ a 0 * (a 0 ^ (2 ^ k - 1) * a (2 ^ k)) :=
          mul_le_mul_of_nonneg_left h1 ha.le
      _ ≤ a 0 * (a 0 ^ (2 ^ k - 1) * (C * r ^ (2 ^ k))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hb _) (pow_nonneg ha.le _)) ha.le
      _ = C * (r * a 0) ^ (2 ^ k) := by
          rw [mul_pow, show a 0 * (a 0 ^ (2 ^ k - 1) * (C * r ^ (2 ^ k))) =
            (a 0 * a 0 ^ (2 ^ k - 1)) * (C * r ^ (2 ^ k)) by ring, e]
          ring
  rcases (mul_nonneg hr ha.le).lt_or_eq with hy | hy0
  · have hq : 1 < a 1 / (r * a 0) := (one_lt_div hy).2 hcon
    have hxq : a 1 = a 1 / (r * a 0) * (r * a 0) := (div_mul_cancel₀ _ hy.ne').symm
    obtain ⟨k, hk'⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop (C / a 0)).exists
    have hle : (a 1 / (r * a 0)) ^ k ≤ (a 1 / (r * a 0)) ^ (2 ^ k) :=
      pow_le_pow_right₀ hq.le Nat.lt_two_pow_self.le
    have h3 := hk k
    rw [hxq, mul_pow, ← mul_assoc] at h3
    have h4 : a 0 * (a 1 / (r * a 0)) ^ (2 ^ k) ≤ C :=
      le_of_mul_le_mul_right h3 (pow_pos hy _)
    have h5 : C < a 0 * (a 1 / (r * a 0)) ^ k := by
      rw [div_lt_iff₀ ha] at hk'
      linarith [mul_comm ((a 1 / (r * a 0)) ^ k) (a 0)]
    have h6 := mul_le_mul_of_nonneg_left hle ha.le
    linarith
  · have h0' := hk 0
    simp only [pow_zero, pow_one] at h0'
    rw [← hy0, mul_zero] at h0'
    have hx : 0 < a 1 := lt_of_eq_of_lt hy0 hcon
    nlinarith [mul_pos ha hx]

/-! ## Osterwalder–Seiler data -/

/-- Reflection-positive data: OS form `B` and time translation `τ`. -/
structure OSData (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- `B F G = E[θ(F) G]`. -/
  B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  symm : ∀ x y, B x y = B y x
  /-- Reflection positivity. -/
  nonneg : ∀ x, 0 ≤ B x x
  /-- Unit time translation. -/
  τ : Module.End ℝ V
  /-- `B`-symmetry of `τ`. -/
  τ_symm : ∀ x y, B (τ x) y = B x (τ y)

namespace OSData

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (D : OSData V)

/-- Cauchy–Schwarz for the semi-definite form `B`. -/
theorem sq_le (x y : V) : D.B x y ^ 2 ≤ D.B x x * D.B y y := by
  have h : ∀ t : ℝ, 0 ≤ D.B y y * (t * t) + 2 * D.B x y * t + D.B x x := by
    intro t
    have e : D.B (x + t • y) (x + t • y) =
        D.B y y * (t * t) + 2 * D.B x y * t + D.B x x := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [D.symm y x]
      ring
    rw [← e]
    exact D.nonneg _
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith

theorem pow_symm (j : ℕ) (x y : V) : D.B ((D.τ ^ j) x) y = D.B x ((D.τ ^ j) y) := by
  induction j generalizing x y with
  | zero => simp
  | succ j ih =>
    calc D.B ((D.τ ^ (j + 1)) x) y = D.B (D.τ ((D.τ ^ j) x)) y := by
          rw [pow_succ', Module.End.mul_apply]
      _ = D.B ((D.τ ^ j) x) (D.τ y) := D.τ_symm _ _
      _ = D.B x ((D.τ ^ j) (D.τ y)) := ih _ _
      _ = D.B x ((D.τ ^ (j + 1)) y) := by rw [pow_succ, Module.End.mul_apply]

/-- `q x n = B(τⁿ x, τⁿ x)`, the squared OS norm of `Tⁿ [x]`. -/
def q (x : V) (n : ℕ) : ℝ := D.B ((D.τ ^ n) x) ((D.τ ^ n) x)

theorem q_nonneg (x : V) (n : ℕ) : 0 ≤ D.q x n := D.nonneg _

theorem q_zero (x : V) : D.q x 0 = D.B x x := by simp [q]

theorem q_eq (x : V) (n : ℕ) : D.q x n = D.B x ((D.τ ^ (2 * n)) x) := by
  unfold q
  rw [D.pow_symm, two_mul, pow_add, Module.End.mul_apply]

theorem q_sq_le (x : V) (j : ℕ) : D.q x j ^ 2 ≤ D.q x 0 * D.q x (2 * j) := by
  rw [D.q_eq x j, D.q_zero]
  exact D.sq_le x _

/-- **`T` preserves the null space of the OS form.** -/
theorem null_preserved {x : V} (hx : D.B x x = 0) : D.B (D.τ x) (D.τ x) = 0 := by
  have h1 := D.q_sq_le x 1
  rw [D.q_zero, hx, zero_mul] at h1
  have h2 : D.q x 1 = 0 := by nlinarith [D.q_nonneg x 1]
  simpa [q] using h2

/-- **Contraction.** If `B(τⁿx, τⁿx)` is bounded in `n` (in the probabilistic
setting, by `‖F‖²_{L²}`), then `B(τx, τx) ≤ B(x, x)`. -/
theorem contraction (x : V) {M : ℝ} (hM : ∀ n, D.q x n ≤ M) :
    D.B (D.τ x) (D.τ x) ≤ D.B x x := by
  have h := le_of_seq_bound (D.q x) (D.q_nonneg x) (D.q_sq_le x) (C := M) zero_le_one
    (fun n => by rw [one_pow, mul_one]; exact hM n)
  rw [one_mul, D.q_zero] at h
  simpa [q] using h

/-- **Clustering gives the gap.** If `B(x, τⁿ x) ≤ C rⁿ` for all `n`, then
`B(τx, τx) ≤ r² B(x, x)`: `‖T [x]‖ ≤ r ‖[x]‖` in the OS norm. -/
theorem gap_of_clustering (x : V) {C r : ℝ} (hr : 0 ≤ r)
    (hdec : ∀ n, D.B x ((D.τ ^ n) x) ≤ C * r ^ n) :
    D.B (D.τ x) (D.τ x) ≤ r ^ 2 * D.B x x := by
  have h := le_of_seq_bound (D.q x) (D.q_nonneg x) (D.q_sq_le x) (C := C) (sq_nonneg r)
    (fun n => by rw [D.q_eq, ← pow_mul]; exact hdec (2 * n))
  rw [D.q_zero] at h
  simpa [q] using h

end OSData

end YangMillsMassGap
