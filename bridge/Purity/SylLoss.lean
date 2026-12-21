import Mathlib

/-!
# Lema "loss" (perda ao dobrar o tempo) — SYL-ONEBOX

Enunciado do lema de SYLforge (one-box.tex, commit 6235f22):
se a cauda `X1 = Σ x_i ≤ r ≤ 1/4`, então
`v·log(1+Σx²) − log(1+Σx^{2v}) ≤ v·log(1+r²) − log(1+r^{2v})`.

A prova aqui NÃO é a do artigo (rearranjo). Usamos:
1. Hölder entre momentos: `(Σx²)^{2v−1} ≤ (Σx)^{2v−2}·Σx^{2v}`;
2. monotonia, em `σ ∈ [0,r²]`, de
   `ψ σ = v·log(1+σ) − log(1+σ^{2v−1}/r^{2v−2})`.
-/

open Real Finset

namespace SylLoss

/-- Hölder entre momentos, forma com expoentes fracionários, soma finita. -/
lemma holder_fin {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    {v : ℝ} (hv : 1 < v) :
    ∑ i ∈ s, x i ^ 2 ≤
      (∑ i ∈ s, x i) ^ ((2*v-2)/(2*v-1)) * (∑ i ∈ s, x i ^ (2*v)) ^ (1/(2*v-1)) := by
  set a := (2*v-2)/(2*v-1) with ha_def
  set b := 1/(2*v-1) with hb_def
  have hd : 0 < 2*v-1 := by linarith
  have ha : 0 < a := div_pos (by linarith) hd
  have hb : 0 < b := div_pos one_pos hd
  have hab : a + b = 1 := by rw [ha_def, hb_def]; field_simp; ring
  have hpq := Real.holderConjugate_one_div ha hb hab
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg (s := s) (f := fun i => x i ^ a)
    (g := fun i => x i ^ (2*v*b)) hpq (fun i _ => rpow_nonneg (hx i) _)
    (fun i _ => rpow_nonneg (hx i) _)
  have e1 : ∀ i, x i ^ a * x i ^ (2*v*b) = x i ^ 2 := by
    intro i
    rcases (hx i).eq_or_lt with h0 | hpos
    · rw [← h0]; simp [zero_rpow ha.ne', zero_rpow (by positivity : (2*v*b) ≠ 0)]
    · rw [← rpow_add hpos]
      have : a + 2*v*b = 2 := by rw [ha_def, hb_def]; field_simp; ring
      rw [this]; norm_num
  have e2 : ∀ i, (x i ^ a) ^ (1/a) = x i := by
    intro i; rw [← rpow_mul (hx i), mul_one_div_cancel ha.ne', rpow_one]
  have e3 : ∀ i, (x i ^ (2*v*b)) ^ (1/b) = x i ^ (2*v) := by
    intro i; rw [← rpow_mul (hx i)]; congr 1; field_simp
  simp only [e1, e2, e3, one_div_one_div] at H
  exact H

/-- `Σ x² ≤ (Σ x)²` para termos não negativos. -/
lemma sumsq_le_sq_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i ∈ s, x i ^ 2 ≤ (∑ i ∈ s, x i) ^ 2 := by
  rw [sq, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hx j) hi) (hx i)

/-- `(k+1)·(1/4)^k ≤ 1` para `k ≥ 0` real. -/
lemma quarter_bound {k : ℝ} (hk : 0 ≤ k) : (k + 1) * (1/4 : ℝ) ^ k ≤ 1 := by
  have h4 : (1:ℝ) < Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_gt_d9]
  have hexp : k + 1 ≤ (4:ℝ) ^ k := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 4)]
    have := Real.add_one_le_exp (Real.log 4 * k)
    nlinarith
  have hpos : (0:ℝ) < 4 ^ k := rpow_pos_of_pos (by norm_num) k
  rw [div_rpow (by norm_num) (by norm_num), one_rpow, ← div_eq_mul_one_div,
    div_le_one hpos]
  exact hexp

/-- A função auxiliar `ψ`. -/
noncomputable def psi (v r σ : ℝ) : ℝ :=
  v * Real.log (1 + σ) - Real.log (1 + σ ^ (2*v-1) / r ^ (2*v-2))

lemma hasDerivAt_psi {v r σ : ℝ} (hv : 1 ≤ v) (hr : 0 < r) (hσ : 0 ≤ σ) :
    HasDerivAt (psi v r)
      (v * (1 / (1 + σ)) -
        ((2*v-1) * σ ^ (2*v-1-1) / r ^ (2*v-2)) / (1 + σ ^ (2*v-1) / r ^ (2*v-2))) σ := by
  have hR : 0 < r ^ (2*v-2) := rpow_pos_of_pos hr _
  have h1 : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + σ)) σ := by
    have := ((hasDerivAt_id σ).const_add 1).log (by simp; linarith)
    simpa using this
  have h2 : HasDerivAt (fun y => y ^ (2*v-1)) ((2*v-1) * σ ^ (2*v-1-1)) σ :=
    Real.hasDerivAt_rpow_const (Or.inr (by linarith))
  have h3 := ((h2.div_const (r ^ (2*v-2))).const_add 1).log
    (by have := rpow_nonneg hσ (2*v-1); positivity)
  exact (h1.const_mul v).sub h3

lemma deriv_psi_nonneg {v r σ : ℝ} (hv : 1 ≤ v) (hr : 0 < r) (hr4 : r ≤ 1/4)
    (hσ : 0 ≤ σ) (hσr : σ ≤ r ^ 2) :
    0 ≤ v * (1 / (1 + σ)) -
        ((2*v-1) * σ ^ (2*v-1-1) / r ^ (2*v-2)) / (1 + σ ^ (2*v-1) / r ^ (2*v-2)) := by
  have hR : 0 < r ^ (2*v-2) := rpow_pos_of_pos hr _
  set w := σ ^ (2*v-2) / r ^ (2*v-2) with hw
  have hk : 0 ≤ 2*v-2 := by linarith
  have hz : σ / r ≤ 1/4 := by
    rw [div_le_iff₀ hr]; nlinarith
  have hz0 : 0 ≤ σ / r := div_nonneg hσ hr.le
  have hw' : w = (σ / r) ^ (2*v-2) := by rw [hw, div_rpow hσ hr.le]
  have hw0 : 0 ≤ w := by rw [hw']; exact rpow_nonneg hz0 _
  have hwq : w ≤ (1/4 : ℝ) ^ (2*v-2) := by
    rw [hw']; exact rpow_le_rpow hz0 hz hk
  have hw1 : (2*v-1) * w ≤ 1 := by
    have := quarter_bound hk
    have e : 2*v-2+1 = 2*v-1 := by ring
    rw [e] at this
    calc (2*v-1) * w ≤ (2*v-1) * (1/4 : ℝ) ^ (2*v-2) :=
          mul_le_mul_of_nonneg_left hwq (by linarith)
      _ ≤ 1 := this
  have hwle : w ≤ 1 := by nlinarith
  have hσ1 : σ ≤ 1 := by nlinarith
  have e1 : σ ^ (2*v-1-1) / r ^ (2*v-2) = w := by
    rw [hw]; congr 2; ring
  have e2 : σ ^ (2*v-1) / r ^ (2*v-2) = σ * w := by
    rcases hσ.eq_or_lt with h0 | hpos
    · rw [← h0, zero_rpow (by linarith : (2*v-1) ≠ 0)]; simp
    · rw [hw, show (2*v-1) = (2*v-2) + 1 by ring, rpow_add hpos, rpow_one]; ring
  rw [mul_div_assoc, e1, e2]
  have hd1 : 0 < 1 + σ := by linarith
  have hd2 : 0 < 1 + σ * w := by positivity
  rw [sub_nonneg, div_le_iff₀ hd2, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hd1]
  have hsw : σ * w ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsw (by linarith : (0:ℝ) ≤ v - 1)]

lemma psi_mono {v r σ : ℝ} (hv : 1 ≤ v) (hr : 0 < r) (hr4 : r ≤ 1/4)
    (hσ : 0 ≤ σ) (hσr : σ ≤ r ^ 2) : psi v r σ ≤ psi v r (r ^ 2) := by
  have hmono : MonotoneOn (psi v r) (Set.Icc 0 (r^2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro y hy
      exact (hasDerivAt_psi hv hr hy.1).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hasDerivAt_psi hv hr hy.1.le).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hasDerivAt_psi hv hr hy.1.le).deriv]
      exact deriv_psi_nonneg hv hr hr4 hy.1.le hy.2.le
  exact hmono ⟨hσ, hσr⟩ ⟨by positivity, le_rfl⟩ hσr

lemma psi_top {v r : ℝ} (hr : 0 < r) :
    psi v r (r ^ 2) = v * Real.log (1 + r ^ 2) - Real.log (1 + r ^ (2*v)) := by
  unfold psi
  congr 3
  rw [← rpow_natCast, ← rpow_mul hr.le, ← rpow_sub hr]
  congr 1; push_cast; ring

/-- **Lema "loss"** (SYLforge), forma com somas infinitas. -/
theorem loss_hasSum {ι : Type*} (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    {X1 X2 X2v r v : ℝ} (h1 : HasSum x X1) (h2 : HasSum (fun i => x i ^ 2) X2)
    (h2v : HasSum (fun i => x i ^ (2*v)) X2v)
    (hr : 0 < r) (hX1 : X1 ≤ r) (hr4 : r ≤ 1/4) (hv : 1 ≤ v) :
    v * Real.log (1 + X2) - Real.log (1 + X2v) ≤
      v * Real.log (1 + r ^ 2) - Real.log (1 + r ^ (2*v)) := by
  have hX1n : 0 ≤ X1 := hasSum_le (fun i => hx i) hasSum_zero h1
  have hX2n : 0 ≤ X2 := hasSum_le (fun i => sq_nonneg (x i)) hasSum_zero h2
  have hX2vn : 0 ≤ X2v := hasSum_le (fun i => rpow_nonneg (hx i) _) hasSum_zero h2v
  rcases hv.eq_or_lt with h1v | h1v
  · subst h1v
    have e : (fun i => x i ^ (2*(1:ℝ))) = fun i => x i ^ 2 := by
      funext i; rw [mul_one, rpow_two]
    rw [e] at h2v
    rw [h2v.unique h2, mul_one, rpow_two]
    simp
  -- X2 ≤ r²
  have hX2r : X2 ≤ r ^ 2 := by
    refine hasSum_le_of_sum_le h2 fun s => ?_
    have hs0 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i _ => hx i
    have hs1 : ∑ i ∈ s, x i ≤ X1 := sum_le_hasSum s (fun i _ => hx i) h1
    calc ∑ i ∈ s, x i ^ 2 ≤ (∑ i ∈ s, x i) ^ 2 := sumsq_le_sq_sum s x hx
      _ ≤ r ^ 2 := pow_le_pow_left₀ hs0 (hs1.trans hX1) 2
  -- Hölder no limite
  have hd : 0 < 2*v-1 := by linarith
  have ha : 0 ≤ (2*v-2)/(2*v-1) := div_nonneg (by linarith) hd.le
  have hb : 0 ≤ 1/(2*v-1) := div_nonneg zero_le_one hd.le
  have hH : X2 ≤ X1 ^ ((2*v-2)/(2*v-1)) * X2v ^ (1/(2*v-1)) := by
    refine hasSum_le_of_sum_le h2 fun s => ?_
    refine (holder_fin s x hx h1v).trans ?_
    exact mul_le_mul
      (rpow_le_rpow (sum_nonneg fun i _ => hx i) (sum_le_hasSum s (fun i _ => hx i) h1) ha)
      (rpow_le_rpow (sum_nonneg fun i _ => rpow_nonneg (hx i) _)
        (sum_le_hasSum s (fun i _ => rpow_nonneg (hx i) _) h2v) hb)
      (rpow_nonneg (sum_nonneg fun i _ => rpow_nonneg (hx i) _) _) (rpow_nonneg hX1n _)
  have hH2 : X2 ^ (2*v-1) ≤ X1 ^ (2*v-2) * X2v := by
    have := rpow_le_rpow hX2n hH hd.le
    rw [mul_rpow (rpow_nonneg hX1n _) (rpow_nonneg hX2vn _), ← rpow_mul hX1n,
      ← rpow_mul hX2vn] at this
    have ea : (2*v-2)/(2*v-1) * (2*v-1) = 2*v-2 := by field_simp
    have eb : 1/(2*v-1) * (2*v-1) = 1 := by field_simp
    rwa [ea, eb, rpow_one] at this
  have hR : 0 < r ^ (2*v-2) := rpow_pos_of_pos hr _
  have hlow : X2 ^ (2*v-1) / r ^ (2*v-2) ≤ X2v := by
    rw [div_le_iff₀ hR]
    calc X2 ^ (2*v-1) ≤ X1 ^ (2*v-2) * X2v := hH2
      _ ≤ r ^ (2*v-2) * X2v :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow hX1n hX1 (by linarith)) hX2vn
      _ = X2v * r ^ (2*v-2) := by ring
  have hpsi : v * Real.log (1 + X2) - Real.log (1 + X2v) ≤ psi v r X2 := by
    unfold psi
    have hp : 0 < 1 + X2 ^ (2*v-1) / r ^ (2*v-2) := by
      have := rpow_nonneg hX2n (2*v-1); positivity
    have := Real.log_le_log hp (by linarith : 1 + X2 ^ (2*v-1) / r ^ (2*v-2) ≤ 1 + X2v)
    linarith
  rw [← psi_top hr]
  exact hpsi.trans (psi_mono hv hr hr4 hX2n hX2r)

end SylLoss
