import SylBar

/-!
# Números da linha `L ≥ 64` (`a_L ≤ 0.055`, `m = 0.03/L`) — SYL-ONEBOX

Crédito: SYLforge (one-box.tex, commit 6235f22). Mesmo esqueleto de `SylBar` (linha `L ≥ 256`);
só as constantes mudam: `c = 3.479`, `b = e^{−3.509}`. Margens: base ≈ 3.7e-5, barreira ≈ 8.6e-4.
-/

open Real Set

namespace Syl.R64

/-! ## Números da linha `L ≥ 64` -/

/-- `c` da barreira (`c = 3C`). -/
def cc : ℝ := 3.479

/-- Barreira `b = e^{−(0.03 + c)}`. -/
noncomputable def bb : ℝ := Real.exp (-(0.03 + cc))

lemma exp_lower : (33.4 : ℝ) ≤ Real.exp 3.509 := by
  have e1 := Real.exp_one_gt_d9
  have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.509) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h4
  have : Real.exp 3.509 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.509 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  rw [this]
  calc (33.4 : ℝ) ≤ 2.7182818283 * 2.7182818283 * 2.7182818283 * 1.66362 := by norm_num
    _ ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.509 := by
        gcongr <;> linarith

lemma bb_pos : 0 < bb := Real.exp_pos _

lemma bb_le : bb ≤ 0.029941 := by
  unfold bb cc
  rw [show -((0.03:ℝ) + 3.479) = -3.509 by norm_num, Real.exp_neg]
  have := exp_lower
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

lemma bb_le_exp : bb ≤ Real.exp (-1) := by
  unfold bb cc; exact Real.exp_le_exp.2 (by norm_num)

lemma log_bb : Real.log bb = -(0.03 + cc) := by unfold bb; rw [Real.log_exp]

/-- A desigualdade `hC` da barreira, com `C = c/3`, para `0 < r ≤ b`. -/
theorem hC_num {r : ℝ} (hr : 0 < r) (hrb : r ≤ bb) :
    (1 + r) * (1 + r ^ 2) * Real.log (1 + r) + (1 + r) * r ^ 2 * (-Real.log r) ≤
      cc / 3 * (r * (1 - r)) := by
  have hb := bb_le
  have h1 := one_add_mul_log_le hr.le
  have h2 := negMulLog_le hr hrb bb_le_exp
  rw [log_bb] at h2
  have hκ : (0.03 + cc) = (3.509 : ℝ) := by unfold cc; norm_num
  rw [hκ] at h2
  have hrl : r * (-Real.log r) ≤ 0.029941 * 3.509 := by nlinarith
  have hr' : r ≤ 0.029941 := hrb.trans hb
  have e1 : (1 + r) * (1 + r ^ 2) * Real.log (1 + r) ≤ (1 + r ^ 2) * (r + r ^ 2 / 2) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 1 + r ^ 2)
    nlinarith
  have e2 : (1 + r) * r ^ 2 * (-Real.log r) ≤ (1 + r) * r * (0.029941 * 3.509) := by
    have := mul_le_mul_of_nonneg_left hrl (by positivity : (0:ℝ) ≤ (1 + r) * r)
    nlinarith
  unfold cc
  nlinarith [mul_pos hr hr, mul_pos (mul_pos hr hr) hr]

lemma exp_upper : Real.exp (0.03 + cc + cc / 64) ≤ 35.31 := by
  have e1 := Real.exp_one_lt_d9
  have h := Real.exp_bound' (x := 0.563359375) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have : Real.exp (0.03 + cc + cc / 64) =
      Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.563359375 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; unfold cc; norm_num
  rw [this]
  calc Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.563359375
      ≤ 2.7182818286 * 2.7182818286 * 2.7182818286 * 1.7566 := by
        gcongr <;> linarith
    _ ≤ 35.31 := by norm_num

/-- Base: `0.055 ≤ φ(B)` para `B ≥ e^{−(0.03 + c + c/64)}`, `B ≤ 1/4`. -/
theorem base_num {B : ℝ} (hB : Real.exp (-(0.03 + cc + cc / 64)) ≤ B) (hB4 : B ≤ 1/4) :
    0.055 ≤ phi B := by
  have h1 : (1 / 35.31 : ℝ) ≤ B := by
    refine le_trans ?_ hB
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) exp_upper
  have := phi_ge_lin (by linarith) hB4
  nlinarith

end Syl.R64
