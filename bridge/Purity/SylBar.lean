import SylKey
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Barreira analítica e números da linha `L ≥ 256` — SYL-ONEBOX

Crédito: SYLforge (one-box.tex, commit 6235f22), seção 4. A barreira é usada aqui na forma
`2V·log(1+r) − log(1+r^{2V}) ≤ φ(r·e^{(V−1)C})`, que evita `φ⁻¹`. A constante `C` é dada por uma
desigualdade explícita (`hC`), verificada para `r ≤ b = e^{−3.4935}` com `C = 3.4835/3`.
-/

open Real Set

namespace Syl

/-! ## `φ` -/

lemma hasDerivAt_phi {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt phi (2 * (1 - r) / ((1 + r) * (1 + r ^ 2))) r := by
  have h1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + r)) r := by
    have := ((hasDerivAt_id' r).const_add 1).log (by linarith)
    simpa using this
  have h2 : HasDerivAt (fun x => Real.log (1 + x ^ 2)) (2 * r / (1 + r ^ 2)) r := by
    have := ((hasDerivAt_pow 2 r).const_add 1).log (by positivity)
    convert this using 1; push_cast; ring
  have h := (h1.const_mul 2).sub h2
  have n1 : 1 + r ≠ 0 := by positivity
  have n2 : 1 + r ^ 2 ≠ 0 := by positivity
  have e : 2 * (1 / (1 + r)) - 2 * r / (1 + r ^ 2) = 2 * (1 - r) / ((1 + r) * (1 + r ^ 2)) := by
    field_simp; ring
  rw [e] at h
  exact h

lemma phi_strictMonoOn : StrictMonoOn phi (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
  · intro x hx
    exact (hasDerivAt_phi hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_phi hx.1.le).deriv]
    have : 0 < 1 - x := by linarith [hx.2]
    have : 0 < 1 + x := by linarith [hx.1]
    positivity

lemma phi_le_phi_iff {r B : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    phi r ≤ phi B ↔ r ≤ B :=
  phi_strictMonoOn.le_iff_le ⟨hr0, hr1⟩ ⟨hB0, hB1⟩

lemma phi_mono {r B : ℝ} (hr0 : 0 ≤ r) (hrB : r ≤ B) (hB1 : B ≤ 1) : phi r ≤ phi B :=
  (phi_le_phi_iff hr0 (hrB.trans hB1) (hr0.trans hrB) hB1).2 hrB

lemma phi_zero : phi 0 = 0 := by simp [phi]

lemma phi_nonneg {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) : 0 ≤ phi B := by
  have := phi_mono le_rfl hB0 hB1; rwa [phi_zero] at this

lemma phi_one : phi 1 = Real.log 2 := by
  unfold phi; norm_num; ring

lemma phi_le_two_mul {B : ℝ} (hB0 : 0 ≤ B) : phi B ≤ 2 * B := by
  unfold phi
  have h1 := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + B)
  have h2 : 0 ≤ Real.log (1 + B ^ 2) := Real.log_nonneg (by nlinarith)
  linarith

lemma phi_ge_lin {B : ℝ} (hB0 : 0 ≤ B) (hB : B ≤ 1/4) : 2 * B - 2 * B ^ 2 ≤ phi B := by
  unfold phi
  have hB1 : |(-B)| < 1 := by rw [abs_neg, abs_of_nonneg hB0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hB1 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, abs_of_nonneg hB0,
    sub_neg_eq_add] at h
  have h' := (abs_le.1 h).1
  have hq : B ^ (3 + 1) / (1 - B) ≤ B ^ 3 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : 0 ≤ B ^ 3 := by positivity
    rw [pow_succ]
    nlinarith [mul_nonneg this (by linarith : (0:ℝ) ≤ 1 - 4 * B)]
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 + B ^ 2)
  norm_num at h' hq
  nlinarith

/-! ## Auxiliares de uma variável -/

/-- `(1+r)·log(1+r) ≤ r + r²/2`. -/
lemma one_add_mul_log_le {r : ℝ} (hr : 0 ≤ r) : (1 + r) * Real.log (1 + r) ≤ r + r ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x => x + x ^ 2 / 2 - (1 + x) * Real.log (1 + x)
  have hg : ∀ x, 0 ≤ x → HasDerivAt g (x - Real.log (1 + x)) x := by
    intro x hx
    have hl : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x := by
      have := ((hasDerivAt_id' x).const_add 1).log (by linarith)
      simpa using this
    have hp : HasDerivAt (fun y => 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
    have h := (((hasDerivAt_id' x).add ((hasDerivAt_pow 2 x).div_const 2)).sub (hp.mul hl))
    have n1 : 1 + x ≠ 0 := by positivity
    refine h.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro x hx; exact (hg x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hg x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hg x (le_of_lt hx)).deriv]
      have := Real.log_le_sub_one_of_pos (by linarith [mem_Ioi.1 hx] : (0:ℝ) < 1 + x)
      linarith
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hr) hr
  simp [g] at this
  linarith

/-- `−r log r` é crescente em `(0, e⁻¹]`. -/
lemma negMulLog_le {r b : ℝ} (hr : 0 < r) (hrb : r ≤ b) (hb : b ≤ Real.exp (-1)) :
    -(r * Real.log r) ≤ -(b * Real.log b) := by
  have hmono : MonotoneOn Real.negMulLog (Icc 0 (Real.exp (-1))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) Real.continuous_negMulLog.continuousOn
      ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (Real.hasDerivAt_negMulLog hx.1.ne').differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(Real.hasDerivAt_negMulLog hx.1.ne').deriv]
      have : Real.log x ≤ -1 := (Real.log_le_iff_le_exp hx.1).2 hx.2.le
      linarith
  have := hmono ⟨hr.le, hrb.trans hb⟩ ⟨hr.le.trans hrb, hb⟩ hrb
  simpa [Real.negMulLog] using this

/-- `x(1−x)/((1+x)(1+x²))` é crescente em `[0, 1/4]`. -/
lemma kfun_le {r w : ℝ} (hr : 0 ≤ r) (hrw : r ≤ w) (hw : w ≤ 1/4) :
    r * (1 - r) / ((1 + r) * (1 + r ^ 2)) ≤ w * (1 - w) / ((1 + w) * (1 + w ^ 2)) := by
  rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
  have key : w * (1 - w) * ((1 + r) * (1 + r ^ 2)) - r * (1 - r) * ((1 + w) * (1 + w ^ 2)) =
      (w - r) * (1 - (w + r) - 2 * w * r - w * r * (w + r) + r ^ 2 * w ^ 2) := by ring
  have hQ : 0 ≤ 1 - (w + r) - 2 * w * r - w * r * (w + r) + r ^ 2 * w ^ 2 := by
    have : r ≤ 1/4 := hrw.trans hw
    have hwr : w * r ≤ 1/16 := by nlinarith
    have : 0 ≤ w * r := by nlinarith
    nlinarith [sq_nonneg (r * w)]
  nlinarith [mul_nonneg (sub_nonneg.2 hrw) hQ]

/-! ## A barreira -/

/-- **Barreira** (SYLforge, seção 4, sem `φ⁻¹`). -/
theorem barrier {r C V b : ℝ} (hr0 : 0 < r) (hV : 1 ≤ V) (hb : b ≤ 1/4) (hC0 : 0 ≤ C)
    (hrb : r * Real.exp ((V - 1) * C) ≤ b)
    (hC : (1 + r) * (1 + r ^ 2) * Real.log (1 + r) + (1 + r) * r ^ 2 * (-Real.log r) ≤
      C * (r * (1 - r))) :
    2 * V * Real.log (1 + r) - Real.log (1 + r ^ (2 * V)) ≤
      phi (r * Real.exp ((V - 1) * C)) := by
  set ℓ := -Real.log r with hℓ
  have hr1 : r ≤ 1/4 := by
    have : 1 ≤ Real.exp ((V - 1) * C) := Real.one_le_exp (by nlinarith)
    nlinarith
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ, neg_nonneg]; exact Real.log_nonpos hr0.le (by linarith)
  let w : ℝ → ℝ := fun v => r * Real.exp ((v - 1) * C)
  let y : ℝ → ℝ := fun v => Real.exp (Real.log r * (2 * v))
  let h : ℝ → ℝ := fun v => phi (w v) - (2 * v * Real.log (1 + r) - Real.log (1 + y v))
  have hw : ∀ v, HasDerivAt w (w v * C) v := by
    intro v
    have := ((((hasDerivAt_id' v).sub_const 1).mul_const C).exp).const_mul r
    refine this.congr_deriv ?_
    show _ = r * Real.exp ((v - 1) * C) * C
    ring
  have hy : ∀ v, HasDerivAt y (y v * (Real.log r * 2)) v := by
    intro v
    have := (((hasDerivAt_id' v).const_mul 2).const_mul (Real.log r)).exp
    convert this using 1; simp [y]
  have hwpos : ∀ v, 0 < w v := fun v => by positivity
  have hd : ∀ v, HasDerivAt h
      (2 * (1 - w v) / ((1 + w v) * (1 + w v ^ 2)) * (w v * C) -
        (2 * Real.log (1 + r) - y v * (Real.log r * 2) / (1 + y v))) v := by
    intro v
    have hp := (hasDerivAt_phi (hwpos v).le).comp v (hw v)
    have hl := ((hy v).const_add 1).log (by positivity)
    have hlin : HasDerivAt (fun v => 2 * v * Real.log (1 + r)) (2 * Real.log (1 + r)) v := by
      have := ((hasDerivAt_id' v).const_mul 2).mul_const (Real.log (1 + r))
      exact this.congr_deriv (by ring)
    exact hp.sub (hlin.sub hl)
  -- the derivative is nonnegative on [1, V]
  have hdn : ∀ v, 1 ≤ v → v ≤ V →
      0 ≤ 2 * (1 - w v) / ((1 + w v) * (1 + w v ^ 2)) * (w v * C) -
        (2 * Real.log (1 + r) - y v * (Real.log r * 2) / (1 + y v)) := by
    intro v hv1 hvV
    have he1 : 1 ≤ Real.exp ((v - 1) * C) := Real.one_le_exp (by nlinarith)
    have hrw : r ≤ w v := by simp only [w]; nlinarith
    have hwb : w v ≤ b := by
      refine le_trans ?_ hrb
      simp only [w]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hr0.le
    have hw4 : w v ≤ 1/4 := hwb.trans hb
    have hy0 : 0 < y v := Real.exp_pos _
    have hyr : y v ≤ r ^ 2 := by
      simp only [y]
      have : Real.log r * (2 * v) ≤ Real.log r * 2 := by nlinarith
      calc Real.exp (Real.log r * (2 * v)) ≤ Real.exp (Real.log r * 2) := Real.exp_le_exp.2 this
        _ = r ^ 2 := by rw [Real.exp_mul, Real.exp_log hr0]; norm_num
    -- pieces
    have hk := kfun_le hr0.le hrw hw4
    have hA : y v / (1 + y v) ≤ r ^ 2 / (1 + r ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hD : 0 < (1 + r) * (1 + r ^ 2) := by positivity
    have hB : Real.log (1 + r) + r ^ 2 / (1 + r ^ 2) * ℓ ≤
        C * (r * (1 - r) / ((1 + r) * (1 + r ^ 2))) := by
      rw [← mul_div_assoc, le_div_iff₀ hD]
      have : r ^ 2 / (1 + r ^ 2) * ℓ * ((1 + r) * (1 + r ^ 2)) = (1 + r) * r ^ 2 * ℓ := by
        field_simp
      nlinarith
    have hwq : 2 * (1 - w v) / ((1 + w v) * (1 + w v ^ 2)) * (w v * C) =
        2 * C * (w v * (1 - w v) / ((1 + w v) * (1 + w v ^ 2))) := by ring
    have hyq : y v * (Real.log r * 2) / (1 + y v) = -(2 * ℓ * (y v / (1 + y v))) := by
      rw [hℓ]; ring
    rw [hwq, hyq]
    have := mul_le_mul_of_nonneg_left hA hℓ0
    have := mul_le_mul_of_nonneg_left hk (by linarith : (0:ℝ) ≤ 2 * C)
    nlinarith
  have hmono : MonotoneOn h (Icc 1 V) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 V) ?_ ?_ ?_
    · intro v _; exact (hd v).continuousAt.continuousWithinAt
    · intro v _; exact (hd v).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      rw [(hd v).deriv]
      exact hdn v hv.1.le hv.2.le
  have h1 : h 1 = 0 := by
    simp only [h, w, y, sub_self, zero_mul, Real.exp_zero, mul_one]
    rw [Real.exp_mul, Real.exp_log hr0]
    unfold phi; norm_num
  have hV' := hmono ⟨le_rfl, hV⟩ ⟨hV, le_rfl⟩ hV
  rw [h1] at hV'
  simp only [h, w, y] at hV'
  rw [Real.rpow_def_of_pos hr0]
  linarith

/-! ## Números da linha `L ≥ 256` -/

/-- `c` da barreira (`c = 3C`). -/
def cc : ℝ := 3.4835

/-- Barreira `b = e^{−(0.01 + c)}`. -/
noncomputable def bb : ℝ := Real.exp (-(0.01 + cc))

lemma exp_lower : (32.89 : ℝ) ≤ Real.exp 3.4935 := by
  have e1 := Real.exp_one_gt_d9
  have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.4935) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h4
  have : Real.exp 3.4935 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.4935 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  rw [this]
  calc (32.89 : ℝ) ≤ 2.7182818283 * 2.7182818283 * 2.7182818283 * 1.638 := by norm_num
    _ ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.4935 := by
        gcongr <;> linarith

lemma bb_pos : 0 < bb := Real.exp_pos _

lemma bb_le : bb ≤ 0.030405 := by
  unfold bb cc
  rw [show -((0.01:ℝ) + 3.4835) = -3.4935 by norm_num, Real.exp_neg]
  have := exp_lower
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

lemma bb_le_exp : bb ≤ Real.exp (-1) := by
  unfold bb cc; exact Real.exp_le_exp.2 (by norm_num)

lemma log_bb : Real.log bb = -(0.01 + cc) := by unfold bb; rw [Real.log_exp]

/-- A desigualdade `hC` da barreira, com `C = c/3`, para `0 < r ≤ b`. -/
theorem hC_num {r : ℝ} (hr : 0 < r) (hrb : r ≤ bb) :
    (1 + r) * (1 + r ^ 2) * Real.log (1 + r) + (1 + r) * r ^ 2 * (-Real.log r) ≤
      cc / 3 * (r * (1 - r)) := by
  have hb := bb_le
  have h1 := one_add_mul_log_le hr.le
  have h2 := negMulLog_le hr hrb bb_le_exp
  rw [log_bb] at h2
  have hκ : (0.01 + cc) = (3.4935 : ℝ) := by unfold cc; norm_num
  rw [hκ] at h2
  have hrl : r * (-Real.log r) ≤ 0.030405 * 3.4935 := by nlinarith
  have hr' : r ≤ 0.030405 := hrb.trans hb
  have e1 : (1 + r) * (1 + r ^ 2) * Real.log (1 + r) ≤ (1 + r ^ 2) * (r + r ^ 2 / 2) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 1 + r ^ 2)
    nlinarith
  have e2 : (1 + r) * r ^ 2 * (-Real.log r) ≤ (1 + r) * r * (0.030405 * 3.4935) := by
    have := mul_le_mul_of_nonneg_left hrl (by positivity : (0:ℝ) ≤ (1 + r) * r)
    nlinarith
  unfold cc
  nlinarith [mul_pos hr hr, mul_pos (mul_pos hr hr) hr]

lemma exp_upper : Real.exp (0.01 + cc + cc / 256) ≤ 33.4 := by
  have e1 := Real.exp_one_lt_d9
  have h := Real.exp_bound' (x := 0.507107421875) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have : Real.exp (0.01 + cc + cc / 256) =
      Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.507107421875 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; unfold cc; norm_num
  rw [this]
  calc Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.507107421875
      ≤ 2.7182818286 * 2.7182818286 * 2.7182818286 * 1.6605 := by
        gcongr <;> linarith
    _ ≤ 33.4 := by norm_num

/-- Base: `0.058 ≤ φ(B)` para `B ≥ e^{−(0.01 + c + c/256)}`, `B ≤ 1/4`. -/
theorem base_num {B : ℝ} (hB : Real.exp (-(0.01 + cc + cc / 256)) ≤ B) (hB4 : B ≤ 1/4) :
    0.058 ≤ phi B := by
  have h1 : (1 / 33.4 : ℝ) ≤ B := by
    refine le_trans ?_ hB
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) exp_upper
  have := phi_ge_lin (by linarith) hB4
  nlinarith

end Syl
