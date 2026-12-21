import Mathlib

/-! # SYL-ONEBOX in Lean, part 1: the binary parameter and the key pointwise inequality

Formalization of the "purity" theorem of SYLforge, *An information test on one Wilson torus*
(`papers/one-box.tex`, commit 6235f22, github.com/SYLforge/yang-mills-spectral-tests).
The mathematics is SYLforge's; this file only formalizes it.

For a finite probability vector `p` with top entry `a = p i0` and purity `P = Σ pᵢ² > 1/2`, let
`r = rho P` be the binary parameter, `P = (1+r²)/(1+r)²`. The time derivative of the purity,
`D = 2 (Σ pᵢ² log pᵢ − P Σ pᵢ log pᵢ)`, is at least its value `bin r` for the binary spectrum
`(1, r)` (Lemma "time", §2 of the paper). -/

open Real Finset Set

noncomputable section

namespace Syl

/-- The binary parameter `r ∈ [0,1)` with `P = (1+r²)/(1+r)²`, for `1/2 ≤ P ≤ 1`. -/
def rho (P : ℝ) : ℝ := (1 - √(2 * P - 1)) / (1 + √(2 * P - 1))

/-- `φ(r) = 2 log(1+r) − log(1+r²) = −log P`. -/
def phi (r : ℝ) : ℝ := 2 * log (1 + r) - log (1 + r ^ 2)

/-- `d P / d log t` for the binary spectrum `(1, r)`, written as a function of `r`. -/
def bin (r : ℝ) : ℝ := 2 * r * (1 - r) * (-log r) / (1 + r) ^ 3

section rho

variable {P : ℝ}

theorem sqrt_le_one_of (h2 : P ≤ 1) : √(2 * P - 1) ≤ 1 := by
  calc √(2 * P - 1) ≤ √1 := Real.sqrt_le_sqrt (by linarith)
    _ = 1 := Real.sqrt_one

theorem rho_nonneg (h2 : P ≤ 1) : 0 ≤ rho P := by
  unfold rho
  have := sqrt_le_one_of h2
  have := Real.sqrt_nonneg (2 * P - 1)
  apply div_nonneg <;> linarith

theorem rho_lt_one (h1 : 1 / 2 < P) : rho P < 1 := by
  unfold rho
  have hw : 0 < √(2 * P - 1) := Real.sqrt_pos.2 (by linarith)
  rw [div_lt_one (by linarith)]
  linarith

theorem rho_pos (h2 : P < 1) : 0 < rho P := by
  unfold rho
  have hw1 : √(2 * P - 1) < 1 := by
    rcases le_or_gt (2 * P - 1) 0 with h | h
    · rw [Real.sqrt_eq_zero'.2 h]; norm_num
    · calc √(2 * P - 1) < √1 := Real.sqrt_lt_sqrt h.le (by linarith)
        _ = 1 := Real.sqrt_one
  have := Real.sqrt_nonneg (2 * P - 1)
  apply div_pos <;> linarith

theorem one_add_rho (h1 : 1 / 2 ≤ P) : 1 + rho P = 2 / (1 + √(2 * P - 1)) := by
  unfold rho
  have := Real.sqrt_nonneg (2 * P - 1)
  field_simp
  ring

theorem P_eq_rho (h1 : 1 / 2 ≤ P) : P = (1 + rho P ^ 2) / (1 + rho P) ^ 2 := by
  have hw0 := Real.sqrt_nonneg (2 * P - 1)
  have hw2 : √(2 * P - 1) ^ 2 = 2 * P - 1 := Real.sq_sqrt (by linarith)
  have hr2 : 1 + rho P ^ 2 = (2 + 2 * √(2 * P - 1) ^ 2) / (1 + √(2 * P - 1)) ^ 2 := by
    unfold rho
    field_simp
    ring
  rw [hr2, one_add_rho h1, hw2]
  field_simp
  ring

/-- `φ(ρ(P)) = −log P`. -/
theorem phi_rho (h1 : 1 / 2 ≤ P) (h2 : P ≤ 1) : phi (rho P) = -log P := by
  have hr := rho_nonneg h2
  conv_rhs => rw [P_eq_rho h1]
  unfold phi
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
  push_cast
  ring

end rho

/-! ## The key pointwise inequality -/

/-- `(a − b)(log a − log b) ≥ 0`. -/
theorem sub_mul_log_sub_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (log a - log b) := by
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [Real.log_le_log ha h])
  · exact mul_nonneg (by linarith) (by linarith [Real.log_le_log hb h])

/-- `x ↦ (a − x)(log a − log x)` is convex on `(0, ∞)` for `0 < a ≤ 1`. -/
theorem convexOn_pairTerm {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ConvexOn ℝ (Ioi 0) (fun x => (a - x) * (log a - log x)) := by
  have h1 : ConvexOn ℝ (Ioi 0) (fun x : ℝ => x * log x) :=
    convexOn_mul_log.subset Ioi_subset_Ici_self (convex_Ioi 0)
  have h2 : ConvexOn ℝ (Ioi 0) (fun x : ℝ => a • (-log) x) :=
    ConvexOn.smul ha0.le strictConcaveOn_log_Ioi.concaveOn.neg
  have h3 : ConvexOn ℝ (Ioi 0) (fun x : ℝ => (-log a) • id x) :=
    ConvexOn.smul (neg_nonneg.2 (Real.log_nonpos ha0.le ha1)) (convexOn_id (convex_Ioi 0))
  have h4 := ((h3.add (convexOn_const (a * log a) (convex_Ioi (0 : ℝ)))).add h2).add h1
  refine h4.congr fun x _ => ?_
  simp only [Pi.add_apply, Pi.neg_apply, smul_eq_mul, id]
  ring

/-- Monotonicity of `k(x) = x(1−x)/(P − x²)` on `P ≤ x`, `x² < P`. -/
theorem kfun_mono {P x y : ℝ} (hP : 0 ≤ P) (hx : P ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1)
    (hyP : y ^ 2 < P) :
    x * (1 - x) / (P - x ^ 2) ≤ y * (1 - y) / (P - y ^ 2) := by
  have hx2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith) hxy 2
  have hdx : 0 < P - x ^ 2 := by linarith
  have hdy : 0 < P - y ^ 2 := by linarith
  rw [div_le_div_iff₀ hdx hdy]
  -- y(1-y)(P-x²) - x(1-x)(P-y²) = (y-x)(P - P(x+y) + xy) ≥ 0
  have key : 0 ≤ P - P * (x + y) + x * y := by
    rcases le_total (x + y) 1 with h | h
    · have : 0 ≤ P * (1 - (x + y)) := mul_nonneg hP (by linarith)
      nlinarith
    · have : x * (1 - (x + y)) ≤ P * (1 - (x + y)) :=
        mul_le_mul_of_nonpos_right hx (by linarith)
      nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hxy) key]

variable {ι : Type*} [DecidableEq ι]

set_option maxHeartbeats 2000000 in
/-- **Key inequality (Lemma "time", pointwise).** -/
theorem key_ineq (s : Finset ι) (p : ι → ℝ) (i0 : ι) (hi0 : i0 ∈ s)
    (hpos : ∀ i ∈ s, 0 < p i) (hsum : ∑ i ∈ s, p i = 1) (htop : ∀ i ∈ s, p i ≤ p i0)
    (hne : ∃ k ∈ s, k ≠ i0) (hP : 1 / 2 < ∑ i ∈ s, p i ^ 2) :
    bin (rho (∑ i ∈ s, p i ^ 2)) ≤
      2 * (∑ i ∈ s, p i ^ 2 * log (p i) - (∑ i ∈ s, p i ^ 2) * ∑ i ∈ s, p i * log (p i)) := by
  set P := ∑ i ∈ s, p i ^ 2 with hPdef
  set a := p i0 with ha
  set E := s.erase i0 with hEdef
  have ha0 : 0 < a := hpos i0 hi0
  have hE : ∑ k ∈ E, p k = 1 - a := by
    have := Finset.add_sum_erase s p hi0
    linarith
  have hEsq : ∑ k ∈ E, p k ^ 2 = P - a ^ 2 := by
    have := Finset.add_sum_erase s (fun i => p i ^ 2) hi0
    linarith
  obtain ⟨k0, hk0s, hk0⟩ := hne
  have hk0E : k0 ∈ E := Finset.mem_erase.2 ⟨hk0, hk0s⟩
  have hEpos : ∀ k ∈ E, 0 < p k := fun k hk => hpos k (Finset.mem_of_mem_erase hk)
  have hEle : ∀ k ∈ E, p k ≤ 1 - a := fun k hk => by
    rw [← hE]
    exact Finset.single_le_sum (fun j hj => (hEpos j hj).le) hk
  have h1a : 0 < 1 - a := by
    have h := hEle k0 hk0E
    have h' := hEpos k0 hk0E
    linarith
  have hPa : P ≤ a := by
    calc P = ∑ i ∈ s, p i * p i := by simp only [hPdef, sq]
      _ ≤ ∑ i ∈ s, a * p i :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (htop i hi) (hpos i hi).le
      _ = a := by rw [← Finset.mul_sum, hsum, mul_one]
  have hPa2 : P - a ^ 2 ≤ (1 - a) ^ 2 := by
    rw [← hEsq]
    calc ∑ k ∈ E, p k ^ 2 = ∑ k ∈ E, p k * p k := by simp only [sq]
      _ ≤ ∑ k ∈ E, (1 - a) * p k :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hEle k hk) (hEpos k hk).le
      _ = (1 - a) ^ 2 := by rw [← Finset.mul_sum, hE, sq]
  have hPpos : 0 < P - a ^ 2 := by
    rw [← hEsq]
    exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨k0, hk0E, by have := hEpos k0 hk0E; positivity⟩
  -- (1) symmetrization
  set T : ι → ι → ℝ := fun j k => p j * p k * ((p j - p k) * (log (p j) - log (p k))) with hTdef
  have hT : ∀ j ∈ s, ∀ k ∈ s, 0 ≤ T j k := fun j hj k hk =>
    mul_nonneg (mul_pos (hpos j hj) (hpos k hk)).le (sub_mul_log_sub_nonneg (hpos j hj) (hpos k hk))
  have hDid : 2 * (∑ i ∈ s, p i ^ 2 * log (p i) - P * ∑ i ∈ s, p i * log (p i)) =
      ∑ j ∈ s, ∑ k ∈ s, T j k := by
    have e1 : (∑ j ∈ s, ∑ k ∈ s, T j k) =
        (∑ j ∈ s, p j ^ 2 * log (p j)) * (∑ k ∈ s, p k)
          - (∑ j ∈ s, p j ^ 2) * (∑ k ∈ s, p k * log (p k))
          - (∑ j ∈ s, p j * log (p j)) * (∑ k ∈ s, p k ^ 2)
          + (∑ j ∈ s, p j) * (∑ k ∈ s, p k ^ 2 * log (p k)) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hTdef]
      ring
    rw [e1, hsum]
    ring
  -- (2) keep the pairs with the top index
  have hlow : 2 * ∑ k ∈ E, T i0 k ≤ ∑ j ∈ s, ∑ k ∈ s, T j k := by
    rw [← Finset.add_sum_erase s _ hi0]
    have hrow : ∑ k ∈ E, T i0 k ≤ ∑ k ∈ s, T i0 k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun k hk _ => hT i0 hi0 k hk)
    have hcol : ∑ j ∈ E, T j i0 ≤ ∑ j ∈ E, ∑ k ∈ s, T j k :=
      Finset.sum_le_sum fun j hj =>
        Finset.single_le_sum (fun k hk => hT j (Finset.mem_of_mem_erase hj) k hk) hi0
    have hsym : ∑ j ∈ E, T j i0 = ∑ k ∈ E, T i0 k :=
      Finset.sum_congr rfl fun j _ => by simp only [hTdef]; ring
    linarith
  -- (3) Jensen with weights p_k / (1 - a)
  set m := (P - a ^ 2) / (1 - a) with hm
  have hm0 : 0 < m := div_pos hPpos h1a
  have hw0 : ∀ k ∈ E, 0 ≤ p k / (1 - a) := fun k hk => div_nonneg (hEpos k hk).le h1a.le
  have hw1 : ∑ k ∈ E, p k / (1 - a) = 1 := by
    rw [← Finset.sum_div, hE, div_self h1a.ne']
  have hmem : ∀ k ∈ E, p k ∈ Ioi (0 : ℝ) := fun k hk => hEpos k hk
  have ha1 : a ≤ 1 := by linarith
  have hJ := (convexOn_pairTerm ha0 ha1).map_sum_le hw0 hw1 hmem
  have hmean : ∑ k ∈ E, (p k / (1 - a)) • p k = m := by
    simp only [smul_eq_mul, hm]
    rw [← hEsq, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hmean] at hJ
  have hsumT : ∑ k ∈ E, T i0 k = a * (1 - a) *
      ∑ k ∈ E, (p k / (1 - a)) • ((a - p k) * (log a - log (p k))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1a' : 1 - p i0 ≠ 0 := by rw [← ha]; exact h1a.ne'
    simp only [hTdef, smul_eq_mul, ha]
    field_simp
  have hstep3 : 2 * (a * (1 - a)) * ((a - m) * (log a - log m)) ≤ 2 * ∑ k ∈ E, T i0 k := by
    rw [hsumT]
    have : 0 ≤ a * (1 - a) := mul_nonneg ha0.le h1a.le
    nlinarith
  -- rewrite the Jensen bound as h(a) = 2a(a−P) log k(a)
  have hka : log a - log m = log (a * (1 - a) / (P - a ^ 2)) := by
    rw [← Real.log_div ha0.ne' hm0.ne', hm]
    congr 1
    field_simp
  have hha : 2 * (a * (1 - a)) * ((a - m) * (log a - log m)) =
      2 * a * (a - P) * log (a * (1 - a) / (P - a ^ 2)) := by
    rw [← hka, hm]
    field_simp
    ring
  -- (4) compare with the binary point ps = (1 + w)/2
  set w := √(2 * P - 1) with hwdef
  have hw0' : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = 2 * P - 1 := Real.sq_sqrt (by linarith)
  have hP1 : P < 1 := by linarith
  have hw1' : w < 1 := by nlinarith
  set ps := (1 + w) / 2 with hps
  have hpsa : ps ≤ a := by
    have h2a : 0 ≤ 2 * a - 1 := by linarith
    have : w ≤ 2 * a - 1 := by
      rw [hwdef]
      calc √(2 * P - 1) ≤ √((2 * a - 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * a - 1 := Real.sqrt_sq h2a
    rw [hps]; linarith
  have hPps : P ≤ ps := by rw [hps]; nlinarith
  have hpsP2 : ps ^ 2 < P := by
    have : ps ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by linarith) hpsa 2
    linarith
  have hk_mono := kfun_mono (by linarith) hPps hpsa ha1 (by linarith)
  have hk1 : 1 ≤ ps * (1 - ps) / (P - ps ^ 2) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hlogmono : log (ps * (1 - ps) / (P - ps ^ 2)) ≤ log (a * (1 - a) / (P - a ^ 2)) :=
    Real.log_le_log (by linarith) hk_mono
  have hlog0 : 0 ≤ log (ps * (1 - ps) / (P - ps ^ 2)) := Real.log_nonneg hk1
  have hcoef : 2 * ps * (ps - P) ≤ 2 * a * (a - P) := by nlinarith
  have hcoef0 : 0 ≤ 2 * ps * (ps - P) := by
    have : 0 ≤ ps := by rw [hps]; linarith
    nlinarith
  have hstep4 : 2 * ps * (ps - P) * log (ps * (1 - ps) / (P - ps ^ 2)) ≤
      2 * a * (a - P) * log (a * (1 - a) / (P - a ^ 2)) :=
    mul_le_mul hcoef hlogmono hlog0 (le_trans hcoef0 hcoef)
  -- (5) the binary value
  have hrho : rho P = (1 - w) / (1 + w) := rfl
  have hPw : P = (1 + w ^ 2) / 2 := by linarith
  have hkps : ps * (1 - ps) / (P - ps ^ 2) = 1 / rho P := by
    rw [hrho, hps, hPw]
    have h1w : 0 < 1 - w := by linarith
    have hden : (1 + w ^ 2) / 2 - ((1 + w) / 2) ^ 2 = (1 - w) ^ 2 / 4 := by ring
    rw [hden]
    have : (1 - w) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hbin : bin (rho P) = 2 * ps * (ps - P) * log (ps * (1 - ps) / (P - ps ^ 2)) := by
    rw [hkps, one_div, Real.log_inv]
    unfold bin
    rw [hrho, hps, hPw]
    have : 0 < 1 + w := by linarith
    field_simp
    ring
  rw [hbin, hDid]
  linarith

/-- Chebyshev-type inequality: if `p` and `L` are similarly ordered on `s` and `Σ p = 1`, then
`Σ p² L ≥ (Σ p²)(Σ p L)`. -/
theorem cheb_nonneg (s : Finset ι) (p L : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (hmono : ∀ j ∈ s, ∀ k ∈ s, 0 ≤ (p j - p k) * (L j - L k)) :
    0 ≤ ∑ i ∈ s, p i ^ 2 * L i - (∑ i ∈ s, p i ^ 2) * ∑ i ∈ s, p i * L i := by
  have e1 : (∑ j ∈ s, ∑ k ∈ s, p j * p k * ((p j - p k) * (L j - L k))) =
      (∑ j ∈ s, p j ^ 2 * L j) * (∑ k ∈ s, p k)
        - (∑ j ∈ s, p j ^ 2) * (∑ k ∈ s, p k * L k)
        - (∑ j ∈ s, p j * L j) * (∑ k ∈ s, p k ^ 2)
        + (∑ j ∈ s, p j) * (∑ k ∈ s, p k ^ 2 * L k) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h0 : 0 ≤ ∑ j ∈ s, ∑ k ∈ s, p j * p k * ((p j - p k) * (L j - L k)) :=
    Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk =>
      mul_nonneg (mul_nonneg (hp j hj) (hp k hk)) (hmono j hj k hk)
  rw [e1, hsum] at h0
  linarith
