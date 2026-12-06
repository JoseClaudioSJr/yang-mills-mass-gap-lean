import YangMillsMassGap.E8_Machine

/-!
# E8 — from the purity defect to the spectral gap, and the Hellinger identity

Continuation of `E8_Machine` (front M0, items 7–8 and the abstract part of M3).

* `ratio_le`, `spectral_ratio`: for `Z(t) = Σ λⱼᵗ` and any non-top eigenvalue `λⱼ`,
  `(λⱼ/λ₀)ᵗ ≤ e^{d(t)} − 1`, where `d(t) = 2 log Z(t) − log Z(2t)` ("purity ⇒ mass").
* `E8_gap`: if the direction-0 partition function at scale `2ⁿL` is a positive spectral sum and
  the E8 seed satisfies `D(L) ≤ 0.008`, then every non-top transfer eigenvalue obeys
  `(λⱼ/λ₀)^L ≤ 78·D(L)`, uniformly in `n`: a mass `≥ −log(78·D(L))/L` at every scale.
* `sqrt_mul_eq_sech`, `trace_pow_four`, `hellinger_identity`, `hellinger_scale`: for a symmetric
  matrix `H` with positive entries,
  `Tr H⁴ / (Tr H²)² = Σ (p+q)/2 · sech(½ log(p/q))`, with the replica densities
  `p = (H_xz H_yw)²/(Tr H²)²`, `q = (H_xw H_yz)²/(Tr H²)²`. For `H = Tᵗ` the left side is
  `Z(4t)/Z(2t)²`: the purity of the box of period `2t` (corrected time scale `L = 2t`).
-/

set_option autoImplicit false

noncomputable section

open Finset Matrix

namespace YangMillsMassGap.E8

/-! ## 1. Purity ⇒ mass -/

theorem ratio_le {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j)
    (j0 : ι) (hmax : ∀ j, x j ≤ x j0) (hpos : 0 < x j0) (j : ι) (hj : j ≠ j0) :
    x j / x j0 ≤ Real.exp (2 * Real.log (∑ k, x k) - Real.log (∑ k, x k ^ 2)) - 1 := by
  have hm1 : x j0 ≤ ∑ k, x k := Finset.single_le_sum (fun k _ => hx k) (Finset.mem_univ j0)
  have hm2 : x j0 ^ 2 ≤ ∑ k, x k ^ 2 :=
    Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j0)
  have hS1p : 0 < ∑ k, x k := lt_of_lt_of_le hpos hm1
  have hS2p : 0 < ∑ k, x k ^ 2 := lt_of_lt_of_le (pow_pos hpos 2) hm2
  have hS2m : ∑ k, x k ^ 2 ≤ x j0 * ∑ k, x k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by nlinarith [hx k, hmax k]
  have hsplit : ∑ k, x k = x j0 + ∑ k ∈ Finset.univ.erase j0, x k :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
  have hjR : x j ≤ ∑ k ∈ Finset.univ.erase j0, x k :=
    Finset.single_le_sum (fun k _ => hx k) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  have hexp : Real.exp (2 * Real.log (∑ k, x k) - Real.log (∑ k, x k ^ 2)) =
      (∑ k, x k) ^ 2 / ∑ k, x k ^ 2 := by
    rw [show 2 * Real.log (∑ k, x k) - Real.log (∑ k, x k ^ 2) =
        Real.log ((∑ k, x k) ^ 2 / ∑ k, x k ^ 2) by
          simp only [Real.log_div (pow_pos hS1p 2).ne' hS2p.ne', Real.log_pow, Nat.cast_ofNat],
      Real.exp_log (div_pos (pow_pos hS1p 2) hS2p)]
  rw [hexp]
  -- x j / m ≤ (S1 - m)/m = S1/m - 1 ≤ S1²/S2 - 1
  have h1 : x j / x j0 ≤ (∑ k, x k) / x j0 - 1 := by
    rw [div_sub_one hpos.ne']
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  have h2 : (∑ k, x k) / x j0 ≤ (∑ k, x k) ^ 2 / ∑ k, x k ^ 2 := by
    rw [div_le_div_iff₀ hpos hS2p]
    nlinarith [mul_le_mul_of_nonneg_left hS2m hS1p.le]
  linarith

/-- **Purity ⇒ mass (spectral form)**: `(λⱼ/λ₀)ᵗ ≤ e^{d(t)} − 1` for every non-top eigenvalue. -/
theorem spectral_ratio {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (j0 : ι) (hmax : ∀ j, lam j ≤ lam j0) (hpos : 0 < lam j0)
    (t : ℕ) (j : ι) (hj : j ≠ j0) :
    (lam j / lam j0) ^ t ≤
      Real.exp (2 * Real.log (Zspec lam t) - Real.log (Zspec lam (2 * t))) - 1 := by
  have e2 : Zspec lam (2 * t) = ∑ k, (lam k ^ t) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by rw [mul_comm, pow_mul]
  have e1 : Zspec lam t = ∑ k, lam k ^ t := rfl
  rw [e1, e2, div_pow]
  exact ratio_le (fun k => lam k ^ t) (fun k => pow_nonneg (hlam k) t) j0
    (fun k => pow_le_pow_left₀ (hlam k) (hmax k) t) (pow_pos hpos t) j hj

theorem exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos := Real.exp_pos x
  have h3 : (1 - x) * Real.exp x ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]
  have h4 : Real.exp x ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - x) hpos.le]
  nlinarith [mul_le_mul_of_nonneg_left h4 hx0]

variable {F : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- **Uniform mass from the E8 machine.** If, at scale `2ⁿL`, the direction-0 partition function
of the box `(t, 2t, 2t, 2t)`, `t = 2ⁿL`, is a positive spectral sum, and the seed satisfies
`D(L) ≤ 0.008`, then every non-top transfer eigenvalue satisfies `(λⱼ/λ₀)^L ≤ 78·D(L)`. -/
theorem E8_gap (h : Hyp F) (L : ℕ) (hD : Ddef F L ≤ 0.008) (n : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j) (j0 : ι)
    (hmax : ∀ j, lam j ≤ lam j0) (hpos : 0 < lam j0)
    (hrep : seed0 F (2 ^ n * L) =
      2 * Real.log (Zspec lam (2 ^ n * L)) - Real.log (Zspec lam (2 * (2 ^ n * L))))
    (j : ι) (hj : j ≠ j0) :
    (lam j / lam j0) ^ L ≤ 78 * Ddef F L := by
  have hD0 := D_nonneg h L
  have hx0 : 0 ≤ 78 * Ddef F L := by linarith
  have hx1 : 78 * Ddef F L ≤ 1 := by linarith
  have hr := spectral_ratio lam hlam j0 hmax hpos (2 ^ n * L) j hj
  rw [← hrep] at hr
  have hs := (seed_le_D h (2 ^ n * L)).1
  have hit := E8_iterate h L hD n
  have hDt0 := D_nonneg h (2 ^ n * L)
  have hpow : (78 * Ddef F L) ^ (2 ^ n) ≤ 78 * Ddef F L :=
    pow_le_of_le_one hx0 hx1 (pow_ne_zero n two_ne_zero)
  have hDt : Ddef F (2 ^ n * L) ≤ 0.008 := by linarith
  have hexp : Real.exp (seed0 F (2 ^ n * L)) - 1 ≤ Real.exp (Ddef F (2 ^ n * L)) - 1 := by
    have := Real.exp_le_exp.2 hs
    linarith
  have hexp2 := exp_sub_one_le_two_mul hDt0 (by linarith)
  have hP0 : 0 ≤ (78 * Ddef F L) ^ (2 ^ n) := pow_nonneg hx0 _
  have hmain : (lam j / lam j0) ^ (2 ^ n * L) ≤ (78 * Ddef F L) ^ (2 ^ n) := by
    linarith
  have hrat0 : 0 ≤ lam j / lam j0 := div_nonneg (hlam j) hpos.le
  rw [show 2 ^ n * L = L * 2 ^ n by ring, pow_mul] at hmain
  exact (pow_le_pow_iff_left₀ (pow_nonneg hrat0 L) hx0 (pow_ne_zero n two_ne_zero)).1 hmain

/-! ## 2. Hellinger identity with the corrected time scale -/

/-- `√(ab) = (a+b)/2 · sech(½ log(a/b))` for `a, b > 0`. -/
theorem sqrt_mul_eq_sech {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) = (a + b) / 2 / Real.cosh (Real.log (a / b) / 2) := by
  obtain ⟨u, hu⟩ : ∃ u, u = Real.exp (Real.log (a / b) / 2) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.exp_pos _
  have hu2 : u ^ 2 = a / b := by
    rw [hu, sq, ← Real.exp_add, add_halves, Real.exp_log (div_pos ha hb)]
  have husq : u = Real.sqrt a / Real.sqrt b := by
    have h := (Real.sqrt_sq hu0.le).symm
    rw [hu2, Real.sqrt_div ha.le] at h
    exact h
  have hcosh : Real.cosh (Real.log (a / b) / 2) = (u + u⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, ← hu]
  rw [hcosh, husq, Real.sqrt_mul ha.le]
  have hmul := Real.mul_self_sqrt ha.le
  have hmul' := Real.mul_self_sqrt hb.le
  have hsa := Real.sqrt_pos.2 ha
  have hsb := Real.sqrt_pos.2 hb
  generalize Real.sqrt a = s at *
  generalize Real.sqrt b = r at *
  subst hmul hmul'
  have hs0 : s ≠ 0 := hsa.ne'
  have hr0 : r ≠ 0 := hsb.ne'
  field_simp

theorem trace_sq_eq {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) :
    trace (H ^ 2) = ∑ x, ∑ z, H x z * H z x := by
  simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]

theorem trace_pow_four {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) :
    trace (H ^ 4) = ∑ x, ∑ w, ∑ y, ∑ z, H x z * H z y * H y w * H w x := by
  have e : H ^ 4 = H * H * H * H := by
    rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_succ, pow_one]
  rw [e]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]

/-- Replica densities `p = (H_xz H_yw)²/(Tr H²)²` and `q = (H_xw H_yz)²/(Tr H²)²`. -/
def pRep {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) (x w y z : n) : ℝ :=
  (H x z * H y w) ^ 2 / trace (H ^ 2) ^ 2
def qRep {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) (x w y z : n) : ℝ :=
  (H x w * H y z) ^ 2 / trace (H ^ 2) ^ 2

/-- **Hellinger identity**: for a symmetric matrix with positive entries,
`Tr H⁴/(Tr H²)² = Σ (p+q)/2 · sech(½ log(p/q))`. -/
theorem hellinger_identity {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ)
    (hsym : ∀ i j, H i j = H j i) (hpos : ∀ i j, 0 < H i j) [Nonempty n] :
    trace (H ^ 4) / trace (H ^ 2) ^ 2 =
      ∑ x, ∑ w, ∑ y, ∑ z, (pRep H x w y z + qRep H x w y z) / 2 /
        Real.cosh (Real.log (pRep H x w y z / qRep H x w y z) / 2) := by
  have hS : 0 < trace (H ^ 2) := by
    rw [trace_sq_eq]
    obtain ⟨i⟩ := ‹Nonempty n›
    have h0 : ∀ x z, 0 ≤ H x z * H z x := fun x z => (mul_pos (hpos x z) (hpos z x)).le
    calc (0 : ℝ) < H i i * H i i := mul_pos (hpos i i) (hpos i i)
      _ ≤ ∑ z, H i z * H z i :=
          Finset.single_le_sum (f := fun z => H i z * H z i) (fun z _ => h0 i z) (Finset.mem_univ i)
      _ ≤ ∑ x, ∑ z, H x z * H z x :=
          Finset.single_le_sum (f := fun x => ∑ z, H x z * H z x)
            (fun x _ => Finset.sum_nonneg fun z _ => h0 x z) (Finset.mem_univ i)
  rw [trace_pow_four]
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  have hp : 0 < pRep H x w y z :=
    div_pos (pow_pos (mul_pos (hpos x z) (hpos y w)) 2) (pow_pos hS 2)
  have hq : 0 < qRep H x w y z :=
    div_pos (pow_pos (mul_pos (hpos x w) (hpos y z)) 2) (pow_pos hS 2)
  rw [← sqrt_mul_eq_sech hp hq]
  unfold pRep qRep
  have hA : 0 ≤ H x z * H y w * (H x w * H y z) / trace (H ^ 2) ^ 2 :=
    div_nonneg (mul_nonneg (mul_pos (hpos x z) (hpos y w)).le
      (mul_pos (hpos x w) (hpos y z)).le) (sq_nonneg _)
  rw [show (H x z * H y w) ^ 2 / trace (H ^ 2) ^ 2 * ((H x w * H y z) ^ 2 / trace (H ^ 2) ^ 2) =
      (H x z * H y w * (H x w * H y z) / trace (H ^ 2) ^ 2) ^ 2 by ring,
    Real.sqrt_sq hA, hsym z y, hsym w x]
  ring

/-- **Corrected time scale**: for `H = Tᵗ`, the Hellinger quantity is `Z(4t)/Z(2t)²`, i.e. the
purity of the box of period `2t`. -/
theorem hellinger_scale {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix n n ℝ) (t : ℕ) :
    trace ((T ^ t) ^ 4) / trace ((T ^ t) ^ 2) ^ 2 =
      trace (T ^ (2 * (2 * t))) / trace (T ^ (2 * t)) ^ 2 := by
  rw [← pow_mul, ← pow_mul, show t * 4 = 2 * (2 * t) by ring, show t * 2 = 2 * t by ring]

end YangMillsMassGap.E8
