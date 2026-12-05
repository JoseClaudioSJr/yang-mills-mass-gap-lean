import Mathlib

/-!
# E8 — abstract four-direction doubling machine

Independent module (it does not touch the E5 recurrence or its constants).

* `core_real`, `one_dim_doubling`, `spectral_doubling`: for a positive transfer operator with
  finite spectrum, `Z(t) = Σ λⱼᵗ`, the logarithmic purity defect `d(t) = 2 log Z(t) − log Z(2t)`
  satisfies `d(2t) ≤ 0.581 · d(t)²` whenever `d(t) ≤ 0.07`; also `d(t) ≥ 0`.
* `Hyp F`: abstract hypotheses on `F = log Z(a, b, c, d)` (partition function of a box with
  side lengths `a, b, c, d`): in each of the four directions, `F(2t) ≤ 2F(t)` and the
  one-dimensional doubling inequality (both follow from `spectral_doubling` when the partition
  function is a trace of a positive transfer operator in that direction).
* `E8_step`: with `D(L) = 16F(L,L,L,L) − F(2L,2L,2L,2L)` and the rectangular seeds
  `δᵢ(L) = 2F(…, L in direction i, 2L elsewhere) − F(2L,2L,2L,2L) ≤ δ ≤ 0.008`,
  `D(2L) ≤ 78 δ²`. The induction constants are `0.65, 3.9, 18.2, 78`.
* `seed_le_D`, `E8_D_step`, `E8_iterate`: `δᵢ(L) ≤ D(L)`, hence `D(2L) ≤ 78 D(L)²` for
  `D(L) ≤ 0.008`, and `78 D(2ⁿL) ≤ (78 D(L))^(2ⁿ)`.

Nothing here assumes a mass gap: the seed is a hypothesis.
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace YangMillsMassGap.E8

/-! ## 1. One-dimensional doubling lemma -/

/-- Real-number core of the one-dimensional lemma. Here `q` is the excited weight. -/
theorem core_real {q d1 d2 : ℝ} (hq0 : 0 ≤ q) (hqd : q ≤ d1) (hd : d1 ≤ 0.07)
    (h2q : 2 * q * (1 - q) ≤ d1) (hd2 : d2 * (1 - q) ^ 2 ≤ 2 * q ^ 2) :
    d2 ≤ 0.581 * d1 ^ 2 := by
  have h1 : q ≤ 0.0377 := by nlinarith [mul_nonneg hq0 (by linarith : (0 : ℝ) ≤ 0.07 - q)]
  have h2 : q ≤ 0.0364 := by nlinarith [mul_nonneg hq0 (by linarith : (0 : ℝ) ≤ 0.0377 - q)]
  have hw : (0.9636 : ℝ) ≤ 1 - q := by linarith
  have hw4 : (0.862 : ℝ) ≤ (1 - q) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.9636) hw 4
    norm_num at h
    linarith
  have h0 : 0 ≤ 2 * q * (1 - q) := by nlinarith
  have hsq : 4 * q ^ 2 * (1 - q) ^ 2 ≤ d1 ^ 2 := by
    have h := pow_le_pow_left₀ h0 h2q 2
    nlinarith [h]
  have hw2 : 0 ≤ (1 - q) ^ 2 := sq_nonneg _
  have h4 : d2 * (1 - q) ^ 4 ≤ d1 ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_right hd2 hw2
    nlinarith [h]
  by_cases hneg : d2 ≤ 0
  · nlinarith [sq_nonneg d1]
  · push_neg at hneg
    have h := mul_le_mul_of_nonneg_left hw4 hneg.le
    nlinarith [sq_nonneg d1]

/-- **One-dimensional doubling lemma** for a finite nonnegative spectrum `x`
(`x = λᵗ`): `d(2t) ≤ 0.581 d(t)²` when `d(t) ≤ 0.07`. -/
theorem one_dim_doubling {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ)
    (hx : ∀ j, 0 ≤ x j) (j0 : ι) (hmax : ∀ j, x j ≤ x j0) (hpos : 0 < x j0)
    (hd : 2 * Real.log (∑ j, x j) - Real.log (∑ j, x j ^ 2) ≤ 0.07) :
    2 * Real.log (∑ j, x j ^ 2) - Real.log (∑ j, x j ^ 4) ≤
      0.581 * (2 * Real.log (∑ j, x j) - Real.log (∑ j, x j ^ 2)) ^ 2 := by
  -- notation
  have hm1 : x j0 ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ j0)
  have hm2 : x j0 ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j0)
  have hm4 : x j0 ^ 4 ≤ ∑ j, x j ^ 4 :=
    Finset.single_le_sum (f := fun j => x j ^ 4) (fun j _ => by positivity) (Finset.mem_univ j0)
  have hS1p : 0 < ∑ j, x j := lt_of_lt_of_le hpos hm1
  have hS2p : 0 < ∑ j, x j ^ 2 := lt_of_lt_of_le (pow_pos hpos 2) hm2
  have hmpos2 : 0 < x j0 ^ 2 := pow_pos hpos 2
  -- S2 ≤ m S1
  have hS2m : ∑ j, x j ^ 2 ≤ x j0 * ∑ j, x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [hx j, hmax j]
  -- splitting off the top eigenvalue
  have hsplit1 : ∑ j, x j = x j0 + ∑ j ∈ Finset.univ.erase j0, x j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
  have hsplit2 : ∑ j, x j ^ 2 = x j0 ^ 2 + ∑ j ∈ Finset.univ.erase j0, x j ^ 2 :=
    (Finset.add_sum_erase _ (fun j => x j ^ 2) (Finset.mem_univ j0)).symm
  set S1 := ∑ j, x j with hS1
  set S2 := ∑ j, x j ^ 2 with hS2
  set S4 := ∑ j, x j ^ 4 with hS4
  set m := x j0 with hm
  set Rs := ∑ j ∈ Finset.univ.erase j0, x j with hRs
  set s2 := ∑ j ∈ Finset.univ.erase j0, x j ^ 2 with hs2def
  have hRs0 : 0 ≤ Rs := Finset.sum_nonneg fun j _ => hx j
  have hs2 : s2 ≤ Rs * Rs := by
    calc s2 = ∑ j ∈ Finset.univ.erase j0, x j * x j := by
          rw [hs2def]
          simp only [sq]
      _ ≤ ∑ j ∈ Finset.univ.erase j0, x j * Rs :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => hx k) hj) (hx j)
      _ = Rs * Rs := by rw [hRs, ← Finset.sum_mul]
  -- d1 controls 1 - S2/S1²
  have h1u : 1 - S2 / S1 ^ 2 ≤ 2 * Real.log S1 - Real.log S2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hS2p (pow_pos hS1p 2))
    rw [Real.log_div hS2p.ne' (pow_pos hS1p 2).ne', Real.log_pow] at h
    push_cast at h
    linarith
  have h1mq : 1 - Rs / S1 = m / S1 := by
    rw [eq_div_iff hS1p.ne', sub_mul, div_mul_cancel₀ _ hS1p.ne', one_mul]
    linarith [hsplit1]
  -- (a) q ≤ d1
  have hu : S2 / S1 ^ 2 ≤ m / S1 := by
    rw [div_le_div_iff₀ (pow_pos hS1p 2) hS1p]
    nlinarith [mul_le_mul_of_nonneg_right hS2m hS1p.le]
  have hqd : Rs / S1 ≤ 2 * Real.log S1 - Real.log S2 := by linarith [hu, h1mq, h1u]
  -- (b) 2q(1-q) ≤ d1
  have hb : 2 * (Rs / S1) * (m / S1) ≤ 1 - S2 / S1 ^ 2 := by
    have e : 2 * (Rs / S1) * (m / S1) = (2 * Rs * m) / S1 ^ 2 := by ring
    rw [e, le_sub_iff_add_le, div_add_div_same, div_le_one (pow_pos hS1p 2)]
    have hsq1 : S1 ^ 2 = (m + Rs) ^ 2 := by rw [hsplit1]
    nlinarith [hsq1, hsplit2, hs2]
  have h2q : 2 * (Rs / S1) * (1 - Rs / S1) ≤ 2 * Real.log S1 - Real.log S2 := by
    rw [h1mq]
    linarith [hb, h1u]
  -- (c) d2 ≤ 2 s2 / m²
  have hlog4 : 4 * Real.log m ≤ Real.log S4 := by
    have h := Real.log_le_log (pow_pos hpos 4) hm4
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hlogS2 : Real.log S2 - 2 * Real.log m ≤ s2 / m ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hS2p hmpos2)
    rw [Real.log_div hS2p.ne' hmpos2.ne', Real.log_pow] at h
    push_cast at h
    have e : S2 / m ^ 2 - 1 = s2 / m ^ 2 := by
      rw [hsplit2, add_div, div_self hmpos2.ne']
      ring
    linarith
  have hd2a : 2 * Real.log S2 - Real.log S4 ≤ 2 * (s2 / m ^ 2) := by linarith
  have hdm : (2 * Real.log S2 - Real.log S4) * m ^ 2 ≤ 2 * (Rs * Rs) := by
    calc (2 * Real.log S2 - Real.log S4) * m ^ 2 ≤ 2 * (s2 / m ^ 2) * m ^ 2 :=
          mul_le_mul_of_nonneg_right hd2a hmpos2.le
      _ = 2 * s2 := by rw [mul_assoc, div_mul_cancel₀ _ hmpos2.ne']
      _ ≤ 2 * (Rs * Rs) := by linarith
  have hd2 : (2 * Real.log S2 - Real.log S4) * (1 - Rs / S1) ^ 2 ≤ 2 * (Rs / S1) ^ 2 := by
    rw [h1mq]
    calc (2 * Real.log S2 - Real.log S4) * (m / S1) ^ 2
        = ((2 * Real.log S2 - Real.log S4) * m ^ 2) / S1 ^ 2 := by ring
      _ ≤ (2 * (Rs * Rs)) / S1 ^ 2 := div_le_div_of_nonneg_right hdm (by positivity)
      _ = 2 * (Rs / S1) ^ 2 := by ring
  exact core_real (div_nonneg hRs0 hS1p.le) hqd hd h2q hd2

/-- Subadditivity `log Z(2t) ≤ 2 log Z(t)`, i.e. `d(t) ≥ 0`. -/
theorem one_dim_sub {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) (j0 : ι)
    (hmax : ∀ j, x j ≤ x j0) (hpos : 0 < x j0) :
    Real.log (∑ j, x j ^ 2) ≤ 2 * Real.log (∑ j, x j) := by
  have hm1 : x j0 ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ j0)
  have hm2 : x j0 ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j0)
  have hS1p : 0 < ∑ j, x j := lt_of_lt_of_le hpos hm1
  have hS2m : ∑ j, x j ^ 2 ≤ x j0 * ∑ j, x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [hx j, hmax j]
  have h : ∑ j, x j ^ 2 ≤ (∑ j, x j) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hm1 hS1p.le]
  have h' := Real.log_le_log (lt_of_lt_of_le (pow_pos hpos 2) hm2) h
  rw [Real.log_pow] at h'
  push_cast at h'
  linarith

/-- Partition function of a finite positive spectrum, `Z(t) = Σ λⱼᵗ`. -/
def Zspec {ι : Type*} [Fintype ι] (lam : ι → ℝ) (t : ℕ) : ℝ := ∑ j, lam j ^ t

/-- **Spectral form**: `d(2t) ≤ 0.581 d(t)²` for `Z(t) = Σ λⱼᵗ`, `λⱼ ≥ 0`, when `d(t) ≤ 0.07`. -/
theorem spectral_doubling {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (j0 : ι) (hmax : ∀ j, lam j ≤ lam j0) (hpos : 0 < lam j0) (t : ℕ)
    (hd : 2 * Real.log (Zspec lam t) - Real.log (Zspec lam (2 * t)) ≤ 0.07) :
    2 * Real.log (Zspec lam (2 * t)) - Real.log (Zspec lam (2 * (2 * t))) ≤
      0.581 * (2 * Real.log (Zspec lam t) - Real.log (Zspec lam (2 * t))) ^ 2 := by
  have e2 : Zspec lam (2 * t) = ∑ j, (lam j ^ t) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [mul_comm, pow_mul]
  have e4 : Zspec lam (2 * (2 * t)) = ∑ j, (lam j ^ t) ^ 4 :=
    Finset.sum_congr rfl fun j _ => by rw [show 2 * (2 * t) = t * 4 by ring, pow_mul]
  have e1 : Zspec lam t = ∑ j, lam j ^ t := rfl
  rw [e1, e2] at hd
  rw [e1, e2, e4]
  exact one_dim_doubling (fun j => lam j ^ t) (fun j => pow_nonneg (hlam j) t) j0
    (fun j => pow_le_pow_left₀ (hlam j) (hmax j) t) (pow_pos hpos t) hd

theorem spectral_sub {ι : Type*} [Fintype ι] (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j) (j0 : ι)
    (hmax : ∀ j, lam j ≤ lam j0) (hpos : 0 < lam j0) (t : ℕ) :
    Real.log (Zspec lam (2 * t)) ≤ 2 * Real.log (Zspec lam t) := by
  have e2 : Zspec lam (2 * t) = ∑ j, (lam j ^ t) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [mul_comm, pow_mul]
  rw [e2]
  exact one_dim_sub (fun j => lam j ^ t) (fun j => pow_nonneg (hlam j) t) j0
    (fun j => pow_le_pow_left₀ (hlam j) (hmax j) t) (pow_pos hpos t)

/-! ## 2. The four-direction machine -/

/-- Abstract hypotheses on `F a b c d = log Z(a, b, c, d)`: subadditivity and the
one-dimensional doubling inequality in each of the four directions. -/
structure Hyp (F : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  sub0 : ∀ a b c d, F (2 * a) b c d ≤ 2 * F a b c d
  sub1 : ∀ a b c d, F a (2 * b) c d ≤ 2 * F a b c d
  sub2 : ∀ a b c d, F a b (2 * c) d ≤ 2 * F a b c d
  sub3 : ∀ a b c d, F a b c (2 * d) ≤ 2 * F a b c d
  dbl0 : ∀ t b c d, 2 * F t b c d - F (2 * t) b c d ≤ 0.07 →
    2 * F (2 * t) b c d - F (2 * (2 * t)) b c d ≤ 0.581 * (2 * F t b c d - F (2 * t) b c d) ^ 2
  dbl1 : ∀ a t c d, 2 * F a t c d - F a (2 * t) c d ≤ 0.07 →
    2 * F a (2 * t) c d - F a (2 * (2 * t)) c d ≤ 0.581 * (2 * F a t c d - F a (2 * t) c d) ^ 2
  dbl2 : ∀ a b t d, 2 * F a b t d - F a b (2 * t) d ≤ 0.07 →
    2 * F a b (2 * t) d - F a b (2 * (2 * t)) d ≤ 0.581 * (2 * F a b t d - F a b (2 * t) d) ^ 2
  dbl3 : ∀ a b c t, 2 * F a b c t - F a b c (2 * t) ≤ 0.07 →
    2 * F a b c (2 * t) - F a b c (2 * (2 * t)) ≤ 0.581 * (2 * F a b c t - F a b c (2 * t)) ^ 2

variable (F : ℕ → ℕ → ℕ → ℕ → ℝ)

/-- Simultaneous doubling defect `D(L) = 16 F(L,L,L,L) − F(2L,2L,2L,2L)`. -/
def Ddef (L : ℕ) : ℝ := 16 * F L L L L - F (2 * L) (2 * L) (2 * L) (2 * L)

/-- Rectangular seeds in the four directions. -/
def seed0 (L : ℕ) : ℝ := 2 * F L (2 * L) (2 * L) (2 * L) - F (2 * L) (2 * L) (2 * L) (2 * L)
def seed1 (L : ℕ) : ℝ := 2 * F (2 * L) L (2 * L) (2 * L) - F (2 * L) (2 * L) (2 * L) (2 * L)
def seed2 (L : ℕ) : ℝ := 2 * F (2 * L) (2 * L) L (2 * L) - F (2 * L) (2 * L) (2 * L) (2 * L)
def seed3 (L : ℕ) : ℝ := 2 * F (2 * L) (2 * L) (2 * L) L - F (2 * L) (2 * L) (2 * L) (2 * L)

variable {F}

theorem sq_le_of_le {e B : ℝ} (h0 : 0 ≤ e) (h : e ≤ B) : e ^ 2 ≤ B ^ 2 :=
  pow_le_pow_left₀ h0 h 2

/-- **E8 step**: `D(2L) ≤ 78 δ²` if all four rectangular seeds are `≤ δ ≤ 0.008`. -/
theorem E8_step (h : Hyp F) (L : ℕ) {δ : ℝ} (hδ : δ ≤ 0.008)
    (h0 : seed0 F L ≤ δ) (h1 : seed1 F L ≤ δ) (h2 : seed2 F L ≤ δ) (h3 : seed3 F L ≤ δ) :
    Ddef F (2 * L) ≤ 78 * δ ^ 2 := by
  unfold seed0 seed1 seed2 seed3 at *
  unfold Ddef
  -- step 1 (direction a): e₁ = seed₀
  have e1n : 0 ≤ 2 * F L (2 * L) (2 * L) (2 * L) - F (2 * L) (2 * L) (2 * L) (2 * L) := by
    linarith [h.sub0 L (2 * L) (2 * L) (2 * L)]
  have hδ0 : 0 ≤ δ := le_trans e1n h0
  have hδδ : δ * δ ≤ 0.008 * δ := mul_le_mul_of_nonneg_right hδ hδ0
  have A1 : 2 * F (2 * L) (2 * L) (2 * L) (2 * L) - F (2 * (2 * L)) (2 * L) (2 * L) (2 * L)
      ≤ 0.65 * δ ^ 2 := by
    have := h.dbl0 L (2 * L) (2 * L) (2 * L) (by linarith)
    have hs := sq_le_of_le e1n h0
    nlinarith [sq_nonneg δ]
  -- step 2 (direction b)
  have e2n : 0 ≤ 2 * F (2 * (2 * L)) L (2 * L) (2 * L)
      - F (2 * (2 * L)) (2 * L) (2 * L) (2 * L) := by
    linarith [h.sub1 (2 * (2 * L)) L (2 * L) (2 * L)]
  have hal2 := h.sub0 (2 * L) L (2 * L) (2 * L)
  have e2b : 2 * F (2 * (2 * L)) L (2 * L) (2 * L)
      - F (2 * (2 * L)) (2 * L) (2 * L) (2 * L) ≤ 2.0052 * δ := by
    nlinarith [hal2, h1, A1, hδδ]
  have A2 : 4 * F (2 * L) (2 * L) (2 * L) (2 * L) - F (2 * (2 * L)) (2 * (2 * L)) (2 * L) (2 * L)
      ≤ 3.9 * δ ^ 2 := by
    have := h.dbl1 (2 * (2 * L)) L (2 * L) (2 * L) (by linarith)
    have hs := sq_le_of_le e2n e2b
    nlinarith [sq_nonneg δ]
  -- step 3 (direction c)
  have e3n : 0 ≤ 2 * F (2 * (2 * L)) (2 * (2 * L)) L (2 * L)
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * L) (2 * L) := by
    linarith [h.sub2 (2 * (2 * L)) (2 * (2 * L)) L (2 * L)]
  have hal3a := h.sub0 (2 * L) (2 * (2 * L)) L (2 * L)
  have hal3b := h.sub1 (2 * L) (2 * L) L (2 * L)
  have e3b : 2 * F (2 * (2 * L)) (2 * (2 * L)) L (2 * L)
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * L) (2 * L) ≤ 4.0312 * δ := by
    nlinarith [hal3a, hal3b, h2, A2, hδδ]
  have A3 : 8 * F (2 * L) (2 * L) (2 * L) (2 * L)
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) (2 * L) ≤ 18.2 * δ ^ 2 := by
    have := h.dbl2 (2 * (2 * L)) (2 * (2 * L)) L (2 * L) (by linarith)
    have hs := sq_le_of_le e3n e3b
    nlinarith [sq_nonneg δ]
  -- step 4 (direction d)
  have e4n : 0 ≤ 2 * F (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) L
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) (2 * L) := by
    linarith [h.sub3 (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) L]
  have hal4a := h.sub0 (2 * L) (2 * (2 * L)) (2 * (2 * L)) L
  have hal4b := h.sub1 (2 * L) (2 * L) (2 * (2 * L)) L
  have hal4c := h.sub2 (2 * L) (2 * L) (2 * L) L
  have e4b : 2 * F (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) L
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) (2 * L) ≤ 8.1456 * δ := by
    nlinarith [hal4a, hal4b, hal4c, h3, A3, hδδ]
  have A4 : 16 * F (2 * L) (2 * L) (2 * L) (2 * L)
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) ≤ 78 * δ ^ 2 := by
    have := h.dbl3 (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) L (by linarith)
    have hs := sq_le_of_le e4n e4b
    nlinarith [sq_nonneg δ]
  exact A4

/-- The rectangular seeds are bounded by the simultaneous defect. -/
theorem seed_le_D (h : Hyp F) (L : ℕ) :
    seed0 F L ≤ Ddef F L ∧ seed1 F L ≤ Ddef F L ∧ seed2 F L ≤ Ddef F L ∧
      seed3 F L ≤ Ddef F L := by
  unfold seed0 seed1 seed2 seed3 Ddef
  have a1 := h.sub1 L L (2 * L) (2 * L)
  have a2 := h.sub2 L L L (2 * L)
  have a3 := h.sub3 L L L L
  have b1 := h.sub0 L L (2 * L) (2 * L)
  have c1 := h.sub0 L (2 * L) L (2 * L)
  have c2 := h.sub1 L L L (2 * L)
  have d1 := h.sub0 L (2 * L) (2 * L) L
  have d2 := h.sub1 L L (2 * L) L
  have d3 := h.sub2 L L L L
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem D_nonneg (h : Hyp F) (L : ℕ) : 0 ≤ Ddef F L := by
  have hs := (seed_le_D h L).1
  have : 0 ≤ seed0 F L := by unfold seed0; linarith [h.sub0 L (2 * L) (2 * L) (2 * L)]
  linarith

/-- **E8 recurrence**: `D(2L) ≤ 78 D(L)²` whenever `D(L) ≤ 0.008`. -/
theorem E8_D_step (h : Hyp F) (L : ℕ) (hD : Ddef F L ≤ 0.008) :
    Ddef F (2 * L) ≤ 78 * Ddef F L ^ 2 := by
  obtain ⟨s0, s1, s2, s3⟩ := seed_le_D h L
  exact E8_step h L hD s0 s1 s2 s3

/-- **Iteration**: `78 D(2ⁿL) ≤ (78 D(L))^(2ⁿ)` when `D(L) ≤ 0.008`. -/
theorem E8_iterate (h : Hyp F) (L : ℕ) (hD : Ddef F L ≤ 0.008) (n : ℕ) :
    78 * Ddef F (2 ^ n * L) ≤ (78 * Ddef F L) ^ (2 ^ n) := by
  have hD0 := D_nonneg h L
  have hx0 : 0 ≤ 78 * Ddef F L := by linarith
  have hx1 : 78 * Ddef F L ≤ 1 := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (78 * Ddef F L) ^ (2 ^ n) ≤ 78 * Ddef F L :=
      pow_le_of_le_one hx0 hx1 (pow_ne_zero n two_ne_zero)
    have hDn : Ddef F (2 ^ n * L) ≤ 0.008 := by linarith
    have hDn0 := D_nonneg h (2 ^ n * L)
    have hstep := E8_D_step h (2 ^ n * L) hDn
    have e : 2 ^ (n + 1) * L = 2 * (2 ^ n * L) := by ring
    rw [e]
    have hsq := sq_le_of_le (by linarith : 0 ≤ 78 * Ddef F (2 ^ n * L)) ih
    calc 78 * Ddef F (2 * (2 ^ n * L)) ≤ (78 * Ddef F (2 ^ n * L)) ^ 2 := by nlinarith
      _ ≤ ((78 * Ddef F L) ^ (2 ^ n)) ^ 2 := hsq
      _ = (78 * Ddef F L) ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ]

end YangMillsMassGap.E8
