import YangMillsMassGap.E8_Machine

/-!
# One-dimensional doubling lemma for summable spectra on an arbitrary index type

`E8.one_dim_doubling` is stated for finite spectra and `M1.one_dim_infinite` for spectra indexed
by `ℕ` in decreasing order. Here the index type is arbitrary and the only order information is a
distinguished largest entry `x j0 > 0`; no enumeration of the spectrum is needed. This is the form
produced by a Hilbert basis of eigenvectors of a compact positive operator.

* `one_dim_doubling_tsum`: `d(2) ≤ 0.581 d(1)²` when `d(1) ≤ 0.07`, with
  `d(1) = 2 log Σ' x − log Σ' x²` and `d(2) = 2 log Σ' x² − log Σ' x⁴`.
* `one_dim_sub_tsum`: `log Σ' x² ≤ 2 log Σ' x`.
* `spectral_doubling_tsum`, `spectral_sub_tsum`: the same for `x = λᵗ`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.STsum

open YangMillsMassGap.E8

variable {ι : Type*}

theorem summable_pow_of_max {x : ι → ℝ} (hx : ∀ j, 0 ≤ x j) {m : ℝ} (hmax : ∀ j, x j ≤ m)
    (hs : Summable x) (k : ℕ) : Summable (fun j => x j ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun j => pow_nonneg (hx j) _) (fun j => ?_) (hs.mul_left (m ^ k))
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hx j) (hmax j) k) (hx j)

/-- **One-dimensional doubling lemma** for a summable nonnegative family with a largest entry. -/
theorem one_dim_doubling_tsum (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) (j0 : ι)
    (hmax : ∀ j, x j ≤ x j0) (hpos : 0 < x j0) (hs : Summable x)
    (hd : 2 * Real.log (∑' j, x j) - Real.log (∑' j, x j ^ 2) ≤ 0.07) :
    2 * Real.log (∑' j, x j ^ 2) - Real.log (∑' j, x j ^ 4) ≤
      0.581 * (2 * Real.log (∑' j, x j) - Real.log (∑' j, x j ^ 2)) ^ 2 := by
  classical
  have hs2 : Summable (fun j => x j ^ 2) := summable_pow_of_max hx hmax hs 1
  have hs4 : Summable (fun j => x j ^ 4) := summable_pow_of_max hx hmax hs 3
  have hm1 : x j0 ≤ ∑' j, x j := hs.le_tsum j0 (fun j _ => hx j)
  have hm2 : x j0 ^ 2 ≤ ∑' j, x j ^ 2 := hs2.le_tsum j0 (fun j _ => sq_nonneg _)
  have hm4 : x j0 ^ 4 ≤ ∑' j, x j ^ 4 := hs4.le_tsum j0 (fun j _ => by positivity)
  have hS1p : 0 < ∑' j, x j := lt_of_lt_of_le hpos hm1
  have hS2p : 0 < ∑' j, x j ^ 2 := lt_of_lt_of_le (pow_pos hpos 2) hm2
  have hmpos2 : 0 < x j0 ^ 2 := pow_pos hpos 2
  -- S2 ≤ m S1
  have hS2m : ∑' j, x j ^ 2 ≤ x j0 * ∑' j, x j := by
    rw [← tsum_mul_left]
    exact hs2.tsum_le_tsum (fun j => by nlinarith [hx j, hmax j]) (hs.mul_left _)
  -- the excited part `y`
  set y : ι → ℝ := fun j => if j = j0 then 0 else x j with hy
  have hy0 : ∀ j, 0 ≤ y j := fun j => by simp only [hy]; split_ifs <;> simp [hx j]
  have hyx : ∀ j, y j ≤ x j := fun j => by simp only [hy]; split_ifs <;> simp [hx j]
  have hys : Summable y := Summable.of_nonneg_of_le hy0 hyx hs
  have hy2 : (fun j => if j = j0 then 0 else x j ^ 2) = fun j => y j ^ 2 := by
    funext j; simp only [hy]; split_ifs <;> simp
  have hsplit1 : ∑' j, x j = x j0 + ∑' j, y j := hs.tsum_eq_add_tsum_ite j0
  have hsplit2 : ∑' j, x j ^ 2 = x j0 ^ 2 + ∑' j, y j ^ 2 := by
    rw [hs2.tsum_eq_add_tsum_ite j0, hy2]
  have hys2 : Summable (fun j => y j ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _)
      (fun j => pow_le_pow_left₀ (hy0 j) (hyx j) 2) hs2
  set S1 := ∑' j, x j with hS1
  set S2 := ∑' j, x j ^ 2 with hS2
  set S4 := ∑' j, x j ^ 4 with hS4
  set m := x j0 with hm
  set Rs := ∑' j, y j with hRs
  set s2 := ∑' j, y j ^ 2 with hs2def
  have hRs0 : 0 ≤ Rs := tsum_nonneg hy0
  have hs2le : s2 ≤ Rs * Rs := by
    calc s2 ≤ ∑' j, y j * Rs := by
          refine hys2.tsum_le_tsum (fun j => ?_) (hys.mul_right Rs)
          rw [sq]
          exact mul_le_mul_of_nonneg_left (hys.le_tsum j (fun i _ => hy0 i)) (hy0 j)
      _ = Rs * Rs := by rw [tsum_mul_right]
  -- from here on the argument is the finite one
  have h1u : 1 - S2 / S1 ^ 2 ≤ 2 * Real.log S1 - Real.log S2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hS2p (pow_pos hS1p 2))
    rw [Real.log_div hS2p.ne' (pow_pos hS1p 2).ne', Real.log_pow] at h
    push_cast at h
    linarith
  have h1mq : 1 - Rs / S1 = m / S1 := by
    rw [eq_div_iff hS1p.ne', sub_mul, div_mul_cancel₀ _ hS1p.ne', one_mul]
    linarith [hsplit1]
  have hu : S2 / S1 ^ 2 ≤ m / S1 := by
    rw [div_le_div_iff₀ (pow_pos hS1p 2) hS1p]
    nlinarith [mul_le_mul_of_nonneg_right hS2m hS1p.le]
  have hqd : Rs / S1 ≤ 2 * Real.log S1 - Real.log S2 := by linarith [hu, h1mq, h1u]
  have hb : 2 * (Rs / S1) * (m / S1) ≤ 1 - S2 / S1 ^ 2 := by
    have e : 2 * (Rs / S1) * (m / S1) = (2 * Rs * m) / S1 ^ 2 := by ring
    rw [e, le_sub_iff_add_le, ← add_div, div_le_one (pow_pos hS1p 2)]
    have hsq1 : S1 ^ 2 = (m + Rs) ^ 2 := by rw [hsplit1]
    nlinarith [hsq1, hsplit2, hs2le]
  have h2q : 2 * (Rs / S1) * (1 - Rs / S1) ≤ 2 * Real.log S1 - Real.log S2 := by
    rw [h1mq]
    linarith [hb, h1u]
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

/-- Subadditivity `log Σ' x² ≤ 2 log Σ' x`. -/
theorem one_dim_sub_tsum (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) (j0 : ι)
    (hmax : ∀ j, x j ≤ x j0) (hpos : 0 < x j0) (hs : Summable x) :
    Real.log (∑' j, x j ^ 2) ≤ 2 * Real.log (∑' j, x j) := by
  have hs2 : Summable (fun j => x j ^ 2) := summable_pow_of_max hx hmax hs 1
  have hm1 : x j0 ≤ ∑' j, x j := hs.le_tsum j0 (fun j _ => hx j)
  have hm2 : x j0 ^ 2 ≤ ∑' j, x j ^ 2 := hs2.le_tsum j0 (fun j _ => sq_nonneg _)
  have hS1p : 0 < ∑' j, x j := lt_of_lt_of_le hpos hm1
  have hS2m : ∑' j, x j ^ 2 ≤ x j0 * ∑' j, x j := by
    rw [← tsum_mul_left]
    exact hs2.tsum_le_tsum (fun j => by nlinarith [hx j, hmax j]) (hs.mul_left _)
  have h : ∑' j, x j ^ 2 ≤ (∑' j, x j) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hm1 hS1p.le]
  have h' := Real.log_le_log (lt_of_lt_of_le (pow_pos hpos 2) hm2) h
  rw [Real.log_pow] at h'
  push_cast at h'
  linarith

theorem tsum_pow_mul (lam : ι → ℝ) (t k : ℕ) :
    ∑' j, (lam j ^ t) ^ k = ∑' j, lam j ^ (t * k) := by
  congr 1; funext j; rw [pow_mul]

/-- **Spectral form**: for `λ ≥ 0` with a largest entry `λ j0 > 0` and `Σ' λᵗ < ∞`,
`d(2t) ≤ 0.581 d(t)²` when `d(t) ≤ 0.07`, where `d(t) = 2 log Σ' λᵗ − log Σ' λ²ᵗ`. -/
theorem spectral_doubling_tsum (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j) (j0 : ι)
    (hmax : ∀ j, lam j ≤ lam j0) (hpos : 0 < lam j0) (t : ℕ)
    (hs : Summable (fun j => lam j ^ t))
    (hd : 2 * Real.log (∑' j, lam j ^ t) - Real.log (∑' j, lam j ^ (2 * t)) ≤ 0.07) :
    2 * Real.log (∑' j, lam j ^ (2 * t)) - Real.log (∑' j, lam j ^ (2 * (2 * t))) ≤
      0.581 * (2 * Real.log (∑' j, lam j ^ t) - Real.log (∑' j, lam j ^ (2 * t))) ^ 2 := by
  have e2 : ∑' j, lam j ^ (2 * t) = ∑' j, (lam j ^ t) ^ 2 := by
    rw [tsum_pow_mul, mul_comm]
  have e4 : ∑' j, lam j ^ (2 * (2 * t)) = ∑' j, (lam j ^ t) ^ 4 := by
    rw [tsum_pow_mul]; congr 2; funext j; ring_nf
  rw [e2] at hd
  rw [e2, e4]
  exact one_dim_doubling_tsum (fun j => lam j ^ t) (fun j => pow_nonneg (hlam j) t) j0
    (fun j => pow_le_pow_left₀ (hlam j) (hmax j) t) (pow_pos hpos t) hs hd

theorem spectral_sub_tsum (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j) (j0 : ι)
    (hmax : ∀ j, lam j ≤ lam j0) (hpos : 0 < lam j0) (t : ℕ)
    (hs : Summable (fun j => lam j ^ t)) :
    Real.log (∑' j, lam j ^ (2 * t)) ≤ 2 * Real.log (∑' j, lam j ^ t) := by
  have e2 : ∑' j, lam j ^ (2 * t) = ∑' j, (lam j ^ t) ^ 2 := by
    rw [tsum_pow_mul, mul_comm]
  rw [e2]
  exact one_dim_sub_tsum (fun j => lam j ^ t) (fun j => pow_nonneg (hlam j) t) j0
    (fun j => pow_le_pow_left₀ (hlam j) (hmax j) t) (pow_pos hpos t) hs

end YangMillsMassGap.STsum
