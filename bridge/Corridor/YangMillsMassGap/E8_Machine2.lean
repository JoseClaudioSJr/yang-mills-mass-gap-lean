import YangMillsMassGap.E8_Machine

/-!
# E8 machine for boxes with all sides `≥ 2`

Same statements as `E8_Machine`, with the hypotheses `Hyp2 F` required only for boxes whose four
sides are all `≥ 2` (the transfer-operator trace `Z = tr Tᵗ` is available for `t ≥ 2`).
`Hyp.toHyp2` shows the old hypotheses imply the new ones.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.E8

/-! ## 2. The four-direction machine -/

/-- Abstract hypotheses on `F a b c d = log Z(a, b, c, d)`: subadditivity and the
one-dimensional doubling inequality in each of the four directions. -/
structure Hyp2 (F : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  sub0 : ∀ a b c d, 2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → F (2 * a) b c d ≤ 2 * F a b c d
  sub1 : ∀ a b c d, 2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → F a (2 * b) c d ≤ 2 * F a b c d
  sub2 : ∀ a b c d, 2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → F a b (2 * c) d ≤ 2 * F a b c d
  sub3 : ∀ a b c d, 2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → F a b c (2 * d) ≤ 2 * F a b c d
  dbl0 : ∀ t b c d, 2 ≤ t → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 * F t b c d - F (2 * t) b c d ≤ 0.07 →
    2 * F (2 * t) b c d - F (2 * (2 * t)) b c d ≤ 0.581 * (2 * F t b c d - F (2 * t) b c d) ^ 2
  dbl1 : ∀ a t c d, 2 ≤ a → 2 ≤ t → 2 ≤ c → 2 ≤ d → 2 * F a t c d - F a (2 * t) c d ≤ 0.07 →
    2 * F a (2 * t) c d - F a (2 * (2 * t)) c d ≤ 0.581 * (2 * F a t c d - F a (2 * t) c d) ^ 2
  dbl2 : ∀ a b t d, 2 ≤ a → 2 ≤ b → 2 ≤ t → 2 ≤ d → 2 * F a b t d - F a b (2 * t) d ≤ 0.07 →
    2 * F a b (2 * t) d - F a b (2 * (2 * t)) d ≤ 0.581 * (2 * F a b t d - F a b (2 * t) d) ^ 2
  dbl3 : ∀ a b c t, 2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ t → 2 * F a b c t - F a b c (2 * t) ≤ 0.07 →
    2 * F a b c (2 * t) - F a b c (2 * (2 * t)) ≤ 0.581 * (2 * F a b c t - F a b c (2 * t)) ^ 2

/-- The unrestricted hypotheses imply the restricted ones. -/
theorem Hyp.toHyp2 {F : ℕ → ℕ → ℕ → ℕ → ℝ} (h : Hyp F) : Hyp2 F :=
  ⟨fun a b c d _ _ _ _ => h.sub0 a b c d, fun a b c d _ _ _ _ => h.sub1 a b c d,
   fun a b c d _ _ _ _ => h.sub2 a b c d, fun a b c d _ _ _ _ => h.sub3 a b c d,
   fun t b c d _ _ _ _ => h.dbl0 t b c d, fun a t c d _ _ _ _ => h.dbl1 a t c d,
   fun a b t d _ _ _ _ => h.dbl2 a b t d, fun a b c t _ _ _ _ => h.dbl3 a b c t⟩

variable {F : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- **E8 step**: `D(2L) ≤ 78 δ²` if all four rectangular seeds are `≤ δ ≤ 0.008`. -/
theorem E8_step2 (h : Hyp2 F) (L : ℕ) (hL : 2 ≤ L) {δ : ℝ} (hδ : δ ≤ 0.008)
    (h0 : seed0 F L ≤ δ) (h1 : seed1 F L ≤ δ) (h2 : seed2 F L ≤ δ) (h3 : seed3 F L ≤ δ) :
    Ddef F (2 * L) ≤ 78 * δ ^ 2 := by
  unfold seed0 seed1 seed2 seed3 at *
  unfold Ddef
  -- step 1 (direction a): e₁ = seed₀
  have e1n : 0 ≤ 2 * F L (2 * L) (2 * L) (2 * L) - F (2 * L) (2 * L) (2 * L) (2 * L) := by
    linarith [h.sub0 L (2 * L) (2 * L) (2 * L) (by omega) (by omega) (by omega) (by omega)]
  have hδ0 : 0 ≤ δ := le_trans e1n h0
  have hδδ : δ * δ ≤ 0.008 * δ := mul_le_mul_of_nonneg_right hδ hδ0
  have A1 : 2 * F (2 * L) (2 * L) (2 * L) (2 * L) - F (2 * (2 * L)) (2 * L) (2 * L) (2 * L)
      ≤ 0.65 * δ ^ 2 := by
    have := h.dbl0 L (2 * L) (2 * L) (2 * L) (by omega) (by omega) (by omega) (by omega) (by linarith)
    have hs := sq_le_of_le e1n h0
    nlinarith [sq_nonneg δ]
  -- step 2 (direction b)
  have e2n : 0 ≤ 2 * F (2 * (2 * L)) L (2 * L) (2 * L)
      - F (2 * (2 * L)) (2 * L) (2 * L) (2 * L) := by
    linarith [h.sub1 (2 * (2 * L)) L (2 * L) (2 * L) (by omega) (by omega) (by omega) (by omega)]
  have hal2 := h.sub0 (2 * L) L (2 * L) (2 * L) (by omega) (by omega) (by omega) (by omega)
  have e2b : 2 * F (2 * (2 * L)) L (2 * L) (2 * L)
      - F (2 * (2 * L)) (2 * L) (2 * L) (2 * L) ≤ 2.0052 * δ := by
    nlinarith [hal2, h1, A1, hδδ]
  have A2 : 4 * F (2 * L) (2 * L) (2 * L) (2 * L) - F (2 * (2 * L)) (2 * (2 * L)) (2 * L) (2 * L)
      ≤ 3.9 * δ ^ 2 := by
    have := h.dbl1 (2 * (2 * L)) L (2 * L) (2 * L) (by omega) (by omega) (by omega) (by omega) (by linarith)
    have hs := sq_le_of_le e2n e2b
    nlinarith [sq_nonneg δ]
  -- step 3 (direction c)
  have e3n : 0 ≤ 2 * F (2 * (2 * L)) (2 * (2 * L)) L (2 * L)
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * L) (2 * L) := by
    linarith [h.sub2 (2 * (2 * L)) (2 * (2 * L)) L (2 * L) (by omega) (by omega) (by omega) (by omega)]
  have hal3a := h.sub0 (2 * L) (2 * (2 * L)) L (2 * L) (by omega) (by omega) (by omega) (by omega)
  have hal3b := h.sub1 (2 * L) (2 * L) L (2 * L) (by omega) (by omega) (by omega) (by omega)
  have e3b : 2 * F (2 * (2 * L)) (2 * (2 * L)) L (2 * L)
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * L) (2 * L) ≤ 4.0312 * δ := by
    nlinarith [hal3a, hal3b, h2, A2, hδδ]
  have A3 : 8 * F (2 * L) (2 * L) (2 * L) (2 * L)
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) (2 * L) ≤ 18.2 * δ ^ 2 := by
    have := h.dbl2 (2 * (2 * L)) (2 * (2 * L)) L (2 * L) (by omega) (by omega) (by omega) (by omega) (by linarith)
    have hs := sq_le_of_le e3n e3b
    nlinarith [sq_nonneg δ]
  -- step 4 (direction d)
  have e4n : 0 ≤ 2 * F (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) L
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) (2 * L) := by
    linarith [h.sub3 (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) L (by omega) (by omega) (by omega) (by omega)]
  have hal4a := h.sub0 (2 * L) (2 * (2 * L)) (2 * (2 * L)) L (by omega) (by omega) (by omega) (by omega)
  have hal4b := h.sub1 (2 * L) (2 * L) (2 * (2 * L)) L (by omega) (by omega) (by omega) (by omega)
  have hal4c := h.sub2 (2 * L) (2 * L) (2 * L) L (by omega) (by omega) (by omega) (by omega)
  have e4b : 2 * F (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) L
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) (2 * L) ≤ 8.1456 * δ := by
    nlinarith [hal4a, hal4b, hal4c, h3, A3, hδδ]
  have A4 : 16 * F (2 * L) (2 * L) (2 * L) (2 * L)
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) ≤ 78 * δ ^ 2 := by
    have := h.dbl3 (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) L (by omega) (by omega) (by omega) (by omega) (by linarith)
    have hs := sq_le_of_le e4n e4b
    nlinarith [sq_nonneg δ]
  exact A4

/-- The rectangular seeds are bounded by the simultaneous defect. -/
theorem seed_le_D2 (h : Hyp2 F) (L : ℕ) (hL : 2 ≤ L) :
    seed0 F L ≤ Ddef F L ∧ seed1 F L ≤ Ddef F L ∧ seed2 F L ≤ Ddef F L ∧
      seed3 F L ≤ Ddef F L := by
  unfold seed0 seed1 seed2 seed3 Ddef
  have a1 := h.sub1 L L (2 * L) (2 * L) (by omega) (by omega) (by omega) (by omega)
  have a2 := h.sub2 L L L (2 * L) (by omega) (by omega) (by omega) (by omega)
  have a3 := h.sub3 L L L L (by omega) (by omega) (by omega) (by omega)
  have b1 := h.sub0 L L (2 * L) (2 * L) (by omega) (by omega) (by omega) (by omega)
  have c1 := h.sub0 L (2 * L) L (2 * L) (by omega) (by omega) (by omega) (by omega)
  have c2 := h.sub1 L L L (2 * L) (by omega) (by omega) (by omega) (by omega)
  have d1 := h.sub0 L (2 * L) (2 * L) L (by omega) (by omega) (by omega) (by omega)
  have d2 := h.sub1 L L (2 * L) L (by omega) (by omega) (by omega) (by omega)
  have d3 := h.sub2 L L L L (by omega) (by omega) (by omega) (by omega)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem D_nonneg2 (h : Hyp2 F) (L : ℕ) (hL : 2 ≤ L) : 0 ≤ Ddef F L := by
  have hs := (seed_le_D2 h L hL).1
  have : 0 ≤ seed0 F L := by unfold seed0; linarith [h.sub0 L (2 * L) (2 * L) (2 * L) (by omega) (by omega) (by omega) (by omega)]
  linarith

/-- **E8 recurrence**: `D(2L) ≤ 78 D(L)²` whenever `D(L) ≤ 0.008`. -/
theorem E8_D_step2 (h : Hyp2 F) (L : ℕ) (hL : 2 ≤ L) (hD : Ddef F L ≤ 0.008) :
    Ddef F (2 * L) ≤ 78 * Ddef F L ^ 2 := by
  obtain ⟨s0, s1, s2, s3⟩ := seed_le_D2 h L hL
  exact E8_step2 h L hL hD s0 s1 s2 s3

/-- **Iteration**: `78 D(2ⁿL) ≤ (78 D(L))^(2ⁿ)` when `D(L) ≤ 0.008`. -/
theorem E8_iterate2 (h : Hyp2 F) (L : ℕ) (hL : 2 ≤ L) (hD : Ddef F L ≤ 0.008) (n : ℕ) :
    78 * Ddef F (2 ^ n * L) ≤ (78 * Ddef F L) ^ (2 ^ n) := by
  have hD0 := D_nonneg2 h L hL
  have hx0 : 0 ≤ 78 * Ddef F L := by linarith
  have hx1 : 78 * Ddef F L ≤ 1 := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (78 * Ddef F L) ^ (2 ^ n) ≤ 78 * Ddef F L :=
      pow_le_of_le_one hx0 hx1 (pow_ne_zero n two_ne_zero)
    have hDn : Ddef F (2 ^ n * L) ≤ 0.008 := by linarith
    have hnL : 2 ≤ 2 ^ n * L := le_trans hL (Nat.le_mul_of_pos_left L (by positivity))
    have hDn0 := D_nonneg2 h (2 ^ n * L) hnL
    have hstep := E8_D_step2 h (2 ^ n * L) hnL hDn
    have e : 2 ^ (n + 1) * L = 2 * (2 ^ n * L) := by ring
    rw [e]
    have hsq := sq_le_of_le (by linarith : 0 ≤ 78 * Ddef F (2 ^ n * L)) ih
    calc 78 * Ddef F (2 * (2 ^ n * L)) ≤ (78 * Ddef F (2 ^ n * L)) ^ 2 := by nlinarith
      _ ≤ ((78 * Ddef F L) ^ (2 ^ n)) ^ 2 := hsq
      _ = (78 * Ddef F L) ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ]



end YangMillsMassGap.E8
