import YangMillsMassGap.E8_Machine2
import YangMillsMassGap.SpectralTsum

/-!
# Lema R′ (Redução Mestre v1.1, §I.3) — rectangular seed without loss of scale

Spectral core of Lemma R′. Let `r j = λⱼ/λ₀ ∈ [0, 1]` (`j ≥ 1`) be the excited ratios of a positive
transfer operator, possibly with infinitely many eigenvalues, and `X t = Σ' j, r j ^ t`.

* `excited_le_two_defect`: if `0 ≤ X_{2b} ≤ X_b` and `d = 2 log(1+X_b) − log(1+X_{2b}) ≤ 1`,
  then `X_b ≤ 2d` (step 3 of the proof).
* `rprime_core`: if `X_b ≤ (1/39) q^(2^k)` with `b = 2^k b₀`, then `r j ^ b₀ ≤ q` for every `j`,
  and `X t ≤ (1/39) q^(t/b₀)` for every `t ≥ b` (steps 4–5).
* `rprime_core_exp`: the same with `q = e^{−μ}`, i.e. `X t ≤ (1/39) e^{−μ t/b₀}`.
* `defect_le_D`: the slab defect `d_n(b) = 2F(b,n,n,n) − F(2b,n,n,n)` is at most the cubic
  defect `D(b)` when `2 ≤ b ≤ n < 2b`, assuming the free energy per site is non-increasing in
  each side `≥ 2` (`MonoSite`).
* `lema_R_prime`: the assembled statement, from the E8 machine on boxes with sides `≥ 2`
  (`Hyp2 F`), the rectangular seed at `b₀ ≥ 2`, `MonoSite F`, and the spectral representation
  `F(t,n,n,n) = t log λ₀ + log(1 + X t)` for `t ≥ 2`.

* `log_lp_antitone`, `monoSite_of_spectral`: `MonoSite F` follows from a positive trace
  representation in each direction (`SpectralRep F`), by monotonicity of `ℓ^t` norms;
  `lema_R_prime_spectral` is Lemma R′ with `MonoSite` discharged this way.
* `hyp_of_ordSpectral`, `lema_R_prime_transfer`: with an ordered transfer spectrum in each
  direction (`OrdSpectralRep F`, traces `tr Tᵗ` only for `t ≥ 2`), the E8 hypotheses `Hyp2 F`
  hold, and Lemma R′ follows from the transfer structure, the rectangular seed and the torus
  spectrum.

All side lengths and trace powers are `≥ 2`: the trace of `T` itself is never used.

No mass gap is assumed: the seed is a hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.RPrime

open YangMillsMassGap.E8

/-- Excited weight `X t = Σ' j, r j ^ t`. -/
def X {ι : Type*} (r : ι → ℝ) (t : ℕ) : ℝ := ∑' j, r j ^ t

/-! ## 1. From the slab defect to the excited weight -/

/-- Step 3: if `0 ≤ y ≤ x` and `d = 2 log(1+x) − log(1+y) ≤ 1`, then `x ≤ 2d`. -/
theorem excited_le_two_defect {x y d : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (hd : d = 2 * Real.log (1 + x) - Real.log (1 + y)) (hd1 : d ≤ 1) : x ≤ 2 * d := by
  have hx : 0 ≤ x := hy.trans hyx
  have hlog : Real.log (1 + y) ≤ Real.log (1 + x) :=
    Real.log_le_log (by linarith) (by linarith)
  have hge : Real.log (1 + x) ≤ d := by rw [hd]; linarith
  have h0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have hd0 : 0 ≤ d := h0.trans hge
  have h1 : 1 + x ≤ Real.exp d := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < 1 + x)]
    exact Real.exp_le_exp.mpr hge
  have h2 := Real.abs_exp_sub_one_le (x := d) (by rw [abs_of_nonneg hd0]; exact hd1)
  rw [abs_of_nonneg hd0] at h2
  have h3 : Real.exp d - 1 ≤ 2 * d := (le_abs_self _).trans h2
  linarith

/-! ## 2. Spectral core (steps 4–5) -/

/-- **Spectral core of Lemma R′.** If `X_b ≤ (1/39) q^(2^k)` with `b = 2^k b₀`, then every excited
ratio satisfies `r j ^ b₀ ≤ q`, and `X t ≤ (1/39) q^(t/b₀)` for every `t ≥ b`. -/
theorem rprime_core {ι : Type*} {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) {b₀ k : ℕ} (hb₀ : 0 < b₀)
    (hs : ∀ t, 2 ^ k * b₀ ≤ t → Summable (fun j => r j ^ t))
    {q : ℝ} (hq : 0 < q) (hX : X r (2 ^ k * b₀) ≤ (1 / 39) * q ^ (2 ^ k)) :
    (∀ j, r j ^ b₀ ≤ q) ∧
      ∀ t, 2 ^ k * b₀ ≤ t → X r t ≤ (1 / 39) * q ^ ((t : ℝ) / b₀) := by
  set b := 2 ^ k * b₀ with hbdef
  have hsb := hs b le_rfl
  have hterm : ∀ j, r j ^ b ≤ X r b := fun j =>
    hsb.le_tsum j (fun i _ => pow_nonneg (hr i) _)
  have hqk : 0 ≤ q ^ (2 ^ k) := pow_nonneg hq.le _
  have hi : ∀ j, r j ^ b₀ ≤ q := by
    intro j
    have h1 : (r j ^ b₀) ^ (2 ^ k) ≤ q ^ (2 ^ k) := by
      have e : (r j ^ b₀) ^ (2 ^ k) = r j ^ b := by rw [← pow_mul, mul_comm]
      rw [e]
      linarith [hterm j]
    exact (pow_le_pow_iff_left₀ (pow_nonneg (hr j) _) hq.le (pow_ne_zero _ two_ne_zero)).1 h1
  have hrq : ∀ j, r j ≤ q ^ ((b₀ : ℝ)⁻¹) := by
    intro j
    have := Real.rpow_le_rpow (pow_nonneg (hr j) b₀) (hi j) (by positivity : (0 : ℝ) ≤ (b₀ : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (hr j) hb₀.ne'] at this
  refine ⟨hi, fun t ht => ?_⟩
  set c := (q ^ ((b₀ : ℝ)⁻¹)) ^ (t - b) with hc
  have hc0 : 0 ≤ c := pow_nonneg (Real.rpow_nonneg hq.le _) _
  have hle : ∀ j, r j ^ t ≤ c * r j ^ b := by
    intro j
    have e : r j ^ t = r j ^ (t - b) * r j ^ b := by rw [← pow_add, Nat.sub_add_cancel ht]
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr j) (hrq j) _) (pow_nonneg (hr j) _)
  have hsum : X r t ≤ c * X r b := by
    unfold X
    rw [← tsum_mul_left]
    exact (hs t ht).tsum_le_tsum hle (hsb.mul_left c)
  have hcq : c * q ^ (2 ^ k) = q ^ ((t : ℝ) / b₀) := by
    have e1 : c = q ^ ((b₀ : ℝ)⁻¹ * ((t - b : ℕ) : ℝ)) := by
      rw [hc, Real.rpow_mul hq.le, Real.rpow_natCast]
    have e2 : q ^ (2 ^ k) = q ^ (((2 ^ k : ℕ) : ℝ)) := (Real.rpow_natCast q _).symm
    rw [e1, e2, ← Real.rpow_add hq]
    congr 1
    have hb0 : (b₀ : ℝ) ≠ 0 := by exact_mod_cast hb₀.ne'
    rw [Nat.cast_sub ht, hbdef]
    push_cast
    field_simp
    ring
  calc X r t ≤ c * X r b := hsum
    _ ≤ c * ((1 / 39) * q ^ (2 ^ k)) := mul_le_mul_of_nonneg_left hX hc0
    _ = (1 / 39) * (c * q ^ (2 ^ k)) := by ring
    _ = (1 / 39) * q ^ ((t : ℝ) / b₀) := by rw [hcq]

/-- `q^x = e^{−μ x}` with `μ = −log q`. -/
theorem rpow_eq_exp_neg {q : ℝ} (hq : 0 < q) (x : ℝ) :
    q ^ x = Real.exp (-(-Real.log q) * x) := by
  rw [Real.rpow_def_of_pos hq]
  ring_nf

/-- Exponential form of the thermal bound: `X t ≤ (1/39) e^{−μ t/b₀}` with `μ = −log q`. -/
theorem rprime_core_exp {ι : Type*} {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) {b₀ k : ℕ} (hb₀ : 0 < b₀)
    (hs : ∀ t, 2 ^ k * b₀ ≤ t → Summable (fun j => r j ^ t))
    {q : ℝ} (hq : 0 < q) (hX : X r (2 ^ k * b₀) ≤ (1 / 39) * q ^ (2 ^ k)) :
    (∀ j, r j ^ b₀ ≤ q) ∧
      ∀ t, 2 ^ k * b₀ ≤ t →
        X r t ≤ (1 / 39) * Real.exp (-(-Real.log q) * t / b₀) := by
  obtain ⟨h1, h2⟩ := rprime_core hr hb₀ hs hq hX
  refine ⟨h1, fun t ht => ?_⟩
  have := h2 t ht
  rw [rpow_eq_exp_neg hq] at this
  convert this using 3
  ring

/-! ## 3. Slab defect versus cubic defect -/

variable {F : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- Free energy per site `f(a,b,c,d) = F(a,b,c,d)/(abcd)`. -/
def fsite (F : ℕ → ℕ → ℕ → ℕ → ℝ) (a b c d : ℕ) : ℝ := F a b c d / ((a : ℝ) * b * c * d)

/-- The free energy per site is non-increasing in each side (for sides `≥ 2`). For a trace
`Z = Σ λⱼᵗ` of a positive operator in each direction this is the monotonicity of `ℓ^t` norms. -/
structure MonoSite (F : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  m0 : ∀ a a' b c d, 2 ≤ a → a ≤ a' → 2 ≤ b → 2 ≤ c → 2 ≤ d → fsite F a' b c d ≤ fsite F a b c d
  m1 : ∀ a b b' c d, 2 ≤ a → 2 ≤ b → b ≤ b' → 2 ≤ c → 2 ≤ d → fsite F a b' c d ≤ fsite F a b c d
  m2 : ∀ a b c c' d, 2 ≤ a → 2 ≤ b → 2 ≤ c → c ≤ c' → 2 ≤ d → fsite F a b c' d ≤ fsite F a b c d
  m3 : ∀ a b c d d', 2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → d ≤ d' → fsite F a b c d' ≤ fsite F a b c d

theorem F_eq_fsite (F : ℕ → ℕ → ℕ → ℕ → ℝ) {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : F a b c d = fsite F a b c d * ((a : ℝ) * b * c * d) := by
  unfold fsite
  have : ((a : ℝ) * b * c * d) ≠ 0 := by positivity
  field_simp

/-- **Slab defect ≤ cubic defect**: for `b ≤ n < 2b`,
`d_n(b) = 2F(b,n,n,n) − F(2b,n,n,n) ≤ (n³/(8b³)) D(b) ≤ D(b)`. -/
theorem defect_le_D (hm : MonoSite F) {b n : ℕ} (hb2 : 2 ≤ b) (hbn : b ≤ n) (hn : n < 2 * b)
    (hD : 0 ≤ Ddef F b) : 2 * F b n n n - F (2 * b) n n n ≤ Ddef F b := by
  have hb : 0 < b := by omega
  have hn2 : 2 ≤ n := hb2.trans hbn
  have hn0 : 0 < n := by omega
  have h2b2 : 2 ≤ 2 * b := by omega
  have h2b : 0 < 2 * b := by omega
  have h2bn : n ≤ 2 * b := hn.le
  -- f(b,n,n,n) ≤ f(b,b,b,b)
  have hA : fsite F b n n n ≤ fsite F b b b b :=
    (hm.m1 b b n n n hb2 hb2 hbn hn2 hn2).trans <|
      (hm.m2 b b b n n hb2 hb2 hb2 hbn hn2).trans (hm.m3 b b b b n hb2 hb2 hb2 hb2 hbn)
  -- f(2b,2b,2b,2b) ≤ f(2b,n,n,n)
  have hB : fsite F (2 * b) (2 * b) (2 * b) (2 * b) ≤ fsite F (2 * b) n n n :=
    (hm.m3 (2 * b) (2 * b) (2 * b) n (2 * b) h2b2 h2b2 h2b2 hn2 h2bn).trans <|
      (hm.m2 (2 * b) (2 * b) n (2 * b) n h2b2 h2b2 hn2 h2bn hn2).trans
        (hm.m1 (2 * b) n (2 * b) n n h2b2 hn2 h2bn hn2 hn2)
  set A := fsite F b n n n
  set B := fsite F (2 * b) n n n
  set P := fsite F b b b b
  set Q := fsite F (2 * b) (2 * b) (2 * b) (2 * b)
  have e1 : F b n n n = A * ((b : ℝ) * n * n * n) := F_eq_fsite F hb hn0 hn0 hn0
  have e2 : F (2 * b) n n n = B * (((2 * b : ℕ) : ℝ) * n * n * n) := F_eq_fsite F h2b hn0 hn0 hn0
  have e3 : F b b b b = P * ((b : ℝ) * b * b * b) := F_eq_fsite F hb hb hb hb
  have e4 : F (2 * b) (2 * b) (2 * b) (2 * b) =
      Q * (((2 * b : ℕ) : ℝ) * (2 * b : ℕ) * (2 * b : ℕ) * (2 * b : ℕ)) :=
    F_eq_fsite F h2b h2b h2b h2b
  unfold Ddef at hD ⊢
  rw [e3, e4] at hD
  rw [e1, e2, e3, e4]
  push_cast at hD ⊢
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnb : (n : ℝ) ≤ 2 * b := by exact_mod_cast h2bn
  have hbn' : (b : ℝ) ≤ n := by exact_mod_cast hbn
  -- `E = P − Q ≥ 0`
  have hb4 : (0 : ℝ) < (b : ℝ) ^ 4 := by positivity
  have hDE : 16 * P * ((b : ℝ) * b * b * b) - Q * (2 * b * (2 * b) * (2 * b) * (2 * b)) =
      16 * (b : ℝ) ^ 4 * (P - Q) := by ring
  have hE : 0 ≤ P - Q := by
    by_contra hneg
    push Not at hneg
    have : 16 * (b : ℝ) ^ 4 * (P - Q) < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    nlinarith
  have hn3 : (n : ℝ) ^ 3 ≤ 8 * (b : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ hnR.le hnb 3
    nlinarith
  have hAB : A - B ≤ P - Q := by linarith
  have key : 2 * (b : ℝ) * n ^ 3 * (A - B) ≤ 2 * (b : ℝ) * n ^ 3 * (P - Q) :=
    mul_le_mul_of_nonneg_left hAB (by positivity)
  have key2 : 2 * (b : ℝ) * n ^ 3 * (P - Q) ≤ 16 * (b : ℝ) ^ 4 * (P - Q) := by
    have : 2 * (b : ℝ) * n ^ 3 ≤ 16 * (b : ℝ) ^ 4 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hE
  nlinarith

/-! ## 4. Assembled Lemma R′ -/

/-- Dyadic bracket: for `0 < c ≤ n` there is `m` with `2^m c ≤ n < 2^(m+1) c`. -/
theorem dyadic_bracket {c n : ℕ} (hc : 0 < c) (hcn : c ≤ n) :
    ∃ m : ℕ, 2 ^ m * c ≤ n ∧ n < 2 ^ (m + 1) * c := by
  have hq : n / c ≠ 0 := by
    have : 1 ≤ n / c := (Nat.le_div_iff_mul_le hc).2 (by omega)
    omega
  refine ⟨Nat.log 2 (n / c), ?_, ?_⟩
  · exact (Nat.le_div_iff_mul_le hc).1 (Nat.pow_log_le_self 2 hq)
  · exact (Nat.div_lt_iff_lt_mul hc).1 (Nat.lt_pow_succ_log_self (by norm_num) _)

theorem X_nonneg {ι : Type*} {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) (t : ℕ) : 0 ≤ X r t :=
  tsum_nonneg fun j => pow_nonneg (hr j) t

/-- `X (2t) ≤ X t` when all ratios lie in `[0, 1]`. -/
theorem X_double_le {ι : Type*} {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1) {t : ℕ}
    (hs1 : Summable (fun j => r j ^ t)) (hs2 : Summable (fun j => r j ^ (2 * t))) :
    X r (2 * t) ≤ X r t :=
  hs2.tsum_le_tsum (fun j => pow_le_pow_of_le_one (hr j) (hr1 j) (by omega)) hs1

/-- **Lemma R′ (Redução Mestre v1.1, §I.3).** Assume the E8 hypotheses `Hyp2 F` (boxes with all
sides `≥ 2`), monotonicity of the free energy per site, a rectangular seed `δᵢ(b₀) ≤ δ` with
`b₀ ≥ 2` and `0 < δ ≤ 0.008`, and, on the spatial torus of side `n ≥ 2 b₀`, the spectral representation
`F(t,n,n,n) = t log λ₀ + log(1 + X t)` for `t ≥ 2` with excited ratios `r j ∈ [0, 1]`. Then
`r j ^ b₀ ≤ 78 δ` for every `j`, and there is `k ≥ 1` with `b = 2^k b₀ ≤ n < 2b` such that
`X t ≤ (1/39) e^{−μ t/b₀}` for every `t ≥ b`, where `μ = −log(78 δ)`. -/
theorem lema_R_prime (h : Hyp2 F) (hm : MonoSite F) {b₀ n : ℕ} (hb₀ : 2 ≤ b₀) (hn : 2 * b₀ ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.008)
    (h0 : seed0 F b₀ ≤ δ) (h1 : seed1 F b₀ ≤ δ) (h2 : seed2 F b₀ ≤ δ) (h3 : seed3 F b₀ ≤ δ)
    {ι : Type*} {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1)
    (hs : ∀ t, 2 ≤ t → Summable (fun j => r j ^ t)) {lam0 : ℝ}
    (hspec : ∀ t, 2 ≤ t → F t n n n = t * Real.log lam0 + Real.log (1 + X r t)) :
    (∀ j, r j ^ b₀ ≤ 78 * δ) ∧
      ∃ k : ℕ, 1 ≤ k ∧ 2 ^ k * b₀ ≤ n ∧ n < 2 * (2 ^ k * b₀) ∧
        ∀ t, 2 ^ k * b₀ ≤ t →
          X r t ≤ (1 / 39) * Real.exp (-(-Real.log (78 * δ)) * t / b₀) := by
  -- step 1: E8 step and iteration from `2 b₀`
  have hstep := E8_step2 h b₀ hb₀ hδ h0 h1 h2 h3
  have hq0 : 0 < 78 * δ := by positivity
  have h2D : Ddef F (2 * b₀) ≤ 0.008 := by nlinarith
  -- step 2: dyadic bracket
  obtain ⟨m, hm1, hm2⟩ := dyadic_bracket (by omega : 0 < 2 * b₀) hn
  set k := m + 1 with hk
  set b := 2 ^ k * b₀ with hb
  have hbm : 2 ^ m * (2 * b₀) = b := by rw [hb, hk, pow_succ]; ring
  have hit := E8_iterate2 h (2 * b₀) (by omega) h2D m
  rw [hbm] at hit
  have hDb : Ddef F b ≤ (78 * δ) ^ (2 ^ k) / 78 := by
    have hD2 := D_nonneg2 h (2 * b₀) (by omega)
    have hbase : 78 * Ddef F (2 * b₀) ≤ (78 * δ) ^ 2 := by nlinarith
    have hpow : (78 * Ddef F (2 * b₀)) ^ (2 ^ m) ≤ ((78 * δ) ^ 2) ^ (2 ^ m) :=
      pow_le_pow_left₀ (by linarith) hbase _
    have e : ((78 * δ) ^ 2) ^ (2 ^ m) = (78 * δ) ^ (2 ^ k) := by
      rw [← pow_mul, hk, pow_succ]; ring_nf
    rw [e] at hpow
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 78)]
    linarith
  have hbpos : 0 < b := by positivity
  have hbn : b ≤ n := by rw [← hbm]; exact hm1
  have hb2 : 2 ≤ b := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [hb]; nlinarith
  have hnb : n < 2 * b := by
    have e : 2 ^ k * (2 * b₀) = 2 * (2 ^ k * b₀) := by ring
    omega
  -- step 3: slab defect, spectral form, and `X_b ≤ 2 d`
  have hDb0 := D_nonneg2 h b hb2
  have hd := defect_le_D hm hb2 hbn hnb hDb0
  have hsb := hs b (by omega)
  have hs2b := hs (2 * b) (by omega)
  have hFb := hspec b (by omega)
  have hF2b := hspec (2 * b) (by omega)
  have hdeq : 2 * F b n n n - F (2 * b) n n n =
      2 * Real.log (1 + X r b) - Real.log (1 + X r (2 * b)) := by
    rw [hFb, hF2b]; push_cast; ring
  have hqk1 : (78 * δ) ^ (2 ^ k) ≤ 1 :=
    pow_le_one₀ hq0.le (by linarith)
  have hd1 : 2 * Real.log (1 + X r b) - Real.log (1 + X r (2 * b)) ≤ 1 := by
    rw [← hdeq]
    have : (78 * δ) ^ (2 ^ k) / 78 ≤ 1 := by
      rw [div_le_one (by norm_num)]; linarith
    linarith
  have hXb := excited_le_two_defect (X_nonneg hr (2 * b)) (X_double_le hr hr1 hsb hs2b) rfl hd1
  have hX : X r b ≤ (1 / 39) * (78 * δ) ^ (2 ^ k) := by
    rw [← hdeq] at hXb
    have : (1 / 39) * (78 * δ) ^ (2 ^ k) = 2 * ((78 * δ) ^ (2 ^ k) / 78) := by ring
    rw [this]
    linarith
  -- steps 4–5
  have hsk : ∀ t, 2 ^ k * b₀ ≤ t → Summable (fun j => r j ^ t) := fun t ht =>
    hs t (hb2.trans ht)
  obtain ⟨hi, hii⟩ := rprime_core_exp hr (by omega) hsk hq0 hX
  exact ⟨hi, k, by omega, hbn, hnb, hii⟩

/-! ## 5. `MonoSite` from the spectral representation (`ℓ^t` norms) -/

/-- Monotonicity of `ℓ^t` norms in log form: for `λ ≥ 0` with a positive entry and
`1 ≤ s ≤ t`, `log(Σ λⱼᵗ)/t ≤ log(Σ λⱼˢ)/s`. -/
theorem log_lp_antitone {ι : Type*} {lam : ι → ℝ} (hl : ∀ j, 0 ≤ lam j) {j0 : ι} (hj0 : 0 < lam j0)
    {s t : ℕ} (hSs : Summable (fun j => lam j ^ s)) (hSt : Summable (fun j => lam j ^ t))
    (hs1 : 1 ≤ s) (hst : s ≤ t) :
    Real.log (∑' j, lam j ^ t) / t ≤ Real.log (∑' j, lam j ^ s) / s := by
  have ht1 : 1 ≤ t := hs1.trans hst
  set S := ∑' j, lam j ^ s with hS
  set T := ∑' j, lam j ^ t with hT
  have hterm : ∀ j, lam j ^ s ≤ S := fun j => hSs.le_tsum j (fun i _ => pow_nonneg (hl i) _)
  have hSpos : 0 < S := lt_of_lt_of_le (pow_pos hj0 s) (hterm j0)
  have hTpos : 0 < T :=
    lt_of_lt_of_le (pow_pos hj0 t) (hSt.le_tsum j0 (fun i _ => pow_nonneg (hl i) _))
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  have htR : (0 : ℝ) < t := by exact_mod_cast ht1
  -- `lam j ≤ S^(1/s)`
  have hle : ∀ j, lam j ≤ S ^ ((s : ℝ)⁻¹) := by
    intro j
    have := Real.rpow_le_rpow (pow_nonneg (hl j) s) (hterm j) (by positivity : (0 : ℝ) ≤ (s : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (hl j) (by omega)] at this
  set c := (S ^ ((s : ℝ)⁻¹)) ^ (t - s) with hc
  have hc0 : 0 ≤ c := pow_nonneg (Real.rpow_nonneg hSpos.le _) _
  have hpt : ∀ j, lam j ^ t ≤ c * lam j ^ s := by
    intro j
    have e : lam j ^ t = lam j ^ (t - s) * lam j ^ s := by rw [← pow_add, Nat.sub_add_cancel hst]
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hl j) (hle j) _) (pow_nonneg (hl j) _)
  have hTle : T ≤ c * S := by
    rw [hT, hS, ← tsum_mul_left]
    exact hSt.tsum_le_tsum hpt (hSs.mul_left c)
  have hcS : c * S = S ^ ((t : ℝ) / s) := by
    have e1 : c = S ^ ((s : ℝ)⁻¹ * ((t - s : ℕ) : ℝ)) := by
      rw [hc, Real.rpow_mul hSpos.le, Real.rpow_natCast]
    rw [e1]
    conv_lhs => rhs; rw [← Real.rpow_one S]
    rw [← Real.rpow_add hSpos]
    congr 1
    rw [Nat.cast_sub hst]
    field_simp
    ring
  have hlog : Real.log T ≤ ((t : ℝ) / s) * Real.log S := by
    rw [← Real.log_rpow hSpos, ← hcS]
    exact Real.log_le_log hTpos hTle
  rw [div_le_div_iff₀ htR hsR]
  have : Real.log T * s ≤ ((t : ℝ) / s) * Real.log S * s := mul_le_mul_of_nonneg_right hlog hsR.le
  have e : ((t : ℝ) / s) * Real.log S * s = Real.log S * t := by field_simp
  linarith

/-- A positive trace representation: `G t = log Σ' j, λⱼᵗ` for `t ≥ 2` (so `Z = tr Tᵗ` is only
needed for Hilbert–Schmidt powers), with `λ ≥ 0` summable in every power `≥ 2` and with a
positive entry. The spectrum may be indexed by any type (e.g. a Hilbert basis of eigenvectors). -/
def TraceRep (G : ℕ → ℝ) : Prop :=
  ∃ (ι : Type) (lam : ι → ℝ), (∀ j, 0 ≤ lam j) ∧ (∃ j, 0 < lam j) ∧
    (∀ t, 2 ≤ t → Summable (fun j => lam j ^ t)) ∧
      ∀ t, 2 ≤ t → G t = Real.log (∑' j, lam j ^ t)

/-- For a trace representation, `G t / t` is non-increasing on `t ≥ 2`. -/
theorem TraceRep.div_antitone {G : ℕ → ℝ} (h : TraceRep G) {s t : ℕ} (hs2 : 2 ≤ s)
    (hst : s ≤ t) : G t / t ≤ G s / s := by
  obtain ⟨ι, lam, hl, ⟨j0, hj0⟩, hsum, hG⟩ := h
  rw [hG t (hs2.trans hst), hG s hs2]
  exact log_lp_antitone hl hj0 (hsum s hs2) (hsum t (hs2.trans hst)) (by omega) hst

/-- Transfer-operator structure in each of the four directions: for any positive values of the
other three sides (`≥ 2`), `F` is a positive trace in the remaining side. -/
structure SpectralRep (F : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  r0 : ∀ b c d, 2 ≤ b → 2 ≤ c → 2 ≤ d → TraceRep (fun t => F t b c d)
  r1 : ∀ a c d, 2 ≤ a → 2 ≤ c → 2 ≤ d → TraceRep (fun t => F a t c d)
  r2 : ∀ a b d, 2 ≤ a → 2 ≤ b → 2 ≤ d → TraceRep (fun t => F a b t d)
  r3 : ∀ a b c, 2 ≤ a → 2 ≤ b → 2 ≤ c → TraceRep (fun t => F a b c t)

/-- Helper: `G t' / (t' p) ≤ G t / (t p)` from `G t'/t' ≤ G t/t` and `p > 0`. -/
theorem div_mul_le_of_div_le {x y u v p : ℝ} (hp : 0 < p) (h : x / u ≤ y / v) :
    x / (u * p) ≤ y / (v * p) := by
  rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
  -- `x / p / u = (x/u)/p`
  have e1 : x / p / u = (x / u) / p := by ring
  have e2 : y / p / v = (y / v) / p := by ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right h hp.le

/-- **`MonoSite` follows from the spectral representation** (monotonicity of `ℓ^t` norms). -/
theorem monoSite_of_spectral (h : SpectralRep F) : MonoSite F := by
  have P : ∀ {x : ℕ}, 2 ≤ x → (0 : ℝ) < x := fun hx => by exact_mod_cast (by omega : 0 < _)
  constructor
  · intro a a' b c d ha haa hb hc hd
    have hm := (h.r0 b c d hb hc hd).div_antitone (s := a) (t := a') ha haa
    have hp : (0 : ℝ) < (b : ℝ) * c * d := by have := P hb; have := P hc; have := P hd; positivity
    unfold fsite
    have := div_mul_le_of_div_le hp hm
    simpa [mul_assoc] using this
  · intro a b b' c d ha hb hbb hc hd
    have hm := (h.r1 a c d ha hc hd).div_antitone (s := b) (t := b') hb hbb
    have hp : (0 : ℝ) < (a : ℝ) * c * d := by have := P ha; have := P hc; have := P hd; positivity
    unfold fsite
    have := div_mul_le_of_div_le hp hm
    have e1 : (a : ℝ) * b' * c * d = b' * (a * c * d) := by ring
    have e2 : (a : ℝ) * b * c * d = b * (a * c * d) := by ring
    simpa [e1, e2] using this
  · intro a b c c' d ha hb hc hcc hd
    have hm := (h.r2 a b d ha hb hd).div_antitone (s := c) (t := c') hc hcc
    have hp : (0 : ℝ) < (a : ℝ) * b * d := by have := P ha; have := P hb; have := P hd; positivity
    unfold fsite
    have := div_mul_le_of_div_le hp hm
    have e1 : (a : ℝ) * b * c' * d = c' * (a * b * d) := by ring
    have e2 : (a : ℝ) * b * c * d = c * (a * b * d) := by ring
    simpa [e1, e2] using this
  · intro a b c d d' ha hb hc hd hdd
    have hm := (h.r3 a b c ha hb hc).div_antitone (s := d) (t := d') hd hdd
    have hp : (0 : ℝ) < (a : ℝ) * b * c := by have := P ha; have := P hb; have := P hc; positivity
    unfold fsite
    have := div_mul_le_of_div_le hp hm
    have e1 : (a : ℝ) * b * c * d' = d' * (a * b * c) := by ring
    have e2 : (a : ℝ) * b * c * d = d * (a * b * c) := by ring
    simpa [e1, e2] using this

/-- **Lemma R′ with `MonoSite` discharged by the spectral representation.** -/
theorem lema_R_prime_spectral (h : Hyp2 F) (hsp : SpectralRep F) {b₀ n : ℕ} (hb₀ : 2 ≤ b₀)
    (hn : 2 * b₀ ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.008)
    (h0 : seed0 F b₀ ≤ δ) (h1 : seed1 F b₀ ≤ δ) (h2 : seed2 F b₀ ≤ δ) (h3 : seed3 F b₀ ≤ δ)
    {ι : Type*} {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1)
    (hs : ∀ t, 2 ≤ t → Summable (fun j => r j ^ t)) {lam0 : ℝ}
    (hspec : ∀ t, 2 ≤ t → F t n n n = t * Real.log lam0 + Real.log (1 + X r t)) :
    (∀ j, r j ^ b₀ ≤ 78 * δ) ∧
      ∃ k : ℕ, 1 ≤ k ∧ 2 ^ k * b₀ ≤ n ∧ n < 2 * (2 ^ k * b₀) ∧
        ∀ t, 2 ^ k * b₀ ≤ t →
          X r t ≤ (1 / 39) * Real.exp (-(-Real.log (78 * δ)) * t / b₀) :=
  lema_R_prime h (monoSite_of_spectral hsp) hb₀ hn hδ0 hδ h0 h1 h2 h3 hr hr1 hs hspec

/-! ## 6. `Hyp2 F` from an ordered transfer spectrum in each direction -/

/-- A positive trace representation with a largest eigenvalue: `G t = log Σ' j, λⱼᵗ` for
`t ≥ 2`, with `λ ≥ 0`, `λ j ≤ λ j0` and `λ j0 > 0`. The spectrum is indexed by an arbitrary type;
no enumeration in decreasing order is required. -/
def OrdTraceRep (G : ℕ → ℝ) : Prop :=
  ∃ (ι : Type) (lam : ι → ℝ) (j0 : ι), (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j ≤ lam j0) ∧ 0 < lam j0 ∧
    (∀ t, 2 ≤ t → Summable (fun j => lam j ^ t)) ∧
      ∀ t, 2 ≤ t → G t = Real.log (∑' j, lam j ^ t)

theorem OrdTraceRep.toTraceRep {G : ℕ → ℝ} (h : OrdTraceRep G) : TraceRep G := by
  obtain ⟨ι, lam, j0, hl, -, h0, hs, hG⟩ := h
  exact ⟨ι, lam, hl, ⟨j0, h0⟩, hs, hG⟩

/-- One-direction E8 inequalities for `t ≥ 2`. -/
theorem OrdTraceRep.sub_dbl {G : ℕ → ℝ} (h : OrdTraceRep G) :
    (∀ t, 2 ≤ t → G (2 * t) ≤ 2 * G t) ∧
    (∀ t, 2 ≤ t → 2 * G t - G (2 * t) ≤ 0.07 →
      2 * G (2 * t) - G (2 * (2 * t)) ≤ 0.581 * (2 * G t - G (2 * t)) ^ 2) := by
  obtain ⟨ι, lam, j0, hl, hmax, h0, hs, hG⟩ := h
  constructor
  · intro t ht
    rw [hG (2 * t) (by omega), hG t ht]
    exact STsum.spectral_sub_tsum lam hl j0 hmax h0 t (hs t ht)
  · intro t ht
    rw [hG (2 * t) (by omega), hG t ht, hG (2 * (2 * t)) (by omega)]
    exact STsum.spectral_doubling_tsum lam hl j0 hmax h0 t (hs t ht)

/-- Ordered transfer structure in each of the four directions (other sides `≥ 2`). -/
structure OrdSpectralRep (F : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  r0 : ∀ b c d, 2 ≤ b → 2 ≤ c → 2 ≤ d → OrdTraceRep (fun t => F t b c d)
  r1 : ∀ a c d, 2 ≤ a → 2 ≤ c → 2 ≤ d → OrdTraceRep (fun t => F a t c d)
  r2 : ∀ a b d, 2 ≤ a → 2 ≤ b → 2 ≤ d → OrdTraceRep (fun t => F a b t d)
  r3 : ∀ a b c, 2 ≤ a → 2 ≤ b → 2 ≤ c → OrdTraceRep (fun t => F a b c t)

theorem OrdSpectralRep.toSpectralRep (h : OrdSpectralRep F) : SpectralRep F :=
  ⟨fun b c d hb hc hd => (h.r0 b c d hb hc hd).toTraceRep,
   fun a c d ha hc hd => (h.r1 a c d ha hc hd).toTraceRep,
   fun a b d ha hb hd => (h.r2 a b d ha hb hd).toTraceRep,
   fun a b c ha hb hc => (h.r3 a b c ha hb hc).toTraceRep⟩

/-- **The E8 hypotheses (sides `≥ 2`) follow from the ordered transfer structure.** No trace of
`T` itself (`t = 1`) and no extension of `F` to degenerate boxes is needed. -/
theorem hyp_of_ordSpectral (h : OrdSpectralRep F) : Hyp2 F where
  sub0 a b c d ha hb hc hd := (h.r0 b c d hb hc hd).sub_dbl.1 a ha
  sub1 a b c d ha hb hc hd := (h.r1 a c d ha hc hd).sub_dbl.1 b hb
  sub2 a b c d ha hb hc hd := (h.r2 a b d ha hb hd).sub_dbl.1 c hc
  sub3 a b c d ha hb hc hd := (h.r3 a b c ha hb hc).sub_dbl.1 d hd
  dbl0 t b c d ht hb hc hd := (h.r0 b c d hb hc hd).sub_dbl.2 t ht
  dbl1 a t c d ha ht hc hd := (h.r1 a c d ha hc hd).sub_dbl.2 t ht
  dbl2 a b t d ha hb ht hd := (h.r2 a b d ha hb hd).sub_dbl.2 t ht
  dbl3 a b c t ha hb hc ht := (h.r3 a b c ha hb hc).sub_dbl.2 t ht

/-- **Lemma R′ from the transfer structure alone.** The E8 hypotheses and `MonoSite` are both
derived from the ordered transfer spectrum in each direction (sides `≥ 2`); the remaining inputs
are the rectangular seed at `b₀ ≥ 2` and the spectral representation on the family torus. -/
theorem lema_R_prime_transfer (hsp : OrdSpectralRep F) {b₀ n : ℕ} (hb₀ : 2 ≤ b₀)
    (hn : 2 * b₀ ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.008)
    (h0 : seed0 F b₀ ≤ δ) (h1 : seed1 F b₀ ≤ δ) (h2 : seed2 F b₀ ≤ δ) (h3 : seed3 F b₀ ≤ δ)
    {ι : Type*} {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1)
    (hs : ∀ t, 2 ≤ t → Summable (fun j => r j ^ t)) {lam0 : ℝ}
    (hspec : ∀ t, 2 ≤ t → F t n n n = t * Real.log lam0 + Real.log (1 + X r t)) :
    (∀ j, r j ^ b₀ ≤ 78 * δ) ∧
      ∃ k : ℕ, 1 ≤ k ∧ 2 ^ k * b₀ ≤ n ∧ n < 2 * (2 ^ k * b₀) ∧
        ∀ t, 2 ^ k * b₀ ≤ t →
          X r t ≤ (1 / 39) * Real.exp (-(-Real.log (78 * δ)) * t / b₀) :=
  lema_R_prime (hyp_of_ordSpectral hsp) (monoSite_of_spectral hsp.toSpectralRep) hb₀ hn hδ0 hδ
    h0 h1 h2 h3 hr hr1 hs hspec

end YangMillsMassGap.RPrime
