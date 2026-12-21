import SylInf
import SylBar
import SylLoss

/-!
# Consequências de uma representação espectral — SYL-ONEBOX

Crédito: SYLforge (one-box.tex, commit 6235f22), seções 2–3. Aqui:
* `tail_le_rho`: a cauda relativa é `≤ r = ρ(P)` (seção 2);
* `Spec.loss`: o lema "loss" lido no espectro (prova nossa via Hölder, ver `SylLoss`);
* `Spec.time_step`: lema "time" de `s` para `s+1` (a partir de `time_inf`);
* `cross`: o cruzamento de dois eixos com a barreira (seção 3–4), sem `φ⁻¹`.
-/

open Real Set Filter

namespace Syl

/-- Representação espectral em uma direção: `f t = Σ μᵢᵗ` para `t ≥ 2`, com topo `μ j0 > 0`. -/
def Spec (f : ℕ → ℝ) : Prop :=
  ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
    ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (f t)

/-- Pureza `P(t) = f(2t)/f(t)²`. -/
noncomputable def Pf (f : ℕ → ℝ) (t : ℕ) : ℝ := f (2 * t) / f t ^ 2

/-- Defeito `a(t) = 2 log f(t) − log f(2t)`. -/
noncomputable def Af (f : ℕ → ℝ) (t : ℕ) : ℝ := 2 * Real.log (f t) - Real.log (f (2 * t))

variable {f : ℕ → ℝ}

lemma Spec.pos (h : Spec f) {t : ℕ} (ht : 2 ≤ t) : 0 < f t := by
  obtain ⟨ι, μ, j0, h0, -, hp, hs⟩ := h
  have := le_hasSum (hs t ht) j0 (fun j _ => pow_nonneg (h0 j) t)
  exact lt_of_lt_of_le (pow_pos hp t) this

/-- `log f(n) ≤ (n/m)·log f(m)` para `2 ≤ m ≤ n`. -/
lemma Spec.log_le (h : Spec f) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    Real.log (f n) ≤ ((n : ℝ) / m) * Real.log (f m) := by
  have hfm := h.pos hm
  have hfn := h.pos (hm.trans hmn)
  obtain ⟨ι, μ, j0, h0, -, -, hs⟩ := h
  set p : ℝ := (n : ℝ) / m with hp
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hp1 : 1 ≤ p := by
    rw [hp, le_div_iff₀ hm0, one_mul]; exact_mod_cast hmn
  set A := f m
  have hy : ∀ i, μ i ^ m ≤ A := fun i =>
    le_hasSum (hs m hm) i (fun j _ => pow_nonneg (h0 j) m)
  have hpow : ∀ i, μ i ^ n = (μ i ^ m) ^ p := by
    intro i
    rw [← Real.rpow_natCast (μ i) m, ← Real.rpow_mul (h0 i), hp,
      mul_div_cancel₀ _ hm0.ne', Real.rpow_natCast]
  have hle : ∀ i, μ i ^ n ≤ μ i ^ m * A ^ (p - 1) := by
    intro i
    rw [hpow i]
    have hy0 : 0 ≤ μ i ^ m := pow_nonneg (h0 i) m
    rw [show p = 1 + (p - 1) by ring, Real.rpow_add' hy0 (by linarith), Real.rpow_one]
    simp only [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0 (hy i) (by linarith)) hy0
  have hsum := hasSum_le hle (hs n (hm.trans hmn)) ((hs m hm).mul_right (A ^ (p - 1)))
  have hAp : A * A ^ (p - 1) = A ^ p := by
    rw [← Real.rpow_one_add' hfm.le (by linarith)]; ring_nf
  rw [hAp] at hsum
  calc Real.log (f n) ≤ Real.log (A ^ p) := Real.log_le_log hfn hsum
    _ = p * Real.log A := Real.log_rpow hfm p

lemma Spec.P_pos (h : Spec f) {t : ℕ} (ht : 2 ≤ t) : 0 < Pf f t :=
  div_pos (h.pos (by omega)) (pow_pos (h.pos ht) 2)

lemma Spec.P_le_one (h : Spec f) {t : ℕ} (ht : 2 ≤ t) : Pf f t ≤ 1 := by
  have h1 := h.log_le ht (by omega : t ≤ 2 * t)
  have hft := h.pos ht
  have hf2 := h.pos (by omega : 2 ≤ 2 * t)
  push_cast at h1
  rw [mul_div_assoc, div_self (by positivity), mul_one] at h1
  have : f (2 * t) ≤ f t ^ 2 := by
    rw [← Real.log_le_log_iff hf2 (by positivity), Real.log_pow]; push_cast; linarith
  unfold Pf
  rw [div_le_one (by positivity)]; exact this

lemma Spec.A_eq (h : Spec f) {t : ℕ} (ht : 2 ≤ t) : Af f t = -Real.log (Pf f t) := by
  unfold Af Pf
  rw [Real.log_div (h.pos (by omega)).ne' (pow_pos (h.pos ht) 2).ne', Real.log_pow]
  push_cast; ring

lemma Spec.A_eq_phi (h : Spec f) {t : ℕ} (ht : 2 ≤ t) (hP : 1 / 2 ≤ Pf f t) :
    Af f t = phi (rho (Pf f t)) := by
  rw [h.A_eq ht, phi_rho hP (h.P_le_one ht)]

/-- Se `a(t) ≤ φ(ρ)` com `ρ ≤ 1/4`, então `P(t) > 1/2` e `ρ(P(t)) ≤ ρ`. -/
lemma Spec.of_A_le (h : Spec f) {t : ℕ} (ht : 2 ≤ t) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 4)
    (hA : Af f t ≤ phi ρ) : 1 / 2 < Pf f t ∧ rho (Pf f t) ≤ ρ := by
  have hPpos := h.P_pos ht
  have hP1 := h.P_le_one ht
  have hlt : phi ρ < Real.log 2 := by
    rw [← phi_one]
    exact phi_strictMonoOn ⟨hρ0, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
  have hhalf : 1 / 2 < Pf f t := by
    have h1 : -Real.log (Pf f t) < Real.log 2 := by rw [← h.A_eq ht]; linarith
    have h2 : Real.log (1 / 2) < Real.log (Pf f t) := by
      rw [one_div, Real.log_inv]; linarith
    exact (Real.log_lt_log_iff (by norm_num) hPpos).1 h2
  refine ⟨hhalf, ?_⟩
  have hr0 := rho_nonneg hP1
  have hr1 := (rho_lt_one hhalf).le
  rw [← phi_le_phi_iff hr0 hr1 hρ0 (by linarith), ← h.A_eq_phi ht hhalf.le]
  exact hA

/-! ## A cauda -/

/-- A cauda relativa `X₁` é `≤ ρ(P)` (SYLforge, seção 2). -/
lemma tail_le_rho {X1 X2 P : ℝ} (h0 : 0 ≤ X2) (hX1 : 0 ≤ X1) (h21 : X2 ≤ X1)
    (h2sq : X2 ≤ X1 ^ 2) (hP : P = (1 + X2) / (1 + X1) ^ 2) (hhalf : 1 / 2 < P) :
    X1 ≤ rho P := by
  have hD : 0 < (1 + X1) ^ 2 := by positivity
  have hX1lt : X1 < 1 := by
    have : P ≤ 1 / (1 + X1) := by
      rw [hP, div_le_div_iff₀ hD (by linarith)]; nlinarith
    have := hhalf.trans_le this
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  set q := √(2 * P - 1) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hfrac0 : 0 ≤ (1 - X1) / (1 + X1) := div_nonneg (by linarith) (by linarith)
  have hineq : 2 * P - 1 ≤ ((1 - X1) / (1 + X1)) ^ 2 := by
    rw [hP, div_pow]
    have e : 2 * ((1 + X2) / (1 + X1) ^ 2) - 1 = (2 * (1 + X2) - (1 + X1) ^ 2) / (1 + X1) ^ 2 := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith) hD.le
  have hqle : q ≤ (1 - X1) / (1 + X1) := by
    rw [hq, ← Real.sqrt_sq hfrac0]
    exact Real.sqrt_le_sqrt hineq
  have hq' : q * (1 + X1) ≤ 1 - X1 := by
    rwa [le_div_iff₀ (by linarith)] at hqle
  unfold rho
  rw [← hq, le_div_iff₀ (by linarith)]
  nlinarith

/-! ## O lema "loss" lido no espectro -/

/-- Lema "loss" com `r ≥ 0` (o caso `r = 0` é trivial). -/
lemma loss_hasSum0 {ι : Type*} (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    {X1 X2 X2v r v : ℝ} (h1 : HasSum x X1) (h2 : HasSum (fun i => x i ^ 2) X2)
    (h2v : HasSum (fun i => x i ^ (2 * v)) X2v)
    (hr : 0 ≤ r) (hX1 : X1 ≤ r) (hr4 : r ≤ 1 / 4) (hv : 1 ≤ v) :
    v * Real.log (1 + X2) - Real.log (1 + X2v) ≤
      v * Real.log (1 + r ^ 2) - Real.log (1 + r ^ (2 * v)) := by
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0
    have hX1n : 0 ≤ X1 := hasSum_le (fun i => hx i) hasSum_zero h1
    have hz : ∀ i, x i = 0 := fun i =>
      le_antisymm ((le_hasSum h1 i (fun j _ => hx j)).trans hX1) (hx i)
    have hv0 : (2 * v) ≠ 0 := by positivity
    have e2 : X2 = 0 := h2.unique (by simpa [hz] using (hasSum_zero : HasSum (fun _ : ι => (0:ℝ)) 0))
    have e2v : X2v = 0 := h2v.unique (by
      simpa [hz, Real.zero_rpow hv0] using (hasSum_zero : HasSum (fun _ : ι => (0:ℝ)) 0))
    rw [e2, e2v, Real.zero_rpow hv0]; simp
  · exact SylLoss.loss_hasSum x hx h1 h2 h2v hpos hX1 hr4 hv

/-- **Lema "loss"** no espectro: para `2t ≤ n`, `v = n/(2t)`, com `r = ρ(P(t)) ≤ 1/4`. -/
theorem Spec.loss (h : Spec f) {t n : ℕ} (ht : 2 ≤ t) (htn : 2 * t ≤ n) (hP : 1 / 2 < Pf f t)
    (hr4 : rho (Pf f t) ≤ 1 / 4) :
    ((n : ℝ) / (2 * t)) * Real.log (f (2 * t)) - Real.log (f n) ≤
      ((n : ℝ) / (2 * t)) * Real.log (1 + rho (Pf f t) ^ 2) -
        Real.log (1 + rho (Pf f t) ^ (2 * ((n : ℝ) / (2 * t)))) := by
  have hft := h.pos ht
  have hf2t := h.pos (by omega : 2 ≤ 2 * t)
  have hfn := h.pos (by omega : 2 ≤ n)
  have hP1 := h.P_le_one ht
  obtain ⟨ι, μ, j0, h0, htop, hp, hs⟩ := h
  classical
  set μ0 := μ j0
  set v : ℝ := (n : ℝ) / (2 * t) with hv
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hv1 : 1 ≤ v := by
    rw [hv, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast htn
  let q : ι → ℝ := fun j => μ j / μ0
  have hq0 : ∀ j, 0 ≤ q j := fun j => div_nonneg (h0 j) hp.le
  have hq1 : ∀ j, q j ≤ 1 := fun j => (div_le_one hp).2 (htop j)
  have hqj0 : q j0 = 1 := div_self hp.ne'
  have hqs : ∀ k, 2 ≤ k → HasSum (fun j => q j ^ k) (f k / μ0 ^ k) := by
    intro k hk
    have := (hs k hk).div_const (μ0 ^ k)
    simpa [q, div_pow] using this
  let x : ι → ℝ := Function.update (fun j => q j ^ t) j0 0
  have hx0 : ∀ j, 0 ≤ x j := by
    intro j; by_cases hj : j = j0
    · simp [x, hj]
    · simp only [x, Function.update_of_ne hj]; exact pow_nonneg (hq0 j) t
  have hx1 : ∀ j, x j ≤ 1 := by
    intro j; by_cases hj : j = j0
    · simp [x, hj]
    · simp only [x, Function.update_of_ne hj]; exact pow_le_one₀ (hq0 j) (hq1 j)
  -- sums
  have hX1 : HasSum x (f t / μ0 ^ t - 1) := by
    have := (hqs t ht).update j0 0
    simp only [hqj0, one_pow] at this
    rw [show f t / μ0 ^ t - 1 = 0 - 1 + f t / μ0 ^ t by ring]; exact this
  have hX2 : HasSum (fun j => x j ^ 2) (f (2 * t) / μ0 ^ (2 * t) - 1) := by
    have := (hqs (2 * t) (by omega)).update j0 0
    simp only [hqj0, one_pow] at this
    have e : (fun j => x j ^ 2) = Function.update (fun j => q j ^ (2 * t)) j0 0 := by
      funext j; by_cases hj : j = j0
      · simp [x, hj]
      · simp only [x, Function.update_of_ne hj]; rw [← pow_mul, mul_comm]
    rw [e, show f (2 * t) / μ0 ^ (2 * t) - 1 = 0 - 1 + f (2 * t) / μ0 ^ (2 * t) by ring]
    exact this
  have hv0 : (2 * v) ≠ 0 := by positivity
  have hX2v : HasSum (fun j => x j ^ (2 * v)) (f n / μ0 ^ n - 1) := by
    have := (hqs n (by omega)).update j0 0
    simp only [hqj0, one_pow] at this
    have e : (fun j => x j ^ (2 * v)) = Function.update (fun j => q j ^ n) j0 0 := by
      funext j; by_cases hj : j = j0
      · simp [x, hj, Real.zero_rpow hv0]
      · simp only [x, Function.update_of_ne hj]
        rw [← Real.rpow_natCast (q j) t, ← Real.rpow_mul (hq0 j)]
        have : (t : ℝ) * (2 * v) = n := by rw [hv]; field_simp
        rw [this, Real.rpow_natCast]
    rw [e, show f n / μ0 ^ n - 1 = 0 - 1 + f n / μ0 ^ n by ring]
    exact this
  -- tail ≤ ρ
  have hX1n : 0 ≤ f t / μ0 ^ t - 1 := hasSum_le hx0 hasSum_zero hX1
  have hX2n : 0 ≤ f (2 * t) / μ0 ^ (2 * t) - 1 :=
    hasSum_le (fun j => sq_nonneg (x j)) hasSum_zero hX2
  have h21 : f (2 * t) / μ0 ^ (2 * t) - 1 ≤ f t / μ0 ^ t - 1 :=
    hasSum_le (fun j => by nlinarith [hx0 j, hx1 j]) hX2 hX1
  have h2sq : f (2 * t) / μ0 ^ (2 * t) - 1 ≤ (f t / μ0 ^ t - 1) ^ 2 := by
    refine hasSum_le_of_sum_le hX2 fun s => ?_
    have hs0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i _ => hx0 i
    have hs1 : ∑ i ∈ s, x i ≤ f t / μ0 ^ t - 1 := sum_le_hasSum s (fun i _ => hx0 i) hX1
    exact (SylLoss.sumsq_le_sq_sum s x hx0).trans (pow_le_pow_left₀ hs0 hs1 2)
  have hμt : 0 < μ0 ^ t := pow_pos hp t
  have hPeq : Pf f t = (1 + (f (2 * t) / μ0 ^ (2 * t) - 1)) / (1 + (f t / μ0 ^ t - 1)) ^ 2 := by
    unfold Pf
    rw [pow_mul']
    have e1 : 1 + (f (2 * t) / (μ0 ^ t) ^ 2 - 1) = f (2 * t) / (μ0 ^ t) ^ 2 := by ring
    have e2 : 1 + (f t / μ0 ^ t - 1) = f t / μ0 ^ t := by ring
    rw [e1, e2, div_pow]
    field_simp
  have htail := tail_le_rho hX2n hX1n h21 h2sq hPeq hP
  have hL := loss_hasSum0 x hx0 hX1 hX2 hX2v (rho_nonneg hP1) htail hr4 hv1
  -- rewrite the left side
  have e1 : 1 + (f (2 * t) / μ0 ^ (2 * t) - 1) = f (2 * t) / μ0 ^ (2 * t) := by ring
  have e2 : 1 + (f n / μ0 ^ n - 1) = f n / μ0 ^ n := by ring
  rw [e1, e2, Real.log_div hf2t.ne' (pow_pos hp _).ne', Real.log_div hfn.ne' (pow_pos hp _).ne',
    Real.log_pow, Real.log_pow] at hL
  have e3 : v * ((2 * t : ℕ) : ℝ) = n := by rw [hv]; push_cast; field_simp
  have : v * (Real.log (f (2 * t)) - ((2 * t : ℕ) : ℝ) * Real.log μ0) -
      (Real.log (f n) - (n : ℝ) * Real.log μ0) = v * Real.log (f (2 * t)) - Real.log (f n) := by
    rw [mul_sub, ← mul_assoc, e3]; ring
  linarith

/-! ## Passo de tempo -/

lemma rho_of_lt_half {P : ℝ} (h : P < 1 / 2) : rho P = 1 := by
  unfold rho
  rw [Real.sqrt_eq_zero'.2 (by linarith)]; norm_num

/-- **Lema "time"** de `s` para `s + 1`, lido em `a(·)`. -/
theorem Spec.time_step (h : Spec f) {s : ℕ} (hs : 2 ≤ s) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 4) (hA : Af f s ≤ phi ρ) :
    Af f (s + 1) ≤ phi (ρ ^ (((s + 1 : ℕ) : ℝ) / s)) := by
  obtain ⟨hhalf, hr⟩ := h.of_A_le hs hρ0 hρ hA
  have hs1 : 2 ≤ s + 1 := by omega
  have hP1' := h.P_le_one hs1
  have hT : rho (Pf f (s + 1)) ≤ rho (Pf f s) ^ (((s + 1 : ℕ) : ℝ) / s) := by
    obtain ⟨ι, μ, j0, h0, htop, hp, hsum⟩ := h
    classical
    exact time_inf μ j0 h0 htop hp f hsum hs (Nat.le_succ s) hhalf
  have hs0 : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hu : 1 ≤ ((s + 1 : ℕ) : ℝ) / s := by
    rw [le_div_iff₀ hs0, one_mul]; push_cast; linarith
  have hr0 := rho_nonneg (h.P_le_one hs)
  have hρu : rho (Pf f s) ^ (((s + 1 : ℕ) : ℝ) / s) ≤ ρ ^ (((s + 1 : ℕ) : ℝ) / s) :=
    Real.rpow_le_rpow hr0 hr (by linarith)
  have hρu1 : ρ ^ (((s + 1 : ℕ) : ℝ) / s) ≤ ρ := by
    rcases hρ0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith)]
    · calc ρ ^ (((s + 1 : ℕ) : ℝ) / s) ≤ ρ ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hpos (by linarith) hu
        _ = ρ := Real.rpow_one ρ
  have hrs1 : rho (Pf f (s + 1)) ≤ 1 / 4 := by linarith
  have hhalf' : 1 / 2 ≤ Pf f (s + 1) := by
    by_contra hc
    push Not at hc
    rw [rho_of_lt_half hc] at hrs1; norm_num at hrs1
  rw [h.A_eq_phi hs1 hhalf']
  exact phi_mono (rho_nonneg hP1') (hT.trans hρu) (by linarith)

/-! ## Cruzamento de dois eixos -/

/-- A desigualdade da constante `C` na barreira. -/
def HypC (C r : ℝ) : Prop :=
  (1 + r) * (1 + r ^ 2) * Real.log (1 + r) + (1 + r) * r ^ 2 * (-Real.log r) ≤ C * (r * (1 - r))

/-- **Cruzamento** (SYLforge, seção 3): alonga o segundo eixo de `2s` para `w`. -/
theorem cross (Z2 : ℕ → ℕ → ℝ) (hsym : ∀ a b, Z2 a b = Z2 b a)
    (hspec : ∀ x, 2 ≤ x → Spec (fun t => Z2 t x)) {s w : ℕ} (hs : 2 ≤ s) (hw : 2 * s ≤ w)
    {ρ C bnd : ℝ} (hρ0 : 0 ≤ ρ) (hC0 : 0 ≤ C) (hb4 : bnd ≤ 1 / 4)
    (hρb : ρ * Real.exp (((w : ℝ) / (2 * s) - 1) * C) ≤ bnd)
    (hC : ∀ r, 0 < r → r ≤ bnd → HypC C r)
    (hA : 2 * Real.log (Z2 s (2 * s)) - Real.log (Z2 (2 * s) (2 * s)) ≤ phi ρ) :
    2 * Real.log (Z2 s w) - Real.log (Z2 (2 * s) w) ≤
      phi (ρ * Real.exp (((w : ℝ) / (2 * s) - 1) * C)) := by
  set v : ℝ := (w : ℝ) / (2 * s) with hv
  have hs0 : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hv1 : 1 ≤ v := by
    rw [hv, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hw
  have he1 : 1 ≤ Real.exp ((v - 1) * C) := Real.one_le_exp (by nlinarith)
  have hρe : ρ ≤ ρ * Real.exp ((v - 1) * C) := le_mul_of_one_le_right hρ0 he1
  have hρ4 : ρ ≤ 1 / 4 := by linarith
  -- second direction as time, transverse length 2s
  set f' : ℕ → ℝ := fun t => Z2 t (2 * s) with hf'
  have hS' : Spec f' := hspec (2 * s) (by omega)
  have hA' : Af f' s ≤ phi ρ := hA
  obtain ⟨hhalf, hr⟩ := hS'.of_A_le hs hρ0 hρ4 hA'
  set r' := rho (Pf f' s) with hr'
  have hr0 : 0 ≤ r' := rho_nonneg (hS'.P_le_one hs)
  have hAeq : Af f' s = phi r' := hS'.A_eq_phi hs hhalf.le
  -- (1) F(s,w) ≤ v F(s,2s)
  have hS : Spec (fun t => Z2 t s) := hspec s hs
  have h1 := hS.log_le (by omega : 2 ≤ 2 * s) hw
  rw [← hsym s w, ← hsym s (2 * s)] at h1
  push_cast at h1
  -- (2) the loss
  have h2 := hS'.loss hs hw hhalf (by linarith)
  simp only [hf'] at h2
  rw [← hsym (2 * s) w] at h2
  -- (3) combine
  have hcomb : 2 * Real.log (Z2 s w) - Real.log (Z2 (2 * s) w) ≤
      2 * v * Real.log (1 + r') - Real.log (1 + r' ^ (2 * v)) := by
    have hAv : v * Af f' s = v * phi r' := by rw [hAeq]
    simp only [Af, hf'] at hAv
    unfold phi at hAv
    nlinarith
  refine hcomb.trans ?_
  -- (4) barrier
  have hfin : ρ * Real.exp ((v - 1) * C) ≤ 1 := by linarith
  rcases hr0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by positivity)]
    simp only [add_zero, Real.log_one, mul_zero, sub_zero]
    exact phi_nonneg (by positivity) hfin
  · have hr'e : r' * Real.exp ((v - 1) * C) ≤ ρ * Real.exp ((v - 1) * C) :=
      mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
    have hB := barrier hpos hv1 hb4 hC0 (hr'e.trans hρb) (hC r' hpos (by linarith))
    exact hB.trans (phi_mono (by positivity) hr'e hfin)

end Syl
