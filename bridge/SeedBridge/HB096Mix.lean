import HB096Port

/-! # HB-096: the mixed (sesquilinear) connected correlation via four positive `corr`

For the φ_s route the lattice smear is a single mixed trace `Tr(Y† K^u X K^v)` (one pair
`X, Y`, no `c′` family). Here:

* `trace_mix_polar`: `Tr(Y† K^u X K^v) = ¼ Σ_k iᵏ T₁(A_k)`, `A_k = X + iᵏ Y` (exact identity);
* `corrMix := ¼ Σ_k iᵏ corr(A_k)`;
* `corrMix_diff_le`: the difference of `corrMix` between separations `u₀+d_s` and `u₀+d_t`
  (same torus) is bounded by `r^{d_s}/2 · Σ_k corr_k(u₀, V)` plus the four upstream thermal
  terms `½ √H_k √((Z²−1)/Z²)` at `s` and at `t`. Triangle inequality only; each `corr_k ≥ 0`
  (`corr_nonneg`), each bound is `corr_le_vacuum_add_thermal`. No integral, no family. -/

set_option autoImplicit false

noncomputable section

namespace HB096

open MassGapBridge.Replica

section Mix

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Summand of the word `Y† K^u X K^v`. -/
def wordTerm2 (Ku Kv X Y : E →L[ℂ] E) (v : E) : ℂ :=
  inner ℂ v (((ContinuousLinearMap.adjoint Y).comp (Ku.comp (X.comp Kv))) v)

theorem wordTerm2_add_smul (Ku Kv X Y : E →L[ℂ] E) (c : ℂ) (v : E) :
    wordTerm2 Ku Kv (X + c • Y) (X + c • Y) v =
      wordTerm2 Ku Kv X X v + c * wordTerm2 Ku Kv Y X v +
        (starRingEnd ℂ) c * wordTerm2 Ku Kv X Y v +
          (starRingEnd ℂ) c * c * wordTerm2 Ku Kv Y Y v := by
  simp only [wordTerm2, map_add, map_smulₛₗ, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
    inner_smul_right, RingHom.id_apply]
  ring

/-- **Polarization of `Y† K^u X K^v`.** -/
theorem wordTerm2_polar (Ku Kv X Y : E →L[ℂ] E) (v : E) :
    wordTerm2 Ku Kv X Y v = (1 / 4 : ℂ) * ∑ k : Fin 4, Complex.I ^ (k : ℕ) *
      wordTerm2 Ku Kv (X + Complex.I ^ (k : ℕ) • Y) (X + Complex.I ^ (k : ℕ) • Y) v := by
  simp only [wordTerm2_add_smul, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  simp only [pow_zero, pow_one, map_one, Complex.conj_I, one_mul, mul_one]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  rw [hI2, hI3]
  simp only [map_neg, map_one, Complex.conj_I, neg_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

variable {ι : Type} (b : HilbertBasis ι ℂ E) {K : E →L[ℂ] E} {lam : ι → ℝ}

/-- `A_k = X + iᵏ Y`. -/
def polA (X Y : E →L[ℂ] E) (k : Fin 4) : E →L[ℂ] E := X + Complex.I ^ (k : ℕ) • Y

/-- **The mixed trace is ¼ Σ iᵏ T₁(A_k)** (exact; `2 ≤ v`). -/
theorem trace_mix_polar (hl : Spec lam) (hs : K.IsSymmetric)
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (X Y : E →L[ℂ] E) (u : ℕ) {v : ℕ} (hv : 2 ≤ v) :
    HasSum (fun i => wordTerm2 (K ^ u) (K ^ v) X Y (b i))
      ((1 / 4 : ℂ) * ∑ k : Fin 4, Complex.I ^ (k : ℕ) * (T1 b (polA X Y k) lam u v : ℂ)) := by
  have h : ∀ k : Fin 4, HasSum (fun i => Complex.I ^ (k : ℕ) *
      wordTerm2 (K ^ u) (K ^ v) (polA X Y k) (polA X Y k) (b i))
      (Complex.I ^ (k : ℕ) * (T1 b (polA X Y k) lam u v : ℂ)) := fun k =>
    (hasSum_trace_corr b (polA X Y k) hl hs hK u hv).mul_left _
  have hsum := (hasSum_sum (s := Finset.univ) fun k _ => h k).mul_left (1 / 4 : ℂ)
  have e : (fun i => wordTerm2 (K ^ u) (K ^ v) X Y (b i)) = fun i => 1 / 4 *
      ∑ k : Fin 4, Complex.I ^ (k : ℕ) *
        wordTerm2 (K ^ u) (K ^ v) (polA X Y k) (polA X Y k) (b i) :=
    funext fun i => wordTerm2_polar (K ^ u) (K ^ v) X Y (b i)
  rw [e]
  exact hsum

/-- The mixed connected correlation. -/
def corrMix (X Y : E →L[ℂ] E) (σ u v : ℕ) : ℂ :=
  (1 / 4 : ℂ) * ∑ k : Fin 4, Complex.I ^ (k : ℕ) * (corr b (polA X Y k) lam σ u v : ℂ)

/-- Upstream thermal term of `corr_le_vacuum_add_thermal`. -/
def thermTerm (A : E →L[ℂ] E) (σ u v w w' : ℕ) : ℝ :=
  1 / 2 * Real.sqrt (Hq b A lam σ u v w w') *
    Real.sqrt ((Zs lam (2 * σ + u + v) ^ 2 - 1) / Zs lam (2 * σ + u + v) ^ 2)

/-- **Decay of the mixed correlation, same torus.** With `v_s + d_s = v_t + d_t = V`,
`d_s ≤ d_t`, `0 ≤ r ≤ 1`:
`‖corrMix(u₀+d_s, v_s) − corrMix(u₀+d_t, v_t)‖ ≤ r^{d_s}/2 · Σ_k corr_k(u₀, V)
  + ¼ Σ_k (therm_k(s) + therm_k(t))`. -/
theorem corrMix_diff_le (hl : Spec lam) {j0 : ι} (h1 : lam j0 = 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hr : ∀ i, i ≠ j0 → lam i ≤ r) (X Y : E →L[ℂ] E)
    {σ u0 ds dt vs vt V ws ws' wt wt' : ℕ} (hd : ds ≤ dt) (hvs : vs + ds = V) (hvt : vt + dt = V)
    (hws : 2 ≤ ws) (hMs : 2 * σ + (u0 + ds) + vs + ws + ws' = 2 * vs)
    (hwt : 2 ≤ wt) (hMt : 2 * σ + (u0 + dt) + vt + wt + wt' = 2 * vt) :
    ‖corrMix b (lam := lam) X Y σ (u0 + ds) vs - corrMix b (lam := lam) X Y σ (u0 + dt) vt‖ ≤
      r ^ ds / 2 * ∑ k : Fin 4, corr b (polA X Y k) lam σ u0 V +
        (1 / 4) * ∑ k : Fin 4, (thermTerm b (lam := lam) (polA X Y k) σ (u0 + ds) vs ws ws' +
          thermTerm b (lam := lam) (polA X Y k) σ (u0 + dt) vt wt wt') := by
  set c : Fin 4 → ℕ → ℕ → ℝ := fun k u v => corr b (polA X Y k) lam σ u v with hc
  have hvs2 : 2 ≤ vs := by omega
  have hvt2 : 2 ≤ vt := by omega
  have hV2 : 2 ≤ V := by omega
  have hnn : ∀ k u v, 2 ≤ v → 0 ≤ c k u v := fun k u v hv =>
    corr_nonneg b (polA X Y k) hl σ u hv (Zs_pos hl h1 (by omega))
  -- each corr at s and at t
  have hbs : ∀ k, c k (u0 + ds) vs ≤
      r ^ ds * c k u0 V + thermTerm b (lam := lam) (polA X Y k) σ (u0 + ds) vs ws ws' := by
    intro k
    have := corr_le_vacuum_add_thermal b (polA X Y k) hl σ u0 ds hws hMs h1 hr0 hr
    rw [hvs] at this
    exact this
  have hbt : ∀ k, c k (u0 + dt) vt ≤
      r ^ dt * c k u0 V + thermTerm b (lam := lam) (polA X Y k) σ (u0 + dt) vt wt wt' := by
    intro k
    have := corr_le_vacuum_add_thermal b (polA X Y k) hl σ u0 dt hwt hMt h1 hr0 hr
    rw [hvt] at this
    exact this
  have hpow : r ^ dt ≤ r ^ ds := pow_le_pow_of_le_one hr0 hr1 hd
  -- the difference
  have hdiff : corrMix b (lam := lam) X Y σ (u0 + ds) vs - corrMix b (lam := lam) X Y σ (u0 + dt) vt =
      (1 / 4 : ℂ) * ∑ k : Fin 4, Complex.I ^ (k : ℕ) *
        ((c k (u0 + ds) vs : ℂ) - (c k (u0 + dt) vt : ℂ)) := by
    simp only [corrMix, hc, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff, norm_mul]
  have hq : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [hq]
  have hnorm : ‖∑ k : Fin 4, Complex.I ^ (k : ℕ) * ((c k (u0 + ds) vs : ℂ) - (c k (u0 + dt) vt : ℂ))‖ ≤
      ∑ k : Fin 4, (c k (u0 + ds) vs + c k (u0 + dt) vt) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have h1' := hnn k (u0 + ds) vs hvs2
    have h2' := hnn k (u0 + dt) vt hvt2
    rw [abs_le]; constructor <;> linarith
  have hsum : ∑ k : Fin 4, (c k (u0 + ds) vs + c k (u0 + dt) vt) ≤
      ∑ k : Fin 4, (2 * r ^ ds * c k u0 V +
        (thermTerm b (lam := lam) (polA X Y k) σ (u0 + ds) vs ws ws' +
          thermTerm b (lam := lam) (polA X Y k) σ (u0 + dt) vt wt wt')) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h0 := hnn k u0 V hV2
    have := hbs k
    have := hbt k
    nlinarith [mul_le_mul_of_nonneg_right hpow h0]
  have e : (1 / 4 : ℝ) * ∑ k : Fin 4, (2 * r ^ ds * c k u0 V +
        (thermTerm b (lam := lam) (polA X Y k) σ (u0 + ds) vs ws ws' +
          thermTerm b (lam := lam) (polA X Y k) σ (u0 + dt) vt wt wt')) =
      r ^ ds / 2 * ∑ k : Fin 4, c k u0 V +
        (1 / 4) * ∑ k : Fin 4, (thermTerm b (lam := lam) (polA X Y k) σ (u0 + ds) vs ws ws' +
          thermTerm b (lam := lam) (polA X Y k) σ (u0 + dt) vt wt wt') := by
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  calc 1 / 4 * ‖∑ k : Fin 4, Complex.I ^ (k : ℕ) *
        ((c k (u0 + ds) vs : ℂ) - (c k (u0 + dt) vt : ℂ))‖
      ≤ 1 / 4 * ∑ k : Fin 4, (c k (u0 + ds) vs + c k (u0 + dt) vt) :=
        mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ ≤ 1 / 4 * ∑ k : Fin 4, (2 * r ^ ds * c k u0 V +
        (thermTerm b (lam := lam) (polA X Y k) σ (u0 + ds) vs ws ws' +
          thermTerm b (lam := lam) (polA X Y k) σ (u0 + dt) vt wt wt')) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := e

end Mix

end HB096
