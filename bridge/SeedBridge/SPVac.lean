import HB097OneSided

/-! # Single phase, step 1 (abstract): subtracting the vacuum

On a fixed torus, `T₁(s) ≤ ‖⟪Ω,XΩ⟫‖² + ρ^{u_s−u_1} T₁(1) + √R₁ √T₁(2s−1)`: the vacuum pair, the excited
vacuum column (gap), and the thermal pairs (Cauchy–Schwarz between separations `1` and `2s−1`);
and `⟪Ω,XΩ⟫` is the one-insertion trace up to `√τ √T₁(1)` (`HB097P.single_insertion`). -/

set_option autoImplicit false
noncomputable section

namespace SPhase
open MassGapBridge.Replica HB097
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type} (b : HilbertBasis ι ℂ E) {lam : ι → ℝ} [DecidableEq ι]

theorem thPart_nonneg (hl : Spec lam) (X : E →L[ℂ] E) (j0 : ι) (u v : ℕ) (p : ι × ι) :
    0 ≤ thPart b lam X j0 u v p := by
  unfold thPart; split_ifs
  · exact le_rfl
  · exact gTerm_nonneg b X hl u v p

theorem thPart_mid (hl : Spec lam) (X : E →L[ℂ] E) (j0 : ι) {us vs u1 v1 ut vt : ℕ}
    (hu : u1 + ut = 2 * us) (hv : v1 + vt = 2 * vs) (p : ι × ι) :
    thPart b lam X j0 us vs p =
      √(thPart b lam X j0 u1 v1 p) * √(thPart b lam X j0 ut vt p) := by
  rw [← Real.sqrt_mul (thPart_nonneg b hl X j0 u1 v1 p)]
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (mul_nonneg (thPart_nonneg b hl X j0 u1 v1 p)
    (thPart_nonneg b hl X j0 ut vt p)) (thPart_nonneg b hl X j0 us vs p)]
  unfold thPart
  split_ifs
  · simp
  · unfold gTerm
    have e1 : lam p.1 ^ v1 * lam p.1 ^ vt = lam p.1 ^ vs * lam p.1 ^ vs := by
      rw [← pow_add, ← pow_add, hv, two_mul]
    have e2 : lam p.2 ^ u1 * lam p.2 ^ ut = lam p.2 ^ us * lam p.2 ^ us := by
      rw [← pow_add, ← pow_add, hu, two_mul]
    linear_combination ((lam p.2 ^ us * lam p.2 ^ us) * (‖coef b X p.2 p.1‖ ^ 2) ^ 2) * e1 +
      (lam p.1 ^ v1 * lam p.1 ^ vt) * (‖coef b X p.2 p.1‖ ^ 2) ^ 2 * e2

/-- **Vacuum subtraction for `T₁`.** -/
theorem T1_le_vac (hl : Spec lam) {j0 : ι} (h1 : lam j0 = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i, i ≠ j0 → lam i ≤ ρ) (X : E →L[ℂ] E) {us vs u1 v1 ut vt : ℕ} (hs : u1 ≤ us)
    (hu : u1 + ut = 2 * us) (hv : v1 + vt = 2 * vs) (hv1 : 2 ≤ v1) (hvt : 2 ≤ vt) :
    T1 b X lam us vs ≤ ‖inner ℂ (b j0) (X (b j0))‖ ^ 2 + ρ ^ (us - u1) * T1 b X lam u1 v1 +
      √(∑' p, thPart b lam X j0 u1 v1 p) * √(T1 b X lam ut vt) := by
  have hvs : 2 ≤ vs := by omega
  have hg := summable_gTerm b X hl u1 hv1
  -- vacuum column
  have hvac : ∑' p, vacPart b lam X j0 us vs p ≤
      ‖inner ℂ (b j0) (X (b j0))‖ ^ 2 + ρ ^ (us - u1) * T1 b X lam u1 v1 := by
    have hsing := hasSum_ite_eq (j0, j0) (‖inner ℂ (b j0) (X (b j0))‖ ^ 2)
    refine hasSum_le (fun p => ?_) (summable_vacPart b hl X j0 us hvs).hasSum
      (hsing.add (hg.hasSum.mul_left (ρ ^ (us - u1))))
    have hg0 := gTerm_nonneg b X hl u1 v1 p
    have hr0 : 0 ≤ ρ ^ (us - u1) := pow_nonneg hρ0 _
    obtain ⟨i, k⟩ := p
    unfold vacPart
    by_cases hi : i = j0
    · subst hi
      by_cases hk : k = i
      · subst hk
        have hp := mul_nonneg hr0 hg0
        simp only [gTerm, coef, h1, one_pow, one_mul, if_true] at hp ⊢
        linarith
      · have hne : ¬ ((i, k) = (i, i)) := fun h => hk (congrArg Prod.snd h)
        rw [if_pos rfl, if_neg hne, zero_add]
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hs
        have h2 : lam k ^ e ≤ ρ ^ e := pow_le_pow_left₀ (hl.nonneg k) (hρ k hk) e
        have h3 : 0 ≤ lam k ^ u1 * ‖coef b X k i‖ ^ 2 :=
          mul_nonneg (pow_nonneg (hl.nonneg k) _) (sq_nonneg _)
        have he : u1 + e - u1 = e := by omega
        simp only [gTerm, h1, one_pow, one_mul, he, pow_add]
        nlinarith [mul_le_mul_of_nonneg_right h2 h3]
    · rw [if_neg hi]
      have : 0 ≤ (if (i, k) = (j0, j0) then ‖inner ℂ (b j0) (X (b j0))‖ ^ 2 else 0) := by
        split_ifs <;> positivity
      exact add_nonneg this (mul_nonneg hr0 hg0)
  -- thermal pairs
  have hth : ∑' p, thPart b lam X j0 us vs p ≤
      √(∑' p, thPart b lam X j0 u1 v1 p) * √(T1 b X lam ut vt) := by
    have hcs := (HB097P.sqrt_cs (thPart_nonneg b hl X j0 u1 v1) (thPart_nonneg b hl X j0 ut vt)
      (summable_thPart b hl X j0 u1 hv1) (summable_thPart b hl X j0 ut hvt)).2
    simp_rw [← thPart_mid b hl X j0 hu hv] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    rw [← tsum_vacPart_add_thPart b hl X j0 ut hvt]
    have := tsum_vacPart_nonneg b hl X j0 ut vt
    linarith
  rw [← tsum_vacPart_add_thPart b hl X j0 us hvs]
  linarith

variable {K : E →L[ℂ] E}

omit [DecidableEq ι] in
theorem T1_eq_form (hl : Spec lam) (hs : K.IsSymmetric) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i)
    (X : E →L[ℂ] E) (u : ℕ) {v : ℕ} (hv : 2 ≤ v) :
    HasSum (fun i => lam i ^ v * RCLike.re (inner ℂ (X (b i)) ((K ^ u) (X (b i)))))
      (T1 b X lam u v) := by
  have hg := (summable_gTerm b X hl u hv).hasSum
  refine (hg.prod_fiberwise fun i => ?_)
  have h := (HB097P.form_hasSum b K lam (fun x y => hs x y) hK u (X (b i))).mul_left (lam i ^ v)
  refine h.congr_fun fun k => ?_
  simp only [gTerm, coef]; ring

/-- **One insertion**: the vacuum expectation is the trace up to `√τ √T₁(1)`. -/
theorem vac_le_trace1 (hl : Spec lam) (hs : K.IsSymmetric)
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) {j0 : ι} (h1 : lam j0 = 1) (X : E →L[ℂ] E)
    {l a u1 v1 : ℕ} (hln : l = v1 + 2 * a + u1) (hv1 : 2 ≤ v1) {TX : ℂ}
    (hT : HasSum (fun i => inner ℂ (b i) ((K ^ (v1 + a + u1)) (X (b i)))) TX) :
    ‖inner ℂ (b j0) (X (b j0))‖ ≤ ‖TX‖ + √(Zs lam l - 1) * √(T1 b X lam u1 v1) := by
  have hZ := hl.summable l (by omega)
  have hf := T1_eq_form b hl hs hK X u1 hv1
  have h := (HB097P.single_insertion b K lam j0 (fun x y => hs x y) hK hl.nonneg h1 X X
    (fun _ => rfl) hln hZ hf.summable hT).2
  rw [HB097P.tau_eq lam j0 h1 hZ.hasSum, hf.tsum_eq] at h
  have h2 := norm_sub_norm_le (inner ℂ (b j0) (X (b j0))) TX
  rw [norm_sub_rev] at h2
  exact sub_le_iff_le_add'.1 (h2.trans h)

/-- **Normalized form.** `M = μ²`, `e = μ T_X / Z`, `S(·) = M T₁(·)/Z`, `Z − 1 ≤ δ`. -/
theorem normalized_vac {V Tx T1s T11 T1t R Z μ δ r : ℝ} (hμ : 0 ≤ μ) (hZ0 : 0 ≤ Z - 1)
    (hZδ : Z - 1 ≤ δ) (hV0 : 0 ≤ V) (hTx : 0 ≤ Tx) (h11 : 0 ≤ T11) (hR : 0 ≤ R)
    (hmain : T1s ≤ V ^ 2 + r * T11 + √R * √T1t) (hV : V ≤ Tx + √(Z - 1) * √T11) :
    μ ^ 2 * (T1s / Z) ≤ (√(1 + δ) * (μ * (Tx / Z)) + √(δ * (μ ^ 2 * (T11 / Z)))) ^ 2 +
      r * (μ ^ 2 * (T11 / Z)) + √(μ ^ 2 * (R / Z)) * √(μ ^ 2 * (T1t / Z)) := by
  have hZ : 0 < Z := by linarith
  have hsZ : √Z * √Z = Z := Real.mul_self_sqrt hZ.le
  have hsZ0 : 0 < √Z := Real.sqrt_pos.2 hZ
  have e1 : √(μ ^ 2 * (R / Z)) * √(μ ^ 2 * (T1t / Z)) = μ ^ 2 * (√R * √T1t / Z) := by
    rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ,
      Real.sqrt_div hR, Real.sqrt_div' _ hZ.le]
    field_simp
    rw [Real.sq_sqrt hZ.le]
    ring
  have hsq : μ * (V / √Z) ≤ √(1 + δ) * (μ * (Tx / Z)) + √(δ * (μ ^ 2 * (T11 / Z))) := by
    have a1 : μ * (Tx / √Z) ≤ √(1 + δ) * (μ * (Tx / Z)) := by
      have : μ * (Tx / √Z) = √Z * (μ * (Tx / Z)) := by
        field_simp; rw [Real.sq_sqrt hZ.le]
      rw [this]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by positivity)
    have a2 : μ * (√(Z - 1) * √T11 / √Z) ≤ √(δ * (μ ^ 2 * (T11 / Z))) := by
      have : μ * (√(Z - 1) * √T11 / √Z) = √((Z - 1) * (μ ^ 2 * (T11 / Z))) := by
        rw [Real.sqrt_mul hZ0, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ, Real.sqrt_div h11]
        ring
      rw [this]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hZδ (by positivity))
    have a3 : μ * (V / √Z) ≤ μ * ((Tx + √(Z - 1) * √T11) / √Z) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hV hsZ0.le) hμ
    rw [add_div, mul_add] at a3
    linarith
  have e2 : μ ^ 2 * (V ^ 2 / Z) = (μ * (V / √Z)) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hZ.le]
  have h3 : (μ * (V / √Z)) ^ 2 ≤
      (√(1 + δ) * (μ * (Tx / Z)) + √(δ * (μ ^ 2 * (T11 / Z)))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsq 2
  have h4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmain hZ.le) (sq_nonneg μ)
  rw [e1]
  rw [← e2] at h3
  calc _ ≤ _ := h4
    _ = μ ^ 2 * (V ^ 2 / Z) + r * (μ ^ 2 * (T11 / Z)) + μ ^ 2 * (√R * √T1t / Z) := by ring
    _ ≤ _ := by linarith

end SPhase
