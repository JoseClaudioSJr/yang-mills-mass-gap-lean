import HB096Mom

/-! # HB-096r-D3 (abstract): Cauchy–Schwarz in the positive form `⟪x, P y⟫`, `P = T^t`,
which splits an odd number of transfer steps between the two quadratic forms -/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

noncomputable section

namespace HB096

open scoped InnerProductSpace

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The positive sesquilinear form `⟪x, P y⟫` as a pre-inner-product core. -/
@[reducible] def posCore (P : H →L[ℂ] H) (hP : P.IsPositive) : PreInnerProductSpace.Core ℂ H where
  inner x y := inner ℂ x (P y)
  conj_inner_symm x y := by
    show (starRingEnd ℂ) (inner ℂ y (P x)) = inner ℂ x (P y)
    rw [inner_conj_symm, hP.inner_left_eq_inner_right]
  re_inner_nonneg x := hP.re_inner_nonneg_right x
  add_left x y z := inner_add_left _ _ _
  smul_left x y r := inner_smul_left _ _ _

/-- **Cauchy–Schwarz for a positive operator**: `|⟪u, P v⟫|² ≤ ⟪u, P u⟫ ⟪v, P v⟫`. -/
theorem pos_cs (P : H →L[ℂ] H) (hP : P.IsPositive) (u v : H) :
    ‖inner ℂ u (P v)‖ ^ 2 ≤ RCLike.re (inner ℂ u (P u)) * RCLike.re (inner ℂ v (P v)) := by
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ H _ _ _ (posCore P hP) u v
  change ‖inner ℂ u (P v)‖ * ‖inner ℂ v (P u)‖ ≤
    RCLike.re (inner ℂ u (P u)) * RCLike.re (inner ℂ v (P v)) at h
  have e : ‖inner ℂ v (P u)‖ = ‖inner ℂ u (P v)‖ := by
    rw [← hP.inner_left_eq_inner_right, ← inner_conj_symm, RCLike.norm_conj]
  rw [e] at h
  nlinarith [h]

theorem re_form_le (P : H →L[ℂ] H) (u : H) :
    RCLike.re (inner ℂ u (P u)) ≤ ‖P‖ * ‖u‖ ^ 2 := by
  calc RCLike.re (inner ℂ u (P u)) ≤ ‖inner ℂ u (P u)‖ := RCLike.re_le_norm _
    _ ≤ ‖u‖ * ‖P u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖P‖ * ‖u‖) := mul_le_mul_of_nonneg_left (P.le_opNorm u) (norm_nonneg _)
    _ = ‖P‖ * ‖u‖ ^ 2 := by ring

/-- **Summed Cauchy–Schwarz in the positive form.** -/
theorem pos_cs_tsum (P : H →L[ℂ] H) (hP : P.IsPositive) (u v : ι → H)
    (hu : Summable fun i => ‖u i‖ ^ 2) (hv : Summable fun i => ‖v i‖ ^ 2) :
    Summable (fun i => RCLike.re (inner ℂ (u i) (P (u i)))) ∧
      Summable (fun i => RCLike.re (inner ℂ (v i) (P (v i)))) ∧
      Summable (fun i => inner ℂ (u i) (P (v i))) ∧
      ‖∑' i, inner ℂ (u i) (P (v i))‖ ^ 2 ≤
        (∑' i, RCLike.re (inner ℂ (u i) (P (u i)))) * (∑' i, RCLike.re (inner ℂ (v i) (P (v i)))) := by
  set x : ι → ℝ := fun i => RCLike.re (inner ℂ (u i) (P (u i))) with hx
  set y : ι → ℝ := fun i => RCLike.re (inner ℂ (v i) (P (v i))) with hy
  have hx0 : ∀ i, 0 ≤ x i := fun i => hP.re_inner_nonneg_right _
  have hy0 : ∀ i, 0 ≤ y i := fun i => hP.re_inner_nonneg_right _
  have hxs : Summable x := Summable.of_nonneg_of_le hx0 (fun i => re_form_le P (u i))
    (hu.mul_left ‖P‖)
  have hys : Summable y := Summable.of_nonneg_of_le hy0 (fun i => re_form_le P (v i))
    (hv.mul_left ‖P‖)
  have hterm : ∀ i, ‖inner ℂ (u i) (P (v i))‖ ≤ √(x i) * √(y i) := fun i => by
    rw [← Real.sqrt_mul (hx0 i)]
    exact Real.le_sqrt_of_sq_le (pos_cs P hP (u i) (v i))
  have hsq : ∀ i, √(x i) * √(y i) ≤ (x i + y i) / 2 := fun i => by
    nlinarith [sq_nonneg (√(x i) - √(y i)), Real.sq_sqrt (hx0 i), Real.sq_sqrt (hy0 i)]
  have hxy : Summable fun i => √(x i) * √(y i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      hsq ((hxs.add hys).div_const 2)
  have hin : Summable fun i => ‖inner ℂ (u i) (P (v i))‖ :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hterm hxy
  refine ⟨hxs, hys, hin.of_norm, ?_⟩
  have h1 : ‖∑' i, inner ℂ (u i) (P (v i))‖ ≤ ∑' i, √(x i) * √(y i) :=
    (norm_tsum_le_tsum_norm hin).trans (hin.tsum_le_tsum hterm hxy)
  have h2 : ∑' i, √(x i) * √(y i) ≤ √(∑' i, x i) * √(∑' i, y i) := by
    refine hxy.tsum_le_of_sum_le fun s => ?_
    refine (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans ?_
    have ex : ∑ i ∈ s, √(x i) ^ 2 = ∑ i ∈ s, x i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hx0 i)
    have ey : ∑ i ∈ s, √(y i) ^ 2 = ∑ i ∈ s, y i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hy0 i)
    rw [ex, ey]
    exact mul_le_mul (Real.sqrt_le_sqrt (hxs.sum_le_tsum s fun i _ => hx0 i))
      (Real.sqrt_le_sqrt (hys.sum_le_tsum s fun i _ => hy0 i)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have h0 : 0 ≤ ∑' i, x i := tsum_nonneg hx0
  have h0' : 0 ≤ ∑' i, y i := tsum_nonneg hy0
  calc ‖∑' i, inner ℂ (u i) (P (v i))‖ ^ 2 ≤ (√(∑' i, x i) * √(∑' i, y i)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    _ = (∑' i, x i) * (∑' i, y i) := by rw [mul_pow, Real.sq_sqrt h0, Real.sq_sqrt h0']

/-- For a positive `P`, `⟪u, P u⟫` is real. -/
theorem form_real (P : H →L[ℂ] H) (hP : P.IsPositive) (u : H) :
    ((RCLike.re (inner ℂ u (P u)) : ℝ) : ℂ) = inner ℂ u (P u) := by
  have h := (Complex.nonneg_iff.mp (hP.inner_nonneg_right u)).2.symm
  apply Complex.ext <;> simp [h]

/-- **D3, operator level.** `T` positive, `A = A'†`, `d = n₁ + t + n₂`, `T^t` positive.
With `u = T^{n₁} A' T^{r+1} b`, `v = T^{n₂} B T^{e+1} b`:
`W = Σᵢ ⟪uᵢ, T^t vᵢ⟫`, `|W|² ≤ Q_L Q_R`, where
`Q_L = Σᵢ ⟪bᵢ, T^{r+1} A T^{2n₁+t} A' T^{r+1} bᵢ⟫` and
`Q_R = Σᵢ ⟪bᵢ, T^{e+1} B† T^{2n₂+t} B T^{e+1} bᵢ⟫`. -/
theorem trace_cs_pos (b : HilbertBasis ι ℂ H) (T A A' B : H →L[ℂ] H) (hT : T.IsPositive)
    (hA : A = ContinuousLinearMap.adjoint A') {r d e n₁ t n₂ : ℕ} (hd : n₁ + t + n₂ = d)
    (hP : (T ^ t).IsPositive) (hS : Summable fun i => ‖T (b i)‖ ^ 2) {W : ℂ}
    (hW : HasSum (fun i => inner ℂ (b i) ((T ^ (r + 1)) (A ((T ^ d) (B ((T ^ (e + 1)) (b i)))))))
      W) :
    ‖W‖ ^ 2 ≤ (∑' i, RCLike.re (inner ℂ (((T ^ n₁) * A' * T ^ r) (T (b i)))
          ((T ^ t) (((T ^ n₁) * A' * T ^ r) (T (b i)))))) *
        (∑' i, RCLike.re (inner ℂ (((T ^ n₂) * B * T ^ e) (T (b i)))
          ((T ^ t) (((T ^ n₂) * B * T ^ e) (T (b i)))))) ∧
      HasSum (fun i => inner ℂ (b i) ((T ^ (r + 1)) (A ((T ^ (n₁ + t + n₁))
          (A' ((T ^ (r + 1)) (b i)))))))
        ((∑' i, RCLike.re (inner ℂ (((T ^ n₁) * A' * T ^ r) (T (b i)))
          ((T ^ t) (((T ^ n₁) * A' * T ^ r) (T (b i)))))) : ℝ) ∧
      HasSum (fun i => inner ℂ (b i) ((T ^ (e + 1)) (ContinuousLinearMap.adjoint B
          ((T ^ (n₂ + t + n₂)) (B ((T ^ (e + 1)) (b i)))))))
        ((∑' i, RCLike.re (inner ℂ (((T ^ n₂) * B * T ^ e) (T (b i)))
          ((T ^ t) (((T ^ n₂) * B * T ^ e) (T (b i)))))) : ℝ) := by
  have hTs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y) := hT.inner_left_eq_inner_right
  have hpow : ∀ (n : ℕ) (w : H), (T ^ n) (T w) = (T ^ (n + 1)) w := fun n w => by
    rw [pow_succ, ContinuousLinearMap.mul_apply]
  obtain ⟨u, hu⟩ : ∃ u : ι → H, u = fun i => ((T ^ n₁) * A' * T ^ r) (T (b i)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ι → H, v = fun i => ((T ^ n₂) * B * T ^ e) (T (b i)) := ⟨_, rfl⟩
  have hu' : ∀ i, u i = (T ^ n₁) (A' ((T ^ (r + 1)) (b i))) := fun i => by
    simp only [hu, ContinuousLinearMap.mul_apply, hpow]
  have hv' : ∀ i, v i = (T ^ n₂) (B ((T ^ (e + 1)) (b i))) := fun i => by
    simp only [hv, ContinuousLinearMap.mul_apply, hpow]
  have key : ∀ (n : ℕ) (z : H), inner ℂ ((T ^ n) z) ((T ^ t) ((T ^ n) z)) =
      inner ℂ z ((T ^ (n + t + n)) z) := fun n z => by
    rw [HB096.pow_symm T hTs, pow_add, pow_add, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply]
  have hpt : ∀ i, inner ℂ (b i) ((T ^ (r + 1)) (A ((T ^ d) (B ((T ^ (e + 1)) (b i)))))) =
      inner ℂ (u i) ((T ^ t) (v i)) := fun i => by
    have hd' : T ^ d = T ^ n₁ * (T ^ t * T ^ n₂) := by rw [← pow_add, ← pow_add, ← hd, add_assoc]
    rw [hu', hv', ← HB096.pow_symm T hTs, hA, ContinuousLinearMap.adjoint_inner_right, hd',
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ← HB096.pow_symm T hTs]
  have hus : Summable fun i => ‖u i‖ ^ 2 := by rw [hu]; exact summable_sq_comp _ T b hS
  have hvs : Summable fun i => ‖v i‖ ^ 2 := by rw [hv]; exact summable_sq_comp _ T b hS
  obtain ⟨hxs, hys, -, hle⟩ := pos_cs_tsum (T ^ t) hP u v hus hvs
  have hW' : HasSum (fun i => inner ℂ (u i) ((T ^ t) (v i))) W := by simpa only [hpt] using hW
  have r1 : ‖W‖ ^ 2 ≤ (∑' i, RCLike.re (inner ℂ (u i) ((T ^ t) (u i)))) *
      (∑' i, RCLike.re (inner ℂ (v i) ((T ^ t) (v i)))) := by rwa [hW'.tsum_eq] at hle
  have r2 : HasSum (fun i => inner ℂ (b i) ((T ^ (r + 1)) (A ((T ^ (n₁ + t + n₁))
      (A' ((T ^ (r + 1)) (b i)))))))
      ((∑' i, RCLike.re (inner ℂ (u i) ((T ^ t) (u i)))) : ℝ) := by
    have e1 : ∀ i, inner ℂ (b i) ((T ^ (r + 1)) (A ((T ^ (n₁ + t + n₁))
        (A' ((T ^ (r + 1)) (b i)))))) = ((RCLike.re (inner ℂ (u i) ((T ^ t) (u i))) : ℝ) : ℂ) :=
      fun i => by
        rw [form_real _ hP, hu', key, ← HB096.pow_symm T hTs, hA,
          ContinuousLinearMap.adjoint_inner_right]
    simp only [e1]
    exact Complex.hasSum_ofReal.mpr hxs.hasSum
  have r3 : HasSum (fun i => inner ℂ (b i) ((T ^ (e + 1)) (ContinuousLinearMap.adjoint B
      ((T ^ (n₂ + t + n₂)) (B ((T ^ (e + 1)) (b i)))))))
      ((∑' i, RCLike.re (inner ℂ (v i) ((T ^ t) (v i)))) : ℝ) := by
    have e2 : ∀ i, inner ℂ (b i) ((T ^ (e + 1)) (ContinuousLinearMap.adjoint B
        ((T ^ (n₂ + t + n₂)) (B ((T ^ (e + 1)) (b i)))))) =
        ((RCLike.re (inner ℂ (v i) ((T ^ t) (v i))) : ℝ) : ℂ) := fun i => by
      rw [form_real _ hP, hv', key, ← HB096.pow_symm T hTs,
        ContinuousLinearMap.adjoint_inner_right]
    simp only [e2]
    exact Complex.hasSum_ofReal.mpr hys.hasSum
  subst hu hv
  exact ⟨r1, r2, r3⟩

end HB096
