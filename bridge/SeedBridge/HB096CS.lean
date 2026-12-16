import HB095Smear

/-! # HB-096r (C, abstract): Cauchy–Schwarz for the gapped trace, positive forms `Q_L`, `Q_R` -/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

noncomputable section

namespace HB096

open scoped InnerProductSpace

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Cauchy–Schwarz for `Σᵢ ⟪fᵢ, gᵢ⟫` with square-summable norms. -/
theorem cs_tsum (f g : ι → H) (hf : Summable fun i => ‖f i‖ ^ 2)
    (hg : Summable fun i => ‖g i‖ ^ 2) :
    Summable (fun i => inner ℂ (f i) (g i)) ∧
      ‖∑' i, inner ℂ (f i) (g i)‖ ^ 2 ≤ (∑' i, ‖f i‖ ^ 2) * (∑' i, ‖g i‖ ^ 2) := by
  have hfg : Summable fun i => ‖f i‖ * ‖g i‖ :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun i => by nlinarith [sq_nonneg (‖f i‖ - ‖g i‖)]) ((hf.add hg).div_const 2)
  have hin : Summable fun i => ‖inner ℂ (f i) (g i)‖ :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => norm_inner_le_norm _ _) hfg
  refine ⟨hin.of_norm, ?_⟩
  have h1 : ‖∑' i, inner ℂ (f i) (g i)‖ ≤ ∑' i, ‖f i‖ * ‖g i‖ :=
    (norm_tsum_le_tsum_norm hin).trans
      (hin.tsum_le_tsum (fun i => norm_inner_le_norm _ _) hfg)
  have h2 : ∑' i, ‖f i‖ * ‖g i‖ ≤ √(∑' i, ‖f i‖ ^ 2) * √(∑' i, ‖g i‖ ^ 2) := by
    refine hfg.tsum_le_of_sum_le fun s => ?_
    refine (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt (hf.sum_le_tsum s fun i _ => sq_nonneg _))
      (Real.sqrt_le_sqrt (hg.sum_le_tsum s fun i _ => sq_nonneg _)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have h0 : 0 ≤ ∑' i, ‖f i‖ ^ 2 := tsum_nonneg fun i => sq_nonneg _
  have h0' : 0 ≤ ∑' i, ‖g i‖ ^ 2 := tsum_nonneg fun i => sq_nonneg _
  calc ‖∑' i, inner ℂ (f i) (g i)‖ ^ 2 ≤ (√(∑' i, ‖f i‖ ^ 2) * √(∑' i, ‖g i‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    _ = (∑' i, ‖f i‖ ^ 2) * (∑' i, ‖g i‖ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt h0, Real.sq_sqrt h0']

theorem pow_symm (T : H →L[ℂ] H) (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)) (n : ℕ)
    (x y : H) : inner ℂ ((T ^ n) x) y = inner ℂ x ((T ^ n) y) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ih, hT]
    rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← pow_succ, ← pow_succ']

theorem summable_sq_comp (X T : H →L[ℂ] H) (b : ι → H) (hS : Summable fun i => ‖T (b i)‖ ^ 2) :
    Summable fun i => ‖X (T (b i))‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun i => sq_nonneg _)
    (fun i => by
      rw [show ‖X‖ ^ 2 * ‖T (b i)‖ ^ 2 = (‖X‖ * ‖T (b i)‖) ^ 2 by ring]
      exact pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm _) 2)
    (hS.mul_left (‖X‖ ^ 2))

/-- **Reflected trace and positive forms.** If `A = A'†`, `T` is symmetric and
`Σ ‖T bᵢ‖² < ∞`, then for `j ≤ d`, with `X = T^j A' T`, `Y = T^{d-j} B T^e`:
`⟪bᵢ, T² A T^d B T^{e+1} bᵢ⟫ = ⟪X T bᵢ, Y T bᵢ⟫`, `Q_L = Σ ‖X T bᵢ‖²`, `Q_R = Σ ‖Y T bᵢ‖²` are
finite and `|W|² ≤ Q_L Q_R`. -/
theorem trace_cs (b : HilbertBasis ι ℂ H) (T A A' B : H →L[ℂ] H)
    (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)) (hA : A = ContinuousLinearMap.adjoint A')
    {d j e : ℕ} (hj : j ≤ d) (hS : Summable fun i => ‖T (b i)‖ ^ 2) {W : ℂ}
    (hW : HasSum (fun i => inner ℂ (b i) ((T ^ (1 + 1)) (A ((T ^ d) (B ((T ^ (e + 1)) (b i)))))))
      W) :
    HasSum (fun i => inner ℂ (((T ^ j) * A' * T) (T (b i))) (((T ^ (d - j)) * B * T ^ e) (T (b i))))
        W ∧
      Summable (fun i => ‖((T ^ j) * A' * T) (T (b i))‖ ^ 2) ∧
      Summable (fun i => ‖((T ^ (d - j)) * B * T ^ e) (T (b i))‖ ^ 2) ∧
      ‖W‖ ^ 2 ≤ (∑' i, ‖((T ^ j) * A' * T) (T (b i))‖ ^ 2) *
        (∑' i, ‖((T ^ (d - j)) * B * T ^ e) (T (b i))‖ ^ 2) := by
  have hpt : ∀ i, inner ℂ (b i) ((T ^ (1 + 1)) (A ((T ^ d) (B ((T ^ (e + 1)) (b i)))))) =
      inner ℂ (((T ^ j) * A' * T) (T (b i))) (((T ^ (d - j)) * B * T ^ e) (T (b i))) := by
    intro i
    have hd : T ^ d = T ^ j * T ^ (d - j) := by rw [← pow_add]; congr 1; omega
    have he : (T ^ (e + 1)) (b i) = (T ^ e) (T (b i)) := by
      rw [pow_succ, ContinuousLinearMap.mul_apply]
    have h2 : (T ^ (1 + 1)) (b i) = T (T (b i)) := by
      rw [pow_succ, pow_one, ContinuousLinearMap.mul_apply]
    rw [← pow_symm T hT, h2, hA, ContinuousLinearMap.adjoint_inner_right, hd,
      ContinuousLinearMap.mul_apply, ← pow_symm T hT, he]
    simp only [ContinuousLinearMap.mul_apply]
  have hX := summable_sq_comp ((T ^ j) * A' * T) T b hS
  have hY := summable_sq_comp ((T ^ (d - j)) * B * T ^ e) T b hS
  have hW' : HasSum (fun i => inner ℂ (((T ^ j) * A' * T) (T (b i)))
      (((T ^ (d - j)) * B * T ^ e) (T (b i)))) W := by
    simpa only [hpt] using hW
  refine ⟨hW', hX, hY, ?_⟩
  have := (cs_tsum _ _ hX hY).2
  rwa [hW'.tsum_eq] at this

/-- `‖X v‖² = ⟪v, X† X v⟫`: the positive forms are traces. -/
theorem norm_sq_eq_inner_adjoint (X : H →L[ℂ] H) (v : H) :
    ((‖X v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v ((ContinuousLinearMap.adjoint X) (X v)) := by
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

end HB096
