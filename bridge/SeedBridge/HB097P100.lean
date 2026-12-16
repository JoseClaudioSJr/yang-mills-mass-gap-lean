import Mathlib

/-! # HB-107 port of the abstract HB-100 spectral lemmas (from ENVIAR_hb100/src/HB100.lean and
the helpers `posCore`, `pos_cs` (HB096D3) and `pow_symm` (HB096CS) of ENVIAR_hb096r), renamed into
namespace `HB097P`. Pure Hilbert-space statements; no Yang–Mills input. -/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

noncomputable section

namespace HB097P

open scoped InnerProductSpace

section Helpers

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

theorem pow_symm (T : H →L[ℂ] H) (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)) (n : ℕ)
    (x y : H) : inner ℂ ((T ^ n) x) y = inner ℂ x ((T ^ n) y) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ih, hT]
    rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← pow_succ, ← pow_succ']

end Helpers


/-! # HB-100 (abstract): exact vacuum–excited–thermal decomposition and its bounds

Setting: a Hilbert basis `b` of eigenvectors of a symmetric `K`, eigenvalues `λᵢ ≥ 0`, a top index
`i0` with `λ_{i0} = 1` (`Ω = b i0`). The spectral gap `λᵢ ≤ ρ` (`i ≠ i0`) enters **only** as an
explicit hypothesis of `vac_excited_bound` (the conditional input of the seed). -/



section P100

open scoped InnerProductSpace

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## Real Cauchy–Schwarz for series -/

theorem sqrt_cs {p q : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i) (hp : Summable p)
    (hq : Summable q) :
    Summable (fun i => √(p i) * √(q i)) ∧
      ∑' i, √(p i) * √(q i) ≤ √(∑' i, p i) * √(∑' i, q i) := by
  have hsq : ∀ i, √(p i) * √(q i) ≤ (p i + q i) / 2 := fun i => by
    nlinarith [sq_nonneg (√(p i) - √(q i)), Real.sq_sqrt (hp0 i), Real.sq_sqrt (hq0 i)]
  have hs : Summable fun i => √(p i) * √(q i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      hsq ((hp.add hq).div_const 2)
  refine ⟨hs, hs.tsum_le_of_sum_le fun s => ?_⟩
  refine (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans ?_
  have ex : ∑ i ∈ s, √(p i) ^ 2 = ∑ i ∈ s, p i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hp0 i)
  have ey : ∑ i ∈ s, √(q i) ^ 2 = ∑ i ∈ s, q i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hq0 i)
  rw [ex, ey]
  exact mul_le_mul (Real.sqrt_le_sqrt (hp.sum_le_tsum s fun i _ => hp0 i))
    (Real.sqrt_le_sqrt (hq.sum_le_tsum s fun i _ => hq0 i)) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

/-! ## Spectral calculus in the eigenbasis -/

variable (b : HilbertBasis ι ℂ H) (K : H →L[ℂ] H) (lam : ι → ℝ)

theorem pow_eigen (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (n : ℕ) (i : ι) :
    (K ^ n) (b i) = ((lam i ^ n : ℝ) : ℂ) • b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, hK, smul_smul]
    push_cast; ring_nf

theorem inner_basis_pow (hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y))
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (n : ℕ) (i : ι) (y : H) :
    inner ℂ (b i) ((K ^ n) y) = ((lam i ^ n : ℝ) : ℂ) * inner ℂ (b i) y := by
  rw [← HB097P.pow_symm K hKs, pow_eigen b K lam hK, inner_smul_left, Complex.conj_ofReal]

/-- `⟪x, Kⁿ x⟫ = Σⱼ λⱼⁿ |⟪bⱼ, x⟫|²`. -/
theorem form_hasSum (hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y))
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (n : ℕ) (x : H) :
    HasSum (fun j => lam j ^ n * ‖inner ℂ (b j) x‖ ^ 2) (RCLike.re (inner ℂ x ((K ^ n) x))) := by
  have h := (b.hasSum_inner_mul_inner x ((K ^ n) x)).mapL Complex.reCLM
  refine h.congr_fun fun j => ?_
  simp only [Complex.reCLM_apply]
  rw [inner_basis_pow b K lam hKs hK, ← inner_conj_symm x (b j), mul_left_comm,
    Complex.re_ofReal_mul, RCLike.conj_mul]
  norm_cast

theorem pow_isPositive (hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y))
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (hl0 : ∀ i, 0 ≤ lam i) (n : ℕ) :
    (K ^ n).IsPositive := by
  refine ⟨fun x y => HB097P.pow_symm K hKs n x y, fun x => ?_⟩
  show 0 ≤ RCLike.re (inner ℂ ((K ^ n) x) x)
  rw [HB097P.pow_symm K hKs]
  exact (form_hasSum b K lam hKs hK n x).nonneg fun j =>
    mul_nonneg (pow_nonneg (hl0 j) n) (sq_nonneg _)

/-- `λᵢᵘ ⟪bᵢ, X bᵢ⟫ = ⟪bᵢ, Kᵘ X bᵢ⟫`: the diagonal of a padded trace. -/
theorem diag_pow (hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y))
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (u : ℕ) (X : H →L[ℂ] H) (i : ι) :
    inner ℂ (b i) ((K ^ u) (X (b i))) = ((lam i ^ u : ℝ) : ℂ) * inner ℂ (b i) (X (b i)) :=
  inner_basis_pow b K lam hKs hK u i _

variable (i0 : ι)

/-! ## 1. Exact decomposition -/

/-- **`HB097P.trace_vac_thermal_split`.** `W = V + E + R` with `V = ⟪Ω,AΩ⟫⟪Ω,BΩ⟫`,
`E = ⟪Ω, A K^d B Ω⟫ − V`, `R = Σ_{i ≠ i0} λᵢ^g ⟪bᵢ, A K^d B bᵢ⟫` (a convergent series). -/
theorem trace_vac_thermal_split (hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y))
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (hi0 : lam i0 = 1) [DecidableEq ι]
    (A B : H →L[ℂ] H) (g d : ℕ) {W : ℂ}
    (hW : HasSum (fun i => inner ℂ (b i) ((K ^ g) (A ((K ^ d) (B (b i)))))) W) :
    HasSum (Function.update (fun i => ((lam i ^ g : ℝ) : ℂ) *
        inner ℂ (b i) (A ((K ^ d) (B (b i))))) i0 0)
      (W - inner ℂ (b i0) (A ((K ^ d) (B (b i0))))) ∧
    W = inner ℂ (b i0) (A (b i0)) * inner ℂ (b i0) (B (b i0)) +
      (inner ℂ (b i0) (A ((K ^ d) (B (b i0)))) -
        inner ℂ (b i0) (A (b i0)) * inner ℂ (b i0) (B (b i0))) +
      (W - inner ℂ (b i0) (A ((K ^ d) (B (b i0))))) := by
  have hW' : HasSum (fun i => ((lam i ^ g : ℝ) : ℂ) * inner ℂ (b i) (A ((K ^ d) (B (b i))))) W :=
    hW.congr_fun fun i => (inner_basis_pow b K lam hKs hK g i _).symm
  have := hW'.update i0 0
  refine ⟨?_, by ring⟩
  have e : W - inner ℂ (b i0) (A ((K ^ d) (B (b i0)))) =
      0 - ((lam i0 ^ g : ℝ) : ℂ) * inner ℂ (b i0) (A ((K ^ d) (B (b i0)))) + W := by
    rw [hi0]; simp only [one_pow, Complex.ofReal_one, one_mul]; ring
  rw [e]; exact this

/-! ## 2. Excited vacuum part -/

/-- **`HB097P.vac_excited_bound`.** Under the gap `λⱼ ≤ ρ` (`j ≠ i0`) and `d₀ ≤ d`:
`|⟪Ω, A K^d B Ω⟫ − ⟪Ω,AΩ⟫⟪Ω,BΩ⟫| ≤ ρ^{d−d₀} √⟪A†Ω, K^{d₀} A†Ω⟫ √⟪BΩ, K^{d₀} BΩ⟫`. -/
theorem vac_excited_bound (hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y))
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (hl0 : ∀ i, 0 ≤ lam i) (hi0 : lam i0 = 1)
    [DecidableEq ι] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ j, j ≠ i0 → lam j ≤ ρ) (A B : H →L[ℂ] H)
    {d d₀ : ℕ} (hd : d₀ ≤ d) :
    ‖inner ℂ (b i0) (A ((K ^ d) (B (b i0)))) -
        inner ℂ (b i0) (A (b i0)) * inner ℂ (b i0) (B (b i0))‖ ≤
      ρ ^ (d - d₀) * (√(RCLike.re (inner ℂ (ContinuousLinearMap.adjoint A (b i0))
          ((K ^ d₀) (ContinuousLinearMap.adjoint A (b i0))))) *
        √(RCLike.re (inner ℂ (B (b i0)) ((K ^ d₀) (B (b i0)))))) := by
  obtain ⟨x, hx⟩ : ∃ x, x = ContinuousLinearMap.adjoint A (b i0) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = B (b i0) := ⟨_, rfl⟩
  rw [← hx, ← hy]
  have hAx : ∀ z, inner ℂ (b i0) (A z) = inner ℂ x z := fun z => by
    rw [hx, ContinuousLinearMap.adjoint_inner_left]
  have hp := form_hasSum b K lam hKs hK d₀ x
  have hq := form_hasSum b K lam hKs hK d₀ y
  obtain ⟨hpq, hle⟩ := sqrt_cs (fun j => mul_nonneg (pow_nonneg (hl0 j) d₀) (sq_nonneg _))
    (fun j => mul_nonneg (pow_nonneg (hl0 j) d₀) (sq_nonneg _)) hp.summable hq.summable
  rw [hp.tsum_eq, hq.tsum_eq] at hle
  have hf := b.hasSum_inner_mul_inner x ((K ^ d) y)
  have hu := hf.update i0 0
  have hval : (0 : ℂ) - inner ℂ x (b i0) * inner ℂ (b i0) ((K ^ d) y) + inner ℂ x ((K ^ d) y) =
      inner ℂ (b i0) (A ((K ^ d) y)) - inner ℂ (b i0) (A (b i0)) * inner ℂ (b i0) y := by
    rw [hAx, hAx, inner_basis_pow b K lam hKs hK, hi0]
    simp only [one_pow, Complex.ofReal_one, one_mul]
    ring
  rw [hval] at hu
  have hbound : ∀ j, ‖Function.update (fun j => inner ℂ x (b j) * inner ℂ (b j) ((K ^ d) y)) i0 0 j‖
      ≤ ρ ^ (d - d₀) * (√(lam j ^ d₀ * ‖inner ℂ (b j) x‖ ^ 2) *
        √(lam j ^ d₀ * ‖inner ℂ (b j) y‖ ^ 2)) := fun j => by
    by_cases hj : j = i0
    · subst hj
      simp only [Function.update_self, norm_zero]
      positivity
    · rw [Function.update_of_ne hj, norm_mul, inner_basis_pow b K lam hKs hK, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hl0 j) d), norm_inner_symm,
        Real.sqrt_mul (pow_nonneg (hl0 j) d₀), Real.sqrt_mul (pow_nonneg (hl0 j) d₀),
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      have hs : √(lam j ^ d₀) * √(lam j ^ d₀) = lam j ^ d₀ :=
        Real.mul_self_sqrt (pow_nonneg (hl0 j) d₀)
      have hpow : lam j ^ d = lam j ^ (d - d₀) * lam j ^ d₀ := by
        rw [← pow_add]; congr 1; omega
      have hlr : lam j ^ (d - d₀) ≤ ρ ^ (d - d₀) := pow_le_pow_left₀ (hl0 j) (hρ j hj) _
      have h0 : 0 ≤ lam j ^ d₀ * (‖inner ℂ (b j) x‖ * ‖inner ℂ (b j) y‖) :=
        mul_nonneg (pow_nonneg (hl0 j) d₀) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      calc ‖inner ℂ (b j) x‖ * (lam j ^ d * ‖inner ℂ (b j) y‖)
          = lam j ^ (d - d₀) * (lam j ^ d₀ * (‖inner ℂ (b j) x‖ * ‖inner ℂ (b j) y‖)) := by
            rw [hpow]; ring
        _ ≤ ρ ^ (d - d₀) * (lam j ^ d₀ * (‖inner ℂ (b j) x‖ * ‖inner ℂ (b j) y‖)) :=
            mul_le_mul_of_nonneg_right hlr h0
        _ = ρ ^ (d - d₀) * (√(lam j ^ d₀) * ‖inner ℂ (b j) x‖ *
              (√(lam j ^ d₀) * ‖inner ℂ (b j) y‖)) := by
            congr 1; rw [mul_mul_mul_comm, hs]
  have hsn : Summable fun j =>
      ‖Function.update (fun j => inner ℂ x (b j) * inner ℂ (b j) ((K ^ d) y)) i0 0 j‖ :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) hbound (hpq.mul_left _)
  calc ‖inner ℂ (b i0) (A ((K ^ d) y)) - inner ℂ (b i0) (A (b i0)) * inner ℂ (b i0) y‖
      = ‖∑' j, Function.update (fun j => inner ℂ x (b j) * inner ℂ (b j) ((K ^ d) y)) i0 0 j‖ := by
        rw [hu.tsum_eq]
    _ ≤ ∑' j, ‖Function.update (fun j => inner ℂ x (b j) * inner ℂ (b j) ((K ^ d) y)) i0 0 j‖ :=
        norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' j, ρ ^ (d - d₀) * (√(lam j ^ d₀ * ‖inner ℂ (b j) x‖ ^ 2) *
          √(lam j ^ d₀ * ‖inner ℂ (b j) y‖ ^ 2)) := hsn.tsum_le_tsum hbound (hpq.mul_left _)
    _ = ρ ^ (d - d₀) * ∑' j, (√(lam j ^ d₀ * ‖inner ℂ (b j) x‖ ^ 2) *
          √(lam j ^ d₀ * ‖inner ℂ (b j) y‖ ^ 2)) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (pow_nonneg hρ0 _)

/-! ## Diagonal tools -/

theorem diag_le_form (hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y))
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (hl0 : ∀ i, 0 ≤ lam i) (v : ℕ) (C : H →L[ℂ] H)
    (i : ι) :
    lam i ^ v * (RCLike.re (inner ℂ (b i) (C (b i)))) ^ 2 ≤
      RCLike.re (inner ℂ (C (b i)) ((K ^ v) (C (b i)))) := by
  have h := form_hasSum b K lam hKs hK v (C (b i))
  have h1 : lam i ^ v * ‖inner ℂ (b i) (C (b i))‖ ^ 2 ≤
      RCLike.re (inner ℂ (C (b i)) ((K ^ v) (C (b i)))) :=
    h.summable.le_tsum i (fun j _ => mul_nonneg (pow_nonneg (hl0 j) v) (sq_nonneg _)) |>.trans
      (le_of_eq h.tsum_eq)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hl0 i) v)) h1
  have := RCLike.abs_re_le_norm (inner ℂ (b i) (C (b i)))
  nlinarith [abs_nonneg (RCLike.re (inner ℂ (b i) (C (b i)))),
    sq_abs (RCLike.re (inner ℂ (b i) (C (b i))))]

/-! ## 3. Thermal part with two four-slab moments -/

/-- **`HB097P.thermal_four_slab_bound`.** With `c^A_i = ⟪A†bᵢ, K^d A†bᵢ⟫`, `c^B_i = ⟪Bbᵢ, K^d Bbᵢ⟫`,
`g_A + g_B = 2g`, `2g_A = l + u_A + v_A`, `2g_B = l + u_B + v_B`:
`|R|² ≤ τ · √(h_A h_B)` with `τ = Σ_{i≠i0} λᵢ^l` and the four-slab traces
`h_A = Σᵢ λᵢ^{u_A} ⟪C_A bᵢ, K^{v_A} C_A bᵢ⟫ = Tr(K^{u_A} C_A K^{v_A} C_A)`, `C_A = A K^d A†`
(and likewise `C_B = B† K^d B`). -/
theorem thermal_four_slab_bound (hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y))
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (hl0 : ∀ i, 0 ≤ lam i) [DecidableEq ι]
    (A B : H →L[ℂ] H) {g d l gA gB uA vA uB vB : ℕ} (hg : gA + gB = 2 * g)
    (hA2 : 2 * gA = l + (uA + vA)) (hB2 : 2 * gB = l + (uB + vB))
    (hZ : Summable fun i => lam i ^ l)
    (hHA : Summable fun i => lam i ^ uA *
      RCLike.re (inner ℂ ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i))
        ((K ^ vA) ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i)))))
    (hHB : Summable fun i => lam i ^ uB *
      RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i))
        ((K ^ vB) ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i))))) :
    Summable (Function.update (fun i => ((lam i ^ g : ℝ) : ℂ) *
        inner ℂ (b i) (A ((K ^ d) (B (b i))))) i0 0) ∧
    ‖∑' i, Function.update (fun i => ((lam i ^ g : ℝ) : ℂ) *
        inner ℂ (b i) (A ((K ^ d) (B (b i))))) i0 0 i‖ ^ 2 ≤
      (∑' i, Function.update (fun i => lam i ^ l) i0 0 i) *
        √((∑' i, lam i ^ uA *
          RCLike.re (inner ℂ ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i))
            ((K ^ vA) ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i))))) *
         (∑' i, lam i ^ uB *
          RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i))
            ((K ^ vB) ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i)))))) := by
  have hPd := pow_isPositive b K lam hKs hK hl0 d
  set cA : ι → ℝ := fun i => RCLike.re (inner ℂ (ContinuousLinearMap.adjoint A (b i))
    ((K ^ d) (ContinuousLinearMap.adjoint A (b i)))) with hcA
  set cB : ι → ℝ := fun i => RCLike.re (inner ℂ (B (b i)) ((K ^ d) (B (b i)))) with hcB
  have hcA0 : ∀ i, 0 ≤ cA i := fun i => hPd.re_inner_nonneg_right _
  have hcB0 : ∀ i, 0 ≤ cB i := fun i => hPd.re_inner_nonneg_right _
  -- the diagonal of `C_A`, `C_B`
  have hdA : ∀ i, RCLike.re (inner ℂ (b i) ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i))) =
      cA i := fun i => by
    simp only [ContinuousLinearMap.mul_apply, hcA]
    rw [← ContinuousLinearMap.adjoint_inner_left]
  have hdB : ∀ i, RCLike.re (inner ℂ (b i) ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i))) =
      cB i := fun i => by
    simp only [ContinuousLinearMap.mul_apply, hcB]
    rw [ContinuousLinearMap.adjoint_inner_right]
  -- `q_i = λ^{u+v} c_i² ≤ h-term`
  have hqA : ∀ i, lam i ^ (uA + vA) * cA i ^ 2 ≤ lam i ^ uA *
      RCLike.re (inner ℂ ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i))
        ((K ^ vA) ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i)))) := fun i => by
    rw [pow_add, mul_assoc, ← hdA]
    exact mul_le_mul_of_nonneg_left (diag_le_form b K lam hKs hK hl0 vA _ i)
      (pow_nonneg (hl0 i) _)
  have hqB : ∀ i, lam i ^ (uB + vB) * cB i ^ 2 ≤ lam i ^ uB *
      RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i))
        ((K ^ vB) ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i)))) := fun i => by
    rw [pow_add, mul_assoc, ← hdB]
    exact mul_le_mul_of_nonneg_left (diag_le_form b K lam hKs hK hl0 vB _ i)
      (pow_nonneg (hl0 i) _)
  have hq0A : ∀ i, 0 ≤ lam i ^ (uA + vA) * cA i ^ 2 := fun i =>
    mul_nonneg (pow_nonneg (hl0 i) _) (sq_nonneg _)
  have hq0B : ∀ i, 0 ≤ lam i ^ (uB + vB) * cB i ^ 2 := fun i =>
    mul_nonneg (pow_nonneg (hl0 i) _) (sq_nonneg _)
  have hqsA := Summable.of_nonneg_of_le hq0A hqA hHA
  have hqsB := Summable.of_nonneg_of_le hq0B hqB hHB
  have htau0 : ∀ i, 0 ≤ Function.update (fun i => lam i ^ l) i0 0 i := fun i => by
    by_cases h : i = i0
    · subst h; simp
    · rw [Function.update_of_ne h]; exact pow_nonneg (hl0 i) l
  have htau : Summable (Function.update (fun i => lam i ^ l) i0 0) :=
    Summable.of_nonneg_of_le htau0 (fun i => by
      by_cases h : i = i0
      · subst h; simp; exact pow_nonneg (hl0 _) l
      · rw [Function.update_of_ne h]) hZ
  obtain ⟨hsA, hleA⟩ := sqrt_cs htau0 hq0A htau hqsA
  obtain ⟨hsB, hleB⟩ := sqrt_cs htau0 hq0B htau hqsB
  -- `p^A_i = 1_{i≠i0} λ^{g_A} c^A_i = √τᵢ √qᵢ`
  have hpA : ∀ i, Function.update (fun i => lam i ^ gA * cA i) i0 0 i ≤
      √(Function.update (fun i => lam i ^ l) i0 0 i) * √(lam i ^ (uA + vA) * cA i ^ 2) := by
    intro i
    by_cases h : i = i0
    · subst h; simp only [Function.update_self]; positivity
    · rw [Function.update_of_ne h, Function.update_of_ne h, ← Real.sqrt_mul (pow_nonneg (hl0 i) l),
        ← mul_assoc, ← pow_add, ← hA2, mul_comm 2 gA, pow_mul, ← mul_pow,
        Real.sqrt_sq (mul_nonneg (pow_nonneg (hl0 i) _) (hcA0 i))]
  have hpB : ∀ i, Function.update (fun i => lam i ^ gB * cB i) i0 0 i ≤
      √(Function.update (fun i => lam i ^ l) i0 0 i) * √(lam i ^ (uB + vB) * cB i ^ 2) := by
    intro i
    by_cases h : i = i0
    · subst h; simp only [Function.update_self]; positivity
    · rw [Function.update_of_ne h, Function.update_of_ne h, ← Real.sqrt_mul (pow_nonneg (hl0 i) l),
        ← mul_assoc, ← pow_add, ← hB2, mul_comm 2 gB, pow_mul, ← mul_pow,
        Real.sqrt_sq (mul_nonneg (pow_nonneg (hl0 i) _) (hcB0 i))]
  have hpA0 : ∀ i, 0 ≤ Function.update (fun i => lam i ^ gA * cA i) i0 0 i := fun i => by
    by_cases h : i = i0
    · subst h; simp
    · rw [Function.update_of_ne h]; exact mul_nonneg (pow_nonneg (hl0 i) _) (hcA0 i)
  have hpB0 : ∀ i, 0 ≤ Function.update (fun i => lam i ^ gB * cB i) i0 0 i := fun i => by
    by_cases h : i = i0
    · subst h; simp
    · rw [Function.update_of_ne h]; exact mul_nonneg (pow_nonneg (hl0 i) _) (hcB0 i)
  have hpsA := Summable.of_nonneg_of_le hpA0 hpA hsA
  have hpsB := Summable.of_nonneg_of_le hpB0 hpB hsB
  have hSA : ∑' i, Function.update (fun i => lam i ^ gA * cA i) i0 0 i ≤
      √(∑' i, Function.update (fun i => lam i ^ l) i0 0 i) *
        √(∑' i, lam i ^ (uA + vA) * cA i ^ 2) := (hpsA.tsum_le_tsum hpA hsA).trans hleA
  have hSB : ∑' i, Function.update (fun i => lam i ^ gB * cB i) i0 0 i ≤
      √(∑' i, Function.update (fun i => lam i ^ l) i0 0 i) *
        √(∑' i, lam i ^ (uB + vB) * cB i ^ 2) := (hpsB.tsum_le_tsum hpB hsB).trans hleB
  have hhA : ∑' i, lam i ^ (uA + vA) * cA i ^ 2 ≤ ∑' i, lam i ^ uA *
      RCLike.re (inner ℂ ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i))
        ((K ^ vA) ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i)))) :=
    hqsA.tsum_le_tsum hqA hHA
  have hhB : ∑' i, lam i ^ (uB + vB) * cB i ^ 2 ≤ ∑' i, lam i ^ uB *
      RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i))
        ((K ^ vB) ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i)))) :=
    hqsB.tsum_le_tsum hqB hHB
  -- the R-terms
  obtain ⟨hRs, hRle⟩ := sqrt_cs hpA0 hpB0 hpsA hpsB
  have hterm : ∀ i, ‖Function.update (fun i => ((lam i ^ g : ℝ) : ℂ) *
      inner ℂ (b i) (A ((K ^ d) (B (b i))))) i0 0 i‖ ≤
      √(Function.update (fun i => lam i ^ gA * cA i) i0 0 i) *
        √(Function.update (fun i => lam i ^ gB * cB i) i0 0 i) := fun i => by
    by_cases h : i = i0
    · subst h; simp only [Function.update_self, norm_zero]; positivity
    · rw [Function.update_of_ne h, Function.update_of_ne h, Function.update_of_ne h, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hl0 i) g),
        ← ContinuousLinearMap.adjoint_inner_left]
      have hcs := HB097P.pos_cs (K ^ d) hPd (ContinuousLinearMap.adjoint A (b i)) (B (b i))
      have h1 : ‖inner ℂ (ContinuousLinearMap.adjoint A (b i)) ((K ^ d) (B (b i)))‖ ≤
          √(cA i) * √(cB i) := by
        rw [← Real.sqrt_mul (hcA0 i)]
        exact Real.le_sqrt_of_sq_le hcs
      have hg2 : lam i ^ gA * lam i ^ gB = (lam i ^ g) ^ 2 := by
        rw [← pow_add, hg, ← pow_mul, mul_comm]
      rw [← Real.sqrt_mul (mul_nonneg (pow_nonneg (hl0 i) _) (hcA0 i)),
        show lam i ^ gA * cA i * (lam i ^ gB * cB i) = (lam i ^ g) ^ 2 * (cA i * cB i) by
          rw [← hg2]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (hl0 i) _),
        Real.sqrt_mul (hcA0 i)]
      exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (hl0 i) g)
  have hRn : Summable fun i => ‖Function.update (fun i => ((lam i ^ g : ℝ) : ℂ) *
      inner ℂ (b i) (A ((K ^ d) (B (b i))))) i0 0 i‖ :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hterm hRs
  refine ⟨hRn.of_norm, ?_⟩
  have hR1 : ‖∑' i, Function.update (fun i => ((lam i ^ g : ℝ) : ℂ) *
      inner ℂ (b i) (A ((K ^ d) (B (b i))))) i0 0 i‖ ≤
      √(∑' i, Function.update (fun i => lam i ^ gA * cA i) i0 0 i) *
        √(∑' i, Function.update (fun i => lam i ^ gB * cB i) i0 0 i) :=
    (norm_tsum_le_tsum_norm hRn).trans ((hRn.tsum_le_tsum hterm hRs).trans hRle)
  have hT0 : 0 ≤ ∑' i, Function.update (fun i => lam i ^ l) i0 0 i := tsum_nonneg htau0
  have hA0' : 0 ≤ ∑' i, Function.update (fun i => lam i ^ gA * cA i) i0 0 i := tsum_nonneg hpA0
  have hB0' : 0 ≤ ∑' i, Function.update (fun i => lam i ^ gB * cB i) i0 0 i := tsum_nonneg hpB0
  have hqA0' : 0 ≤ ∑' i, lam i ^ (uA + vA) * cA i ^ 2 := tsum_nonneg hq0A
  have hqB0' : 0 ≤ ∑' i, lam i ^ (uB + vB) * cB i ^ 2 := tsum_nonneg hq0B
  calc _ ≤ (√(∑' i, Function.update (fun i => lam i ^ gA * cA i) i0 0 i) *
        √(∑' i, Function.update (fun i => lam i ^ gB * cB i) i0 0 i)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hR1 2
    _ = (∑' i, Function.update (fun i => lam i ^ gA * cA i) i0 0 i) *
        (∑' i, Function.update (fun i => lam i ^ gB * cB i) i0 0 i) := by
          rw [mul_pow, Real.sq_sqrt hA0', Real.sq_sqrt hB0']
    _ ≤ (√(∑' i, Function.update (fun i => lam i ^ l) i0 0 i) *
          √(∑' i, lam i ^ (uA + vA) * cA i ^ 2)) *
        (√(∑' i, Function.update (fun i => lam i ^ l) i0 0 i) *
          √(∑' i, lam i ^ (uB + vB) * cB i ^ 2)) :=
          mul_le_mul hSA hSB hB0' (by positivity)
    _ = (∑' i, Function.update (fun i => lam i ^ l) i0 0 i) *
        √((∑' i, lam i ^ (uA + vA) * cA i ^ 2) * (∑' i, lam i ^ (uB + vB) * cB i ^ 2)) := by
          rw [Real.sqrt_mul hqA0']
          have := Real.mul_self_sqrt hT0
          linear_combination (√(∑' i, lam i ^ (uA + vA) * cA i ^ 2) *
            √(∑' i, lam i ^ (uB + vB) * cB i ^ 2)) * this
    _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hT0
          exact mul_le_mul hhA hhB hqB0' (hqA0'.trans hhA)

/-! ## 4. One-insertion averages and the connected bound -/

theorem norm_inner_basis_self (i : ι) : inner ℂ (b i) (b i) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp

/-- **One insertion.** With `c_i = ⟪Y bᵢ, K^{d₀} Y bᵢ⟫`, `S = Σ λᵢ^g cᵢ` (the reference two-slab
moment `Tr(K^g Y† K^{d₀} Y)`), `l = g + 2a + d₀` and `T_X = Tr(K^{g+a+d₀} X)`, `|⟪Ω,XΩ⟫| ≤ √S` and
`|T_X − ⟪Ω,XΩ⟫| ≤ √τ √S`, `τ = Σ_{i≠i0} λᵢ^l` (for `|⟪bᵢ,Xbᵢ⟫| = |⟪bᵢ,Ybᵢ⟫|`). -/
theorem single_insertion (hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y))
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (hl0 : ∀ i, 0 ≤ lam i) (hi0 : lam i0 = 1)
    [DecidableEq ι] (X Y : H →L[ℂ] H)
    (hXY : ∀ i, ‖inner ℂ (b i) (X (b i))‖ = ‖inner ℂ (b i) (Y (b i))‖) {l g a d₀ : ℕ}
    (hl : l = g + 2 * a + d₀) (hZ : Summable fun i => lam i ^ l)
    (hS : Summable fun i => lam i ^ g * RCLike.re (inner ℂ (Y (b i)) ((K ^ d₀) (Y (b i)))))
    {TX : ℂ} (hT : HasSum (fun i => inner ℂ (b i) ((K ^ (g + a + d₀)) (X (b i)))) TX) :
    ‖inner ℂ (b i0) (X (b i0))‖ ≤
        √(∑' i, lam i ^ g * RCLike.re (inner ℂ (Y (b i)) ((K ^ d₀) (Y (b i))))) ∧
      ‖TX - inner ℂ (b i0) (X (b i0))‖ ≤ √(∑' i, Function.update (fun i => lam i ^ l) i0 0 i) *
        √(∑' i, lam i ^ g * RCLike.re (inner ℂ (Y (b i)) ((K ^ d₀) (Y (b i))))) := by
  have hPd := pow_isPositive b K lam hKs hK hl0 d₀
  set c : ι → ℝ := fun i => RCLike.re (inner ℂ (Y (b i)) ((K ^ d₀) (Y (b i)))) with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => hPd.re_inner_nonneg_right _
  have key : ∀ i, (lam i ^ d₀) ^ 2 * ‖inner ℂ (b i) (Y (b i))‖ ^ 2 ≤ lam i ^ d₀ * c i := by
    intro i
    have h := HB097P.pos_cs (K ^ d₀) hPd (b i) (Y (b i))
    rw [inner_basis_pow b K lam hKs hK, inner_basis_pow b K lam hKs hK, norm_inner_basis_self,
      mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (hl0 i) _), mul_pow] at h
    have e : RCLike.re ((lam i ^ d₀ : ℝ) : ℂ) = lam i ^ d₀ := Complex.ofReal_re _
    rw [e] at h
    exact h
  have hS0 : ∀ i, 0 ≤ lam i ^ g * c i := fun i => mul_nonneg (pow_nonneg (hl0 i) _) (hc0 i)
  refine ⟨?_, ?_⟩
  · have h0 := key i0
    rw [hi0, one_pow, one_pow, one_mul, one_mul] at h0
    have hci : c i0 ≤ ∑' i, lam i ^ g * c i := by
      have := hS.le_tsum i0 (fun j _ => hS0 j)
      rwa [hi0, one_pow, one_mul] at this
    rw [hXY]
    exact Real.le_sqrt_of_sq_le (h0.trans hci)
  · have htau0 : ∀ i, 0 ≤ Function.update (fun i => lam i ^ l) i0 0 i := fun i => by
      by_cases h : i = i0
      · subst h; simp
      · rw [Function.update_of_ne h]; exact pow_nonneg (hl0 i) l
    have htau : Summable (Function.update (fun i => lam i ^ l) i0 0) :=
      Summable.of_nonneg_of_le htau0 (fun i => by
        by_cases h : i = i0
        · subst h; simp; exact pow_nonneg (hl0 _) l
        · rw [Function.update_of_ne h]) hZ
    obtain ⟨hpq, hle⟩ := sqrt_cs htau0 hS0 htau hS
    have hT' : HasSum (fun i => ((lam i ^ (g + a + d₀) : ℝ) : ℂ) * inner ℂ (b i) (X (b i))) TX :=
      hT.congr_fun fun i => (inner_basis_pow b K lam hKs hK _ i _).symm
    have hu := hT'.update i0 0
    have hval : (0 : ℂ) - ((lam i0 ^ (g + a + d₀) : ℝ) : ℂ) * inner ℂ (b i0) (X (b i0)) + TX =
        TX - inner ℂ (b i0) (X (b i0)) := by
      rw [hi0]; simp only [one_pow, Complex.ofReal_one, one_mul]; ring
    rw [hval] at hu
    have hterm : ∀ i, ‖Function.update (fun i => ((lam i ^ (g + a + d₀) : ℝ) : ℂ) *
        inner ℂ (b i) (X (b i))) i0 0 i‖ ≤
        √(Function.update (fun i => lam i ^ l) i0 0 i) * √(lam i ^ g * c i) := fun i => by
      by_cases h : i = i0
      · subst h; simp only [Function.update_self, norm_zero]; positivity
      · rw [Function.update_of_ne h, Function.update_of_ne h, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hl0 i) _), hXY,
          ← Real.sqrt_mul (pow_nonneg (hl0 i) l)]
        apply Real.le_sqrt_of_sq_le
        have e1 : (lam i ^ (g + a + d₀) * ‖inner ℂ (b i) (Y (b i))‖) ^ 2 =
            lam i ^ (2 * g + 2 * a) * ((lam i ^ d₀) ^ 2 * ‖inner ℂ (b i) (Y (b i))‖ ^ 2) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; rw [show (g + a + d₀) * 2 = (2 * g + 2 * a) + d₀ * 2 by ring,
            pow_add]; ring
        have e2 : lam i ^ l * (lam i ^ g * c i) = lam i ^ (2 * g + 2 * a) * (lam i ^ d₀ * c i) := by
          rw [hl]; rw [show g + 2 * a + d₀ = (g + 2 * a) + d₀ by ring]; simp only [pow_add, pow_mul]
          ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left (key i) (pow_nonneg (hl0 i) _)
    have hn : Summable fun i => ‖Function.update (fun i => ((lam i ^ (g + a + d₀) : ℝ) : ℂ) *
        inner ℂ (b i) (X (b i))) i0 0 i‖ :=
      Summable.of_nonneg_of_le (fun i => norm_nonneg _) hterm hpq
    rw [← hu.tsum_eq]
    exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hterm hpq).trans hle)

theorem tau_eq (hi0 : lam i0 = 1) [DecidableEq ι] {l : ℕ} {Z : ℝ}
    (hZ : HasSum (fun i => lam i ^ l) Z) :
    ∑' i, Function.update (fun i => lam i ^ l) i0 0 i = Z - 1 := by
  have := (hZ.update i0 0).tsum_eq
  rw [this, hi0]; ring

/-- **`HB097P.connected_bound`.** `|⟪Ω,AΩ⟫⟪Ω,BΩ⟫ Z − T_A T_B| ≤ (2τ + 2√τ) √S_A √S_B`, with
`T_A = Tr(K^{g_A+a+d₀} A)`, `T_B = Tr(K^{g_B+b'+d₀} B)`, `Z = Tr K^l = 1 + τ` and the reference
moments `S_A = Tr(K^{g_A} A K^{d₀} A†)`, `S_B = Tr(K^{g_B} B† K^{d₀} B)`. Dividing by `Z²`:
`|V/Z − ⟨A⟩⟨B⟩| ≤ (2τ+2√τ)/Z · √(M_A M_B)`. -/
theorem connected_bound (hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y))
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (hl0 : ∀ i, 0 ≤ lam i) (hi0 : lam i0 = 1)
    [DecidableEq ι] (A B : H →L[ℂ] H) {l gA gB a b' d₀ : ℕ}
    (hlA : l = gA + 2 * a + d₀) (hlB : l = gB + 2 * b' + d₀) {Z : ℝ}
    (hZ : HasSum (fun i => lam i ^ l) Z)
    (hSA : Summable fun i => lam i ^ gA * RCLike.re (inner ℂ (ContinuousLinearMap.adjoint A (b i))
      ((K ^ d₀) (ContinuousLinearMap.adjoint A (b i)))))
    (hSB : Summable fun i => lam i ^ gB * RCLike.re (inner ℂ (B (b i)) ((K ^ d₀) (B (b i)))))
    {TA TB : ℂ} (hTA : HasSum (fun i => inner ℂ (b i) ((K ^ (gA + a + d₀)) (A (b i)))) TA)
    (hTB : HasSum (fun i => inner ℂ (b i) ((K ^ (gB + b' + d₀)) (B (b i)))) TB) :
    ‖inner ℂ (b i0) (A (b i0)) * inner ℂ (b i0) (B (b i0)) * (Z : ℂ) - TA * TB‖ ≤
      (2 * (Z - 1) + 2 * √(Z - 1)) *
        (√(∑' i, lam i ^ gA * RCLike.re (inner ℂ (ContinuousLinearMap.adjoint A (b i))
          ((K ^ d₀) (ContinuousLinearMap.adjoint A (b i))))) *
         √(∑' i, lam i ^ gB * RCLike.re (inner ℂ (B (b i)) ((K ^ d₀) (B (b i)))))) := by
  have hXA : ∀ i, ‖inner ℂ (b i) (A (b i))‖ =
      ‖inner ℂ (b i) (ContinuousLinearMap.adjoint A (b i))‖ := fun i => by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]
  obtain ⟨hα, hεA⟩ := single_insertion b K lam i0 hKs hK hl0 hi0 A _ hXA hlA hZ.summable hSA hTA
  obtain ⟨hβ, hεB⟩ := single_insertion b K lam i0 hKs hK hl0 hi0 B B (fun _ => rfl) hlB
    hZ.summable hSB hTB
  rw [tau_eq lam i0 hi0 hZ] at hεA hεB
  set α := inner ℂ (b i0) (A (b i0))
  set β := inner ℂ (b i0) (B (b i0))
  set sA := √(∑' i, lam i ^ gA * RCLike.re (inner ℂ (ContinuousLinearMap.adjoint A (b i))
    ((K ^ d₀) (ContinuousLinearMap.adjoint A (b i)))))
  set sB := √(∑' i, lam i ^ gB * RCLike.re (inner ℂ (B (b i)) ((K ^ d₀) (B (b i)))))
  have hτ : 0 ≤ Z - 1 := by
    rw [← tau_eq lam i0 hi0 hZ]
    exact tsum_nonneg fun i => by
      by_cases h : i = i0
      · subst h; simp
      · rw [Function.update_of_ne h]; exact pow_nonneg (hl0 i) l
  set r := √(Z - 1)
  have hr2 : r * r = Z - 1 := Real.mul_self_sqrt hτ
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hsA : 0 ≤ sA := Real.sqrt_nonneg _
  have hsB : 0 ≤ sB := Real.sqrt_nonneg _
  have e : α * β * (Z : ℂ) - TA * TB = α * β * ((Z - 1 : ℝ) : ℂ) - α * (TB - β) -
      (TA - α) * β - (TA - α) * (TB - β) := by push_cast; ring
  rw [e]
  have n1 : ‖α * β * ((Z - 1 : ℝ) : ℂ)‖ ≤ sA * sB * (Z - 1) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ]
    exact mul_le_mul (mul_le_mul hα hβ (norm_nonneg _) hsA) le_rfl hτ (by positivity)
  have n2 : ‖α * (TB - β)‖ ≤ sA * (r * sB) := by
    rw [norm_mul]; exact mul_le_mul hα hεB (norm_nonneg _) hsA
  have n3 : ‖(TA - α) * β‖ ≤ r * sA * sB := by
    rw [norm_mul]; exact mul_le_mul hεA hβ (norm_nonneg _) (by positivity)
  have n4 : ‖(TA - α) * (TB - β)‖ ≤ r * sA * (r * sB) := by
    rw [norm_mul]; exact mul_le_mul hεA hεB (norm_nonneg _) (by positivity)
  calc _ ≤ ‖α * β * ((Z - 1 : ℝ) : ℂ)‖ + ‖α * (TB - β)‖ + ‖(TA - α) * β‖ +
        ‖(TA - α) * (TB - β)‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add ((norm_sub_le _ _)) le_rfl)) le_rfl)
    _ ≤ sA * sB * (Z - 1) + sA * (r * sB) + r * sA * sB + r * sA * (r * sB) := by
          linarith only [n1, n2, n3, n4]
    _ = (2 * (Z - 1) + 2 * r) * (sA * sB) := by
          linear_combination (sA * sB) * hr2

/-- **Diagonal ≤ trace.** `⟨YΩ, K^{d₀} YΩ⟩ ≤ Σᵢ λᵢ^g ⟨Ybᵢ, K^{d₀} Ybᵢ⟩` (`λ_{i0} = 1`): turns the
vacuum factors of `vac_excited_bound` into the two-slab moments `Z·M`. -/
theorem vac_le_trace (hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y))
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (hl0 : ∀ i, 0 ≤ lam i) (hi0 : lam i0 = 1)
    (Y : H →L[ℂ] H) {g d₀ : ℕ}
    (hS : Summable fun i => lam i ^ g * RCLike.re (inner ℂ (Y (b i)) ((K ^ d₀) (Y (b i))))) :
    RCLike.re (inner ℂ (Y (b i0)) ((K ^ d₀) (Y (b i0)))) ≤
      ∑' i, lam i ^ g * RCLike.re (inner ℂ (Y (b i)) ((K ^ d₀) (Y (b i)))) := by
  have hPd := pow_isPositive b K lam hKs hK hl0 d₀
  have := hS.le_tsum i0 (fun j _ => mul_nonneg (pow_nonneg (hl0 j) _)
    (hPd.re_inner_nonneg_right _))
  rwa [hi0, one_pow, one_mul] at this

end P100

end HB097P
