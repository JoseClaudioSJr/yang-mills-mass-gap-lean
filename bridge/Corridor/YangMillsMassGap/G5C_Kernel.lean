import YangMillsMassGap.G5C_Reflection

/-!
# G5-C1-D: positive definiteness of the exponential kernel on SU(2)

The isolated kernel lemma behind reflection positivity of the Wilson action:

  `K_β(A, B) = exp(β/2 · Re tr(A Bᴴ))`,  `β ≥ 0`,

is a positive semidefinite kernel: for every finite family `A₁, …, Aₙ` the matrix
`(K_β(A_i, A_j))_{ij}` is positive semidefinite. For `U ∈ SU(2)`, `Bᴴ = B⁻¹`, so this is
`exp(β/2 · Re tr(U_i U_j⁻¹))` (`su2Kernel_posSemidef`).

Proof (no representation theory):
1. `Re tr(A Bᴴ) = Σ_{kl} (Re A_kl Re B_kl + Im A_kl Im B_kl)` (`frob_eq`): a real inner
   product on `ℂ^{2×2} ≅ ℝ⁸`. Its Gram matrix is a sum of rank-one matrices `v vᵀ`, hence
   positive semidefinite (`frob_gram_posSemidef`).
2. Entrywise powers `(G_ij^k)` of a positive semidefinite `G` are positive semidefinite:
   `k = 0` is the all-ones matrix `𝟙 𝟙ᵀ`, and the step is Mathlib's Schur product theorem
   (`PosSemidef.hadamard`) (`hpow_posSemidef`).
3. `exp(γ G_ij) = Σ_k γ^k G_ij^k / k!` with `γ ≥ 0`: every quadratic form
   `xᵀ (exp(γ G_ij)) x` is a convergent series of non-negative terms
   `γ^k/k! · xᵀ (G_ij^k) x` (`expKernel_posSemidef`).
4. Complex coefficients: for a real positive semidefinite `K` and `c ∈ ℂⁿ`,
   `Re Σ_{ij} c̄_i c_j K_ij ≥ 0` (`complex_form_re_nonneg`) and `Im Σ_{ij} c̄_i c_j K_ij = 0`
   (`complex_form_im_eq_zero`, by symmetry of `K`): the form is a nonnegative real number,
   which is how reflection positivity is stated.

Not yet: the connection with the boundary plaquettes, and positivity of the Yang–Mills
measure (C1-E).
-/

set_option autoImplicit false

open Matrix YangMillsMassGap.G5A

noncomputable section

namespace YangMillsMassGap.G5C

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier


/-- Real Frobenius pairing `⟪A, B⟫ = Re tr(A Bᴴ)`. -/
def frob (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ := (Matrix.trace (A * Bᴴ)).re

theorem frob_eq (A B : Matrix (Fin d) (Fin d) ℂ) :
    frob A B = ∑ k, ∑ l, ((A k l).re * (B k l).re + (A k l).im * (B k l).im) := by
  simp [frob, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]

variable {ι : Type*} [Fintype ι]

/-- **The Gram matrix of the Frobenius pairing is positive semidefinite.** -/
theorem frob_gram_posSemidef (A : ι → Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.of fun i j => frob (A i) (A j)).PosSemidef := by
  have h : (Matrix.of fun i j => frob (A i) (A j)) =
      ∑ k, ∑ l, (vecMulVec (fun i => (A i k l).re) (fun i => (A i k l).re) +
        vecMulVec (fun i => (A i k l).im) (fun i => (A i k l).im)) := by
    ext i j
    simp [frob_eq, vecMulVec_apply, Matrix.sum_apply]
  rw [h]
  refine posSemidef_sum _ fun k _ => posSemidef_sum _ fun l _ => PosSemidef.add ?_ ?_
  · simpa using posSemidef_vecMulVec_self_star (fun i => (A i k l).re)
  · simpa using posSemidef_vecMulVec_self_star (fun i => (A i k l).im)

/-- **Entrywise powers** of a positive semidefinite real matrix are positive semidefinite
(Schur product theorem). -/
theorem hpow_posSemidef {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (k : ℕ) :
    (Matrix.of fun i j => G i j ^ k).PosSemidef := by
  induction k with
  | zero =>
    convert posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℝ)) using 1
    ext i j
    simp [vecMulVec_apply]
  | succ k ih =>
    have h : (Matrix.of fun i j => G i j ^ (k + 1)) =
        Matrix.hadamard (Matrix.of fun i j => G i j ^ k) G := by
      ext i j
      simp [hadamard_apply, pow_succ]
    rw [h]
    exact ih.hadamard hG

/-- **Exponential kernel**: for `G ⪰ 0` and `γ ≥ 0`, `(exp(γ G_ij))_{ij} ⪰ 0`. -/
theorem expKernel_posSemidef {G : Matrix ι ι ℝ} (hG : G.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ) :
    (Matrix.of fun i j => Real.exp (γ * G i j)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have h := hG.isHermitian.apply i j
    simp only [star_trivial] at h
    simp [Matrix.conjTranspose_apply, h]
  · have hterm : ∀ i j, HasSum (fun k : ℕ => (γ * G i j) ^ k / k.factorial)
        (Real.exp (γ * G i j)) := by
      intro i j
      have h := NormedSpace.expSeries_div_hasSum_exp (γ * G i j)
      rwa [← Real.exp_eq_exp_ℝ] at h
    have hsum : HasSum (fun k : ℕ => ∑ i, star x i * ∑ j, (γ * G i j) ^ k / k.factorial * x j)
        (star x ⬝ᵥ ((Matrix.of fun i j => Real.exp (γ * G i j)) *ᵥ x)) := by
      simp only [dotProduct, mulVec, Matrix.of_apply]
      refine hasSum_sum fun i _ => ?_
      refine HasSum.mul_left _ (hasSum_sum fun j _ => ?_)
      exact (hterm i j).mul_right _
    refine hsum.nonneg fun k => ?_
    have hk := (hpow_posSemidef hG k).dotProduct_mulVec_nonneg x
    have hc : 0 ≤ γ ^ k / k.factorial := by positivity
    have h : ∑ i, star x i * ∑ j, (γ * G i j) ^ k / k.factorial * x j =
        (γ ^ k / k.factorial) * (star x ⬝ᵥ ((Matrix.of fun i j => G i j ^ k) *ᵥ x)) := by
      simp only [dotProduct, mulVec, Matrix.of_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h]
    exact mul_nonneg hc hk

/-- **`exp(γ Re tr(A_i A_jᴴ))` is positive semidefinite** for `γ ≥ 0`, any matrices. -/
theorem frobKernel_posSemidef {γ : ℝ} (hγ : 0 ≤ γ) (A : ι → Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.of fun i j => Real.exp (γ * frob (A i) (A j))).PosSemidef := by
  have h := expKernel_posSemidef (frob_gram_posSemidef A) hγ
  simpa using h

/-- **SU(2) kernel** `exp(β/2 · Re tr(U_i U_j⁻¹))` is positive semidefinite for `β ≥ 0`. -/
theorem su2Kernel_posSemidef {β : ℝ} (hβ : 0 ≤ β) (U : ι → SU2) :
    (Matrix.of fun i j => Real.exp (β / 2 *
      (Matrix.trace ((U i : Matrix (Fin d) (Fin d) ℂ) *
        (((U j)⁻¹ : SU2) : Matrix (Fin d) (Fin d) ℂ))).re)).PosSemidef := by
  have h := frobKernel_posSemidef (by positivity : 0 ≤ β / 2) fun i => (U i : Matrix (Fin d) (Fin d) ℂ)
  convert h using 3 with i j
  simp only [frob, coe_inv_SU2, star_eq_conjTranspose]

/-- **Complex coefficients**: for a real positive semidefinite `K` and `c ∈ ℂⁿ`,
`Re Σ_{ij} c̄_i c_j K_ij ≥ 0`. -/
theorem complex_form_re_nonneg {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (c : ι → ℂ) :
    0 ≤ (∑ i, ∑ j, star (c i) * c j * (K i j : ℂ)).re := by
  have ha := hK.dotProduct_mulVec_nonneg fun i => (c i).re
  have hb := hK.dotProduct_mulVec_nonneg fun i => (c i).im
  simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum] at ha hb
  have key : ∀ i j, (star (c i) * c j * (K i j : ℂ)).re =
      (c i).re * (K i j * (c j).re) + (c i).im * (K i j * (c j).im) := by
    intro i j
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [Complex.re_sum, key, Finset.sum_add_distrib]
  exact add_nonneg ha hb

/-- **The form is real**: for a real symmetric `K` and `c ∈ ℂⁿ`, `Im Σ_{ij} c̄_i c_j K_ij = 0`.
With `complex_form_re_nonneg`: `Σ_{ij} c̄_i c_j K_ij` is a nonnegative real number. -/
theorem complex_form_im_eq_zero {K : Matrix ι ι ℝ} (hK : K.IsHermitian) (c : ι → ℂ) :
    (∑ i, ∑ j, star (c i) * c j * (K i j : ℂ)).im = 0 := by
  have key : ∀ i j, (star (c i) * c j * (K i j : ℂ)).im =
      (c i).re * (c j).im * K i j - (c i).im * (c j).re * K i j := by
    intro i j
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [Complex.im_sum, key, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := hK.apply i j
  simp only [star_trivial] at h
  rw [h]
  ring

end YangMillsMassGap.G5C
