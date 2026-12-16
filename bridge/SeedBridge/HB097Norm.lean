import HB097Split

/-! # HB-097 (A.5): normalization — a two-block trace is `corrMix` plus an `s`-independent term

Pure Hilbert-space algebra. `T = μ₀ K`, `K` symmetric with eigenbasis `b` (`K bᵢ = λᵢ bᵢ`,
`Spec λ`, `λ_{j0} = 1`), `μ₀ > 0`. If `Σᵢ ⟪bᵢ, T^v A_L T^u A_R bᵢ⟫ = Z_p · z` and
`Σᵢ ⟪bᵢ, T^{2σ+u+v} bᵢ⟫ = Z_p` (the partition function of the torus of length `2σ+u+v`), then
`z = corrMix(X, Y)(σ, u, v) + mixTr(X, Y)(σ, u, v)`, with `X = μ₀^{-σ} A_R`,
`Y = (μ₀^{-σ} A_L)†`. The additive term `mixTr` involves only `tr(σ+u+v)` and `Z(2σ+u+v)`: it
depends on `(u, v)` only through `u + v` (`mixTr_congr`), i.e. it is the same for every
separation of the two blocks on a fixed torus. -/

set_option autoImplicit false

noncomputable section

namespace HB097

open MassGapBridge.Replica

section Norm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type} (b : HilbertBasis ι ℂ E) {K : E →L[ℂ] E} {lam : ι → ℝ}

/-- The disconnected part of the mixed form (polarized `|tr/Z|²`). -/
def mixTr (X Y : E →L[ℂ] E) (σ u v : ℕ) : ℂ :=
  (1 / 4 : ℂ) * ∑ k : Fin 4, Complex.I ^ (k : ℕ) *
    ((‖tr b (HB096.polA X Y k) lam (σ + u + v) / (Zs lam (2 * σ + u + v) : ℂ)‖ ^ 2 : ℝ) : ℂ)

/-- `mixTr` depends on `(u, v)` only through `u + v`. -/
theorem mixTr_congr (X Y : E →L[ℂ] E) (σ : ℕ) {u v u' v' : ℕ} (h : u + v = u' + v') :
    mixTr b (lam := lam) X Y σ u v = mixTr b (lam := lam) X Y σ u' v' := by
  unfold mixTr
  rw [show σ + u + v = σ + u' + v' by omega, show 2 * σ + u + v = 2 * σ + u' + v' by omega]

theorem corrMix_add_mixTr (X Y : E →L[ℂ] E) (σ u v : ℕ) :
    HB096.corrMix b (lam := lam) X Y σ u v + mixTr b (lam := lam) X Y σ u v =
      (1 / 4 : ℂ) * ∑ k : Fin 4, Complex.I ^ (k : ℕ) *
        ((T1 b (HB096.polA X Y k) lam u v / Zs lam (2 * σ + u + v) : ℝ) : ℂ) := by
  unfold HB096.corrMix mixTr corr
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

variable [CompleteSpace E] in
/-- **Normalization of a two-block trace.** -/
theorem trace_eq_corrMix (hl : Spec lam) (hs : K.IsSymmetric)
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) {j0 : ι} (h1 : lam j0 = 1) {μ₀ : ℝ} (hμ : 0 < μ₀)
    (AL AR : E →L[ℂ] E) (σ u v : ℕ) (hv : 2 ≤ v) {Zp : ℝ} {z : ℂ}
    (hZ : HasSum (fun i => inner ℂ (b i) (((((μ₀ : ℂ)) • K) ^ (2 * σ + u + v)) (b i))) (Zp : ℂ))
    (htr : HasSum (fun i => inner ℂ (b i) (((((μ₀ : ℂ)) • K) ^ v)
      ((AL.comp (((((μ₀ : ℂ)) • K) ^ u).comp AR)) (b i)))) ((Zp : ℂ) * z)) :
    z = HB096.corrMix b (lam := lam) ((((μ₀ ^ σ)⁻¹ : ℝ) : ℂ) • AR)
          (ContinuousLinearMap.adjoint ((((μ₀ ^ σ)⁻¹ : ℝ) : ℂ) • AL)) σ u v +
        mixTr b (lam := lam) ((((μ₀ ^ σ)⁻¹ : ℝ) : ℂ) • AR)
          (ContinuousLinearMap.adjoint ((((μ₀ ^ σ)⁻¹ : ℝ) : ℂ) • AL)) σ u v := by
  set X : E →L[ℂ] E := (((μ₀ ^ σ)⁻¹ : ℝ) : ℂ) • AR with hX
  set Y : E →L[ℂ] E := ContinuousLinearMap.adjoint ((((μ₀ ^ σ)⁻¹ : ℝ) : ℂ) • AL) with hY
  set M := 2 * σ + u + v with hM
  have hM2 : 2 ≤ M := by omega
  have hZpos : 0 < Zs lam M := Zs_pos hl h1 hM2
  have hμc : (μ₀ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  -- 1. `Z_p = μ₀^M Z_s(M)`
  have hZ' : HasSum (fun i => inner ℂ (b i) (((((μ₀ : ℂ)) • K) ^ M) (b i)))
      ((μ₀ : ℂ) ^ M * (Zs lam M : ℂ)) := by
    have h := (hasSum_trace_pow b hl hK hM2).mul_left ((μ₀ : ℂ) ^ M)
    refine h.congr_fun fun i => ?_
    rw [smul_pow, ContinuousLinearMap.smul_apply, inner_smul_right]
  have hZp : (Zp : ℂ) = (μ₀ : ℂ) ^ M * (Zs lam M : ℂ) := hZ.unique hZ'
  -- 2. termwise identity
  have hterm : ∀ i, inner ℂ (b i) (((((μ₀ : ℂ)) • K) ^ v)
      ((AL.comp (((((μ₀ : ℂ)) • K) ^ u).comp AR)) (b i))) =
      (μ₀ : ℂ) ^ M * HB096.wordTerm2 (K ^ u) (K ^ v) X Y (b i) := by
    intro i
    simp only [HB096.wordTerm2, hY, ContinuousLinearMap.adjoint_adjoint, hX, smul_pow,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul,
      inner_smul_right]
    rw [pow_apply_basis b hK v i, map_smul, map_smul, map_smul, inner_smul_right,
      inner_basis_pow b hs hK i _ v]
    have hσ : ((μ₀ : ℂ) ^ σ) ≠ 0 := pow_ne_zero _ hμc
    push_cast
    rw [hM]
    field_simp
    ring
  -- 3. the mixed trace
  have hmix := HB096.trace_mix_polar b hl hs hK X Y u hv
  have hmix' := hmix.mul_left ((μ₀ : ℂ) ^ M)
  have heq : (Zp : ℂ) * z = (μ₀ : ℂ) ^ M * ((1 / 4 : ℂ) * ∑ k : Fin 4, Complex.I ^ (k : ℕ) *
      (T1 b (HB096.polA X Y k) lam u v : ℂ)) :=
    htr.unique (hmix'.congr_fun fun i => hterm i)
  rw [hZp] at heq
  have hZc : (Zs lam M : ℂ) ≠ 0 := by exact_mod_cast hZpos.ne'
  have hμM : (μ₀ : ℂ) ^ M ≠ 0 := pow_ne_zero _ hμc
  rw [corrMix_add_mixTr]
  have hz : z = ((1 / 4 : ℂ) * ∑ k : Fin 4, Complex.I ^ (k : ℕ) *
      (T1 b (HB096.polA X Y k) lam u v : ℂ)) / (Zs lam M : ℂ) := by
    have h2 : (Zs lam M : ℂ) * z = (1 / 4 : ℂ) * ∑ k : Fin 4, Complex.I ^ (k : ℕ) *
        (T1 b (HB096.polA X Y k) lam u v : ℂ) :=
      mul_left_cancel₀ hμM (by rw [← mul_assoc]; exact heq)
    rw [eq_div_iff hZc, mul_comm]
    exact h2
  rw [hz, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

end Norm

end HB097
