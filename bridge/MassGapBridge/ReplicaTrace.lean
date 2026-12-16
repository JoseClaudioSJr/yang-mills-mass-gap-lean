import MassGapBridge.ReplicaExpansion

/-!
# MassGapBridge.ReplicaTrace — Phase 2.3c, item 6: the 16 single-replica series are traces

Abstract setting of `ReplicaExpansion`, now with the operator: `K` symmetric, `K bᵢ = λᵢ bᵢ`.

* The single-replica matrices of `ReplicaExpansion` are matrices of operators
  (`coef_pow`, `coef_pow_comp`, `coef_adjoint_comp_pow`, `coef_gU`):
  `Δ_t = (K^t)`, `R_t = (K^t A)`, `C_t = (A† K^t)`, `G_u = (A† K^u A)`.
* For bounded `X, Y`, `w ≥ 2`, any `w'`:
  `Σᵢ ⟪bᵢ, K^w X K^{w'} Y† bᵢ⟫ = R_{w,w'}((X), (Y))` (`hasSum_trace_Rw`): each `R` is the diagonal
  sum of a single-replica operator with four insertion slots, convergent in the eigenbasis.
* Hence (`Zsq_Hq_trace`) `Z_M² H = Σ_{α,γ} σ_ασ_γ Tr(K^w L_α K^{w'} L_γ†) Tr(K^w R_α K^{w'} R_γ†)`
  with `L = (A†K^uA, A†K^{s+u}, K^{s+u}A, K^{2s+u})`, `R = (K^{2s+u}, K^{s+u}A, A†K^{s+u}, A†K^uA)`,
  `Tr X := Σᵢ ⟪bᵢ, X bᵢ⟫` (each series convergent, `HasSum`).

Identification of the single-replica traces with Wilson moments (concrete `K`, `A = Â_F`, slab
composition, public wiring) is **not** done here; no bound uniform in `N, p` is claimed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace MassGapBridge.Replica

section Trace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type} (b : HilbertBasis ι ℂ E) (A : E →L[ℂ] E) {lam : ι → ℝ}
variable {K : E →L[ℂ] E}

/-- Diagonal sum `Tr X = Σᵢ ⟪bᵢ, X bᵢ⟫` (a `tsum`; convergence is proved where used). -/
def dtr (X : E →L[ℂ] E) : ℂ := ∑' i, ⟪b i, X (b i)⟫_ℂ

/-! ## 1. Matrices of the single-replica operators -/

theorem inner_basis_basis [DecidableEq ι] (i i' : ι) :
    ⟪b i, b i'⟫_ℂ = if i = i' then 1 else 0 :=
  orthonormal_iff_ite.1 b.orthonormal i i'

theorem coef_pow (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (t : ℕ) :
    coef b (K ^ t) = dg lam t := by
  classical
  funext i i'
  rw [coef, pow_apply_basis b hK t i', inner_smul_right, inner_basis_basis]
  by_cases h : i = i'
  · subst h
    simp [dg]
  · simp [dg, h]

theorem coef_pow_comp (hs : K.IsSymmetric) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (t : ℕ) :
    coef b ((K ^ t).comp A) = ra b A lam t := by
  funext i i'
  rw [coef, ContinuousLinearMap.comp_apply, inner_basis_pow b hs hK i _ t, ra]
  push_cast
  rfl

theorem coef_adjoint_comp_pow (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (t : ℕ) :
    coef b ((ContinuousLinearMap.adjoint A).comp (K ^ t)) = ca b A lam t := by
  funext i i'
  rw [coef, ContinuousLinearMap.comp_apply, pow_apply_basis b hK t i', map_smul,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_right, ca, ← inner_conj_symm]
  unfold coef
  ring

theorem coef_gU (hs : K.IsSymmetric) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (u : ℕ) :
    coef b ((ContinuousLinearMap.adjoint A).comp ((K ^ u).comp A)) = gU b A lam u := by
  funext i i'
  rw [coef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, gU,
    ← (b.hasSum_inner_mul_inner (A (b i)) ((K ^ u).comp A (b i'))).tsum_eq]
  congr 1
  funext k
  rw [ContinuousLinearMap.comp_apply, inner_basis_pow b hs hK k _ u, ← inner_conj_symm]
  push_cast
  unfold coef
  ring

/-! ## 2. Rows of a bounded operator, and the trace form of `R_{w,w'}` -/

theorem rowL2_coef (X : E →L[ℂ] E) : RowL2 (coef b X) :=
  rowL2_of_le (g := fun i i' => ‖coef b X i i'‖ ^ 2) (c := ‖X‖ ^ 2)
    (fun i => (hasSum_coef_row b X i).summable)
    (fun i => by
      rw [(hasSum_coef_row b X i).tsum_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_apply_le b X i) 2)
    (fun _ _ => le_rfl)

/-- **`R_{w,w'}((X),(Y)) = Σᵢ ⟪bᵢ, K^w X K^{w'} Y† bᵢ⟫`**, a convergent single-replica trace. -/
theorem hasSum_trace_Rw (hl : Spec lam) (hs : K.IsSymmetric)
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) {w : ℕ} (hw : 2 ≤ w) (w' : ℕ) (X Y : E →L[ℂ] E) :
    HasSum (fun i => ⟪b i, ((K ^ w).comp (X.comp ((K ^ w').comp
        (ContinuousLinearMap.adjoint Y)))) (b i)⟫_ℂ)
      (Rw lam w w' (coef b X) (coef b Y)) := by
  have hsum := (summable_norm_rwTerm hl hw w' (rowL2_coef b X) (rowL2_coef b Y)).of_norm
  have hfib : ∀ i, HasSum (fun i' => rwTerm lam w w' (coef b X) (coef b Y) (i, i'))
      ⟪b i, ((K ^ w).comp (X.comp ((K ^ w').comp
        (ContinuousLinearMap.adjoint Y)))) (b i)⟫_ℂ := by
    intro i
    have h := b.hasSum_inner_mul_inner ((ContinuousLinearMap.adjoint X) (b i))
      ((K ^ w') ((ContinuousLinearMap.adjoint Y) (b i)))
    have hval : ⟪b i, ((K ^ w).comp (X.comp ((K ^ w').comp
        (ContinuousLinearMap.adjoint Y)))) (b i)⟫_ℂ =
        (lam i : ℂ) ^ w * ⟪(ContinuousLinearMap.adjoint X) (b i),
          (K ^ w') ((ContinuousLinearMap.adjoint Y) (b i))⟫_ℂ := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [inner_basis_pow b hs hK i _ w, ContinuousLinearMap.adjoint_inner_left]
    rw [hval]
    refine (h.mul_left ((lam i : ℂ) ^ w)).congr_fun ?_
    intro i'
    simp only [rwTerm]
    rw [ContinuousLinearMap.adjoint_inner_left, inner_basis_pow b hs hK i' _ w',
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (Y (b i')) (b i)]
    push_cast
    unfold coef
    ring
  exact hsum.hasSum.prod_fiberwise hfib

theorem Rw_eq_dtr (hl : Spec lam) (hs : K.IsSymmetric)
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) {w : ℕ} (hw : 2 ≤ w) (w' : ℕ) (X Y : E →L[ℂ] E) :
    Rw lam w w' (coef b X) (coef b Y) =
      dtr b ((K ^ w).comp (X.comp ((K ^ w').comp (ContinuousLinearMap.adjoint Y)))) :=
  (hasSum_trace_Rw b hl hs hK hw w' X Y).tsum_eq.symm

/-! ## 3. `Z² H` as 16 products of single-replica traces -/

variable (K) in
/-- Left-replica operators `(A†K^uA, A†K^{s+u}, K^{s+u}A, K^{2s+u})`. -/
def opL (s u : ℕ) : Fin 4 → E →L[ℂ] E :=
  ![(ContinuousLinearMap.adjoint A).comp ((K ^ u).comp A),
    (ContinuousLinearMap.adjoint A).comp (K ^ (s + u)), (K ^ (s + u)).comp A, K ^ (2 * s + u)]

variable (K) in
/-- Right-replica operators `(K^{2s+u}, K^{s+u}A, A†K^{s+u}, A†K^uA)`. -/
def opR (s u : ℕ) : Fin 4 → E →L[ℂ] E :=
  ![K ^ (2 * s + u), (K ^ (s + u)).comp A, (ContinuousLinearMap.adjoint A).comp (K ^ (s + u)),
    (ContinuousLinearMap.adjoint A).comp ((K ^ u).comp A)]

theorem coef_opL (hs : K.IsSymmetric) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (s u : ℕ)
    (α : Fin 4) : coef b (opL A K s u α) = eL b A lam s u α := by
  fin_cases α
  · exact coef_gU b A hs hK u
  · exact coef_adjoint_comp_pow b A hK (s + u)
  · exact coef_pow_comp b A hs hK (s + u)
  · exact coef_pow b hK (2 * s + u)

theorem coef_opR (hs : K.IsSymmetric) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (s u : ℕ)
    (α : Fin 4) : coef b (opR A K s u α) = eR b A lam s u α := by
  fin_cases α
  · exact coef_pow b hK (2 * s + u)
  · exact coef_pow_comp b A hs hK (s + u)
  · exact coef_adjoint_comp_pow b A hK (s + u)
  · exact coef_gU b A hs hK u

/-- **`Z_M² H` as 16 products of convergent single-replica traces.** -/
theorem Zsq_Hq_trace (hl : Spec lam) (hs : K.IsSymmetric)
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (s u v : ℕ) {w : ℕ} (hw : 2 ≤ w) (w' : ℕ)
    (hZ : Zs lam (2 * s + u + v) ≠ 0) :
    ((Zs lam (2 * s + u + v) ^ 2 * Hq b A lam s u v w w' : ℝ) : ℂ) =
      ∑ α : Fin 4, ∑ γ : Fin 4, (sg α : ℂ) * (sg γ : ℂ) *
        (dtr b ((K ^ w).comp ((opL A K s u α).comp ((K ^ w').comp
            (ContinuousLinearMap.adjoint (opL A K s u γ))))) *
          dtr b ((K ^ w).comp ((opR A K s u α).comp ((K ^ w').comp
            (ContinuousLinearMap.adjoint (opR A K s u γ)))))) := by
  rw [Zsq_Hq_expand b A hl s u v hw w' hZ]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [← coef_opL b A hs hK s u α, ← coef_opL b A hs hK s u γ, ← coef_opR b A hs hK s u α,
    ← coef_opR b A hs hK s u γ, Rw_eq_dtr b hl hs hK hw w', Rw_eq_dtr b hl hs hK hw w']

end Trace

end MassGapBridge.Replica
