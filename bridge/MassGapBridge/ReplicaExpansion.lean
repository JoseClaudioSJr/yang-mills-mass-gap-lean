import MassGapBridge.ReplicaThermal

/-!
# MassGapBridge.ReplicaExpansion — Phase 2.3c, item 6 (abstract part): the 16-term expansion of `H`

Same abstract setting as `ReplicaIdentity` / `ReplicaThermal`: a Hilbert basis `b` of `E`, weights
`0 ≤ λᵢ ≤ 1` with `Σ λᵢᵗ < ∞` for `t ≥ 2` only (`Spec`), any bounded `A`, `aₖᵢ = ⟪bₖ, A bᵢ⟫`.

**Factorization of `B`** (`Bm_factor`). With `D_A = X − Y`, `X = A ⊗ K^s`, `Y = K^s ⊗ A`,
`B = D_A† P^u D_A` splits into four tensor products of single-replica matrices:

  `B_{(i,j),(i',j')} = G(i,i')·Δ(j,j') − C(i,i')·R(j,j') − R(i,i')·C(j,j') + Δ(i,i')·G(j,j')`

* `G = gU u`  : `G(i,i') = Σₖ λₖᵘ conj(aₖᵢ) aₖᵢ'`  (matrix of `A† K^u A`);
* `Δ = dg (2s+u)` : `δ_{ii'} λᵢ^{2s+u}`             (matrix of `K^{2s+u}`);
* `R = ra (s+u)` : `λᵢ^{s+u} aᵢᵢ'`                   (matrix of `K^{s+u} A`);
* `C = ca (s+u)` : `conj(aᵢ'ᵢ) λᵢ'^{s+u}`             (matrix of `A† K^{s+u}`).

**16-term expansion** (`hasSum_Hterm_expand`, `tsum_Hterm_expand`). For `w ≥ 2`, any `w'`,

  `Σ_{I,J} p_I^w p_J^{w'} |B_{IJ}|² = Σ_{α,γ ∈ Fin 4} σ_α σ_γ · R_{w,w'}(e_α, e_γ) · R_{w,w'}(f_α, f_γ)`

with `R_{w,w'}(e, e') = Σ_{(i,i')} λᵢ^w λᵢ'^{w'} e(i,i') conj(e'(i,i'))`, `e = (G, C, R, Δ)`,
`f = (Δ, R, C, G)`, `σ = (1, −1, −1, 1)`. Every one of the 32 single-replica series is absolutely
convergent (`summable_norm_rwTerm`), proved from row bounds (Bessel / Parseval), not assumed.
`R_{w,w'}(e, e')` is, for operators, `Tr(K^w E K^{w'} E'†)`: a single-replica trace with four
insertions. `R(Δ,Δ) = Σᵢ λᵢ^{w+w'+2(2s+u)}` (`Rw_dg_dg`), i.e. `Z_M` when `M + w + w' = 2v`,
`M = 2s+u+v` (`time_length`).

This module does **not** identify the single-replica series with Wilson moments (that needs the
concrete operators and the public multi-point wiring), and claims **no** bound uniform in `N, p`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace MassGapBridge.Replica

section Expansion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type} (b : HilbertBasis ι ℂ E) (A : E →L[ℂ] E) {lam : ι → ℝ}

/-! ## 1. Single-replica matrices -/

variable (lam) in
/-- `G(i,i') = Σₖ λₖᵘ conj(aₖᵢ) aₖᵢ'` (matrix of `A† K^u A`). -/
def gU (u : ℕ) (i i' : ι) : ℂ :=
  ∑' k, ((lam k ^ u : ℝ) : ℂ) * (conj (coef b A k i) * coef b A k i')

variable (lam) in
/-- `Δ(i,i') = δ_{ii'} λᵢᵗ` (matrix of `K^t`). -/
def dg (t : ℕ) (i i' : ι) : ℂ := by
  classical exact if i = i' then ((lam i ^ t : ℝ) : ℂ) else 0

variable (lam) in
/-- `R(i,i') = λᵢᵗ aᵢᵢ'` (matrix of `K^t A`). -/
def ra (t : ℕ) (i i' : ι) : ℂ := ((lam i ^ t : ℝ) : ℂ) * coef b A i i'

variable (lam) in
/-- `C(i,i') = conj(aᵢ'ᵢ) λᵢ'ᵗ` (matrix of `A† K^t`). -/
def ca (t : ℕ) (i i' : ι) : ℂ := conj (coef b A i' i) * ((lam i' ^ t : ℝ) : ℂ)

/-! ## 2. Splitting `B` into four pieces -/

theorem summable_pw_conj_mul (hl : Spec lam) (u : ℕ) {x y : ι × ι → ℂ}
    (hx : Summable fun K => ‖x K‖ ^ 2) (hy : Summable fun K => ‖y K‖ ^ 2) :
    Summable fun K => ((pw lam K ^ u : ℝ) : ℂ) * (conj (x K) * y K) := by
  refine Summable.of_norm_bounded ((hx.add hy).mul_left (1 / 2)) fun K => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (pw_nonneg hl K) u)]
  have h1 := pw_pow_le_one hl K u
  have h0 := pow_nonneg (pw_nonneg hl K) u
  have hxy : ‖x K‖ * ‖y K‖ ≤ 1 / 2 * (‖x K‖ ^ 2 + ‖y K‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x K‖ - ‖y K‖)]
  calc pw lam K ^ u * (‖x K‖ * ‖y K‖) ≤ 1 * (‖x K‖ * ‖y K‖) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ 1 / 2 * (‖x K‖ ^ 2 + ‖y K‖ ^ 2) := by rw [one_mul]; exact hxy

theorem Bm_split (hl : Spec lam) (s u : ℕ) (I J : ι × ι) :
    Bm b A lam s u I J =
      (∑' K, ((pw lam K ^ u : ℝ) : ℂ) * (conj (Xm b A lam s (I, K)) * Xm b A lam s (J, K))) -
      (∑' K, ((pw lam K ^ u : ℝ) : ℂ) * (conj (Xm b A lam s (I, K)) * Ym b A lam s (J, K))) -
      (∑' K, ((pw lam K ^ u : ℝ) : ℂ) * (conj (Ym b A lam s (I, K)) * Xm b A lam s (J, K))) +
      (∑' K, ((pw lam K ^ u : ℝ) : ℂ) * (conj (Ym b A lam s (I, K)) * Ym b A lam s (J, K))) := by
  obtain ⟨i, j⟩ := I
  obtain ⟨i', j'⟩ := J
  have h1 := summable_pw_conj_mul hl u (hasSum_Xm_col b A hl s i j).summable
    (hasSum_Xm_col b A hl s i' j').summable
  have h2 := summable_pw_conj_mul hl u (hasSum_Xm_col b A hl s i j).summable
    (hasSum_Ym_col b A hl s i' j').summable
  have h3 := summable_pw_conj_mul hl u (hasSum_Ym_col b A hl s i j).summable
    (hasSum_Xm_col b A hl s i' j').summable
  have h4 := summable_pw_conj_mul hl u (hasSum_Ym_col b A hl s i j).summable
    (hasSum_Ym_col b A hl s i' j').summable
  rw [← h1.tsum_sub h2, ← (h1.sub h2).tsum_sub h3, ← ((h1.sub h2).sub h3).tsum_add h4]
  unfold Bm
  congr 1
  funext K
  simp only [Dm, map_sub]
  ring

/-! ## 3. The four pieces -/

theorem tsum_XX (s u : ℕ) (i j i' j' : ι) :
    ∑' K, ((pw lam K ^ u : ℝ) : ℂ) * (conj (Xm b A lam s ((i, j), K)) * Xm b A lam s ((i', j'), K)) =
      gU b A lam u i i' * dg lam (2 * s + u) j j' := by
  classical
  have hinj : Function.Injective (fun k : ι => (k, j)) := fun _ _ h => (Prod.ext_iff.1 h).1
  have hsupp : Function.support (fun K : ι × ι => ((pw lam K ^ u : ℝ) : ℂ) *
      (conj (Xm b A lam s ((i, j), K)) * Xm b A lam s ((i', j'), K))) ⊆ Set.range (fun k : ι => (k, j)) := by
    intro K hK
    by_contra hn
    apply hK
    have hne : K.2 ≠ j := fun h => hn ⟨K.1, by rcases K with ⟨k, l⟩; simp only at h; subst h; rfl⟩
    simp [Xm, hne]
  rw [← hinj.tsum_eq hsupp]
  by_cases hj : j = j'
  · subst hj
    simp only [Xm, if_true, dg]
    unfold gU
    rw [← tsum_mul_right]
    congr 1
    funext k
    simp only [pw, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  · simp [Xm, hj, dg]

theorem tsum_XY (s u : ℕ) (i j i' j' : ι) :
    ∑' K, ((pw lam K ^ u : ℝ) : ℂ) * (conj (Xm b A lam s ((i, j), K)) * Ym b A lam s ((i', j'), K)) =
      ca b A lam (s + u) i i' * ra b A lam (s + u) j j' := by
  classical
  rw [tsum_eq_single (i', j) (fun K hK => ?_)]
  · simp only [Xm, Ym, if_true, ca, ra, pw, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  · rcases K with ⟨k, l⟩
    by_cases h1 : l = j
    · by_cases h2 : k = i'
      · exact absurd (by rw [h1, h2]) hK
      · simp [Ym, h2]
    · simp [Xm, h1]

theorem tsum_YX (s u : ℕ) (i j i' j' : ι) :
    ∑' K, ((pw lam K ^ u : ℝ) : ℂ) * (conj (Ym b A lam s ((i, j), K)) * Xm b A lam s ((i', j'), K)) =
      ra b A lam (s + u) i i' * ca b A lam (s + u) j j' := by
  classical
  rw [tsum_eq_single (i, j') (fun K hK => ?_)]
  · simp only [Xm, Ym, if_true, ca, ra, pw, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  · rcases K with ⟨k, l⟩
    by_cases h1 : k = i
    · by_cases h2 : l = j'
      · exact absurd (by rw [h1, h2]) hK
      · simp [Xm, h2]
    · simp [Ym, h1]

theorem tsum_YY (s u : ℕ) (i j i' j' : ι) :
    ∑' K, ((pw lam K ^ u : ℝ) : ℂ) * (conj (Ym b A lam s ((i, j), K)) * Ym b A lam s ((i', j'), K)) =
      dg lam (2 * s + u) i i' * gU b A lam u j j' := by
  classical
  have hinj : Function.Injective (fun l : ι => (i, l)) := fun _ _ h => (Prod.ext_iff.1 h).2
  have hsupp : Function.support (fun K : ι × ι => ((pw lam K ^ u : ℝ) : ℂ) *
      (conj (Ym b A lam s ((i, j), K)) * Ym b A lam s ((i', j'), K))) ⊆ Set.range (fun l : ι => (i, l)) := by
    intro K hK
    by_contra hn
    apply hK
    have hne : K.1 ≠ i := fun h => hn ⟨K.2, by rcases K with ⟨k, l⟩; simp only at h; subst h; rfl⟩
    simp [Ym, hne]
  rw [← hinj.tsum_eq hsupp]
  by_cases hi : i = i'
  · subst hi
    simp only [Ym, if_true, dg]
    unfold gU
    rw [← tsum_mul_left]
    congr 1
    funext l
    simp only [pw, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  · simp [Ym, hi, dg]

/-- **Factorization of `B = D_A† P^u D_A` into single-replica matrices.** -/
theorem Bm_factor (hl : Spec lam) (s u : ℕ) (i j i' j' : ι) :
    Bm b A lam s u (i, j) (i', j') =
      gU b A lam u i i' * dg lam (2 * s + u) j j' -
        ca b A lam (s + u) i i' * ra b A lam (s + u) j j' -
        ra b A lam (s + u) i i' * ca b A lam (s + u) j j' +
        dg lam (2 * s + u) i i' * gU b A lam u j j' := by
  rw [Bm_split b A hl, tsum_XX, tsum_XY, tsum_YX, tsum_YY]

/-! ## 4. Row bounds of the single-replica matrices -/

/-- Rows square summable, with a uniform bound. -/
def RowL2 (e : ι → ι → ℂ) : Prop :=
  ∃ c : ℝ, ∀ i, Summable (fun i' => ‖e i i'‖ ^ 2) ∧ ∑' i', ‖e i i'‖ ^ 2 ≤ c

theorem rowL2_of_le {e : ι → ι → ℂ} {g : ι → ι → ℝ} {c : ℝ} (hg : ∀ i, Summable (g i))
    (hc : ∀ i, ∑' i', g i i' ≤ c) (hle : ∀ i i', ‖e i i'‖ ^ 2 ≤ g i i') : RowL2 e := by
  refine ⟨c, fun i => ?_⟩
  have hs : Summable (fun i' => ‖e i i'‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hle i) (hg i)
  exact ⟨hs, (Summable.tsum_le_tsum (hle i) hs (hg i)).trans (hc i)⟩

theorem hasSum_coef_row (i : ι) :
    HasSum (fun i' => ‖coef b A i i'‖ ^ 2) (‖(ContinuousLinearMap.adjoint A) (b i)‖ ^ 2) := by
  have h := TransferKernel.hasSum_norm_sq_inner b ((ContinuousLinearMap.adjoint A) (b i))
  have hf : (fun i' => ‖⟪b i', (ContinuousLinearMap.adjoint A) (b i)⟫_ℂ‖ ^ 2) =
      fun i' => ‖coef b A i i'‖ ^ 2 := by
    funext i'
    rw [norm_inner_symm, ContinuousLinearMap.adjoint_inner_left]
    rfl
  rwa [hf] at h

theorem norm_adjoint_apply_le (i : ι) : ‖(ContinuousLinearMap.adjoint A) (b i)‖ ≤ ‖A‖ := by
  calc ‖(ContinuousLinearMap.adjoint A) (b i)‖ ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖b i‖ :=
        (ContinuousLinearMap.adjoint A).le_opNorm _
    _ = ‖A‖ := by rw [LinearIsometryEquiv.norm_map, b.orthonormal.1 i, mul_one]

theorem norm_real_pow_le_one (hl : Spec lam) (i : ι) (t : ℕ) : ‖((lam i ^ t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [norm_real_pow hl]
  exact pow_le_one₀ (hl.nonneg i) (hl.le_one i)

theorem rowL2_dg (hl : Spec lam) (t : ℕ) : RowL2 (dg lam t (ι := ι)) := by
  classical
  refine rowL2_of_le (g := fun i i' => if i = i' then 1 else 0) (c := 1) (fun i => ?_)
    (fun i => ?_) (fun i i' => ?_)
  · exact summable_of_ne_finset_zero (s := {i}) fun i' hi' => by
      rw [Finset.mem_singleton] at hi'
      simp [Ne.symm hi']
  · rw [tsum_eq_single i (fun i' hi' => by simp [Ne.symm hi'])]
    simp
  · by_cases h : i = i'
    · subst h
      simp only [dg, if_true]
      exact pow_le_one₀ (norm_nonneg _) (norm_real_pow_le_one hl i t)
    · simp [dg, h]

theorem rowL2_ra (hl : Spec lam) (t : ℕ) : RowL2 (ra b A lam t) := by
  refine rowL2_of_le (g := fun i i' => ‖coef b A i i'‖ ^ 2) (c := ‖A‖ ^ 2)
    (fun i => (hasSum_coef_row b A i).summable) (fun i => ?_) (fun i i' => ?_)
  · rw [(hasSum_coef_row b A i).tsum_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_apply_le b A i) 2
  · rw [ra, norm_mul]
    refine pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ 2
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_real_pow_le_one hl i t)

theorem rowL2_ca (hl : Spec lam) (t : ℕ) : RowL2 (ca b A lam t) := by
  refine rowL2_of_le (g := fun i i' => ‖coef b A i' i‖ ^ 2) (c := ‖A‖ ^ 2)
    (fun i => (hasSum_coef_sq b A i).summable) (fun i => ?_) (fun i i' => ?_)
  · rw [(hasSum_coef_sq b A i).tsum_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_basis_le b A i) 2
  · rw [ca, norm_mul, Complex.norm_conj]
    refine pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ 2
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_real_pow_le_one hl i' t)

theorem rowL2_gU (hl : Spec lam) (u : ℕ) : RowL2 (gU b A lam u) := by
  have hy : ∀ i, Summable (fun k => ‖((lam k ^ u : ℝ) : ℂ) * conj (coef b A k i)‖ ^ 2) ∧
      ∑' k, ‖((lam k ^ u : ℝ) : ℂ) * conj (coef b A k i)‖ ^ 2 ≤ ‖A‖ ^ 2 := fun i => by
    have hle : ∀ k, ‖((lam k ^ u : ℝ) : ℂ) * conj (coef b A k i)‖ ^ 2 ≤ ‖coef b A k i‖ ^ 2 :=
      fun k => by
        rw [norm_mul, Complex.norm_conj]
        refine pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ 2
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_real_pow_le_one hl k u)
    have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle (hasSum_coef_sq b A i).summable
    refine ⟨hs, (Summable.tsum_le_tsum hle hs (hasSum_coef_sq b A i).summable).trans ?_⟩
    rw [(hasSum_coef_sq b A i).tsum_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_basis_le b A i) 2
  refine ⟨‖A‖ ^ 2 * ‖A‖ ^ 2, fun i => ?_⟩
  obtain ⟨-, hs, hle⟩ := coef_row_bessel b A (hy i).1
  have hf : (fun i' => ‖gU b A lam u i i'‖ ^ 2) =
      fun i' => ‖∑' k, ((lam k ^ u : ℝ) : ℂ) * conj (coef b A k i) * coef b A k i'‖ ^ 2 := by
    funext i'
    unfold gU
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (tsum_congr fun k => by ring)
  rw [hf]
  exact ⟨hs, hle.trans (mul_le_mul_of_nonneg_left (hy i).2 (sq_nonneg _))⟩

/-! ## 5. Weighted absolute summability of the single-replica series -/

variable (lam) in
/-- Summand of `R_{w,w'}(e, e')`. -/
def rwTerm (w w' : ℕ) (e e' : ι → ι → ℂ) (q : ι × ι) : ℂ :=
  ((lam q.1 ^ w * lam q.2 ^ w' : ℝ) : ℂ) * (e q.1 q.2 * conj (e' q.1 q.2))

variable (lam) in
/-- `R_{w,w'}(e, e') = Σ_{(i,i')} λᵢ^w λᵢ'^{w'} e(i,i') conj(e'(i,i'))`. -/
def Rw (w w' : ℕ) (e e' : ι → ι → ℂ) : ℂ := ∑' q, rwTerm lam w w' e e' q

theorem summable_wrow (hl : Spec lam) {w : ℕ} (hw : 2 ≤ w) {e : ι → ι → ℂ} (he : RowL2 e) :
    Summable fun q : ι × ι => lam q.1 ^ w * ‖e q.1 q.2‖ ^ 2 := by
  obtain ⟨c, hc⟩ := he
  set f : ι × ι → ℝ := fun q => lam q.1 ^ w * ‖e q.1 q.2‖ ^ 2 with hfdef
  have hnn : 0 ≤ f := fun q => mul_nonneg (pow_nonneg (hl.nonneg _) _) (sq_nonneg _)
  refine (summable_prod_of_nonneg hnn).2 ⟨fun i => (hc i).1.mul_left (lam i ^ w), ?_⟩
  refine Summable.of_nonneg_of_le
    (fun i => tsum_nonneg fun i' => mul_nonneg (pow_nonneg (hl.nonneg i) w) (sq_nonneg _))
    (fun i => ?_) ((hl.summable w hw).mul_right c)
  show ∑' i', lam i ^ w * ‖e i i'‖ ^ 2 ≤ lam i ^ w * c
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hc i).2 (pow_nonneg (hl.nonneg i) w)

theorem summable_norm_rwTerm (hl : Spec lam) {w : ℕ} (hw : 2 ≤ w) (w' : ℕ)
    {e e' : ι → ι → ℂ} (he : RowL2 e) (he' : RowL2 e') :
    Summable fun q => ‖rwTerm lam w w' e e' q‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
    (((summable_wrow hl hw he).add (summable_wrow hl hw he')).mul_left (1 / 2))
  obtain ⟨i, i'⟩ := q
  simp only [rwTerm]
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hl.nonneg i) w) (pow_nonneg (hl.nonneg i') w'))]
  have h0 := pow_nonneg (hl.nonneg i) w
  have h1 := pow_le_one₀ (n := w') (hl.nonneg i') (hl.le_one i')
  have h1' := pow_nonneg (hl.nonneg i') w'
  have hxy : ‖e i i'‖ * ‖e' i i'‖ ≤ 1 / 2 * (‖e i i'‖ ^ 2 + ‖e' i i'‖ ^ 2) := by
    nlinarith [sq_nonneg (‖e i i'‖ - ‖e' i i'‖)]
  have hp : 0 ≤ ‖e i i'‖ * ‖e' i i'‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc lam i ^ w * lam i' ^ w' * (‖e i i'‖ * ‖e' i i'‖)
      ≤ lam i ^ w * 1 * (‖e i i'‖ * ‖e' i i'‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h0) hp
    _ ≤ lam i ^ w * (1 / 2 * (‖e i i'‖ ^ 2 + ‖e' i i'‖ ^ 2)) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hxy h0
    _ = 1 / 2 * (lam i ^ w * ‖e i i'‖ ^ 2 + lam i ^ w * ‖e' i i'‖ ^ 2) := by ring

/-! ## 6. The 16-term expansion -/

/-- Signs `σ = (1, −1, −1, 1)`. -/
def sg : Fin 4 → ℝ := ![1, -1, -1, 1]

variable (lam) in
/-- Left-replica matrices `(G, C, R, Δ)`. -/
def eL (s u : ℕ) : Fin 4 → ι → ι → ℂ :=
  ![gU b A lam u, ca b A lam (s + u), ra b A lam (s + u), dg lam (2 * s + u)]

variable (lam) in
/-- Right-replica matrices `(Δ, R, C, G)`. -/
def eR (s u : ℕ) : Fin 4 → ι → ι → ℂ :=
  ![dg lam (2 * s + u), ra b A lam (s + u), ca b A lam (s + u), gU b A lam u]

theorem rowL2_eL (hl : Spec lam) (s u : ℕ) (α : Fin 4) : RowL2 (eL b A lam s u α) := by
  fin_cases α
  · exact rowL2_gU b A hl u
  · exact rowL2_ca b A hl (s + u)
  · exact rowL2_ra b A hl (s + u)
  · exact rowL2_dg hl (2 * s + u)

theorem rowL2_eR (hl : Spec lam) (s u : ℕ) (α : Fin 4) : RowL2 (eR b A lam s u α) := by
  fin_cases α
  · exact rowL2_dg hl (2 * s + u)
  · exact rowL2_ra b A hl (s + u)
  · exact rowL2_ca b A hl (s + u)
  · exact rowL2_gU b A hl u

theorem Bm_factor_sum (hl : Spec lam) (s u : ℕ) (i j i' j' : ι) :
    Bm b A lam s u (i, j) (i', j') =
      ∑ α : Fin 4, (sg α : ℂ) * (eL b A lam s u α i i' * eR b A lam s u α j j') := by
  rw [Bm_factor b A hl]
  simp [Fin.sum_univ_four, sg, eL, eR]
  ring

/-- `|Σ_α σ_α x_α y_α|² = Σ_{α,γ} σ_α σ_γ (x_α conj x_γ)(y_α conj y_γ)`. -/
theorem norm_sq_sum_four (x y : Fin 4 → ℂ) :
    ((‖∑ α : Fin 4, (sg α : ℂ) * (x α * y α)‖ : ℝ) : ℂ) ^ 2 =
      ∑ α : Fin 4, ∑ γ : Fin 4, (sg α : ℂ) * (sg γ : ℂ) *
        ((x α * conj (x γ)) * (y α * conj (y γ))) := by
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => ?_
  simp only [map_mul, Complex.conj_ofReal]
  ring

theorem Hterm_expand (hl : Spec lam) (s u w w' : ℕ) (i j i' j' : ι) :
    ((Hterm b A lam s u w w' ((i, j), (i', j')) : ℝ) : ℂ) =
      ∑ α : Fin 4, ∑ γ : Fin 4, (sg α : ℂ) * (sg γ : ℂ) *
        (rwTerm lam w w' (eL b A lam s u α) (eL b A lam s u γ) (i, i') *
          rwTerm lam w w' (eR b A lam s u α) (eR b A lam s u γ) (j, j')) := by
  unfold Hterm
  simp only
  rw [Bm_factor_sum b A hl]
  push_cast
  rw [norm_sq_sum_four, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [rwTerm, pw]
  push_cast
  ring

theorem hasSum_prod_rwTerm (hl : Spec lam) {w : ℕ} (hw : 2 ≤ w) (w' : ℕ)
    {e e' f f' : ι → ι → ℂ} (he : RowL2 e) (he' : RowL2 e') (hf : RowL2 f) (hf' : RowL2 f') :
    HasSum (fun Q : (ι × ι) × (ι × ι) => rwTerm lam w w' e e' Q.1 * rwTerm lam w w' f f' Q.2)
      (Rw lam w w' e e' * Rw lam w w' f f') := by
  have h1 := summable_norm_rwTerm hl hw w' he he'
  have h2 := summable_norm_rwTerm hl hw w' hf hf'
  have hs := summable_mul_of_summable_norm h1 h2
  rw [Rw, Rw, tsum_mul_tsum_of_summable_norm h1 h2]
  exact hs.hasSum

/-- **The 16-term expansion of `Z² H`**, as an absolutely convergent identity. -/
theorem hasSum_Hterm_expand (hl : Spec lam) (s u : ℕ) {w : ℕ} (hw : 2 ≤ w) (w' : ℕ) :
    HasSum (fun P => ((Hterm b A lam s u w w' P : ℝ) : ℂ))
      (∑ α : Fin 4, ∑ γ : Fin 4, (sg α : ℂ) * (sg γ : ℂ) *
        (Rw lam w w' (eL b A lam s u α) (eL b A lam s u γ) *
          Rw lam w w' (eR b A lam s u α) (eR b A lam s u γ))) := by
  set e := Equiv.prodProdProdComm ι ι ι ι
  rw [← e.symm.hasSum_iff]
  have hf : ((fun P => ((Hterm b A lam s u w w' P : ℝ) : ℂ)) ∘ e.symm) =
      fun Q => ∑ α : Fin 4, ∑ γ : Fin 4, (sg α : ℂ) * (sg γ : ℂ) *
        (rwTerm lam w w' (eL b A lam s u α) (eL b A lam s u γ) Q.1 *
          rwTerm lam w w' (eR b A lam s u α) (eR b A lam s u γ) Q.2) := by
    funext Q
    obtain ⟨⟨i, i'⟩, ⟨j, j'⟩⟩ := Q
    exact Hterm_expand b A hl s u w w' i j i' j'
  rw [hf]
  refine hasSum_sum fun α _ => hasSum_sum fun γ _ => ?_
  exact (hasSum_prod_rwTerm hl hw w' (rowL2_eL b A hl s u α) (rowL2_eL b A hl s u γ)
    (rowL2_eR b A hl s u α) (rowL2_eR b A hl s u γ)).mul_left _

theorem tsum_Hterm_expand (hl : Spec lam) (s u : ℕ) {w : ℕ} (hw : 2 ≤ w) (w' : ℕ) :
    ((∑' P, Hterm b A lam s u w w' P : ℝ) : ℂ) =
      ∑ α : Fin 4, ∑ γ : Fin 4, (sg α : ℂ) * (sg γ : ℂ) *
        (Rw lam w w' (eL b A lam s u α) (eL b A lam s u γ) *
          Rw lam w w' (eR b A lam s u α) (eR b A lam s u γ)) := by
  rw [Complex.ofReal_tsum]
  exact (hasSum_Hterm_expand b A hl s u hw w').tsum_eq

/-- `Z_M² H = Σ_{16}`, with `Z_M > 0`. -/
theorem Zsq_Hq_expand (hl : Spec lam) (s u v : ℕ) {w : ℕ} (hw : 2 ≤ w) (w' : ℕ)
    (hZ : Zs lam (2 * s + u + v) ≠ 0) :
    ((Zs lam (2 * s + u + v) ^ 2 * Hq b A lam s u v w w' : ℝ) : ℂ) =
      ∑ α : Fin 4, ∑ γ : Fin 4, (sg α : ℂ) * (sg γ : ℂ) *
        (Rw lam w w' (eL b A lam s u α) (eL b A lam s u γ) *
          Rw lam w w' (eR b A lam s u α) (eR b A lam s u γ)) := by
  rw [← tsum_Hterm_expand b A hl s u hw w', Hq, mul_div_cancel₀ _ (pow_ne_zero 2 hZ)]

/-! ## 7. Time length and the pure-`K` factor -/

/-- `M + w + w' = 2v`, `M = 2s+u+v` ⟹ `w + w' + 2(2s+u) = M`: each replica has time length `M`. -/
theorem time_length {s u v w w' : ℕ} (hM : 2 * s + u + v + w + w' = 2 * v) :
    w + w' + 2 * (2 * s + u) = 2 * s + u + v := by omega

/-- `R_{w,w'}(Δ_t, Δ_{t'}) = Σᵢ λᵢ^{w+w'+t+t'}` (the replica carrying no insertion). -/
theorem Rw_dg_dg (t t' w w' : ℕ) :
    Rw lam w w' (dg lam t) (dg lam t') = ((∑' i, lam i ^ (w + w' + t + t') : ℝ) : ℂ) := by
  classical
  have hinj : Function.Injective (fun i : ι => (i, i)) := fun _ _ h => (Prod.ext_iff.1 h).1
  have hsupp : Function.support (rwTerm lam w w' (dg lam t) (dg lam t')) ⊆
      Set.range (fun i : ι => (i, i)) := by
    intro q hq
    by_contra hn
    apply hq
    have hne : q.1 ≠ q.2 := fun h => hn ⟨q.1, by rcases q with ⟨a, c⟩; simp only at h; subst h; rfl⟩
    simp [rwTerm, dg, hne]
  rw [Rw, ← hinj.tsum_eq hsupp, Complex.ofReal_tsum]
  congr 1
  funext i
  simp only [rwTerm, dg, if_true, Complex.conj_ofReal]
  push_cast
  ring

/-- With `M + w + w' = 2v`: `R_{w,w'}(Δ, Δ) = Z_M`, `Δ = dg (2s+u)`. -/
theorem Rw_dg_dg_eq_Zs {s u v w w' : ℕ} (hM : 2 * s + u + v + w + w' = 2 * v) :
    Rw lam w w' (dg lam (2 * s + u)) (dg lam (2 * s + u)) = ((Zs lam (2 * s + u + v) : ℝ) : ℂ) := by
  rw [Rw_dg_dg, Zs]
  congr 3
  funext i
  congr 1
  omega

end Expansion

end MassGapBridge.Replica
