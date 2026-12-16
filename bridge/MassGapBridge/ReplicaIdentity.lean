import MassGapBridge.TransferKernel

/-!
# MassGapBridge.ReplicaIdentity — Phase 2.2a (exact two-replica identity)

Abstract setting: a Hilbert space `E`, a Hilbert basis `b` of eigenvectors of a symmetric operator
`K` (`K bᵢ = λᵢ bᵢ`), with `0 ≤ λᵢ ≤ 1` and **only** `Σ λᵢᵗ < ∞` for `t ≥ 2`
(`K²` trace class; `K` itself is *not* assumed trace class), and any bounded operator `A`.
Let `M = 2s + u + v` with `v ≥ 2`, `aₖᵢ = ⟪bₖ, A bᵢ⟫`.

**Traces on `E`** (diagonal sums in the eigenbasis, proved as identities of operators):
* `Z_M = Tr K^M = Σ λᵢ^M` (`hasSum_trace_pow`);
* `Tr(A K^{M−s}) = Σ λᵢ^{M−s} aᵢᵢ =: t` (`hasSum_trace_A_pow`), with `M − s = s + u + v`;
* `Tr(A† K^u A K^v) = Σᵢ λᵢ^v Σₖ λₖ^u |aₖᵢ|² =: T₁` (`hasSum_trace_corr`), `A†` the adjoint;
* `C_M(u) = T₁/Z_M − |t/Z_M|²` (`corr`).

**Replica side.** On `E ⊗ E` with product basis `bᵢ ⊗ bⱼ`, `P = K ⊗ K` is diagonal with
eigenvalues `λᵢλⱼ`, and `D_A = A ⊗ K^s − K^s ⊗ A` has matrix elements
`⟪bₖ⊗bₗ, D_A (bᵢ⊗bⱼ)⟫ = aₖᵢ λⱼˢ δₗⱼ − λᵢˢ δₖᵢ aₗⱼ` (`Dm`). Hence
`Tr(D_A† P^u D_A P^v) = Σ_{(i,j),(k,l)} (λᵢλⱼ)^v (λₖλₗ)^u |Dm|²` (`replicaTerm`), the squared
Hilbert–Schmidt norm of `P^{u/2} D_A P^{v/2}`.

**Theorem** (`replica_identity`): this series converges and
`Σ replicaTerm = 2 Z_M² C_M(u)`; consequently `C_M(u) ≥ 0`. Also
`⟪Ω₂, D_A Ω₂⟫ = Dm((j0,j0),(j0,j0)) = 0` (`Dm_diag`).

**Remaining obligation (reported, not assumed):** Mathlib has no completed Hilbert tensor product
`E ⊗̂ E` of infinite-dimensional spaces nor a trace-class theory. The replica trace is therefore
formalized through its matrix elements in the product basis (the standard expansion of
`Tr(X† P^u X P^v)` for `P` diagonal). Constructing `E ⊗̂ E`, the bounded operators `P`, `D_A`,
and identifying the operator trace with `Σ replicaTerm` is obligation **O-2.2a-1**.

§3 instantiates the theorem for the concrete normalized Wilson transfer operator
`normalizedTransfer g n hβ` of `TransferKernel.lean`. No seed is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace MassGapBridge.Replica

/-! ## 1. Traces on `E` in an eigenbasis -/

section Abstract

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type} (b : HilbertBasis ι ℂ E)

/-- Matrix elements `aₖᵢ = ⟪bₖ, A bᵢ⟫`. -/
def coef (A : E →L[ℂ] E) (k i : ι) : ℂ := ⟪b k, A (b i)⟫_ℂ

/-- Hypotheses on the spectrum: `0 ≤ λ ≤ 1`, `Σ λᵗ < ∞` for `t ≥ 2` only. -/
structure Spec (lam : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ lam i
  le_one : ∀ i, lam i ≤ 1
  summable : ∀ t, 2 ≤ t → Summable fun i => lam i ^ t

variable (A : E →L[ℂ] E) {lam : ι → ℝ}

theorem hasSum_coef_sq (i : ι) : HasSum (fun k => ‖coef b A k i‖ ^ 2) (‖A (b i)‖ ^ 2) :=
  TransferKernel.hasSum_norm_sq_inner b (A (b i))

theorem norm_apply_basis_le (i : ι) : ‖A (b i)‖ ≤ ‖A‖ := by
  have := A.le_opNorm (b i)
  rwa [b.orthonormal.1 i, mul_one] at this

theorem norm_coef_le (k i : ι) : ‖coef b A k i‖ ≤ ‖A‖ := by
  calc ‖coef b A k i‖ ≤ ‖b k‖ * ‖A (b i)‖ := norm_inner_le_norm _ _
    _ = ‖A (b i)‖ := by rw [b.orthonormal.1 k, one_mul]
    _ ≤ ‖A‖ := norm_apply_basis_le b A i

variable {K : E →L[ℂ] E}

theorem inner_basis_pow (hs : K.IsSymmetric) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i)
    (k : ι) (x : E) : ∀ u : ℕ, ⟪b k, (K ^ u) x⟫_ℂ = (lam k : ℂ) ^ u * ⟪b k, x⟫_ℂ
  | 0 => by simp
  | u + 1 => by
    rw [pow_succ']
    show ⟪b k, K ((K ^ u) x)⟫_ℂ = _
    have h1 : ⟪K (b k), (K ^ u) x⟫_ℂ = ⟪b k, K ((K ^ u) x)⟫_ℂ := hs (b k) _
    rw [← h1, hK k, inner_smul_left, Complex.conj_ofReal, inner_basis_pow hs hK k x u]
    ring

theorem pow_apply_basis (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (u : ℕ) (i : ι) :
    (K ^ u) (b i) = ((lam i ^ u : ℝ) : ℂ) • b i := by
  rw [YangMillsMassGap.EigenBasis.pow_apply_eigen _ (hK i) u]
  push_cast
  rfl

/-- `⟪x, K^u x⟫ = Σₖ λₖ^u |⟪bₖ, x⟫|²`. -/
theorem hasSum_inner_pow (hs : K.IsSymmetric) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i)
    (u : ℕ) (x : E) :
    HasSum (fun k => ((lam k ^ u * ‖⟪b k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ⟪x, (K ^ u) x⟫_ℂ := by
  have h := b.hasSum_inner_mul_inner x ((K ^ u) x)
  have hf : (fun k => ⟪x, b k⟫_ℂ * ⟪b k, (K ^ u) x⟫_ℂ) =
      fun k => ((lam k ^ u * ‖⟪b k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    funext k
    rw [inner_basis_pow b hs hK k x u, ← inner_conj_symm x (b k)]
    have : conj ⟪b k, x⟫_ℂ * ((lam k : ℂ) ^ u * ⟪b k, x⟫_ℂ) =
        (lam k : ℂ) ^ u * (conj ⟪b k, x⟫_ℂ * ⟪b k, x⟫_ℂ) := by ring
    rw [this, RCLike.conj_mul]
    push_cast
    rfl
  rwa [hf] at h

variable (lam) in
/-- `g(i, k) = λᵢ^v λₖ^u |aₖᵢ|²`. -/
def gTerm (u v : ℕ) (p : ι × ι) : ℝ := lam p.1 ^ v * lam p.2 ^ u * ‖coef b A p.2 p.1‖ ^ 2

theorem gTerm_nonneg (hl : Spec lam) (u v : ℕ) : 0 ≤ gTerm b A lam u v := fun p => by
  unfold gTerm
  have := hl.nonneg p.1
  have := hl.nonneg p.2
  positivity

theorem summable_gTerm_fiber (hl : Spec lam) (u v : ℕ) (i : ι) :
    Summable fun k => gTerm b A lam u v (i, k) := by
  refine Summable.of_nonneg_of_le (fun k => gTerm_nonneg b A hl u v (i, k)) (fun k => ?_)
    ((hasSum_coef_sq b A i).summable.mul_left (lam i ^ v))
  unfold gTerm
  have h1 : lam k ^ u ≤ 1 := pow_le_one₀ (hl.nonneg k) (hl.le_one k)
  have h2 : 0 ≤ lam i ^ v * ‖coef b A k i‖ ^ 2 := by
    have := hl.nonneg i; positivity
  nlinarith [pow_nonneg (hl.nonneg k) u]

theorem tsum_gTerm_fiber_le (hl : Spec lam) (u v : ℕ) (i : ι) :
    ∑' k, gTerm b A lam u v (i, k) ≤ lam i ^ v * ‖A‖ ^ 2 := by
  have hle : ∑' k, gTerm b A lam u v (i, k) ≤ lam i ^ v * ‖A (b i)‖ ^ 2 := by
    refine hasSum_le (fun k => ?_) (summable_gTerm_fiber b A hl u v i).hasSum
      ((hasSum_coef_sq b A i).mul_left (lam i ^ v))
    unfold gTerm
    have h1 : lam k ^ u ≤ 1 := pow_le_one₀ (hl.nonneg k) (hl.le_one k)
    have h2 : 0 ≤ lam i ^ v * ‖coef b A k i‖ ^ 2 := by
      have := hl.nonneg i; positivity
    nlinarith [pow_nonneg (hl.nonneg k) u]
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hl.nonneg i) v))
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_basis_le b A i) 2

theorem summable_gTerm (hl : Spec lam) (u : ℕ) {v : ℕ} (hv : 2 ≤ v) :
    Summable (gTerm b A lam u v) := by
  refine (summable_prod_of_nonneg (gTerm_nonneg b A hl u v)).2
    ⟨summable_gTerm_fiber b A hl u v, ?_⟩
  refine Summable.of_nonneg_of_le (fun i => tsum_nonneg fun k => gTerm_nonneg b A hl u v (i, k))
    (tsum_gTerm_fiber_le b A hl u v) ((hl.summable v hv).mul_right _)

variable (lam) in
/-- `T₁ = Tr(A† K^u A K^v)` (value). -/
def T1 (u v : ℕ) : ℝ := ∑' p, gTerm b A lam u v p

variable (lam) in
/-- `Z_M = Tr K^M` (value). -/
def Zs (M : ℕ) : ℝ := ∑' i, lam i ^ M

variable (lam) in
/-- `cᵢ = λᵢ^r aᵢᵢ`, the diagonal of `A K^r`. -/
def cTerm (r : ℕ) (i : ι) : ℂ := ((lam i ^ r : ℝ) : ℂ) * coef b A i i

variable (lam) in
/-- `t = Tr(A K^r)` (value). -/
def tr (r : ℕ) : ℂ := ∑' i, cTerm b A lam r i

theorem summable_cTerm (hl : Spec lam) {r : ℕ} (hr : 2 ≤ r) :
    Summable (cTerm b A lam r) := by
  refine Summable.of_norm_bounded ((hl.summable r hr).mul_right ‖A‖) fun i => ?_
  unfold cTerm
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hl.nonneg i) r)]
  exact mul_le_mul_of_nonneg_left (norm_coef_le b A i i) (pow_nonneg (hl.nonneg i) r)

/-- **`Tr K^M = Z_M`** (diagonal sum in the eigenbasis). -/
theorem hasSum_trace_pow (hl : Spec lam) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) {M : ℕ}
    (hM : 2 ≤ M) :
    HasSum (fun i => ⟪b i, (K ^ M) (b i)⟫_ℂ) ((Zs lam M : ℝ) : ℂ) := by
  have hf : (fun i => ⟪b i, (K ^ M) (b i)⟫_ℂ) = fun i => ((lam i ^ M : ℝ) : ℂ) := by
    funext i
    rw [pow_apply_basis b hK, inner_smul_right, TransferKernel.inner_self_basis, mul_one]
  rw [hf]
  exact Complex.hasSum_ofReal.2 (hl.summable M hM).hasSum

/-- **`Tr(A K^r) = t`**. -/
theorem hasSum_trace_A_pow (hl : Spec lam) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) {r : ℕ}
    (hr : 2 ≤ r) :
    HasSum (fun i => ⟪b i, (A.comp (K ^ r)) (b i)⟫_ℂ) (tr b A lam r) := by
  have hf : (fun i => ⟪b i, (A.comp (K ^ r)) (b i)⟫_ℂ) = cTerm b A lam r := by
    funext i
    rw [ContinuousLinearMap.comp_apply, pow_apply_basis b hK, map_smul, inner_smul_right]
    rfl
  rw [hf]
  exact (summable_cTerm b A hl hr).hasSum

/-- **`Tr(A† K^u A K^v) = T₁`** (needs only `v ≥ 2`). -/
theorem hasSum_trace_corr (hl : Spec lam) (hs : K.IsSymmetric)
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (u : ℕ) {v : ℕ} (hv : 2 ≤ v) :
    HasSum (fun i => ⟪b i, ((ContinuousLinearMap.adjoint A).comp
      ((K ^ u).comp (A.comp (K ^ v)))) (b i)⟫_ℂ) ((T1 b A lam u v : ℝ) : ℂ) := by
  have hfib : ∀ i, HasSum (fun k => gTerm b A lam u v (i, k))
      (lam i ^ v * ∑' k, lam k ^ u * ‖coef b A k i‖ ^ 2) := by
    intro i
    have h := (summable_gTerm_fiber b A hl u v i).hasSum
    have he : ∑' k, gTerm b A lam u v (i, k) =
        lam i ^ v * ∑' k, lam k ^ u * ‖coef b A k i‖ ^ 2 := by
      rw [← tsum_mul_left]
      congr 1
      funext k
      unfold gTerm
      ring
    rwa [he] at h
  have hreal : HasSum (fun i => lam i ^ v * ∑' k, lam k ^ u * ‖coef b A k i‖ ^ 2)
      (T1 b A lam u v) :=
    (summable_gTerm b A hl u hv).hasSum.prod_fiberwise hfib
  have hf : (fun i => ⟪b i, ((ContinuousLinearMap.adjoint A).comp
      ((K ^ u).comp (A.comp (K ^ v)))) (b i)⟫_ℂ) =
      fun i => ((lam i ^ v * ∑' k, lam k ^ u * ‖coef b A k i‖ ^ 2 : ℝ) : ℂ) := by
    funext i
    simp only [ContinuousLinearMap.comp_apply]
    rw [pow_apply_basis b hK v i, map_smul, map_smul, map_smul, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right]
    have hin := hasSum_inner_pow b hs hK u (A (b i))
    have hsum : Summable fun k => lam k ^ u * ‖coef b A k i‖ ^ 2 :=
      Summable.of_nonneg_of_le
        (fun k => mul_nonneg (pow_nonneg (hl.nonneg k) u) (sq_nonneg _))
        (fun k => by
          have h1 : lam k ^ u ≤ 1 := pow_le_one₀ (hl.nonneg k) (hl.le_one k)
          nlinarith [sq_nonneg ‖coef b A k i‖, pow_nonneg (hl.nonneg k) u])
        (hasSum_coef_sq b A i).summable
    have huniq := hin.unique (Complex.hasSum_ofReal.2 hsum.hasSum)
    rw [huniq]
    push_cast
    rfl
  rw [hf]
  exact Complex.hasSum_ofReal.2 hreal

variable (lam) in
/-- `C_M(u) = T₁/Z_M − |t/Z_M|²`, `M = 2s + u + v`, `M − s = s + u + v`. -/
def corr (s u v : ℕ) : ℝ :=
  T1 b A lam u v / Zs lam (2 * s + u + v) -
    ‖tr b A lam (s + u + v) / (Zs lam (2 * s + u + v) : ℂ)‖ ^ 2

/-! ## 2. The replica side and the identity -/

variable (lam) in
/-- First part of the matrix element: `⟪bₖ⊗bₗ, (A ⊗ K^s)(bᵢ⊗bⱼ)⟫ = aₖᵢ λⱼˢ δₗⱼ`;
`x = ((i, j), (k, l))`. -/
def Xm (s : ℕ) (x : (ι × ι) × (ι × ι)) : ℂ := by
  classical exact
    if x.2.2 = x.1.2 then coef b A x.2.1 x.1.1 * ((lam x.1.2 ^ s : ℝ) : ℂ) else 0

variable (lam) in
/-- Second part: `⟪bₖ⊗bₗ, (K^s ⊗ A)(bᵢ⊗bⱼ)⟫ = λᵢˢ δₖᵢ aₗⱼ`. -/
def Ym (s : ℕ) (x : (ι × ι) × (ι × ι)) : ℂ := by
  classical exact
    if x.2.1 = x.1.1 then ((lam x.1.1 ^ s : ℝ) : ℂ) * coef b A x.2.2 x.1.2 else 0

variable (lam) in
/-- Matrix element `⟪bₖ⊗bₗ, D_A (bᵢ⊗bⱼ)⟫`, `D_A = A ⊗ K^s − K^s ⊗ A`. -/
def Dm (s : ℕ) (x : (ι × ι) × (ι × ι)) : ℂ := Xm b A lam s x - Ym b A lam s x

variable (lam) in
/-- Weight `(λᵢλⱼ)^v (λₖλₗ)^u` of `P^v` (input) and `P^u` (output). -/
def wt (u v : ℕ) (x : (ι × ι) × (ι × ι)) : ℝ :=
  (lam x.1.1 * lam x.1.2) ^ v * (lam x.2.1 * lam x.2.2) ^ u

variable (lam) in
/-- The terms of `Tr(D_A† P^u D_A P^v)` in the product basis. -/
def replicaTerm (s u v : ℕ) (x : (ι × ι) × (ι × ι)) : ℝ :=
  wt lam u v x * ‖Dm b A lam s x‖ ^ 2

/-- `⟪Ω₂, D_A Ω₂⟫ = 0`: the diagonal matrix elements of `D_A` vanish (`Ω₂ = b_{j0} ⊗ b_{j0}`). -/
theorem Dm_diag (s : ℕ) (i : ι) : Dm b A lam s ((i, i), (i, i)) = 0 := by
  simp only [Dm, Xm, Ym, if_true]
  ring

theorem wt_nonneg (hl : Spec lam) (u v : ℕ) (x : (ι × ι) × (ι × ι)) : 0 ≤ wt lam u v x := by
  unfold wt
  have := hl.nonneg x.1.1; have := hl.nonneg x.1.2
  have := hl.nonneg x.2.1; have := hl.nonneg x.2.2
  positivity

theorem replicaTerm_nonneg (hl : Spec lam) (s u v : ℕ) (x : (ι × ι) × (ι × ι)) :
    0 ≤ replicaTerm b A lam s u v x :=
  mul_nonneg (wt_nonneg hl u v x) (sq_nonneg _)

/-- Embeddings of the supports of the three pieces. -/
def e1 (p : (ι × ι) × ι) : (ι × ι) × (ι × ι) := ((p.1.1, p.2), (p.1.2, p.2))
def e2 (p : (ι × ι) × ι) : (ι × ι) × (ι × ι) := ((p.2, p.1.1), (p.2, p.1.2))
def e3 (p : ι × ι) : (ι × ι) × (ι × ι) := (p, p)

theorem e1_inj : Function.Injective (e1 (ι := ι)) := by
  rintro ⟨⟨i, k⟩, j⟩ ⟨⟨i', k'⟩, j'⟩ h
  simp only [e1, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, -⟩ := h
  rfl

theorem e2_inj : Function.Injective (e2 (ι := ι)) := by
  rintro ⟨⟨j, l⟩, i⟩ ⟨⟨j', l'⟩, i'⟩ h
  simp only [e2, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, -, rfl⟩ := h
  rfl

theorem e3_inj : Function.Injective (e3 (ι := ι)) := fun p q h => by
  simp only [e3, Prod.mk.injEq] at h
  exact h.1

theorem norm_real_pow (hl : Spec lam) (i : ι) (s : ℕ) : ‖((lam i ^ s : ℝ) : ℂ)‖ = lam i ^ s := by
  rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hl.nonneg i) s)]

/-- Piece 1: `Σ w |X|² = T₁ Z_M` (support `l = j`, embedding `e1`). -/
theorem piece1 (hl : Spec lam) (s u : ℕ) {v : ℕ} (hv : 2 ≤ v) :
    HasSum (fun x => wt lam u v x * ‖Xm b A lam s x‖ ^ 2)
      (T1 b A lam u v * Zs lam (2 * s + u + v)) := by
  classical
  have hM : 2 ≤ 2 * s + u + v := by omega
  have hprod := (summable_gTerm b A hl u hv).hasSum.mul (hl.summable _ hM).hasSum
    ((summable_gTerm b A hl u hv).mul_of_nonneg (hl.summable _ hM)
      (gTerm_nonneg b A hl u v) fun i => pow_nonneg (hl.nonneg i) _)
  refine (e1_inj.hasSum_iff fun x hx => ?_).1 ?_
  · have hne : x.2.2 ≠ x.1.2 := fun h => hx ⟨((x.1.1, x.2.1), x.1.2), by
      rcases x with ⟨⟨i, j⟩, ⟨k, l⟩⟩; simp only at h; subst h; rfl⟩
    simp [Xm, hne]
  · have hf : (fun x => wt lam u v x * ‖Xm b A lam s x‖ ^ 2) ∘ e1 =
        fun p : (ι × ι) × ι => gTerm b A lam u v p.1 * lam p.2 ^ (2 * s + u + v) := by
      funext p
      rcases p with ⟨⟨i, k⟩, j⟩
      simp only [Function.comp_apply, e1, Xm, if_true, wt, gTerm]
      rw [norm_mul, norm_real_pow hl]
      ring
    rw [hf]
    exact hprod

/-- Piece 2: `Σ w |Y|² = T₁ Z_M` (support `k = i`, embedding `e2`). -/
theorem piece2 (hl : Spec lam) (s u : ℕ) {v : ℕ} (hv : 2 ≤ v) :
    HasSum (fun x => wt lam u v x * ‖Ym b A lam s x‖ ^ 2)
      (T1 b A lam u v * Zs lam (2 * s + u + v)) := by
  classical
  have hM : 2 ≤ 2 * s + u + v := by omega
  have hprod := (summable_gTerm b A hl u hv).hasSum.mul (hl.summable _ hM).hasSum
    ((summable_gTerm b A hl u hv).mul_of_nonneg (hl.summable _ hM)
      (gTerm_nonneg b A hl u v) fun i => pow_nonneg (hl.nonneg i) _)
  refine (e2_inj.hasSum_iff fun x hx => ?_).1 ?_
  · have hne : x.2.1 ≠ x.1.1 := fun h => hx ⟨((x.1.2, x.2.2), x.1.1), by
      rcases x with ⟨⟨i, j⟩, ⟨k, l⟩⟩; simp only at h; subst h; rfl⟩
    simp [Ym, hne]
  · have hf : (fun x => wt lam u v x * ‖Ym b A lam s x‖ ^ 2) ∘ e2 =
        fun p : (ι × ι) × ι => gTerm b A lam u v p.1 * lam p.2 ^ (2 * s + u + v) := by
      funext p
      rcases p with ⟨⟨j, l⟩, i⟩
      simp only [Function.comp_apply, e2, Ym, if_true, wt, gTerm]
      rw [norm_mul, norm_real_pow hl]
      ring
    rw [hf]
    exact hprod

/-- The diagonal `cᵢ = λᵢ^r aᵢᵢ` is absolutely summable for `r ≥ 2`. -/
theorem summable_norm_cTerm (hl : Spec lam) {r : ℕ} (hr : 2 ≤ r) :
    Summable fun i => ‖cTerm b A lam r i‖ :=
  Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (fun i => by
      unfold cTerm
      rw [norm_mul, norm_real_pow hl]
      exact mul_le_mul_of_nonneg_left (norm_coef_le b A i i) (pow_nonneg (hl.nonneg i) _))
    ((hl.summable _ hr).mul_right ‖A‖)

/-- `Σ_{i,j} Re(c̄ᵢ cⱼ) = |t|²`. -/
theorem hasSum_re_conj_mul (hl : Spec lam) {r : ℕ} (hr : 2 ≤ r) :
    HasSum (fun p : ι × ι => (conj (cTerm b A lam r p.1) * cTerm b A lam r p.2).re)
      (‖tr b A lam r‖ ^ 2) := by
  have hc : HasSum (cTerm b A lam r) (tr b A lam r) := (summable_cTerm b A hl hr).hasSum
  have hcn := summable_norm_cTerm b A hl hr
  have hcc : HasSum (fun i => conj (cTerm b A lam r i)) (conj (tr b A lam r)) :=
    Complex.hasSum_conj'.2 hc
  have hcn' : Summable fun i => ‖conj (cTerm b A lam r i)‖ :=
    hcn.congr fun i => (Complex.norm_conj (cTerm b A lam r i)).symm
  have hsm : Summable fun x : ι × ι => conj (cTerm b A lam r x.1) * cTerm b A lam r x.2 :=
    summable_mul_of_summable_norm (R := ℂ) (f := fun i => conj (cTerm b A lam r i))
      (g := cTerm b A lam r) hcn' hcn
  have hprod : HasSum (fun x : ι × ι => conj (cTerm b A lam r x.1) * cTerm b A lam r x.2)
      (conj (tr b A lam r) * tr b A lam r) :=
    HasSum.mul (f := fun i => conj (cTerm b A lam r i)) (g := cTerm b A lam r) hcc hc hsm
  have hre : HasSum (fun x : ι × ι => (conj (cTerm b A lam r x.1) * cTerm b A lam r x.2).re)
      (conj (tr b A lam r) * tr b A lam r).re := Complex.hasSum_re hprod
  have hval : (conj (tr b A lam r) * tr b A lam r).re = ‖tr b A lam r‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rwa [hval] at hre

/-- Off the diagonal support, `⟪X, Y⟫ = 0`. -/
theorem inner_XY_eq_zero (s : ℕ) (x : (ι × ι) × (ι × ι)) (hx : x ∉ Set.range e3) :
    ⟪Xm b A lam s x, Ym b A lam s x⟫_ℂ = 0 := by
  classical
  rcases x with ⟨⟨i, j⟩, ⟨k, l⟩⟩
  by_cases hl2 : l = j
  · by_cases hk : k = i
    · subst hl2; subst hk; exact absurd ⟨(k, l), rfl⟩ hx
    · have : Ym b A lam s ((i, j), (k, l)) = 0 := by
        simp only [Ym]; exact if_neg hk
      rw [this, inner_zero_right]
  · have : Xm b A lam s ((i, j), (k, l)) = 0 := by
      simp only [Xm]; exact if_neg hl2
    rw [this, inner_zero_left]

/-- On the diagonal support: `w Re⟪X, Y⟫ = Re(c̄ᵢ cⱼ)` with `c = λ^{s+u+v} a`. -/
theorem wt_inner_XY_e3 (s u v : ℕ) (p : ι × ι) :
    wt lam u v (e3 p) * RCLike.re ⟪Xm b A lam s (e3 p), Ym b A lam s (e3 p)⟫_ℂ =
      (conj (cTerm b A lam (s + u + v) p.1) * cTerm b A lam (s + u + v) p.2).re := by
  classical
  rcases p with ⟨i, j⟩
  simp only [e3, Xm, Ym, if_true, wt, cTerm, RCLike.inner_apply, RCLike.re_to_complex]
  rw [← Complex.re_ofReal_mul]
  congr 1
  simp only [map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- Piece 3: `Σ w Re⟪X, Y⟫ = |t|²`, `t = Tr(A K^{s+u+v})` (support `k = i, l = j`). -/
theorem piece3 (hl : Spec lam) (s u v : ℕ) (hr : 2 ≤ s + u + v) :
    HasSum (fun x => wt lam u v x * RCLike.re ⟪Xm b A lam s x, Ym b A lam s x⟫_ℂ)
      (‖tr b A lam (s + u + v)‖ ^ 2) := by
  refine (e3_inj.hasSum_iff fun x hx => ?_).1 ?_
  · rw [inner_XY_eq_zero b A s x hx, map_zero, mul_zero]
  · have hf : (fun x => wt lam u v x * RCLike.re ⟪Xm b A lam s x, Ym b A lam s x⟫_ℂ) ∘ e3 =
        fun p : ι × ι => (conj (cTerm b A lam (s + u + v) p.1) *
          cTerm b A lam (s + u + v) p.2).re := funext (wt_inner_XY_e3 b A s u v)
    rw [hf]
    exact hasSum_re_conj_mul b A hl hr

/-- Pointwise `|X − Y|² = |X|² + |Y|² − 2 Re⟪X, Y⟫`. -/
theorem replicaTerm_split (s u v : ℕ) : replicaTerm b A lam s u v = fun x =>
    wt lam u v x * ‖Xm b A lam s x‖ ^ 2 + wt lam u v x * ‖Ym b A lam s x‖ ^ 2 -
      2 * (wt lam u v x * RCLike.re ⟪Xm b A lam s x, Ym b A lam s x⟫_ℂ) := by
  funext x
  unfold replicaTerm Dm
  rw [@norm_sub_sq ℂ ℂ _ _ _ (Xm b A lam s x) (Ym b A lam s x)]
  ring

/-- **Exact two-replica identity.** For `v ≥ 2` and `Z_M > 0`,
`Σ_{(i,j),(k,l)} (λᵢλⱼ)^v (λₖλₗ)^u |⟪bₖ⊗bₗ, D_A(bᵢ⊗bⱼ)⟫|² = 2 Z_M² C_M(u)`. -/
theorem replica_identity (hl : Spec lam) (s u : ℕ) {v : ℕ} (hv : 2 ≤ v)
    (hZ : 0 < Zs lam (2 * s + u + v)) :
    HasSum (replicaTerm b A lam s u v) (2 * Zs lam (2 * s + u + v) ^ 2 * corr b A lam s u v) := by
  rw [replicaTerm_split]
  have htot := ((piece1 b A hl s u hv).add (piece2 b A hl s u hv)).sub
    ((piece3 b A hl s u v (by omega)).mul_left 2)
  have hZn : ‖((Zs lam (2 * s + u + v) : ℝ) : ℂ)‖ = Zs lam (2 * s + u + v) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hZ.le]
  have hval : 2 * Zs lam (2 * s + u + v) ^ 2 * corr b A lam s u v =
      T1 b A lam u v * Zs lam (2 * s + u + v) + T1 b A lam u v * Zs lam (2 * s + u + v) -
        2 * ‖tr b A lam (s + u + v)‖ ^ 2 := by
    rw [corr, norm_div, hZn]
    field_simp
    ring
  rw [hval]
  exact htot

/-- **Non-negativity**: `Tr(D_A† P^u D_A P^v) ≥ 0`, hence `C_M(u) ≥ 0`. -/
theorem corr_nonneg (hl : Spec lam) (s u : ℕ) {v : ℕ} (hv : 2 ≤ v)
    (hZ : 0 < Zs lam (2 * s + u + v)) : 0 ≤ corr b A lam s u v := by
  have h := replica_identity b A hl s u hv hZ
  have h0 : 0 ≤ 2 * Zs lam (2 * s + u + v) ^ 2 * corr b A lam s u v :=
    hasSum_le (replicaTerm_nonneg b A hl s u v) hasSum_zero h
  have hpos : 0 < 2 * Zs lam (2 * s + u + v) ^ 2 := by positivity
  exact (mul_nonneg_iff_of_pos_left hpos).1 h0

/-- `Z_M ≥ 1 > 0` when `λ_{j0} = 1`. -/
theorem Zs_pos (hl : Spec lam) {j0 : ι} (h1 : lam j0 = 1) {M : ℕ} (hM : 2 ≤ M) :
    0 < Zs lam M := by
  have h := le_hasSum (hl.summable M hM).hasSum j0 fun j _ => pow_nonneg (hl.nonneg j) M
  rw [h1, one_pow] at h
  exact lt_of_lt_of_le one_pos h

end Abstract

/-! ## 3. The concrete normalized Wilson transfer operator -/

section Concrete

open YangMills YangMillsMassGap YangMillsMassGap.PublicBridge TransferKernel

variable {g : GaugeGroup}

/-- Everything proved for one operator `K`, eigenbasis `b`, eigenvalues `λ`, insertion `A`. -/
def ReplicaPackage {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ι : Type} (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (K A : E →L[ℂ] E) (s u v : ℕ) : Prop :=
  HasSum (fun i => ⟪b i, (K ^ (2 * s + u + v)) (b i)⟫_ℂ)
      ((Zs lam (2 * s + u + v) : ℝ) : ℂ) ∧
    HasSum (fun i => ⟪b i, (A.comp (K ^ (s + u + v))) (b i)⟫_ℂ) (tr b A lam (s + u + v)) ∧
    HasSum (fun i => ⟪b i, ((ContinuousLinearMap.adjoint A).comp
      ((K ^ u).comp (A.comp (K ^ v)))) (b i)⟫_ℂ) ((T1 b A lam u v : ℝ) : ℂ) ∧
    0 < Zs lam (2 * s + u + v) ∧
    HasSum (replicaTerm b A lam s u v)
      (2 * Zs lam (2 * s + u + v) ^ 2 * corr b A lam s u v) ∧
    0 ≤ corr b A lam s u v ∧
    ∀ i, Dm b A lam s ((i, i), (i, i)) = 0

theorem replicaPackage_of_spec {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {ι : Type} (b : HilbertBasis ι ℂ E) {lam : ι → ℝ} {K : E →L[ℂ] E}
    (A : E →L[ℂ] E) (hl : Spec lam) (hs : K.IsSymmetric) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i)
    {j0 : ι} (h1 : lam j0 = 1) (s u : ℕ) {v : ℕ} (hv : 2 ≤ v) :
    ReplicaPackage b lam K A s u v := by
  have hZ := Zs_pos hl h1 (M := 2 * s + u + v) (by omega)
  exact ⟨hasSum_trace_pow b hl hK (by omega), hasSum_trace_A_pow b A hl hK (by omega),
    hasSum_trace_corr b A hl hs hK u hv, hZ, replica_identity b A hl s u hv hZ,
    corr_nonneg b A hl s u hv hZ, fun i => Dm_diag b A s i⟩

theorem normalize_isSymmetric {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →L[ℂ] E} (hs : T.IsSymmetric) (c : ℝ) : (TransferKernel.normalize T c).IsSymmetric := by
  intro x y
  change ⟪((((c⁻¹ : ℝ) : ℂ)) • T) x, y⟫_ℂ = ⟪x, ((((c⁻¹ : ℝ) : ℂ)) • T) y⟫_ℂ
  rw [smul_apply, smul_apply, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  congr 1
  exact hs x y

/-- **Phase 2.2a for the concrete operator.** For the normalized Wilson transfer operator
`K = ‖T‖⁻¹ T` of the slice `(ℤ/n)³` (`n ≥ 1`, `β ≥ 0`), there is an eigenbasis `b` of `K` with
eigenvalues `λ ∈ [0, 1]`, `λ_{j0} = 1`, `Σ λᵗ < ∞` for `t ≥ 2`, such that for **every**
bounded `A` and all `s, u` and `v ≥ 2`, the trace identities, the replica identity
`Tr(D_A† P^u D_A P^v) = 2 Z_M² C_M(u)`, `C_M(u) ≥ 0` and `⟪Ω₂, D_A Ω₂⟫ = 0` hold. -/
theorem replica_identity_wilson (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g n)) (lam : ι → ℝ) (j0 : ι),
      (∀ i, normalizedTransfer g n hβ (b i) = (lam i : ℂ) • b i) ∧ lam j0 = 1 ∧ Spec lam ∧
      ∀ (A : SliceSpace g n →L[ℂ] SliceSpace g n) (s u v : ℕ), 2 ≤ v →
        ReplicaPackage b lam (normalizedTransfer g n hβ) A s u v := by
  obtain ⟨ι, b, μ, j0, hb, hμ0, hmax, hj0, hpos, htr⟩ := wilson_eigenbasis (g := g) n hβ
  set lam : ι → ℝ := fun i => μ i / μ j0 with hlam
  have hK : ∀ i, normalizedTransfer g n hβ (b i) = (lam i : ℂ) • b i := by
    intro i
    rw [normalizedTransfer, ← hj0]
    exact normalize_apply_eigen b hb (μ j0) i
  have hl : Spec lam :=
    { nonneg := fun i => div_nonneg (hμ0 i) hpos.le
      le_one := fun i => (div_le_one hpos).2 (hmax i)
      summable := fun t ht => by
        have := ((htr t ht).2.summable).div_const (μ j0 ^ t)
        simpa only [hlam, div_pow] using this }
  have h1 : lam j0 = 1 := div_self hpos.ne'
  have hs : (normalizedTransfer g n hβ).IsSymmetric :=
    normalize_isSymmetric (R5.transferOp_isSymmetric hβ) _
  exact ⟨ι, b, lam, j0, hK, h1, hl, fun A s u v hv =>
    replicaPackage_of_spec b A hl hs hK h1 s u hv⟩

end Concrete

end MassGapBridge.Replica
