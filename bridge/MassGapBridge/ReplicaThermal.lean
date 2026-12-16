import MassGapBridge.ReplicaIdentity

/-!
# MassGapBridge.ReplicaThermal — Phase 2.2b (matrix vacuum/thermal separation)

Same abstract setting as `ReplicaIdentity` (Phase 2.2a): a Hilbert basis `b` of eigenvectors of
`K` with eigenvalues `0 ≤ λᵢ ≤ 1`, `Σ λᵢᵗ < ∞` only for `t ≥ 2`, any bounded `A`, and the matrix
elements `D_{K,I} = Dm ((I, K))` of `D_A = A ⊗ K^s − K^s ⊗ A` in the product basis
(`I = (i, j)` input, `K = (k, l)` output). No Hilbert tensor product, trace class or fractional
power is used: everything is a statement about absolutely convergent series.

* `pw I = λ_{I.1} λ_{I.2}` (eigenvalue of `P = K ⊗ K`), `Z = Z_M²`, `M = 2s + u + v`.
* `Bm I J = Σ_K p_K^u conj(D_{K,I}) D_{K,J}` (matrix of `D_A† P^u D_A`), absolutely convergent
  (`summable_Bm_terms`); its diagonal is real, `Bm I I = Bd I = Σ_K p_K^u |D_{K,I}|²` (`Bm_diag`).
* **Split** (`thermal_split`): `2 Z C_M(u) = g(u) + E_th`, `g(u) = Bd (j0, j0)`,
  `E_th = Σ_{I ≠ (j0,j0)} p_I^v Bd I`, both `≥ 0`.
* **Vacuum decay** (`vacuum_bound`): if `λ_{j0} = 1` and `λᵢ ≤ r` for `i ≠ j0`, then for
  `u = u₀ + d`, `v₀ = v + d` (same `M`): `g(u)/(2Z) ≤ r^d C_M(u₀)` — uses `Dm_diag`.
* **Thermal bound** (`thermal_bound`): for `w ≥ 2` and `M + w + w' = 2v`,
  `H = (1/Z) Σ_{I,J} p_I^w p_J^{w'} |B_{IJ}|²` converges (`summable_Hterm`, proved, not assumed)
  and `E_th/(2Z) ≤ ½ √H √((Z−1)/Z)` (Cauchy–Schwarz, `Σ_{I≠0} p_I^M = Z − 1`, diagonal of `H`).
* **Target** (`corr_le_vacuum_add_thermal`):
  `C_M(u) ≤ r^d C_M(u₀) + ½ √H √((Z−1)/Z)`.

The summability of `H` for `w' ∈ {0, 1}` needs the boundedness of `D_A` in matrix form,
`Σ_J |Σ_K x_K D_{K,J}|² ≤ 4‖A‖² Σ_K |x_K|²` (`summable_xD_row`), proved from Bessel's inequality
for `A†` (`coef_row_bessel`).

§3 instantiates everything for the concrete normalized Wilson transfer operator, with the spectral
bound `λᵢ ≤ r (i ≠ j0)` as an explicit hypothesis. No seed is used and `H` is **not** identified
with a physical moment here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace MassGapBridge.Replica

section Thermal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type} (b : HilbertBasis ι ℂ E) (A : E →L[ℂ] E) {lam : ι → ℝ}

/-! ## 0. Elementary facts -/

theorem norm_sub_sq_le_two (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_sub_le x y
  have h0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  have h1 : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem hasSum_indicator_compl_single {α : Type} {f : α → ℝ} {a : ℝ} (hf : HasSum f a) (o : α) :
    HasSum (Set.indicator {o}ᶜ f) (a - f o) := by
  have h1 : HasSum (Set.indicator {o} f) (f o) := by
    have h := hasSum_single (f := Set.indicator {o} f) o fun J hJ =>
      Set.indicator_of_notMem (by simpa using hJ) f
    rwa [Set.indicator_of_mem (Set.mem_singleton o)] at h
  rw [Set.indicator_compl]
  exact hf.sub h1

variable (lam) in
/-- Eigenvalue of `P = K ⊗ K` on `b_{I.1} ⊗ b_{I.2}`. -/
def pw (I : ι × ι) : ℝ := lam I.1 * lam I.2

theorem pw_nonneg (hl : Spec lam) (I : ι × ι) : 0 ≤ pw lam I :=
  mul_nonneg (hl.nonneg _) (hl.nonneg _)

theorem pw_le_one (hl : Spec lam) (I : ι × ι) : pw lam I ≤ 1 :=
  mul_le_one₀ (hl.le_one _) (hl.nonneg _) (hl.le_one _)

theorem pw_pow_le_one (hl : Spec lam) (I : ι × ι) (n : ℕ) : pw lam I ^ n ≤ 1 :=
  pow_le_one₀ (pw_nonneg hl I) (pw_le_one hl I)

/-- `Σ_I p_I^t = Z_t²` for `t ≥ 2`. -/
theorem hasSum_pw_pow (hl : Spec lam) {t : ℕ} (ht : 2 ≤ t) :
    HasSum (fun I => pw lam I ^ t) (Zs lam t ^ 2) := by
  have hs := hl.summable t ht
  have h := hs.hasSum.mul hs.hasSum
    (hs.mul_of_nonneg hs (fun i => pow_nonneg (hl.nonneg i) t) fun i => pow_nonneg (hl.nonneg i) t)
  have hf : (fun I : ι × ι => pw lam I ^ t) = fun x : ι × ι => lam x.1 ^ t * lam x.2 ^ t := by
    funext x
    simp only [pw, mul_pow]
  rw [hf, sq]
  exact h

/-! ## 1. Columns of `D_A` -/

theorem hasSum_Xm_col (hl : Spec lam) (s : ℕ) (i j : ι) :
    HasSum (fun K : ι × ι => ‖Xm b A lam s ((i, j), K)‖ ^ 2)
      ((lam j ^ s) ^ 2 * ‖A (b i)‖ ^ 2) := by
  classical
  have hinj : Function.Injective (fun k : ι => (k, j)) := fun _ _ h => (Prod.ext_iff.1 h).1
  refine (hinj.hasSum_iff fun K hK => ?_).1 ?_
  · have hne : K.2 ≠ j := fun h => hK ⟨K.1, by rcases K with ⟨k, l⟩; simp only at h; subst h; rfl⟩
    simp [Xm, hne]
  · have hf : (fun K : ι × ι => ‖Xm b A lam s ((i, j), K)‖ ^ 2) ∘ (fun k : ι => (k, j)) =
        fun k => (lam j ^ s) ^ 2 * ‖coef b A k i‖ ^ 2 := by
      funext k
      simp only [Function.comp_apply, Xm, if_true]
      rw [norm_mul, norm_real_pow hl]
      ring
    rw [hf]
    exact (hasSum_coef_sq b A i).mul_left _

theorem hasSum_Ym_col (hl : Spec lam) (s : ℕ) (i j : ι) :
    HasSum (fun K : ι × ι => ‖Ym b A lam s ((i, j), K)‖ ^ 2)
      ((lam i ^ s) ^ 2 * ‖A (b j)‖ ^ 2) := by
  classical
  have hinj : Function.Injective (fun l : ι => (i, l)) := fun _ _ h => (Prod.ext_iff.1 h).2
  refine (hinj.hasSum_iff fun K hK => ?_).1 ?_
  · have hne : K.1 ≠ i := fun h => hK ⟨K.2, by rcases K with ⟨k, l⟩; simp only at h; subst h; rfl⟩
    simp [Ym, hne]
  · have hf : (fun K : ι × ι => ‖Ym b A lam s ((i, j), K)‖ ^ 2) ∘ (fun l : ι => (i, l)) =
        fun l => (lam i ^ s) ^ 2 * ‖coef b A l j‖ ^ 2 := by
      funext l
      simp only [Function.comp_apply, Ym, if_true]
      rw [norm_mul, norm_real_pow hl]
      ring
    rw [hf]
    exact (hasSum_coef_sq b A j).mul_left _

theorem sq_pow_le_one (hl : Spec lam) (i : ι) (s : ℕ) : (lam i ^ s) ^ 2 ≤ 1 :=
  pow_le_one₀ (pow_nonneg (hl.nonneg i) s) (pow_le_one₀ (hl.nonneg i) (hl.le_one i))

theorem sq_norm_apply_le (i : ι) : ‖A (b i)‖ ^ 2 ≤ ‖A‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_apply_basis_le b A i) 2

/-- Columns of `D_A` are square summable, with `Σ_K |D_{K,I}|² ≤ 4‖A‖²`. -/
theorem col_Dm (hl : Spec lam) (s : ℕ) (I : ι × ι) :
    Summable (fun K => ‖Dm b A lam s (I, K)‖ ^ 2) ∧
      ∑' K, ‖Dm b A lam s (I, K)‖ ^ 2 ≤ 4 * ‖A‖ ^ 2 := by
  obtain ⟨i, j⟩ := I
  have hg := ((hasSum_Xm_col b A hl s i j).mul_left 2).add ((hasSum_Ym_col b A hl s i j).mul_left 2)
  have hle : ∀ K, ‖Dm b A lam s ((i, j), K)‖ ^ 2 ≤
      2 * ‖Xm b A lam s ((i, j), K)‖ ^ 2 + 2 * ‖Ym b A lam s ((i, j), K)‖ ^ 2 :=
    fun K => norm_sub_sq_le_two _ _
  have hs : Summable (fun K => ‖Dm b A lam s ((i, j), K)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun K => sq_nonneg _) hle hg.summable
  refine ⟨hs, (hasSum_le hle hs.hasSum hg).trans ?_⟩
  have h1 := mul_le_mul (sq_pow_le_one hl j s) (sq_norm_apply_le b A i) (sq_nonneg _) zero_le_one
  have h2 := mul_le_mul (sq_pow_le_one hl i s) (sq_norm_apply_le b A j) (sq_nonneg _) zero_le_one
  linarith

/-! ## 2. The diagonal `Bd` and the fiberwise replica identity -/

variable (lam) in
/-- `B_{II} = Σ_K p_K^u |D_{K,I}|²` (diagonal of `D_A† P^u D_A`). -/
def Bd (s u : ℕ) (I : ι × ι) : ℝ := ∑' K, pw lam K ^ u * ‖Dm b A lam s (I, K)‖ ^ 2

theorem summable_Bd_fiber (hl : Spec lam) (s u : ℕ) (I : ι × ι) :
    Summable fun K => pw lam K ^ u * ‖Dm b A lam s (I, K)‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun K => mul_nonneg (pow_nonneg (pw_nonneg hl K) u) (sq_nonneg _))
    (fun K => mul_le_of_le_one_left (sq_nonneg _) (pw_pow_le_one hl K u)) (col_Dm b A hl s I).1

theorem Bd_nonneg (hl : Spec lam) (s u : ℕ) (I : ι × ι) : 0 ≤ Bd b A lam s u I :=
  tsum_nonneg fun K => mul_nonneg (pow_nonneg (pw_nonneg hl K) u) (sq_nonneg _)

theorem Bd_le (hl : Spec lam) (s u : ℕ) (I : ι × ι) : Bd b A lam s u I ≤ 4 * ‖A‖ ^ 2 :=
  (hasSum_le (fun K => mul_le_of_le_one_left (sq_nonneg _) (pw_pow_le_one hl K u))
    (summable_Bd_fiber b A hl s u I).hasSum (col_Dm b A hl s I).1.hasSum).trans
    (col_Dm b A hl s I).2

/-- Fiberwise form of the replica identity: `Σ_I p_I^v B_{II} = 2 Z_M² C_M(u)`. -/
theorem hasSum_pw_Bd (hl : Spec lam) (s u : ℕ) {v : ℕ} (hv : 2 ≤ v)
    (hZ : 0 < Zs lam (2 * s + u + v)) :
    HasSum (fun I => pw lam I ^ v * Bd b A lam s u I)
      (2 * Zs lam (2 * s + u + v) ^ 2 * corr b A lam s u v) := by
  refine (replica_identity b A hl s u hv hZ).prod_fiberwise fun I => ?_
  have h := (summable_Bd_fiber b A hl s u I).hasSum.mul_left (pw lam I ^ v)
  have hf : (fun K => replicaTerm b A lam s u v (I, K)) =
      fun K => pw lam I ^ v * (pw lam K ^ u * ‖Dm b A lam s (I, K)‖ ^ 2) := by
    funext K
    simp only [replicaTerm, wt, pw]
    ring
  rw [hf]
  exact h

/-! ## 3. Vacuum/thermal split -/

variable (lam) in
/-- Thermal terms `p_I^v B_{II}` for `I ≠ (j0, j0)`, zero at the vacuum index. -/
def thermTerm (s u v : ℕ) (j0 : ι) : ι × ι → ℝ :=
  Set.indicator {(j0, j0)}ᶜ fun I => pw lam I ^ v * Bd b A lam s u I

variable (lam) in
/-- `E_th = Σ_{I ≠ (j0,j0)} p_I^v B_{II}`. -/
def Eth (s u v : ℕ) (j0 : ι) : ℝ := ∑' I, thermTerm b A lam s u v j0 I

theorem thermTerm_nonneg (hl : Spec lam) (s u v : ℕ) (j0 : ι) (I : ι × ι) :
    0 ≤ thermTerm b A lam s u v j0 I :=
  Set.indicator_nonneg (fun J _ => mul_nonneg (pow_nonneg (pw_nonneg hl J) v)
    (Bd_nonneg b A hl s u J)) I

theorem hasSum_thermTerm (hl : Spec lam) (s u : ℕ) {v : ℕ} (hv : 2 ≤ v) {j0 : ι}
    (h1 : lam j0 = 1) (hZ : 0 < Zs lam (2 * s + u + v)) :
    HasSum (thermTerm b A lam s u v j0)
      (2 * Zs lam (2 * s + u + v) ^ 2 * corr b A lam s u v - Bd b A lam s u (j0, j0)) := by
  have h := hasSum_indicator_compl_single (hasSum_pw_Bd b A hl s u hv hZ) (j0, j0)
  have hp : pw lam (j0, j0) ^ v * Bd b A lam s u (j0, j0) = Bd b A lam s u (j0, j0) := by
    simp [pw, h1]
  rw [hp] at h
  exact h

/-- **Vacuum/thermal split.** `2 Z C_M(u) = g(u) + E_th` with `g(u) = B_{00} ≥ 0`, `E_th ≥ 0`. -/
theorem thermal_split (hl : Spec lam) (s u : ℕ) {v : ℕ} (hv : 2 ≤ v) {j0 : ι}
    (h1 : lam j0 = 1) :
    2 * Zs lam (2 * s + u + v) ^ 2 * corr b A lam s u v =
        Bd b A lam s u (j0, j0) + Eth b A lam s u v j0 ∧
      0 ≤ Bd b A lam s u (j0, j0) ∧ 0 ≤ Eth b A lam s u v j0 := by
  have hZ := Zs_pos hl h1 (M := 2 * s + u + v) (by omega)
  refine ⟨?_, Bd_nonneg b A hl s u _, tsum_nonneg (thermTerm_nonneg b A hl s u v j0)⟩
  have h := (hasSum_thermTerm b A hl s u hv h1 hZ).tsum_eq
  unfold Eth
  rw [h]
  ring

/-! ## 4. Vacuum decay -/

theorem pw_le_r (hl : Spec lam) {j0 : ι} {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ i, i ≠ j0 → lam i ≤ r)
    (K : ι × ι) (hK : K ≠ (j0, j0)) : pw lam K ≤ r := by
  obtain ⟨k, l⟩ := K
  by_cases hk : k = j0
  · have hl2 : l ≠ j0 := fun h => hK (by rw [hk, h])
    calc lam k * lam l ≤ 1 * r := mul_le_mul (hl.le_one k) (hr l hl2) (hl.nonneg l) zero_le_one
      _ = r := one_mul r
  · calc lam k * lam l ≤ r * 1 := mul_le_mul (hr k hk) (hl.le_one l) (hl.nonneg l) hr0
      _ = r := mul_one r

/-- `g(u₀ + d) ≤ r^d g(u₀)`: the vacuum column of `D_A` has no vacuum component (`Dm_diag`). -/
theorem Bd_vac_decay (hl : Spec lam) (s u0 d : ℕ) {j0 : ι} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ i, i ≠ j0 → lam i ≤ r) :
    Bd b A lam s (u0 + d) (j0, j0) ≤ r ^ d * Bd b A lam s u0 (j0, j0) := by
  unfold Bd
  rw [← tsum_mul_left]
  refine hasSum_le (fun K => ?_) (summable_Bd_fiber b A hl s (u0 + d) (j0, j0)).hasSum
    ((summable_Bd_fiber b A hl s u0 (j0, j0)).mul_left _).hasSum
  by_cases hK : K = (j0, j0)
  · subst hK
    rw [Dm_diag]
    simp
  · have hpK := pw_le_r hl hr0 hr K hK
    have hD : 0 ≤ pw lam K ^ u0 * ‖Dm b A lam s ((j0, j0), K)‖ ^ 2 :=
      mul_nonneg (pow_nonneg (pw_nonneg hl K) u0) (sq_nonneg _)
    calc pw lam K ^ (u0 + d) * ‖Dm b A lam s ((j0, j0), K)‖ ^ 2
        = pw lam K ^ d * (pw lam K ^ u0 * ‖Dm b A lam s ((j0, j0), K)‖ ^ 2) := by ring
      _ ≤ r ^ d * (pw lam K ^ u0 * ‖Dm b A lam s ((j0, j0), K)‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pw_nonneg hl K) hpK d) hD

/-- **Vacuum bound.** With `M = 2s + (u₀+d) + v` fixed (`v₀ = v + d`):
`g(u₀+d) / (2 Z_M²) ≤ r^d C_M(u₀)`. -/
theorem vacuum_bound (hl : Spec lam) (s u0 d : ℕ) {v : ℕ} (hv : 2 ≤ v) {j0 : ι}
    (h1 : lam j0 = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ i, i ≠ j0 → lam i ≤ r) :
    Bd b A lam s (u0 + d) (j0, j0) / (2 * Zs lam (2 * s + (u0 + d) + v) ^ 2) ≤
      r ^ d * corr b A lam s u0 (v + d) := by
  have hMeq : 2 * s + u0 + (v + d) = 2 * s + (u0 + d) + v := by ring
  have hZ := Zs_pos hl h1 (M := 2 * s + (u0 + d) + v) (by omega)
  have hZ' : 0 < Zs lam (2 * s + u0 + (v + d)) := by rw [hMeq]; exact hZ
  have hle := le_hasSum (hasSum_pw_Bd b A hl s u0 (v := v + d) (by omega) hZ') (j0, j0)
    fun J _ => mul_nonneg (pow_nonneg (pw_nonneg hl J) _) (Bd_nonneg b A hl s u0 J)
  have hp : pw lam (j0, j0) ^ (v + d) * Bd b A lam s u0 (j0, j0) = Bd b A lam s u0 (j0, j0) := by
    simp [pw, h1]
  rw [hp, hMeq] at hle
  have hpos : 0 < 2 * Zs lam (2 * s + (u0 + d) + v) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  calc Bd b A lam s (u0 + d) (j0, j0) ≤ r ^ d * Bd b A lam s u0 (j0, j0) :=
        Bd_vac_decay b A hl s u0 d hr0 hr
    _ ≤ r ^ d * (2 * Zs lam (2 * s + (u0 + d) + v) ^ 2 * corr b A lam s u0 (v + d)) :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg hr0 d)
    _ = r ^ d * corr b A lam s u0 (v + d) * (2 * Zs lam (2 * s + (u0 + d) + v) ^ 2) := by ring

/-! ## 5. Boundedness of `D_A` in matrix form (Bessel for `A†`) -/

/-- For `y ∈ ℓ²`, `Σᵢ |Σₖ yₖ aₖᵢ|² ≤ ‖A‖² Σₖ |yₖ|²` (the rows of `A` act boundedly). -/
theorem coef_row_bessel {y : ι → ℂ} (hy : Summable fun k => ‖y k‖ ^ 2) :
    (∀ i, Summable fun k => y k * coef b A k i) ∧
      Summable (fun i => ‖∑' k, y k * coef b A k i‖ ^ 2) ∧
      ∑' i, ‖∑' k, y k * coef b A k i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑' k, ‖y k‖ ^ 2 := by
  have hmem : Memℓp (fun k => conj (y k)) 2 := by
    refine (memℓp_gen_iff (by norm_num)).2 ?_
    have h2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
    simp only [h2, Real.rpow_natCast, Complex.norm_conj]
    exact hy
  set Y : E := b.repr.symm ⟨fun k => conj (y k), hmem⟩ with hYdef
  have hYk : ∀ k, ⟪b k, Y⟫_ℂ = conj (y k) := fun k => by
    rw [← b.repr_apply_apply, hYdef, LinearIsometryEquiv.apply_symm_apply]
  have hinner : ∀ i, HasSum (fun k => y k * coef b A k i) ⟪Y, A (b i)⟫_ℂ := fun i => by
    have h := b.hasSum_inner_mul_inner Y (A (b i))
    have hf : (fun k => ⟪Y, b k⟫_ℂ * ⟪b k, A (b i)⟫_ℂ) = fun k => y k * coef b A k i := by
      funext k
      rw [← inner_conj_symm, hYk, Complex.conj_conj]
      rfl
    rwa [hf] at h
  have hnormY : ∑' k, ‖y k‖ ^ 2 = ‖Y‖ ^ 2 := by
    have h := TransferKernel.hasSum_norm_sq_inner b Y
    have hf : (fun k => ‖⟪b k, Y⟫_ℂ‖ ^ 2) = fun k => ‖y k‖ ^ 2 := by
      funext k
      rw [hYk, Complex.norm_conj]
    rw [hf] at h
    exact h.tsum_eq
  have hrow : HasSum (fun i => ‖∑' k, y k * coef b A k i‖ ^ 2)
      (‖(ContinuousLinearMap.adjoint A) Y‖ ^ 2) := by
    have h := TransferKernel.hasSum_norm_sq_inner b ((ContinuousLinearMap.adjoint A) Y)
    have hf : (fun i => ‖⟪b i, (ContinuousLinearMap.adjoint A) Y⟫_ℂ‖ ^ 2) =
        fun i => ‖∑' k, y k * coef b A k i‖ ^ 2 := by
      funext i
      rw [(hinner i).tsum_eq, ← ContinuousLinearMap.adjoint_inner_left A (b i) Y, norm_inner_symm]
    rwa [hf] at h
  refine ⟨fun i => (hinner i).summable, hrow.summable, ?_⟩
  rw [hrow.tsum_eq, hnormY]
  have hZ : ‖(ContinuousLinearMap.adjoint A) Y‖ ≤ ‖A‖ * ‖Y‖ := by
    calc ‖(ContinuousLinearMap.adjoint A) Y‖ ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖Y‖ :=
          (ContinuousLinearMap.adjoint A).le_opNorm Y
      _ = ‖A‖ * ‖Y‖ := by rw [LinearIsometryEquiv.norm_map]
  calc ‖(ContinuousLinearMap.adjoint A) Y‖ ^ 2 ≤ (‖A‖ * ‖Y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hZ 2
    _ = ‖A‖ ^ 2 * ‖Y‖ ^ 2 := by ring

/-- Square-summable fibers of a square-summable family on `ι × ι`. -/
theorem summable_fiber_left {x : ι × ι → ℂ} (hx : Summable fun K => ‖x K‖ ^ 2) (i : ι) :
    Summable fun l => ‖x (i, l)‖ ^ 2 :=
  hx.comp_injective (i := fun l : ι => (i, l)) fun _ _ h => (Prod.ext_iff.1 h).2

/-- Rows of the second kind: `Σ_{(i,j)} |Σ_l x_{(i,l)} a_{lj}|² ≤ ‖A‖² Σ |x|²`. -/
theorem rows_second (x : ι × ι → ℂ) (hx : Summable fun K => ‖x K‖ ^ 2) :
    Summable (fun J : ι × ι => ‖∑' l, x (J.1, l) * coef b A l J.2‖ ^ 2) ∧
      ∑' J : ι × ι, ‖∑' l, x (J.1, l) * coef b A l J.2‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑' K, ‖x K‖ ^ 2 := by
  have hnn : 0 ≤ fun J : ι × ι => ‖∑' l, x (J.1, l) * coef b A l J.2‖ ^ 2 :=
    fun J => sq_nonneg _
  have hfib := fun i => coef_row_bessel b A (summable_fiber_left hx i)
  have hxfib : HasSum (fun i => ∑' l, ‖x (i, l)‖ ^ 2) (∑' K, ‖x K‖ ^ 2) :=
    hx.hasSum.prod_fiberwise fun i => (summable_fiber_left hx i).hasSum
  have hs : Summable (fun J : ι × ι => ‖∑' l, x (J.1, l) * coef b A l J.2‖ ^ 2) := by
    refine (summable_prod_of_nonneg hnn).2 ⟨fun i => (hfib i).2.1, ?_⟩
    exact Summable.of_nonneg_of_le (fun i => tsum_nonneg fun j => sq_nonneg _)
      (fun i => (hfib i).2.2) (hxfib.summable.mul_left _)
  refine ⟨hs, ?_⟩
  have h1 := hs.hasSum.prod_fiberwise fun i => ((hfib i).2.1).hasSum
  have h2 := hasSum_le (fun i => (hfib i).2.2) h1 (hxfib.mul_left (‖A‖ ^ 2))
  exact h2

/-- Rows of the first kind, by symmetry: `Σ_{(i,j)} |Σ_k x_{(k,j)} a_{ki}|² ≤ ‖A‖² Σ |x|²`. -/
theorem rows_first (x : ι × ι → ℂ) (hx : Summable fun K => ‖x K‖ ^ 2) :
    Summable (fun J : ι × ι => ‖∑' k, x (k, J.2) * coef b A k J.1‖ ^ 2) ∧
      ∑' J : ι × ι, ‖∑' k, x (k, J.2) * coef b A k J.1‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑' K, ‖x K‖ ^ 2 := by
  set e := Equiv.prodComm ι ι
  have hxs : Summable fun K => ‖(x ∘ e) K‖ ^ 2 :=
    (e.summable_iff (f := fun K => ‖x K‖ ^ 2)).2 hx
  obtain ⟨hs, hle⟩ := rows_second b A (x ∘ e) hxs
  have hf : (fun J : ι × ι => ‖∑' k, x (k, J.2) * coef b A k J.1‖ ^ 2) =
      (fun J : ι × ι => ‖∑' l, (x ∘ e) (J.1, l) * coef b A l J.2‖ ^ 2) ∘ e := by
    funext J
    rfl
  have hxe : ∑' K, ‖(x ∘ e) K‖ ^ 2 = ∑' K, ‖x K‖ ^ 2 := e.tsum_eq (fun K => ‖x K‖ ^ 2)
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact (e.summable_iff).2 hs
  · rw [hf]
    rw [hxe] at hle
    exact (e.tsum_eq (fun J : ι × ι => ‖∑' l, (x ∘ e) (J.1, l) * coef b A l J.2‖ ^ 2)).trans_le hle

/-- `Σ_K x_K D_{K,J} = λ_j^s Σ_k x_{(k,j)} a_{ki} − λ_i^s Σ_l x_{(i,l)} a_{lj}` for `J = (i, j)`. -/
theorem hasSum_xD (x : ι × ι → ℂ) (hx : Summable fun K => ‖x K‖ ^ 2) (s : ℕ) (i j : ι) :
    HasSum (fun K => x K * Dm b A lam s ((i, j), K))
      (((lam j ^ s : ℝ) : ℂ) * ∑' k, x (k, j) * coef b A k i -
        ((lam i ^ s : ℝ) : ℂ) * ∑' l, x (i, l) * coef b A l j) := by
  classical
  have hxs : Summable fun K => ‖(x ∘ Equiv.prodComm ι ι) K‖ ^ 2 :=
    ((Equiv.prodComm ι ι).summable_iff (f := fun K => ‖x K‖ ^ 2)).2 hx
  have hS1 : Summable fun k => x (k, j) * coef b A k i :=
    (coef_row_bessel b A (summable_fiber_left hxs j)).1 i
  have hS2 : Summable fun l => x (i, l) * coef b A l j :=
    (coef_row_bessel b A (summable_fiber_left hx i)).1 j
  have hX : HasSum (fun K => x K * Xm b A lam s ((i, j), K))
      (((lam j ^ s : ℝ) : ℂ) * ∑' k, x (k, j) * coef b A k i) := by
    have hinj : Function.Injective (fun k : ι => (k, j)) := fun _ _ h => (Prod.ext_iff.1 h).1
    refine (hinj.hasSum_iff fun K hK => ?_).1 ?_
    · have hne : K.2 ≠ j := fun h => hK ⟨K.1, by
        rcases K with ⟨k, l⟩; simp only at h; subst h; rfl⟩
      simp [Xm, hne]
    · have hf : (fun K => x K * Xm b A lam s ((i, j), K)) ∘ (fun k : ι => (k, j)) =
          fun k => ((lam j ^ s : ℝ) : ℂ) * (x (k, j) * coef b A k i) := by
        funext k
        simp only [Function.comp_apply, Xm, if_true]
        ring
      rw [hf]
      exact hS1.hasSum.mul_left _
  have hY : HasSum (fun K => x K * Ym b A lam s ((i, j), K))
      (((lam i ^ s : ℝ) : ℂ) * ∑' l, x (i, l) * coef b A l j) := by
    have hinj : Function.Injective (fun l : ι => (i, l)) := fun _ _ h => (Prod.ext_iff.1 h).2
    refine (hinj.hasSum_iff fun K hK => ?_).1 ?_
    · have hne : K.1 ≠ i := fun h => hK ⟨K.2, by
        rcases K with ⟨k, l⟩; simp only at h; subst h; rfl⟩
      simp [Ym, hne]
    · have hf : (fun K => x K * Ym b A lam s ((i, j), K)) ∘ (fun l : ι => (i, l)) =
          fun l => ((lam i ^ s : ℝ) : ℂ) * (x (i, l) * coef b A l j) := by
        funext l
        simp only [Function.comp_apply, Ym, if_true]
        ring
      rw [hf]
      exact hS2.hasSum.mul_left _
  have hf : (fun K => x K * Dm b A lam s ((i, j), K)) =
      fun K => x K * Xm b A lam s ((i, j), K) - x K * Ym b A lam s ((i, j), K) := by
    funext K
    simp only [Dm]
    ring
  rw [hf]
  exact hX.sub hY

/-- **`‖D_A‖ ≤ 2‖A‖` in matrix form**: for `x ∈ ℓ²(ι × ι)`,
`Σ_J |Σ_K x_K D_{K,J}|² ≤ 4‖A‖² Σ_K |x_K|²`. -/
theorem summable_xD_row (hl : Spec lam) (x : ι × ι → ℂ) (hx : Summable fun K => ‖x K‖ ^ 2)
    (s : ℕ) :
    Summable (fun J : ι × ι => ‖∑' K, x K * Dm b A lam s (J, K)‖ ^ 2) ∧
      ∑' J : ι × ι, ‖∑' K, x K * Dm b A lam s (J, K)‖ ^ 2 ≤
        4 * ‖A‖ ^ 2 * ∑' K, ‖x K‖ ^ 2 := by
  obtain ⟨hs1, hle1⟩ := rows_first b A x hx
  obtain ⟨hs2, hle2⟩ := rows_second b A x hx
  have hpt : ∀ J : ι × ι, ‖∑' K, x K * Dm b A lam s (J, K)‖ ^ 2 ≤
      2 * ‖∑' k, x (k, J.2) * coef b A k J.1‖ ^ 2 +
        2 * ‖∑' l, x (J.1, l) * coef b A l J.2‖ ^ 2 := by
    rintro ⟨i, j⟩
    rw [(hasSum_xD b A x hx s i j).tsum_eq]
    refine (norm_sub_sq_le_two _ _).trans ?_
    have hj : ‖((lam j ^ s : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_real_pow hl]; exact pow_le_one₀ (hl.nonneg j) (hl.le_one j)
    have hi : ‖((lam i ^ s : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_real_pow hl]; exact pow_le_one₀ (hl.nonneg i) (hl.le_one i)
    have e1 : ‖((lam j ^ s : ℝ) : ℂ) * ∑' k, x (k, j) * coef b A k i‖ ^ 2 ≤
        ‖∑' k, x (k, j) * coef b A k i‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hj)
    have e2 : ‖((lam i ^ s : ℝ) : ℂ) * ∑' l, x (i, l) * coef b A l j‖ ^ 2 ≤
        ‖∑' l, x (i, l) * coef b A l j‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hi)
    linarith
  have hg := ((hs1.mul_left 2).add (hs2.mul_left 2))
  have hs : Summable (fun J : ι × ι => ‖∑' K, x K * Dm b A lam s (J, K)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun J => sq_nonneg _) hpt hg
  refine ⟨hs, (hasSum_le hpt hs.hasSum hg.hasSum).trans ?_⟩
  rw [(hs1.mul_left 2).tsum_add (hs2.mul_left 2), tsum_mul_left, tsum_mul_left]
  linarith

/-! ## 6. The matrix `B = D_A† P^u D_A` -/

variable (lam) in
/-- `B_{IJ} = Σ_K p_K^u conj(D_{K,I}) D_{K,J}`. -/
def Bm (s u : ℕ) (I J : ι × ι) : ℂ :=
  ∑' K, ((pw lam K ^ u : ℝ) : ℂ) * (conj (Dm b A lam s (I, K)) * Dm b A lam s (J, K))

variable (lam) in
/-- The row vector `x_K = p_K^u conj(D_{K,I})`. -/
def xRow (s u : ℕ) (I : ι × ι) (K : ι × ι) : ℂ :=
  ((pw lam K ^ u : ℝ) : ℂ) * conj (Dm b A lam s (I, K))

theorem norm_xRow_sq_le (hl : Spec lam) (s u : ℕ) (I K : ι × ι) :
    ‖xRow b A lam s u I K‖ ^ 2 ≤ ‖Dm b A lam s (I, K)‖ ^ 2 := by
  unfold xRow
  rw [norm_mul, Complex.norm_conj, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (pw_nonneg hl K) u)]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (pow_nonneg (pw_nonneg hl K) u) (pw_pow_le_one hl K u))

theorem xRow_l2 (hl : Spec lam) (s u : ℕ) (I : ι × ι) :
    Summable (fun K => ‖xRow b A lam s u I K‖ ^ 2) ∧
      ∑' K, ‖xRow b A lam s u I K‖ ^ 2 ≤ 4 * ‖A‖ ^ 2 := by
  have hs : Summable (fun K => ‖xRow b A lam s u I K‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun K => sq_nonneg _) (norm_xRow_sq_le b A hl s u I)
      (col_Dm b A hl s I).1
  exact ⟨hs, (hasSum_le (norm_xRow_sq_le b A hl s u I) hs.hasSum
    (col_Dm b A hl s I).1.hasSum).trans (col_Dm b A hl s I).2⟩

theorem Bm_eq (s u : ℕ) (I J : ι × ι) :
    Bm b A lam s u I J = ∑' K, xRow b A lam s u I K * Dm b A lam s (J, K) := by
  unfold Bm xRow
  congr 1
  funext K
  ring

/-- The defining series of `B_{IJ}` converges absolutely... in the sense that it is summable. -/
theorem summable_Bm_terms (hl : Spec lam) (s u : ℕ) (I : ι × ι) (i j : ι) :
    Summable fun K => ((pw lam K ^ u : ℝ) : ℂ) *
      (conj (Dm b A lam s (I, K)) * Dm b A lam s ((i, j), K)) := by
  have h := (hasSum_xD (lam := lam) b A (xRow b A lam s u I) (xRow_l2 b A hl s u I).1 s i j).summable
  refine h.congr fun K => ?_
  unfold xRow
  ring

/-- Rows of `B` are square summable, uniformly: `Σ_J |B_{IJ}|² ≤ 16‖A‖⁴`. -/
theorem row_Bm (hl : Spec lam) (s u : ℕ) (I : ι × ι) :
    Summable (fun J => ‖Bm b A lam s u I J‖ ^ 2) ∧
      ∑' J, ‖Bm b A lam s u I J‖ ^ 2 ≤ 16 * ‖A‖ ^ 4 := by
  obtain ⟨hx, hxle⟩ := xRow_l2 b A hl s u I
  obtain ⟨hs, hle⟩ := summable_xD_row b A hl (xRow b A lam s u I) hx s
  have hf : (fun J => ‖Bm b A lam s u I J‖ ^ 2) =
      fun J => ‖∑' K, xRow b A lam s u I K * Dm b A lam s (J, K)‖ ^ 2 := by
    funext J
    rw [Bm_eq]
  rw [hf]
  refine ⟨hs, hle.trans ?_⟩
  have h4 : 0 ≤ 4 * ‖A‖ ^ 2 := by positivity
  calc 4 * ‖A‖ ^ 2 * ∑' K, ‖xRow b A lam s u I K‖ ^ 2 ≤ 4 * ‖A‖ ^ 2 * (4 * ‖A‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hxle h4
    _ = 16 * ‖A‖ ^ 4 := by ring

/-- The diagonal of `B` is real: `B_{II} = Bd I`. -/
theorem Bm_diag (s u : ℕ) (I : ι × ι) : Bm b A lam s u I I = ((Bd b A lam s u I : ℝ) : ℂ) := by
  unfold Bm Bd
  rw [Complex.ofReal_tsum]
  congr 1
  funext K
  rw [Complex.conj_mul']
  push_cast
  ring

theorem norm_Bm_diag (hl : Spec lam) (s u : ℕ) (I : ι × ι) :
    ‖Bm b A lam s u I I‖ = Bd b A lam s u I := by
  rw [Bm_diag, Complex.norm_real, Real.norm_of_nonneg (Bd_nonneg b A hl s u I)]

/-! ## 7. The four-insertion quantity `H` -/

variable (lam) in
/-- `p_I^w p_J^{w'} |B_{IJ}|²`. -/
def Hterm (s u w w' : ℕ) (P : (ι × ι) × (ι × ι)) : ℝ :=
  pw lam P.1 ^ w * pw lam P.2 ^ w' * ‖Bm b A lam s u P.1 P.2‖ ^ 2

variable (lam) in
/-- `H = (1/Z) Σ_{I,J} p_I^w p_J^{w'} |B_{IJ}|²`, `Z = Z_M²`, `M = 2s + u + v`. -/
def Hq (s u v w w' : ℕ) : ℝ :=
  (∑' P, Hterm b A lam s u w w' P) / Zs lam (2 * s + u + v) ^ 2

theorem Hterm_nonneg (hl : Spec lam) (s u w w' : ℕ) (P : (ι × ι) × (ι × ι)) :
    0 ≤ Hterm b A lam s u w w' P :=
  mul_nonneg (mul_nonneg (pow_nonneg (pw_nonneg hl _) _) (pow_nonneg (pw_nonneg hl _) _))
    (sq_nonneg _)

/-- **`H` converges** for `w ≥ 2` and every `w'` (proved, not assumed). -/
theorem summable_Hterm (hl : Spec lam) (s u : ℕ) {w : ℕ} (hw : 2 ≤ w) (w' : ℕ) :
    Summable (Hterm b A lam s u w w') := by
  have hfib_le : ∀ I J, Hterm b A lam s u w w' (I, J) ≤ pw lam I ^ w * ‖Bm b A lam s u I J‖ ^ 2 :=
    fun I J => by
      unfold Hterm
      have h1 := pw_pow_le_one hl J w'
      have h2 : 0 ≤ pw lam I ^ w * ‖Bm b A lam s u I J‖ ^ 2 :=
        mul_nonneg (pow_nonneg (pw_nonneg hl I) w) (sq_nonneg _)
      calc pw lam I ^ w * pw lam J ^ w' * ‖Bm b A lam s u I J‖ ^ 2
          = pw lam J ^ w' * (pw lam I ^ w * ‖Bm b A lam s u I J‖ ^ 2) := by ring
        _ ≤ pw lam I ^ w * ‖Bm b A lam s u I J‖ ^ 2 := mul_le_of_le_one_left h2 h1
  have hfib : ∀ I, Summable fun J => Hterm b A lam s u w w' (I, J) := fun I =>
    Summable.of_nonneg_of_le (fun J => Hterm_nonneg b A hl s u w w' _) (hfib_le I)
      ((row_Bm b A hl s u I).1.mul_left _)
  refine (summable_prod_of_nonneg (Hterm_nonneg b A hl s u w w')).2 ⟨hfib, ?_⟩
  refine Summable.of_nonneg_of_le (fun I => tsum_nonneg fun J => Hterm_nonneg b A hl s u w w' _)
    (fun I => ?_) ((hasSum_pw_pow hl hw).summable.mul_right (16 * ‖A‖ ^ 4))
  calc ∑' J, Hterm b A lam s u w w' (I, J) ≤ ∑' J, pw lam I ^ w * ‖Bm b A lam s u I J‖ ^ 2 :=
        hasSum_le (hfib_le I) (hfib I).hasSum ((row_Bm b A hl s u I).1.mul_left _).hasSum
    _ = pw lam I ^ w * ∑' J, ‖Bm b A lam s u I J‖ ^ 2 := tsum_mul_left
    _ ≤ pw lam I ^ w * (16 * ‖A‖ ^ 4) :=
        mul_le_mul_of_nonneg_left (row_Bm b A hl s u I).2 (pow_nonneg (pw_nonneg hl I) w)

theorem Hq_nonneg (hl : Spec lam) (s u v w w' : ℕ) : 0 ≤ Hq b A lam s u v w w' :=
  div_nonneg (tsum_nonneg (Hterm_nonneg b A hl s u w w')) (sq_nonneg _)

/-- Diagonal of `H`: `Σ_I p_I^{w+w'} B_{II}² ≤ Z H`. -/
theorem diag_le_H (hl : Spec lam) (s u : ℕ) {w : ℕ} (hw : 2 ≤ w) (w' : ℕ) :
    Summable (fun I => pw lam I ^ (w + w') * Bd b A lam s u I ^ 2) ∧
      ∑' I, pw lam I ^ (w + w') * Bd b A lam s u I ^ 2 ≤ ∑' P, Hterm b A lam s u w w' P := by
  have hH := summable_Hterm b A hl s u hw w'
  have hdiag : ∀ I, pw lam I ^ (w + w') * Bd b A lam s u I ^ 2 =
      Hterm b A lam s u w w' (I, I) := fun I => by
    unfold Hterm
    rw [norm_Bm_diag b A hl, pow_add]
  have hinj : Function.Injective (fun I : ι × ι => (I, I)) := fun _ _ h => (Prod.ext_iff.1 h).1
  have hs : Summable (fun I => pw lam I ^ (w + w') * Bd b A lam s u I ^ 2) := by
    have := hH.comp_injective hinj
    exact this.congr fun I => (hdiag I).symm
  refine ⟨hs, ?_⟩
  exact Summable.tsum_le_tsum_of_inj (fun I : ι × ι => (I, I)) hinj
    (fun c _ => Hterm_nonneg b A hl s u w w' c) (fun I => (hdiag I).le) hs hH

/-! ## 8. Thermal bound and the target estimate -/

theorem hasSum_pw_pow_compl (hl : Spec lam) {t : ℕ} (ht : 2 ≤ t) {j0 : ι} (h1 : lam j0 = 1) :
    HasSum (Set.indicator {(j0, j0)}ᶜ fun I => pw lam I ^ t) (Zs lam t ^ 2 - 1) := by
  have h := hasSum_indicator_compl_single (hasSum_pw_pow hl ht) (j0, j0)
  have hp : pw lam (j0, j0) ^ t = 1 := by simp [pw, h1]
  rwa [hp] at h

/-- **Thermal bound.** For `w ≥ 2` and `M + w + w' = 2v` (`M = 2s+u+v`):
`E_th / (2Z) ≤ ½ √H √((Z−1)/Z)`, `Z = Z_M²`. -/
theorem thermal_bound (hl : Spec lam) (s u : ℕ) {v w w' : ℕ} (hw : 2 ≤ w)
    (hM : 2 * s + u + v + w + w' = 2 * v) {j0 : ι} (h1 : lam j0 = 1) :
    Eth b A lam s u v j0 / (2 * Zs lam (2 * s + u + v) ^ 2) ≤
      1 / 2 * Real.sqrt (Hq b A lam s u v w w') *
        Real.sqrt ((Zs lam (2 * s + u + v) ^ 2 - 1) / Zs lam (2 * s + u + v) ^ 2) := by
  set M := 2 * s + u + v with hMdef
  have hM2 : 2 ≤ M := by omega
  have hZ : 0 < Zs lam M := Zs_pos hl h1 hM2
  set Z := Zs lam M with hZdef
  -- Cauchy–Schwarz factors
  set F : ι × ι → ℝ := Set.indicator {(j0, j0)}ᶜ fun I => Real.sqrt (pw lam I ^ M) with hF
  set G : ι × ι → ℝ := fun I => Real.sqrt (pw lam I ^ (w + w') * Bd b A lam s u I ^ 2) with hG
  have hFnn : ∀ I, 0 ≤ F I := fun I =>
    Set.indicator_nonneg (fun J _ => Real.sqrt_nonneg _) I
  have hGnn : ∀ I, 0 ≤ G I := fun I => Real.sqrt_nonneg _
  have hF2 : ∀ I, F I ^ 2 = Set.indicator {(j0, j0)}ᶜ (fun I => pw lam I ^ M) I := fun I => by
    by_cases hI : I ∈ ({(j0, j0)}ᶜ : Set (ι × ι))
    · rw [hF, Set.indicator_of_mem hI, Set.indicator_of_mem hI,
        Real.sq_sqrt (pow_nonneg (pw_nonneg hl I) M)]
    · rw [hF, Set.indicator_of_notMem hI, Set.indicator_of_notMem hI]
      ring
  have hG2 : ∀ I, G I ^ 2 = pw lam I ^ (w + w') * Bd b A lam s u I ^ 2 := fun I =>
    Real.sq_sqrt (mul_nonneg (pow_nonneg (pw_nonneg hl I) _) (sq_nonneg _))
  have hFsum := hasSum_pw_pow_compl hl hM2 h1
  obtain ⟨hGs, hGle⟩ := diag_le_H b A hl s u hw w'
  -- thermal terms factor as F * G
  have hfac : ∀ I, thermTerm b A lam s u v j0 I = F I * G I := fun I => by
    by_cases hI : I ∈ ({(j0, j0)}ᶜ : Set (ι × ι))
    · rw [thermTerm, Set.indicator_of_mem hI, hF, Set.indicator_of_mem hI, hG,
        ← Real.sqrt_mul (pow_nonneg (pw_nonneg hl I) M)]
      have hsq : pw lam I ^ M * (pw lam I ^ (w + w') * Bd b A lam s u I ^ 2) =
          (pw lam I ^ v * Bd b A lam s u I) ^ 2 := by
        have hp : pw lam I ^ M * pw lam I ^ (w + w') = pw lam I ^ v * pw lam I ^ v := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        calc pw lam I ^ M * (pw lam I ^ (w + w') * Bd b A lam s u I ^ 2)
            = (pw lam I ^ M * pw lam I ^ (w + w')) * Bd b A lam s u I ^ 2 := by ring
          _ = (pw lam I ^ v * pw lam I ^ v) * Bd b A lam s u I ^ 2 := by rw [hp]
          _ = (pw lam I ^ v * Bd b A lam s u I) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (mul_nonneg (pow_nonneg (pw_nonneg hl I) v)
        (Bd_nonneg b A hl s u I))]
    · rw [thermTerm, Set.indicator_of_notMem hI, hF, Set.indicator_of_notMem hI, zero_mul]
  -- Hölder with p = q = 2
  have hF2s : Summable fun I => F I ^ (2 : ℝ) := by
    simp only [Real.rpow_two, hF2]
    exact hFsum.summable
  have hG2s : Summable fun I => G I ^ (2 : ℝ) := by
    simp only [Real.rpow_two, hG2]
    exact hGs
  have hCS := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two hFnn hGnn
    hF2s hG2s
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, hF2, hG2] at hCS
  rw [hFsum.tsum_eq] at hCS
  have hE : Eth b A lam s u v j0 = ∑' I, F I * G I := by
    unfold Eth
    exact tsum_congr hfac
  -- assemble
  have hZ2 : 0 < Z ^ 2 := by positivity
  have hHdef : ∑' P, Hterm b A lam s u w w' P = Z ^ 2 * Hq b A lam s u v w w' := by
    unfold Hq
    rw [← hMdef, ← hZdef]
    field_simp
  have hGle' : ∑' I, pw lam I ^ (w + w') * Bd b A lam s u I ^ 2 ≤
      Z ^ 2 * Hq b A lam s u v w w' := hGle.trans hHdef.le
  have hHq := Hq_nonneg b A hl s u v w w'
  have hEle : Eth b A lam s u v j0 ≤ Real.sqrt (Z ^ 2 - 1) * (Z * Real.sqrt (Hq b A lam s u v w w')) := by
    rw [hE]
    refine hCS.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    calc Real.sqrt (∑' I, pw lam I ^ (w + w') * Bd b A lam s u I ^ 2)
        ≤ Real.sqrt (Z ^ 2 * Hq b A lam s u v w w') := Real.sqrt_le_sqrt hGle'
      _ = Z * Real.sqrt (Hq b A lam s u v w w') := by
        rw [Real.sqrt_mul hZ2.le, Real.sqrt_sq hZ.le]
  have hdiv : Real.sqrt ((Z ^ 2 - 1) / Z ^ 2) = Real.sqrt (Z ^ 2 - 1) / Z := by
    rw [Real.sqrt_div' _ hZ2.le, Real.sqrt_sq hZ.le]
  rw [hdiv, div_le_iff₀ (by positivity)]
  calc Eth b A lam s u v j0 ≤ Real.sqrt (Z ^ 2 - 1) * (Z * Real.sqrt (Hq b A lam s u v w w')) :=
        hEle
    _ = 1 / 2 * Real.sqrt (Hq b A lam s u v w w') * (Real.sqrt (Z ^ 2 - 1) / Z) *
          (2 * Z ^ 2) := by
        field_simp

/-- **Target estimate (Phase 2.2b).** Let `λ_{j0} = 1`, `λᵢ ≤ r` for `i ≠ j0`, `u = u₀ + d`,
`M = 2s + u + v` (kept fixed: `v₀ = v + d`), `w ≥ 2`, `M + w + w' = 2v`. Then
`C_M(u) ≤ r^d C_M(u₀) + ½ √H √((Z−1)/Z)` with `Z = Z_M²`. -/
theorem corr_le_vacuum_add_thermal (hl : Spec lam) (s u0 d : ℕ) {v w w' : ℕ} (hw : 2 ≤ w)
    (hM : 2 * s + (u0 + d) + v + w + w' = 2 * v) {j0 : ι} (h1 : lam j0 = 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : ∀ i, i ≠ j0 → lam i ≤ r) :
    corr b A lam s (u0 + d) v ≤ r ^ d * corr b A lam s u0 (v + d) +
      1 / 2 * Real.sqrt (Hq b A lam s (u0 + d) v w w') *
        Real.sqrt ((Zs lam (2 * s + (u0 + d) + v) ^ 2 - 1) / Zs lam (2 * s + (u0 + d) + v) ^ 2) := by
  have hv : 2 ≤ v := by omega
  obtain ⟨hsplit, -, -⟩ := thermal_split b A hl s (u0 + d) hv h1
  have hZ := Zs_pos hl h1 (M := 2 * s + (u0 + d) + v) (by omega)
  have hpos : 0 < 2 * Zs lam (2 * s + (u0 + d) + v) ^ 2 := by positivity
  have hC : corr b A lam s (u0 + d) v =
      Bd b A lam s (u0 + d) (j0, j0) / (2 * Zs lam (2 * s + (u0 + d) + v) ^ 2) +
        Eth b A lam s (u0 + d) v j0 / (2 * Zs lam (2 * s + (u0 + d) + v) ^ 2) := by
    rw [← add_div, ← hsplit]
    field_simp
  rw [hC]
  exact add_le_add (vacuum_bound b A hl s u0 d hv h1 hr0 hr)
    (thermal_bound b A hl s (u0 + d) hw hM h1)

end Thermal

/-! ## 9. The concrete normalized Wilson transfer operator -/

section Concrete

open YangMills YangMillsMassGap YangMillsMassGap.PublicBridge TransferKernel

variable {g : GaugeGroup}

/-- Everything proved in this module for one eigenbasis, eigenvalue list and insertion. -/
def ThermalPackage {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ι : Type} (b : HilbertBasis ι ℂ E) (lam : ι → ℝ) (A : E →L[ℂ] E) (j0 : ι) (r : ℝ)
    (s u0 d v w w' : ℕ) : Prop :=
  (2 * Zs lam (2 * s + (u0 + d) + v) ^ 2 * corr b A lam s (u0 + d) v =
      Bd b A lam s (u0 + d) (j0, j0) + Eth b A lam s (u0 + d) v j0) ∧
    0 ≤ Bd b A lam s (u0 + d) (j0, j0) ∧ 0 ≤ Eth b A lam s (u0 + d) v j0 ∧
    Bd b A lam s (u0 + d) (j0, j0) / (2 * Zs lam (2 * s + (u0 + d) + v) ^ 2) ≤
      r ^ d * corr b A lam s u0 (v + d) ∧
    Summable (Hterm b A lam s (u0 + d) w w') ∧
    Eth b A lam s (u0 + d) v j0 / (2 * Zs lam (2 * s + (u0 + d) + v) ^ 2) ≤
      1 / 2 * Real.sqrt (Hq b A lam s (u0 + d) v w w') *
        Real.sqrt ((Zs lam (2 * s + (u0 + d) + v) ^ 2 - 1) /
          Zs lam (2 * s + (u0 + d) + v) ^ 2) ∧
    corr b A lam s (u0 + d) v ≤ r ^ d * corr b A lam s u0 (v + d) +
      1 / 2 * Real.sqrt (Hq b A lam s (u0 + d) v w w') *
        Real.sqrt ((Zs lam (2 * s + (u0 + d) + v) ^ 2 - 1) /
          Zs lam (2 * s + (u0 + d) + v) ^ 2)

theorem thermalPackage_of_spec {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {ι : Type} (b : HilbertBasis ι ℂ E) {lam : ι → ℝ} (A : E →L[ℂ] E)
    (hl : Spec lam) {j0 : ι} (h1 : lam j0 = 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ i, i ≠ j0 → lam i ≤ r) (s u0 d : ℕ) {v w w' : ℕ} (hw : 2 ≤ w)
    (hM : 2 * s + (u0 + d) + v + w + w' = 2 * v) :
    ThermalPackage b lam A j0 r s u0 d v w w' := by
  have hv : 2 ≤ v := by omega
  obtain ⟨hsplit, hg, hE⟩ := thermal_split b A hl s (u0 + d) hv h1
  exact ⟨hsplit, hg, hE, vacuum_bound b A hl s u0 d hv h1 hr0 hr,
    summable_Hterm b A hl s (u0 + d) hw w', thermal_bound b A hl s (u0 + d) hw hM h1,
    corr_le_vacuum_add_thermal b A hl s u0 d hw hM h1 hr0 hr⟩

/-- **Phase 2.2b for the concrete operator.** For the normalized Wilson transfer operator of the
slice `(ℤ/n)³` there is an eigenbasis with `λ_{j0} = 1` such that, for every bounded `A`, every
`r ≥ 0` bounding the non-vacuum eigenvalues (an explicit spectral hypothesis; the seed is **not**
used), and all admissible `s, u₀, d, v, w, w'`, the split, the vacuum and thermal bounds and the
target estimate hold. -/
theorem replica_thermal_wilson (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g n)) (lam : ι → ℝ) (j0 : ι),
      (∀ i, normalizedTransfer g n hβ (b i) = (lam i : ℂ) • b i) ∧ lam j0 = 1 ∧ Spec lam ∧
      ∀ (A : SliceSpace g n →L[ℂ] SliceSpace g n) (r : ℝ), 0 ≤ r → (∀ i, i ≠ j0 → lam i ≤ r) →
        ∀ (s u0 d v w w' : ℕ), 2 ≤ w → 2 * s + (u0 + d) + v + w + w' = 2 * v →
          ThermalPackage b lam A j0 r s u0 d v w w' := by
  obtain ⟨ι, b, lam, j0, hK, h1, hl, -⟩ := replica_identity_wilson (g := g) n hβ
  exact ⟨ι, b, lam, j0, hK, h1, hl, fun A r hr0 hr s u0 d v w w' hw hM =>
    thermalPackage_of_spec b A hl h1 hr0 hr s u0 d hw hM⟩

end Concrete

end MassGapBridge.Replica
