import MassGapBridge.TransferKernel

/-!
# PURE-3 (parte abstrata) — setores de fluxo elétrico de `(ℤ₂)³`

Espaço de Hilbert complexo `E` qualquer. Dados `T` compacto e positivo e uma ação unitária
`ω : (ℤ₂)³ → E →L E` (`ω 0 = 1`, `ω (k+h) = ω k ω h`, preserva produto interno) que comuta com
`T`, provamos:

* projetores `P_e = 2⁻³ Σ_k (−1)^{e·k} ω_k`: `P_f P_e = δ_{ef} P_e`, `Σ_e P_e = 1`,
  `ω_h P_e = (−1)^{e·h} P_e`, `ω_h = Σ_e (−1)^{e·h} P_e`, `P_e` simétrico e comuta com `T`;
* **traço independente da base** (`hasSum_trace_indep`): `Σ_i ⟪b'_i, X Y b'_i⟫` tem a mesma soma
  em toda base de Hilbert `b'`, para `X, Y` simétricos de Hilbert–Schmidt;
* **autobase por setor** (`sector_eigen`): `T P_e` é compacto e positivo; numa autobase dele,
  todo vetor de autovalor `μ ≠ 0` está em `H_e = ran P_e` e é autovetor de `T` com o mesmo `μ`
  (autovalores degenerados e o núcleo de `T` não exigem nenhuma escolha);
  `Tr(P_e Tᵗ) = Σ_i μ_iᵗ` em **toda** base.
-/

set_option autoImplicit false

noncomputable section

open scoped ComplexConjugate

namespace Pure3

/-! ## 1. Caracteres de `(ℤ₂)³` -/

/-- O grupo das torções espaciais `(ℤ₂)³`. -/
abbrev K3 := Fin 3 → ZMod 2

/-- `(−1)^{e·k}`. -/
def chi (e k : K3) : ℤ := (-1) ^ (∑ i, e i * k i).val

lemma negOnePow_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  revert a b; decide

lemma K3_add_self (k : K3) : k + k = 0 := by
  funext i
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  exact this (k i)

lemma chi_add (e k h : K3) : chi e (k + h) = chi e k * chi e h := by
  unfold chi
  rw [← negOnePow_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.add_apply, mul_add]

lemma chi_comm (e k : K3) : chi e k = chi k e := by
  unfold chi
  simp_rw [mul_comm (e _)]

lemma chi_add_left (e f k : K3) : chi (e + f) k = chi e k * chi f k := by
  rw [chi_comm, chi_add, chi_comm k, chi_comm k]

lemma chi_sq (e k : K3) : chi e k * chi e k = 1 := by
  unfold chi
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma chi_zero_left (k : K3) : chi 0 k = 1 := by simp [chi]

lemma chi_zero_right (e : K3) : chi e 0 = 1 := by simp [chi]

lemma card_K3 : Fintype.card K3 = 8 := by
  simp [ZMod.card]

/-- Ortogonalidade: `Σ_k (−1)^{e·k} = 8 δ_{e,0}`. -/
lemma sum_chi (e : K3) : ∑ k, chi e k = if e = 0 then 8 else 0 := by
  split_ifs with he
  · subst he
    simp only [chi_zero_left, Finset.sum_const, Finset.card_univ, card_K3]
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra h
      push Not at h
      exact he (funext h)
    have hi1 : e i = 1 := by
      have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact this _ hi
    have hd : chi e (Pi.single i 1) = -1 := by
      unfold chi
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp [hi1]
      decide
    have h := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : K3)) (fun k => chi e k)
    simp only [Equiv.coe_addRight, chi_add, hd, mul_neg, mul_one, Finset.sum_neg_distrib] at h
    linarith

/-! ## 2. Projetores de setor -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Ação unitária de `(ℤ₂)³`. -/
structure CenterAction (ω : K3 → E →L[ℂ] E) : Prop where
  zero : ω 0 = 1
  add : ∀ k h, ω (k + h) = ω k * ω h
  inner : ∀ k x y, inner ℂ (ω k x) (ω k y) = inner ℂ x y

/-- `P_e = 2⁻³ Σ_k (−1)^{e·k} ω_k`. -/
def proj (ω : K3 → E →L[ℂ] E) (e : K3) : E →L[ℂ] E :=
  (8 : ℂ)⁻¹ • ∑ k, (chi e k : ℂ) • ω k

variable {ω : K3 → E →L[ℂ] E}

/-- `ω_h P_e = (−1)^{e·h} P_e`. -/
theorem omega_mul_proj (hω : CenterAction ω) (h e : K3) :
    ω h * proj ω e = (chi e h : ℂ) • proj ω e := by
  have s1 : ∑ k, ω h * ((chi e k : ℂ) • ω k) =
      ∑ k, (chi e (h + (h + k)) : ℂ) • ω (h + k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, ← hω.add, ← add_assoc, K3_add_self, zero_add]
  have s2 : ∑ k, (chi e (h + (h + k)) : ℂ) • ω (h + k) = ∑ k, (chi e (h + k) : ℂ) • ω k :=
    Equiv.sum_comp (Equiv.addLeft h) (fun k => (chi e (h + k) : ℂ) • ω k)
  have s3 : ∑ k, (chi e (h + k) : ℂ) • ω k = ∑ k, (chi e h : ℂ) • ((chi e k : ℂ) • ω k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [chi_add, smul_smul]
    push_cast
    rfl
  unfold proj
  rw [mul_smul_comm, Finset.mul_sum, s1, s2, s3, ← Finset.smul_sum, smul_comm]

/-- `Σ_e P_e = 1`. -/
theorem sum_proj (hω : CenterAction ω) : ∑ e, proj ω e = 1 := by
  unfold proj
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have h : ∀ k : K3, (∑ e, (chi e k : ℂ)) = if k = 0 then 8 else 0 := by
    intro k
    have := sum_chi k
    simp_rw [chi_comm _ k]
    rw [← Int.cast_sum, this]
    split_ifs <;> simp
  simp_rw [h, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hω.zero,
    smul_smul]
  norm_num

/-- `P_f P_e = δ_{ef} P_e`. -/
theorem proj_mul_proj (hω : CenterAction ω) (f e : K3) :
    proj ω f * proj ω e = if e = f then proj ω e else 0 := by
  conv_lhs => rw [proj]
  rw [smul_mul_assoc, Finset.sum_mul]
  simp_rw [smul_mul_assoc, omega_mul_proj hω, smul_smul, ← Finset.sum_smul, smul_smul]
  have h : (∑ k, (chi f k : ℂ) * (chi e k : ℂ)) = if e = f then 8 else 0 := by
    have : (∑ k, (chi f k : ℂ) * (chi e k : ℂ)) = ((∑ k, chi (f + e) k : ℤ) : ℂ) := by
      push_cast
      simp_rw [chi_add_left]
      push_cast
      rfl
    rw [this, sum_chi]
    have hfe : (f + e = 0) ↔ (e = f) := by
      constructor
      · intro h
        have := congrArg (· + f) h
        simp only [zero_add] at this
        rw [add_comm f e, add_assoc, K3_add_self, add_zero] at this
        exact this
      · rintro rfl; exact K3_add_self e
    by_cases hef : e = f
    · rw [if_pos (hfe.2 hef), if_pos hef]; norm_num
    · rw [if_neg (fun h => hef (hfe.1 h)), if_neg hef]; norm_num
  rw [h]
  split_ifs <;> norm_num

theorem proj_idem (hω : CenterAction ω) (e : K3) : proj ω e * proj ω e = proj ω e := by
  rw [proj_mul_proj hω, if_pos rfl]

theorem proj_orth (hω : CenterAction ω) {e f : K3} (h : e ≠ f) : proj ω f * proj ω e = 0 := by
  rw [proj_mul_proj hω, if_neg h]

/-- Inversão de caracteres: `ω_h = Σ_e (−1)^{e·h} P_e`. -/
theorem omega_eq_sum (hω : CenterAction ω) (h : K3) :
    ω h = ∑ e, (chi e h : ℂ) • proj ω e := by
  conv_lhs => rw [← mul_one (ω h), ← sum_proj hω, Finset.mul_sum]
  simp_rw [omega_mul_proj hω]

theorem omega_symm (hω : CenterAction ω) (k : K3) (x y : E) :
    inner ℂ (ω k x) y = inner ℂ x (ω k y) := by
  have hk : ω k * ω k = 1 := by rw [← hω.add, K3_add_self, hω.zero]
  conv_lhs => rw [← hω.inner k (ω k x) y]
  rw [← ContinuousLinearMap.mul_apply, hk, ContinuousLinearMap.one_apply]

theorem proj_symm (hω : CenterAction ω) (e : K3) (x y : E) :
    inner ℂ (proj ω e x) y = inner ℂ x (proj ω e y) := by
  unfold proj
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, inner_smul_left,
    inner_smul_right, sum_inner, inner_sum, omega_symm hω]
  simp [map_inv₀]
  exact Or.inl (map_ofNat _ 8)

theorem proj_isSymmetric (hω : CenterAction ω) (e : K3) : (proj ω e).IsSymmetric :=
  fun x y => proj_symm hω e x y

theorem commute_proj {T : E →L[ℂ] E} (hT : ∀ k, Commute T (ω k))
    (e : K3) : Commute T (proj ω e) := by
  unfold proj
  exact (Commute.sum_right _ _ _ fun k _ => (hT k).smul_right _).smul_right _


/-! ## 3. Traço independente da base -/

omit [CompleteSpace E] in
lemma symm_apply {A : E →L[ℂ] E} (hA : A.IsSymmetric) (x y : E) :
    inner ℂ (A x) y = inner ℂ x (A y) := hA x y

omit [CompleteSpace E] in
/-- **Traço independente da base.** Para `X, Y` simétricos com `Σ‖X b_j‖², Σ‖Y b_j‖² < ∞`
numa base `b`, a diagonal de `X Y` soma o mesmo valor em **toda** base de Hilbert `b'`. -/
theorem hasSum_trace_indep {ι ι' : Type} (b : HilbertBasis ι ℂ E) (b' : HilbertBasis ι' ℂ E)
    {X Y : E →L[ℂ] E} (hX : X.IsSymmetric) (hY : Y.IsSymmetric)
    (hXs : Summable fun j => ‖X (b j)‖ ^ 2) (hYs : Summable fun j => ‖Y (b j)‖ ^ 2) :
    HasSum (fun i => inner ℂ (b' i) ((X * Y) (b' i)))
      (∑' j, inner ℂ (Y (b j)) (X (b j))) := by
  set F : ι × ι' → ℂ := fun p => inner ℂ (X (b' p.2)) (b p.1) * inner ℂ (b p.1) (Y (b' p.2))
    with hF
  have hsq : ∀ {Z : E →L[ℂ] E}, Summable (fun j => ‖Z (b j)‖ ^ 2) →
      Summable (fun p : ι × ι' => ‖inner ℂ (b' p.2) (Z (b p.1))‖ ^ 2) := by
    intro Z hZ
    refine (summable_prod_of_nonneg (fun p => sq_nonneg _)).2 ⟨fun j =>
      (MassGapBridge.TransferKernel.hasSum_norm_sq_inner b' (Z (b j))).summable, ?_⟩
    refine hZ.congr fun j => ?_
    exact ((MassGapBridge.TransferKernel.hasSum_norm_sq_inner b' (Z (b j))).tsum_eq).symm
  have hFs : Summable F := by
    refine Summable.of_norm_bounded ((hsq hXs).add (hsq hYs)) fun p => ?_
    have e1 : inner ℂ (X (b' p.2)) (b p.1) = inner ℂ (b' p.2) (X (b p.1)) := hX _ _
    have e2 : ‖inner ℂ (b p.1) (Y (b' p.2))‖ = ‖inner ℂ (b' p.2) (Y (b p.1))‖ := by
      rw [← symm_apply hY, ← inner_conj_symm, RCLike.norm_conj]
    simp only [hF, norm_mul, e1, e2]
    nlinarith [sq_nonneg (‖inner ℂ (b' p.2) (X (b p.1))‖ - ‖inner ℂ (b' p.2) (Y (b p.1))‖)]
  -- fibra em `j`: Parseval na base `b'`
  have hj : ∀ j, HasSum (fun i => F (j, i)) (inner ℂ (Y (b j)) (X (b j))) := by
    intro j
    refine (b'.hasSum_inner_mul_inner (Y (b j)) (X (b j))).congr_fun fun i => ?_
    simp only [hF]
    rw [symm_apply hX, ← symm_apply hY, mul_comm]
  -- fibra em `i`: Parseval na base `b`
  have hi : ∀ i, HasSum (fun j => F (j, i)) (inner ℂ (b' i) ((X * Y) (b' i))) := by
    intro i
    have h := b.hasSum_inner_mul_inner (X (b' i)) (Y (b' i))
    rw [symm_apply hX] at h
    exact h
  have h1 := hFs.hasSum.prod_fiberwise hj
  have h2 : HasSum (F ∘ Equiv.prodComm ι' ι) (∑' p, F p) :=
    (Equiv.hasSum_iff (Equiv.prodComm ι' ι)).2 hFs.hasSum
  have h3 := h2.prod_fiberwise (fun i => hi i)
  rw [h1.tsum_eq]
  exact h3

omit [CompleteSpace E] in
theorem isSymmetric_mul {A B : E →L[ℂ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hc : Commute A B) : (A * B).IsSymmetric := by
  intro x y
  show inner ℂ ((A * B) x) y = inner ℂ x ((A * B) y)
  rw [ContinuousLinearMap.mul_apply, symm_apply hA, symm_apply hB, ← ContinuousLinearMap.mul_apply,
    hc.eq]

omit [CompleteSpace E] in
theorem isSymmetric_pow {A : E →L[ℂ] E} (hA : A.IsSymmetric) : ∀ n : ℕ, (A ^ n).IsSymmetric
  | 0 => by intro x y; simp
  | n + 1 => by
    rw [pow_succ]
    exact isSymmetric_mul (isSymmetric_pow hA n) hA ((Commute.refl A).pow_left n)

variable (E) in
/-- Uma base de Hilbert fixa de `E`. -/
def stdBasis : HilbertBasis ↥(Classical.choose (exists_hilbertBasis ℂ E)) ℂ E :=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ E))

/-- `Tr A`: soma da diagonal na base fixa. Os teoremas abaixo mostram que, para os operadores
usados, a mesma soma vale em **toda** base. -/
def trace (A : E →L[ℂ] E) : ℂ := ∑' i, inner ℂ (stdBasis E i) (A (stdBasis E i))

/-! ## 4. Hipóteses do setor e autobases por setor -/

/-- `T` compacto, positivo, comutando com a ação de centro `ω`, com autobase de
Hilbert–Schmidt `w` (`T w_j = ν_j w_j`, `ν ≥ 0`, `Σ ν_j² < ∞`). -/
structure SectorData (T : E →L[ℂ] E) (ω : K3 → E →L[ℂ] E) {ιw : Type}
    (w : HilbertBasis ιw ℂ E) (ν : ιw → ℝ) : Prop where
  center : CenterAction ω
  comm : ∀ k, Commute T (ω k)
  compact : IsCompactOperator T
  pos : T.IsPositive
  eig : ∀ j, T (w j) = (ν j : ℂ) • w j
  nonneg : ∀ j, 0 ≤ ν j
  hs : Summable fun j => ν j ^ 2

variable {T : E →L[ℂ] E} {ιw : Type} {w : HilbertBasis ιw ℂ E} {ν : ιw → ℝ}

theorem SectorData.nu_le (hS : SectorData T ω w ν) (j : ιw) : ν j ≤ ‖T‖ := by
  have h := T.le_opNorm (w j)
  rw [hS.eig j, norm_smul, w.orthonormal.1 j, mul_one, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (hS.nonneg j)] at h
  exact h

omit [CompleteSpace E] in
theorem summable_sq_of_le {F : ιw → E} {C : ℝ} (hF : ∀ j, ‖F j‖ ≤ C * ν j)
    (hν2 : Summable fun j => ν j ^ 2) : Summable fun j => ‖F j‖ ^ 2 :=
  (hν2.mul_left (C ^ 2)).of_nonneg_of_le (fun j => sq_nonneg _) fun j => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hF j) 2

theorem SectorData.proj_mul_pow (hS : SectorData T ω w ν) (e : K3) (m : ℕ) :
    T * proj ω e * (T ^ (m + 1) * proj ω e) = proj ω e * T ^ (m + 2) := by
  have hc := commute_proj (T := T) hS.comm e
  have hc' : Commute (proj ω e) (T ^ (m + 1)) := (hc.pow_left (m + 1)).symm
  calc T * proj ω e * (T ^ (m + 1) * proj ω e)
      = T * (proj ω e * T ^ (m + 1)) * proj ω e := by simp only [mul_assoc]
    _ = T * (T ^ (m + 1) * proj ω e) * proj ω e := by rw [hc'.eq]
    _ = T ^ (m + 2) * (proj ω e * proj ω e) := by
        rw [show T ^ (m + 2) = T * T ^ (m + 1) from pow_succ' T (m + 1)]
        simp only [mul_assoc]
    _ = proj ω e * T ^ (m + 2) := by
        rw [proj_idem hS.center, (hc.pow_left (m + 2)).eq]

/-- **Traço setorial em toda base**: `Σ_i ⟪b_i, P_e T^{m+2} b_i⟫ = Tr(P_e T^{m+2})`. -/
theorem SectorData.hasSum_trace_sector (hS : SectorData T ω w ν) (e : K3) (m : ℕ) {ι : Type}
    (b : HilbertBasis ι ℂ E) :
    HasSum (fun i => inner ℂ (b i) ((proj ω e * T ^ (m + 2)) (b i)))
      (trace (proj ω e * T ^ (m + 2))) := by
  have hc := commute_proj (T := T) hS.comm e
  have hP := proj_isSymmetric hS.center e
  have hTs : T.IsSymmetric := hS.pos.isSymmetric
  have hX : (T * proj ω e).IsSymmetric := isSymmetric_mul hTs hP hc
  have hY : (T ^ (m + 1) * proj ω e).IsSymmetric :=
    isSymmetric_mul (isSymmetric_pow hTs _) hP (hc.pow_left _)
  have hXs : Summable fun j => ‖(T * proj ω e) (w j)‖ ^ 2 := by
    refine summable_sq_of_le (C := ‖proj ω e‖) (fun j => ?_) hS.hs
    rw [hc.eq, ContinuousLinearMap.mul_apply, hS.eig, map_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hS.nonneg j), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (((proj ω e).le_opNorm _).trans (by rw [w.orthonormal.1 j, mul_one])) (hS.nonneg j)
  have hYs : Summable fun j => ‖(T ^ (m + 1) * proj ω e) (w j)‖ ^ 2 := by
    refine summable_sq_of_le (C := ‖proj ω e‖ * ‖T‖ ^ m) (fun j => ?_) hS.hs
    rw [(hc.pow_left _).eq, ContinuousLinearMap.mul_apply,
      YangMillsMassGap.EigenBasis.pow_apply_eigen _ (hS.eig j), map_smul, norm_smul,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hS.nonneg j)]
    have h1 : ‖proj ω e (w j)‖ ≤ ‖proj ω e‖ :=
      ((proj ω e).le_opNorm _).trans (by rw [w.orthonormal.1 j, mul_one])
    have h2 : ν j ^ (m + 1) ≤ ‖T‖ ^ m * ν j := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hS.nonneg j) (hS.nu_le j) m)
        (hS.nonneg j)
    calc ν j ^ (m + 1) * ‖proj ω e (w j)‖ ≤ (‖T‖ ^ m * ν j) * ‖proj ω e‖ :=
          mul_le_mul h2 h1 (norm_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg _) _) (hS.nonneg j))
      _ = ‖proj ω e‖ * ‖T‖ ^ m * ν j := by ring
  have key := hS.proj_mul_pow e m
  have hb := hasSum_trace_indep w b hX hY hXs hYs
  have hstd := hasSum_trace_indep w (stdBasis E) hX hY hXs hYs
  rw [key] at hb hstd
  unfold trace
  rw [hstd.tsum_eq]
  exact hb

/-- **Autobase por setor.** `T P_e` é compacto e positivo; numa autobase dele, os autovalores
estão em `[0, ‖T‖]`; um autovetor de autovalor `μ ≠ 0` está em `H_e`, é autovetor de `T` com o
mesmo `μ`, tem carga `ω_k b = (−1)^{e·k} b` e é anulado pelos outros projetores; e
`Σ_i μ_i^{m+2} = Tr(P_e T^{m+2})`. Autovalores degenerados de `T` e o seu núcleo não exigem
nenhuma escolha: cada setor é diagonalizado separadamente, e `μ = 0` não contribui. -/
theorem SectorData.sector_eigen (hS : SectorData T ω w ν) (e : K3) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ E) (μ : ι → ℝ),
      (∀ i, (T * proj ω e) (b i) = (μ i : ℂ) • b i) ∧ (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ ‖T‖) ∧
      (∀ i, μ i ≠ 0 → proj ω e (b i) = b i ∧ T (b i) = (μ i : ℂ) • b i ∧
        (∀ k, ω k (b i) = (chi e k : ℂ) • b i) ∧ ∀ f, f ≠ e → proj ω f (b i) = 0) ∧
      ∀ m : ℕ, trace (proj ω e * T ^ (m + 2)) = ((trace (proj ω e * T ^ (m + 2))).re : ℂ) ∧
        HasSum (fun i => μ i ^ (m + 2)) (trace (proj ω e * T ^ (m + 2))).re := by
  have hc := commute_proj (T := T) hS.comm e
  have hP := proj_isSymmetric hS.center e
  have hidem := proj_idem hS.center e
  have hTs : T.IsSymmetric := hS.pos.isSymmetric
  have hcomp : IsCompactOperator (T * proj ω e) := hS.compact.comp_clm (proj ω e)
  have hpos : (T * proj ω e).IsPositive := by
    refine ⟨isSymmetric_mul hTs hP hc, fun x => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    have h1 : (T * proj ω e) x = proj ω e (T (proj ω e x)) := by
      have h := congrArg (fun A : E →L[ℂ] E => A (proj ω e x)) hc.eq
      simp only [ContinuousLinearMap.mul_apply] at h
      rw [ContinuousLinearMap.mul_apply, ← h, ← ContinuousLinearMap.mul_apply (proj ω e) (proj ω e) x,
        hidem]
    rw [h1, symm_apply hP]
    have := hS.pos.2 (proj ω e x)
    rwa [ContinuousLinearMap.reApplyInnerSelf_apply] at this
  obtain ⟨ι, b, μ, hμ0, hμle, hb⟩ :=
    YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis _ hcomp hpos
  have hnorm : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  -- vetores de autovalor não nulo
  have hadapt : ∀ i, μ i ≠ 0 → proj ω e (b i) = b i := by
    intro i hi
    have h1 : proj ω e ((T * proj ω e) (b i)) = (T * proj ω e) (b i) := by
      rw [← ContinuousLinearMap.mul_apply, ← mul_assoc, ← hc.eq, mul_assoc, hidem]
    rw [hb i, map_smul] at h1
    have hμ : (μ i : ℂ) ≠ 0 := by exact_mod_cast hi
    exact smul_right_injective E hμ h1
  have hTb : ∀ i, μ i ≠ 0 → T (b i) = (μ i : ℂ) • b i := by
    intro i hi
    have := hb i
    rw [ContinuousLinearMap.mul_apply, hadapt i hi] at this
    exact this
  refine ⟨ι, b, μ, hb, hμ0, fun i => ?_, fun i hi => ⟨hadapt i hi, hTb i hi, fun k => ?_,
    fun f hf => ?_⟩, fun m => ?_⟩
  · by_cases hi : μ i = 0
    · rw [hi]; exact norm_nonneg _
    · have h := T.le_opNorm (b i)
      rw [hTb i hi, norm_smul, hnorm, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hμ0 i)] at h
      exact h
  · rw [← hadapt i hi, ← ContinuousLinearMap.mul_apply, omega_mul_proj hS.center,
      ContinuousLinearMap.smul_apply]
  · rw [← hadapt i hi, ← ContinuousLinearMap.mul_apply, proj_orth hS.center (Ne.symm hf)]
    rfl
  · have htr := hS.hasSum_trace_sector e m b
    have hdiag : ∀ i, inner ℂ (b i) ((proj ω e * T ^ (m + 2)) (b i)) =
        ((μ i ^ (m + 2) : ℝ) : ℂ) := by
      intro i
      have hpow : proj ω e * T ^ (m + 2) = (T * proj ω e) ^ (m + 2) := by
        rw [hc.mul_pow, (IsIdempotentElem.pow_succ_eq (m + 1) hidem), (hc.pow_left _).eq]
      rw [hpow, YangMillsMassGap.EigenBasis.pow_apply_eigen _ (hb i), inner_smul_right,
        inner_self_eq_norm_sq_to_K, hnorm]
      push_cast
      ring
    simp_rw [hdiag] at htr
    have hsum : Summable fun i => μ i ^ (m + 2) := Complex.summable_ofReal.1 htr.summable
    have heq : trace (proj ω e * T ^ (m + 2)) = ((∑' i, μ i ^ (m + 2) : ℝ) : ℂ) :=
      htr.unique (Complex.hasSum_ofReal.2 hsum.hasSum)
    rw [heq, Complex.ofReal_re]
    exact ⟨rfl, hsum.hasSum⟩

/-! ## 5. Traços totais e torcidos -/

theorem SectorData.diag_twist (hS : SectorData T ω w ν) (k : K3) (t : ℕ) {ι : Type}
    (b : HilbertBasis ι ℂ E) (i : ι) :
    inner ℂ (b i) ((ω k * T ^ t) (b i)) =
      ∑ e, (chi e k : ℂ) * inner ℂ (b i) ((proj ω e * T ^ t) (b i)) := by
  rw [omega_eq_sum hS.center k, Finset.sum_mul, ContinuousLinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_mul_assoc, ContinuousLinearMap.smul_apply, inner_smul_right]

/-- **Funções de partição torcidas** `Z^{(k)}(t) = Tr(ω_k Tᵗ) = Σ_e (−1)^{e·k} Z_e(t)`, em toda
base. Com `k = 0`: `Tr(Tᵗ) = Σ_e Z_e(t)`. -/
theorem SectorData.hasSum_trace_twist (hS : SectorData T ω w ν) (k : K3) (m : ℕ) {ι : Type}
    (b : HilbertBasis ι ℂ E) :
    HasSum (fun i => inner ℂ (b i) ((ω k * T ^ (m + 2)) (b i)))
      (∑ e, (chi e k : ℂ) * trace (proj ω e * T ^ (m + 2))) := by
  simp_rw [hS.diag_twist k (m + 2) b]
  exact hasSum_sum fun e _ => (hS.hasSum_trace_sector e m b).mul_left _

theorem SectorData.hasSum_trace_total (hS : SectorData T ω w ν) (m : ℕ) {ι : Type}
    (b : HilbertBasis ι ℂ E) :
    HasSum (fun i => inner ℂ (b i) ((T ^ (m + 2)) (b i)))
      (∑ e, trace (proj ω e * T ^ (m + 2))) := by
  have h := hS.hasSum_trace_twist 0 m b
  simp only [hS.center.zero, one_mul, chi_zero_right, Int.cast_one] at h
  exact h

/-! ## 6. Vácuo no setor neutro -/

theorem SectorData.proj_zero_of_neutral (hS : SectorData T ω w ν) {v : E}
    (hv : ∀ k, ω k v = v) : proj ω 0 v = v := by
  unfold proj
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, chi_zero_left,
    Int.cast_one, one_smul, hv, Finset.sum_const, Finset.card_univ, card_K3]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- Um vetor neutro de autovalor `‖T‖` aparece na autobase do setor neutro. -/
theorem SectorData.vacuum_index (hS : SectorData T ω w ν) {v : E} (hv0 : v ≠ 0)
    (hv : T v = (‖T‖ : ℂ) • v) (hvn : ∀ k, ω k v = v) {ι : Type} (b : HilbertBasis ι ℂ E)
    (μ : ι → ℝ) (hb : ∀ i, (T * proj ω 0) (b i) = (μ i : ℂ) • b i) : ∃ j0, μ j0 = ‖T‖ := by
  have hc := commute_proj (T := T) hS.comm 0
  have hsym : (T * proj ω 0).IsSymmetric :=
    isSymmetric_mul hS.pos.isSymmetric (proj_isSymmetric hS.center 0) hc
  refine YangMillsMassGap.EigenBasis.exists_index_of_eigen _ hsym b μ hb hv0 ?_
  rw [ContinuousLinearMap.mul_apply, hS.proj_zero_of_neutral hvn, hv]

end Pure3
