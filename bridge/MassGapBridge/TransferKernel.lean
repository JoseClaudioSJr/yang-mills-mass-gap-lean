import MassGapBridge.RectangularWilson

/-!
# MassGapBridge.TransferKernel — Phase 2.1 (operator-level spectral interface)

Phase 2.0 (`lattice_gap_of_seed`) exposed only an *existential* family `μ` of numbers whose
power sums are the public normalizer. This module ties every estimate to **one concrete
operator**: the Wilson transfer operator

  `T = R5.transferOpG (toUGroup g) (S := ![n, n, n]) hβ`

on `L²` of the spatial slice `(ℤ/n)³` (`n = side C N p`, `β = C.beta N p`), and its
normalization `K = ‖T‖⁻¹ • T` (`normalize`, `kernelAt`).

* `transferAt`, `kernelAt` are *definitions* (not witnesses): `K` is determined by the
  family, `N`, `p` alone.
* The Hilbert basis `b` in the conclusion is a basis of eigenvectors **of that `T`**
  (`T (b i) = μ i • b i`), with `μ j0 = ‖T‖` the top eigenvalue and `Ω = b j0`.
* The trace identities are traces **of `T^n` and `K^n` in that same basis**: the
  diagonal matrix elements `⟪b i, Tⁿ b i⟫` sum to the contract partition function of the
  cube of side `n`. No spectral equality is inferred from a single trace moment: the
  eigenvalue bounds come from Lemma R′ applied to the full family `t ↦ Σ μᵢᵗ`, `t ≥ 2`,
  where every `μᵢ` is an eigenvalue of `T` read off the eigen-equation.

Main theorem: `transferKernel_of_seed` — under `RectangularSeedAt C ℓ`, along the
contract's ordered eventual quantifiers, items 1–8 of the Phase 2.1 task.

Lattice statement only. It does not prove `ConditionalBridge`.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge

open MeasureTheory Filter
open YangMills YangMills.Wilson
open YangMillsMassGap.PublicBridge

namespace TransferKernel

/-! ## 1. Generic facts: a symmetric operator diagonal in a Hilbert basis -/

section Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} (b : HilbertBasis ι ℂ E)

/-- Parseval: `Σ ‖⟪b i, x⟫‖² = ‖x‖²`. -/
theorem hasSum_norm_sq_inner (x : E) :
    HasSum (fun i => ‖inner ℂ (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  have hf : (fun i => inner ℂ x (b i) * inner ℂ (b i) x) =
      fun i => ((‖inner ℂ (b i) x‖ ^ 2 : ℝ) : ℂ) := by
    funext i
    rw [← inner_conj_symm x (b i), RCLike.conj_mul]
    push_cast
    rfl
  have hv : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [hf, hv] at h
  exact Complex.hasSum_ofReal.1 h

/-- The normalization `c⁻¹ • T` (for `c = ‖T‖` this is the transfer operator normalized by
its largest eigenvalue). -/
def normalize (T : E →L[ℂ] E) (c : ℝ) : E →L[ℂ] E := ((c⁻¹ : ℝ) : ℂ) • T

variable {T : E →L[ℂ] E} {μ : ι → ℝ}

theorem normalize_apply_eigen (hb : ∀ i, T (b i) = (μ i : ℂ) • b i) (c : ℝ) (i : ι) :
    normalize T c (b i) = ((μ i / c : ℝ) : ℂ) • b i := by
  simp only [normalize, smul_apply, hb i, smul_smul]
  congr 1
  push_cast
  ring

theorem inner_normalize (hs : T.IsSymmetric) (hb : ∀ i, T (b i) = (μ i : ℂ) • b i)
    (c : ℝ) (i : ι) (v : E) :
    inner ℂ (b i) (normalize T c v) = ((μ i / c : ℝ) : ℂ) * inner ℂ (b i) v := by
  simp only [normalize, smul_apply, inner_smul_right]
  have h1 : inner ℂ (T (b i)) v = inner ℂ (b i) (T v) := hs (b i) v
  rw [← h1, hb i, inner_smul_left, Complex.conj_ofReal]
  push_cast
  ring

theorem normalize_pow_apply_eigen (hb : ∀ i, T (b i) = (μ i : ℂ) • b i) (c : ℝ) (m : ℕ)
    (i : ι) : (normalize T c ^ m) (b i) = (((μ i / c) ^ m : ℝ) : ℂ) • b i := by
  refine (YangMillsMassGap.EigenBasis.pow_apply_eigen _ (normalize_apply_eigen b hb c i) m).trans ?_
  push_cast
  rfl

theorem inner_self_basis (i : ι) : inner ℂ (b i) (b i) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
  simp

/-- Trace of `(c⁻¹ T)^m` in the eigenbasis. -/
theorem hasSum_trace_normalize_pow (hb : ∀ i, T (b i) = (μ i : ℂ) • b i) (c : ℝ) (m : ℕ)
    {s : ℝ} (hs : HasSum (fun i => (μ i / c) ^ m) s) :
    HasSum (fun i => inner ℂ (b i) ((normalize T c ^ m) (b i))) (s : ℂ) := by
  have hf : (fun i => inner ℂ (b i) ((normalize T c ^ m) (b i))) =
      fun i => (((μ i / c) ^ m : ℝ) : ℂ) := by
    funext i
    rw [normalize_pow_apply_eigen b hb, inner_smul_right, inner_self_basis, mul_one]
  rw [hf]
  exact Complex.hasSum_ofReal.2 hs

variable {j0 : ι}

/-- `K Ω = Ω` for `K = μ_{j0}⁻¹ T`, `Ω = b j0`. -/
theorem normalize_top (hb : ∀ i, T (b i) = (μ i : ℂ) • b i) (hpos : 0 < μ j0) :
    normalize T (μ j0) (b j0) = b j0 := by
  rw [normalize_apply_eigen b hb, div_self hpos.ne']
  simp

/-- **Simplicity**: every fixed vector of `K` is a multiple of `Ω`. -/
theorem normalize_fixed_eq (hs : T.IsSymmetric) (hb : ∀ i, T (b i) = (μ i : ℂ) • b i)
    {r : ℝ} (hr1 : r < 1) (hrat : ∀ j, j ≠ j0 → μ j / μ j0 ≤ r) {v : E}
    (hv : normalize T (μ j0) v = v) : v = inner ℂ (b j0) v • b j0 := by
  have hz : ∀ i, i ≠ j0 → inner ℂ (b i) v = 0 := by
    intro i hi
    have h1 := inner_normalize b hs hb (μ j0) i v
    rw [hv] at h1
    have hne : ((μ i / μ j0 : ℝ) : ℂ) ≠ 1 := by
      intro h
      have : μ i / μ j0 = 1 := by exact_mod_cast h
      linarith [hrat i hi]
    have h2 : (1 - ((μ i / μ j0 : ℝ) : ℂ)) * inner ℂ (b i) v = 0 := by
      rw [sub_mul, one_mul, ← h1, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm hne))
  have hsum := b.hasSum_repr v
  have hsingle : HasSum (fun i => b.repr v i • b i) (b.repr v j0 • b j0) :=
    hasSum_single j0 fun i hi => by rw [b.repr_apply_apply, hz i hi, zero_smul]
  have h := hsum.unique hsingle
  rw [b.repr_apply_apply] at h
  exact h

/-- **Invariance** of `Ω⊥` under `K`. -/
theorem normalize_orth (hs : T.IsSymmetric) (hb : ∀ i, T (b i) = (μ i : ℂ) • b i) {v : E}
    (hv : inner ℂ (b j0) v = 0) : inner ℂ (b j0) (normalize T (μ j0) v) = 0 := by
  rw [inner_normalize b hs hb, hv, mul_zero]

/-- **Gap on `Ω⊥`**: `‖K v‖ ≤ r ‖v‖` for `v ⊥ Ω`, if every other eigenvalue ratio is in
`[0, r]`. Proof by Parseval in the eigenbasis. -/
theorem norm_normalize_le (hs : T.IsSymmetric) (hb : ∀ i, T (b i) = (μ i : ℂ) • b i)
    (h0 : ∀ i, 0 ≤ μ i) (hpos : 0 < μ j0) {r : ℝ} (hr0 : 0 ≤ r)
    (hrat : ∀ j, j ≠ j0 → μ j / μ j0 ≤ r) {v : E} (hv : inner ℂ (b j0) v = 0) :
    ‖normalize T (μ j0) v‖ ≤ r * ‖v‖ := by
  have hK := hasSum_norm_sq_inner b (normalize T (μ j0) v)
  have hV := (hasSum_norm_sq_inner b v).mul_left (r ^ 2)
  have hle : ‖normalize T (μ j0) v‖ ^ 2 ≤ r ^ 2 * ‖v‖ ^ 2 := by
    refine hasSum_le (fun i => ?_) hK hV
    rw [inner_normalize b hs hb, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]
    by_cases hi : i = j0
    · subst hi
      rw [hv, norm_zero]
      simp
    · have hq0 : 0 ≤ μ i / μ j0 := div_nonneg (h0 i) hpos.le
      have hq : (μ i / μ j0) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hq0 (hrat i hi) 2
      exact mul_le_mul_of_nonneg_right hq (by positivity)
  have hle' : ‖normalize T (μ j0) v‖ ^ 2 ≤ (r * ‖v‖) ^ 2 := by rwa [mul_pow]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hr0 (norm_nonneg _))
    two_ne_zero).1 hle'

/-- Operator norm of `K` restricted to `Ω⊥ = (ℂ ∙ Ω)ᗮ`. -/
theorem opNorm_normalize_orth_le (hs : T.IsSymmetric) (hb : ∀ i, T (b i) = (μ i : ℂ) • b i)
    (h0 : ∀ i, 0 ≤ μ i) (hpos : 0 < μ j0) {r : ℝ} (hr0 : 0 ≤ r)
    (hrat : ∀ j, j ≠ j0 → μ j / μ j0 ≤ r) :
    ‖(normalize T (μ j0)).comp (ℂ ∙ b j0)ᗮ.subtypeL‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ hr0 fun x => ?_
  have hx : inner ℂ (b j0) (x : E) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 x.2
  exact norm_normalize_le b hs hb h0 hpos hr0 hrat hx

end Generic

/-! ## 2. The concrete Wilson transfer operator of the public cubic torus -/

open YangMillsMassGap

instance neZero_vec3 (n : ℕ) [NeZero n] : ∀ k, NeZero ((![n, n, n] : Fin 3 → ℕ) k) :=
  fun k => by fin_cases k <;> simpa using (inferInstance : NeZero n)

variable (g : GaugeGroup)

/-- `L²` of the spatial slice `(ℤ/n)³` of the transported gauge group. -/
abbrev SliceSpace (n : ℕ) [NeZero n] := R5.SliceHilbertG (toUGroup g) ![n, n, n]

/-- The Wilson transfer operator of the slice `(ℤ/n)³` (the corridor operator, unchanged). -/
def wilsonTransfer (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    SliceSpace g n →L[ℂ] SliceSpace g n :=
  R5.transferOpG (toUGroup g) (S := ![n, n, n]) hβ

/-- The normalized transfer operator `K = ‖T‖⁻¹ • T`. -/
def normalizedTransfer (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    SliceSpace g n →L[ℂ] SliceSpace g n :=
  normalize (wilsonTransfer g n hβ) ‖wilsonTransfer g n hβ‖

theorem normalizedTransfer_eq (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    normalizedTransfer g n hβ = ((‖wilsonTransfer g n hβ‖⁻¹ : ℝ) : ℂ) • wilsonTransfer g n hβ :=
  rfl

variable {g}

/-- **The eigenbasis of the concrete operator, with its trace identities.** For `n ≥ 2` there
is a Hilbert basis `b` of eigenvectors of `T` itself, eigenvalues `μ ≥ 0`, top index `j0` with
`μ j0 = ‖T‖ > 0`, and for every `t ≥ 2` the diagonal of `Tᵗ` in `b` sums to `Z(t, n, n, n)`. -/
theorem wilson_eigenbasis (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g n)) (μ : ι → ℝ) (j0 : ι),
      (∀ i, wilsonTransfer g n hβ (b i) = (μ i : ℂ) • b i) ∧ (∀ i, 0 ≤ μ i) ∧
      (∀ i, μ i ≤ μ j0) ∧ μ j0 = ‖wilsonTransfer g n hβ‖ ∧ 0 < μ j0 ∧
      ∀ t, 2 ≤ t →
        HasSum (fun i => inner ℂ (b i) ((wilsonTransfer g n hβ ^ t) (b i)))
          ((R5.ZqG (toUGroup g) β ![t, n, n, n] : ℝ) : ℂ) ∧
        HasSum (fun i => μ i ^ t) (R5.ZqG (toUGroup g) β ![t, n, n, n]) := by
  obtain ⟨ι, b, μ, h0, hle, hb⟩ := EigenBasis.exists_pos_eigen_hilbertBasis
    (wilsonTransfer g n hβ) (R5.transferOp_isCompactOperator hβ) (R5.transferOp_isPositive hβ)
  obtain ⟨hlam, e, he1, he, -, -⟩ :=
    R5.transferOp_spectral_gap (G := toUGroup g) (S := ![n, n, n]) hβ
  have he0 : e ≠ 0 := by
    intro h; rw [h, norm_zero] at he1; exact zero_ne_one he1
  obtain ⟨j0, hj0⟩ := EigenBasis.exists_index_of_eigen _ (R5.transferOp_isSymmetric hβ) b μ hb
    he0 he
  have htr : ∀ t, 2 ≤ t →
      HasSum (fun i => inner ℂ (b i) ((wilsonTransfer g n hβ ^ t) (b i)))
        ((R5.ZqG (toUGroup g) β ![t, n, n, n] : ℝ) : ℂ) := by
    intro t ht
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
    have hs := R5.hasSum_trace_transferOp_pow (G := toUGroup g) (S := ![n, n, n]) hβ b m
    have hZ : R5.ZqG (toUGroup g) β ![m + 2, n, n, n] =
        ∫ a, R5.kpowG (toUGroup g) β (m + 1) (a, a)
          ∂(R5.sHaarG (toUGroup g) (S := ![n, n, n])) := by
      rw [R5.vec_cons_eq, ← R5.partition_rtorus_eq_Zq]
      exact R5.partition_eq_trace (n := m + 1) hβ
    rw [hZ]
    exact hs
  refine ⟨ι, b, μ, j0, hb, h0, fun i => hj0 ▸ hle i, hj0, hj0 ▸ hlam, fun t ht => ⟨htr t ht, ?_⟩⟩
  have hf : (fun i => inner ℂ (b i) ((wilsonTransfer g n hβ ^ t) (b i))) =
      fun i => ((μ i ^ t : ℝ) : ℂ) := by
    funext i
    rw [EigenBasis.pow_apply_eigen _ (hb i), inner_smul_right, inner_self_basis, mul_one]
    push_cast
    rfl
  have h := htr t ht
  rw [hf] at h
  exact Complex.hasSum_ofReal.1 h

/-- **Lemma R′ on the eigenvalues of the concrete operator**: under the seed at scale
`b₀`, `n ≥ 2 b₀`, every non-top eigenvalue ratio of `T` satisfies `(μⱼ/μ_{j0})^{b₀} ≤ 78δ`,
and the excited weight decays (same conclusion as `R5.lema_R_prime_wilson_seed`, but for the
eigenvalues of the eigenbasis of `wilson_eigenbasis`, not an independent witness). -/
theorem wilson_eigen_seed {β : ℝ} (hβ : 0 ≤ β) {b₀ n : ℕ} [NeZero n] (hb₀ : 2 ≤ b₀)
    (hn : 2 * b₀ ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.008)
    (h0 : E8.seed0 (SeedPublic.Fw g β) b₀ ≤ δ) (h1 : E8.seed1 (SeedPublic.Fw g β) b₀ ≤ δ)
    (h2 : E8.seed2 (SeedPublic.Fw g β) b₀ ≤ δ) (h3 : E8.seed3 (SeedPublic.Fw g β) b₀ ≤ δ)
    {ι : Type} (μ : ι → ℝ) (j0 : ι) (hμ0 : ∀ i, 0 ≤ μ i) (hmax : ∀ i, μ i ≤ μ j0)
    (hpos : 0 < μ j0)
    (key : ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (R5.ZqG (toUGroup g) β ![t, n, n, n])) :
    (∀ j, j ≠ j0 → (μ j / μ j0) ^ b₀ ≤ 78 * δ) ∧
      (∀ t, 2 ≤ t → Summable (fun j => R5.exRatio μ j0 j ^ t)) ∧
      ∃ k : ℕ, 1 ≤ k ∧ 2 ^ k * b₀ ≤ n ∧ n < 2 * (2 ^ k * b₀) ∧
        ∀ t, 2 ^ k * b₀ ≤ t →
          RPrime.X (R5.exRatio μ j0) t ≤ (1 / 39) * Real.exp (-(-Real.log (78 * δ)) * t / b₀) := by
  classical
  have hr : ∀ j, 0 ≤ R5.exRatio μ j0 j := fun j => by
    unfold R5.exRatio; split_ifs
    · exact le_rfl
    · exact div_nonneg (hμ0 j) hpos.le
  have hr1 : ∀ j, R5.exRatio μ j0 j ≤ 1 := fun j => by
    unfold R5.exRatio; split_ifs
    · exact zero_le_one
    · exact (div_le_one hpos).2 (hmax j)
  have hs : ∀ t, 2 ≤ t → Summable (fun j => R5.exRatio μ j0 j ^ t) := by
    intro t ht
    refine Summable.of_nonneg_of_le (fun j => pow_nonneg (hr j) t) (fun j => ?_)
      ((key t ht).summable.div_const (μ j0 ^ t))
    unfold R5.exRatio; split_ifs
    · rw [zero_pow (by omega)]; exact div_nonneg (pow_nonneg (hμ0 j) t) (pow_pos hpos t).le
    · rw [div_pow]
  have hspec : ∀ t, 2 ≤ t →
      SeedPublic.Fw g β t n n n =
        t * Real.log (μ j0) + Real.log (1 + RPrime.X (R5.exRatio μ j0) t) := by
    intro t ht
    unfold SeedPublic.Fw R5.FwG
    rw [← (key t ht).tsum_eq]
    exact R5.log_tsum_eq_spectral hμ0 hpos (by omega) (key t ht).summable
  obtain ⟨hi, hk⟩ := R5.lema_R_prime_wilson (G := toUGroup g) hβ hb₀ hn hδ0 hδ h0 h1 h2 h3 hr
    hr1 hs hspec
  refine ⟨fun j hj => ?_, hs, hk⟩
  have := hi j
  unfold R5.exRatio at this
  rwa [if_neg hj] at this

/-- `Σ (μᵢ/μ_{j0})ᵗ = 1 + X t`. -/
theorem hasSum_ratio_pow {ι : Type} [DecidableEq ι] {μ : ι → ℝ} {j0 : ι} (hpos : 0 < μ j0)
    {t : ℕ} (ht : 1 ≤ t) (hs : Summable (fun j => R5.exRatio μ j0 j ^ t)) :
    HasSum (fun i => (μ i / μ j0) ^ t) (1 + RPrime.X (R5.exRatio μ j0) t) := by
  have h1 : HasSum (fun i => if i = j0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq j0 1
  have h2 := hs.hasSum
  have hf : (fun i => (μ i / μ j0) ^ t) =
      fun i => (if i = j0 then (1 : ℝ) else 0) + R5.exRatio μ j0 i ^ t := by
    funext i
    unfold R5.exRatio
    by_cases hi : i = j0
    · subst hi
      rw [if_pos rfl, if_pos rfl, div_self hpos.ne', one_pow, zero_pow (by omega), add_zero]
    · simp [hi]
  rw [hf]
  exact h1.add h2

/-! ## 3. Along the family: the transfer operator and kernel at `(N, p)` -/

instance neZero_side (C : WilsonFamily g) (N p : ℕ) : NeZero (SeedPublic.side C N p) :=
  ⟨by unfold SeedPublic.side; exact Nat.mul_ne_zero (C.period p).ne_zero (C.denominator N).ne_zero⟩

variable {B : Maxwell.Reference g} {C : WilsonFamily g}

/-- The actual Wilson transfer operator `T_{N,p}` at `β = C.beta N p` on the slice
`(ℤ/n)³`, `n = side C N p` (the spatial slice of the public torus `n⁴`). -/
def transferAt (hT : WilsonTrajectory B C) (N p : ℕ) :
    SliceSpace g (SeedPublic.side C N p) →L[ℂ] SliceSpace g (SeedPublic.side C N p) :=
  wilsonTransfer g (SeedPublic.side C N p) (SeedPublic.beta_pos hT N p).le

/-- The normalized transfer operator `K_{N,p} = ‖T_{N,p}‖⁻¹ • T_{N,p}`. -/
def kernelAt (hT : WilsonTrajectory B C) (N p : ℕ) :
    SliceSpace g (SeedPublic.side C N p) →L[ℂ] SliceSpace g (SeedPublic.side C N p) :=
  normalizedTransfer g (SeedPublic.side C N p) (SeedPublic.beta_pos hT N p).le

theorem kernelAt_eq (hT : WilsonTrajectory B C) (N p : ℕ) :
    kernelAt hT N p = ((‖transferAt hT N p‖⁻¹ : ℝ) : ℂ) • transferAt hT N p :=
  rfl

/-- The public cube side as a positive integer: `l = P_p · D_N`. -/
def cubeSide (C : WilsonFamily g) (N p : ℕ) : ℕ+ := C.period p * C.denominator N

theorem cubeSide_val (C : WilsonFamily g) (N p : ℕ) :
    ((cubeSide C N p : ℕ+) : ℕ) = SeedPublic.side C N p := by
  simp [cubeSide, SeedPublic.side]

/-- The contract partition function of the public cube is `Z(n, n, n, n)`. -/
theorem partition_cubeSide (C : WilsonFamily g) (N p : ℕ) (β : ℝ) :
    partition g C.haar β (cube (cubeSide C N p)) =
      R5.ZqG (toUGroup g) β ![SeedPublic.side C N p, SeedPublic.side C N p,
        SeedPublic.side C N p, SeedPublic.side C N p] := by
  rw [partition_eq_Zq, sides_cube, cubeSide_val]

/-- **Operator-level spectral package at `(N, p)`** (items 1–7 of Phase 2.1). With
`T = transferAt hT N p`, `K = kernelAt hT N p = ‖T‖⁻¹ • T`, `n = side C N p`,
`Z = partition g C.haar (C.beta N p) (cube (cubeSide C N p))`, `r = e^{-a_N · gapTarget ℓ}`. -/
def KernelPackage (hT : WilsonTrajectory B C) (ℓ : ℝ) (N p : ℕ) : Prop :=
  (transferAt hT N p).IsPositive ∧ IsCompactOperator (transferAt hT N p) ∧
    0 < ‖transferAt hT N p‖ ∧
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g (SeedPublic.side C N p))) (μ : ι → ℝ)
      (j0 : ι),
      -- `b` is an eigenbasis of the actual operator `T`, top eigenvalue `μ j0 = ‖T‖`
      (∀ i, transferAt hT N p (b i) = (μ i : ℂ) • b i) ∧ (∀ i, 0 ≤ μ i ∧ μ i ≤ μ j0) ∧
      μ j0 = ‖transferAt hT N p‖ ∧
      -- `Ω = b j0`: normalized, fixed by `K`, simple
      ‖b j0‖ = 1 ∧ kernelAt hT N p (b j0) = b j0 ∧
      (∀ v, kernelAt hT N p v = v → v = inner ℂ (b j0) v • b j0) ∧
      -- `Ω⊥` is invariant, and `K` contracts it by `r`
      (∀ v, inner ℂ (b j0) v = 0 → inner ℂ (b j0) (kernelAt hT N p v) = 0) ∧
      (∀ v, inner ℂ (b j0) v = 0 →
        ‖kernelAt hT N p v‖ ≤ Real.exp (-(C.mesh N * gapTarget ℓ)) * ‖v‖) ∧
      ‖(kernelAt hT N p).comp (ℂ ∙ b j0)ᗮ.subtypeL‖ ≤ Real.exp (-(C.mesh N * gapTarget ℓ)) ∧
      -- trace identities of `Tⁿ` and `Kⁿ` in the same basis `b`
      HasSum (fun i => inner ℂ (b i) ((transferAt hT N p ^ SeedPublic.side C N p) (b i)))
        ((partition g C.haar (C.beta N p) (cube (cubeSide C N p)) : ℝ) : ℂ) ∧
      HasSum (fun i => inner ℂ (b i) ((kernelAt hT N p ^ SeedPublic.side C N p) (b i)))
        ((partition g C.haar (C.beta N p) (cube (cubeSide C N p)) /
          ‖transferAt hT N p‖ ^ SeedPublic.side C N p : ℝ) : ℂ) ∧
      -- normalized thermal trace: `0 ≤ Tr(Kⁿ) − 1 ≤ e^{-gapTarget ℓ · P_p}/39`
      0 ≤ partition g C.haar (C.beta N p) (cube (cubeSide C N p)) /
          ‖transferAt hT N p‖ ^ SeedPublic.side C N p - 1 ∧
      partition g C.haar (C.beta N p) (cube (cubeSide C N p)) /
          ‖transferAt hT N p‖ ^ SeedPublic.side C N p - 1 ≤
        (1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val))

/-- **Phase 2.1 main theorem.** Under the contract seed `RectangularSeedAt C ℓ`, along the
contract's ordered eventual quantifiers (`∀ᶠ p`, then `2ℓ ≤ P_p`, then `∀ᶠ N`), the actual
normalized Wilson transfer operator `K_{N,p}` satisfies the operator-level package
`KernelPackage`. -/
theorem transferKernel_of_seed (hT : WilsonTrajectory B C) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : RectangularSeedAt C ℓ) :
    ∀ᶠ p in atTop, 2 * ℓ ≤ (C.period p).val → ∀ᶠ N in atTop, KernelPackage hT ℓ N p := by
  classical
  set S := seedDataOf C hℓ h with hS
  have hev := Filter.eventually_atTop.1 (h.choose_spec.2.2)
  filter_upwards [Filter.eventually_ge_atTop hev.choose] with p hp hper
  have hpS : p ∈ S.Pi := hp
  have hper' : 2 * S.ell ≤ (C.period p).val := hper
  filter_upwards [Filter.eventually_ge_atTop (S.N0 p)] with N hN
  obtain ⟨hb2, ⟨h0, h1, h2, h3⟩, hmesh⟩ := S.seed p hpS N hN
  set b₀ := S.b0 N p
  set n := SeedPublic.side C N p with hn_def
  have hβ := (SeedPublic.beta_pos hT N p).le
  have hn : 2 * b₀ ≤ n := SeedPublic.two_mul_le_side C hper' hmesh
  have hδ : S.δ = 8 / 1000 := seedDataOf_δ C hℓ h
  have hell : S.ell = ℓ := seedDataOf_ell C hℓ h
  -- the eigenbasis of the actual operator
  obtain ⟨ι, b, μ, j0, hb, hμ0, hmax, hj0, hpos, htr⟩ := wilson_eigenbasis (g := g) n hβ
  have key : ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (R5.ZqG (toUGroup g) (C.beta N p) ![t, n, n, n]) :=
    fun t ht => (htr t ht).2
  obtain ⟨hrat, hsumm, k, -, hkn, -, hX⟩ := wilson_eigen_seed (g := g) hβ hb2 hn S.δ_pos S.δ_le
    h0 h1 h2 h3 μ j0 hμ0 hmax hpos key
  -- lattice units (as in `SeedPublic.lattice_gap`)
  have h78 : 0 < 78 * S.δ := by linarith [S.δ_pos]
  have h78' : 78 * S.δ < 1 := by linarith [S.δ_le]
  set m := -Real.log (78 * S.δ) with hm
  have hm0 : 0 ≤ m := by rw [hm, neg_nonneg]; exact (Real.log_neg h78 h78').le
  have hbpos : (0 : ℝ) < b₀ := by exact_mod_cast (show 0 < b₀ by omega)
  have hkey : C.mesh N / S.ell ≤ 1 / b₀ := by
    rw [div_le_div_iff₀ S.ell_pos hbpos]; linarith
  have hgap : gapTarget ℓ = m / S.ell := by
    rw [hm, hδ, hell, gapTarget]
  set r := Real.exp (-(C.mesh N * gapTarget ℓ)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hratio : ∀ j, j ≠ j0 → μ j / μ j0 ≤ r := by
    intro j hj
    have hpow := hrat j hj
    have hle : μ j / μ j0 ≤ Real.exp (-m / b₀) := by
      by_contra hlt
      push Not at hlt
      have : Real.exp (-m / b₀) ^ b₀ < (μ j / μ j0) ^ b₀ :=
        pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by omega)
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hbpos.ne', hm, neg_neg,
        Real.exp_log h78] at this
      linarith
    refine hle.trans (Real.exp_le_exp.2 ?_)
    rw [hgap]
    have : C.mesh N * (m / S.ell) ≤ m / b₀ := by
      have := mul_le_mul_of_nonneg_left hkey hm0
      calc C.mesh N * (m / S.ell) = m * (C.mesh N / S.ell) := by ring
        _ ≤ m * (1 / b₀) := this
        _ = m / b₀ := by ring
    linarith [show -m / (b₀ : ℝ) = -(m / b₀) by ring]
  have hr1 : r < 1 := by
    -- the ratio bound `(μⱼ/μ_{j0})^{b₀} ≤ 78δ < 1` is what is used for simplicity;
    -- here `r < 1` follows from `a_N · gapTarget ℓ > 0`.
    rw [hr, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]
    have hmesh_pos : 0 < C.mesh N := by
      unfold WilsonFamily.mesh
      have : (0 : ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
      positivity
    have hgt : 0 < gapTarget ℓ := by
      rw [hgap]
      have : 0 < m := by rw [hm, neg_pos]; exact Real.log_neg h78 h78'
      exact div_pos this S.ell_pos
    exact mul_pos hmesh_pos hgt
  have hTs : (transferAt hT N p).IsSymmetric := R5.transferOp_isSymmetric _
  have hnT : ‖transferAt hT N p‖ = μ j0 := hj0.symm
  have hK : kernelAt hT N p = normalize (transferAt hT N p) (μ j0) := by
    rw [kernelAt, normalizedTransfer, ← hnT]; rfl
  -- traces
  have hZ : partition g C.haar (C.beta N p) (cube (cubeSide C N p)) =
      R5.ZqG (toUGroup g) (C.beta N p) ![n, n, n, n] := partition_cubeSide C N p _
  have hn2 : 2 ≤ n := by omega
  have hXbound : RPrime.X (R5.exRatio μ j0) n ≤
      (1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val)) := by
    have h := hX n hkn
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
    have hE := SeedPublic.mesh_mul_side C N p
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have : (m / S.ell) * (C.period p).val ≤ m * n / b₀ := by
      rw [← hE]
      have := mul_le_mul_of_nonneg_left hkey (mul_nonneg hm0 hn0)
      calc m / S.ell * (C.mesh N * n) = m * n * (C.mesh N / S.ell) := by ring
        _ ≤ m * n * (1 / b₀) := this
        _ = m * n / b₀ := by ring
    have e : -(-Real.log (78 * S.δ)) * (n : ℝ) / b₀ = -(m * n / b₀) := by rw [hm]; ring
    rw [e, hgap]
    linarith
  have hX0 : 0 ≤ RPrime.X (R5.exRatio μ j0) n := by
    unfold RPrime.X
    refine tsum_nonneg fun j => pow_nonneg ?_ _
    unfold R5.exRatio; split_ifs
    · exact le_rfl
    · exact div_nonneg (hμ0 j) hpos.le
  have hratsum : HasSum (fun i => (μ i / μ j0) ^ n) (1 + RPrime.X (R5.exRatio μ j0) n) :=
    hasSum_ratio_pow hpos (by omega) (hsumm n hn2)
  have hdiv : HasSum (fun i => (μ i / μ j0) ^ n)
      (R5.ZqG (toUGroup g) (C.beta N p) ![n, n, n, n] / μ j0 ^ n) := by
    have := (key n hn2).div_const (μ j0 ^ n)
    simpa only [div_pow] using this
  have hquot : partition g C.haar (C.beta N p) (cube (cubeSide C N p)) /
      ‖transferAt hT N p‖ ^ n = 1 + RPrime.X (R5.exRatio μ j0) n := by
    rw [hZ, hnT]
    exact hdiv.unique hratsum
  refine ⟨R5.transferOp_isPositive _, R5.transferOp_isCompactOperator _, by rw [hnT]; exact hpos,
    ι, b, μ, j0, hb, fun i => ⟨hμ0 i, hmax i⟩, hj0, b.orthonormal.1 j0, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hK]; exact normalize_top b hb hpos
  · intro v hv
    rw [hK] at hv
    exact normalize_fixed_eq b hTs hb hr1 hratio hv
  · intro v hv
    rw [hK]; exact normalize_orth b hTs hb hv
  · intro v hv
    rw [hK]; exact norm_normalize_le b hTs hb hμ0 hpos hr0 hratio hv
  · rw [hK]; exact opNorm_normalize_orth_le b hTs hb hμ0 hpos hr0 hratio
  · rw [hZ]; exact (htr n hn2).1
  · rw [hquot, hK]
    exact hasSum_trace_normalize_pow b hb (μ j0) n hratsum
  · rw [hquot]; linarith
  · rw [hquot]; linarith

end TransferKernel

end MassGapBridge
