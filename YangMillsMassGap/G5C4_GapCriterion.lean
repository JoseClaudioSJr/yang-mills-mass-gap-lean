import YangMillsMassGap.G5C2_Orth
import YangMillsMassGap.ClusteringToGap

/-!
# G5-C4 (part 1): the spectral ratio of `T_L` is a decay rate of `⟨v, T_L^n v⟩`

For a fixed time slice `(ℤ/L)^3`, let `T = T_L` be the transfer operator, `e` a unit eigenvector
for `λ₀ = ‖T‖` and `λ₁ = ‖T − λ₀ ⟪e, ·⟫ e‖` (`deflate`). For `0 ≤ q`:

**Theorem** (`deflate_le_iff_inner_decay`).
`λ₁ ≤ q λ₀` **iff** for every `v ⊥ e` there is `C_v` with `Re ⟪v, Tⁿ v⟫ ≤ C_v (q λ₀)ⁿ` for all `n`.

The direction `⇐` only needs the decay on a family `D` whose closed span contains `e^⊥`
(`deflate_le_of_inner_decay`): it is `Transfer.norm_apply_le_of_inner_clustering` (no spectral
measure; `‖T v‖^(2^k) ≤ ‖v‖^(2^k−1) ‖T^(2^k) v‖`) applied to `T_L`. The constants `C_v` may depend
on `v` and on `L`; only the rate `q` matters.

**Why this is the uniform-gap criterion.** If the hypothesis holds for every `L` with the same
`q < 1`, then `λ₁(L)/λ₀(L) ≤ q` for every `L`: a spectral ratio uniform in the volume. For
`v = (M_F − ⟨F⟩) e`, `⟪v, Tⁿ v⟫ / λ₀ⁿ = ⟪e, M_F Tⁿ M_F e⟫ / λ₀ⁿ − ⟨F⟩²` is the connected
correlation of `F` at time distance `n` on the infinite time cylinder `(ℤ/L)^3 × ℤ`, so the
hypothesis is clustering on that cylinder, uniformly in `L`, for all `n` (not on a torus of fixed
time extent, where periodicity returns). Identifying it with a limit of lattice expectations and
proving it at small `β` are not done here.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
  YangMillsMassGap.G5C2
open scoped ComplexConjugate

noncomputable section

namespace YangMillsMassGap.G5C4

variable {L : ℕ} [NeZero L]

/-! ## The orthogonal complement of `e` (self-contained; `main` does not yet contain G5-C3) -/

/-- `f^⊥ = f − ⟪e, f⟫ e`. -/
def perp (e f : SliceHilbert L) : SliceHilbert L := f - inner ℂ e f • e

theorem inner_perp {e : SliceHilbert L} (he1 : ‖e‖ = 1) (f : SliceHilbert L) :
    inner ℂ e (perp e f) = 0 := by
  rw [perp, inner_sub_right, inner_smul_right, inner_self_one he1, mul_one, sub_self]

theorem norm_perp_le {e : SliceHilbert L} (he1 : ‖e‖ = 1) (f : SliceHilbert L) :
    ‖perp e f‖ ≤ ‖f‖ := by
  have h0 : inner ℂ (inner ℂ e f • e) (perp e f) = 0 := by
    rw [inner_smul_left, inner_perp he1, mul_zero]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  have hf : inner ℂ e f • e + perp e f = f := by
    unfold perp
    abel
  rw [hf] at hp
  refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg f)).2 ?_
  rw [hp]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

theorem inner_transferOp_eq_zero {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L}
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) {f : SliceHilbert L}
    (hf : inner ℂ e f = 0) : inner ℂ e (transferOp hβ f) = 0 := by
  have hs : inner ℂ (transferOp hβ e) f = inner ℂ e (transferOp hβ f) :=
    transferOp_isSymmetric hβ e f
  rw [← hs, he, inner_smul_left, hf, mul_zero]

/-- On `e^⊥`, `T^m` stays in `e^⊥` and contracts by `λ₁^m`. -/
theorem pow_orth_bound {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L}
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) {f : SliceHilbert L}
    (hf : inner ℂ e f = 0) :
    ∀ m : ℕ, inner ℂ e (((transferOp hβ) ^ m) f) = 0 ∧
      ‖((transferOp hβ) ^ m) f‖ ≤ ‖deflate hβ e‖ ^ m * ‖f‖
  | 0 => by simp [hf]
  | m + 1 => by
    obtain ⟨h1, h2⟩ := pow_orth_bound hβ he hf m
    have hT : ((transferOp hβ) ^ (m + 1)) f = transferOp hβ (((transferOp hβ) ^ m) f) := by
      rw [pow_succ']
      rfl
    rw [hT]
    refine ⟨inner_transferOp_eq_zero hβ he h1, ?_⟩
    have hd : deflate hβ e (((transferOp hβ) ^ m) f) = transferOp hβ (((transferOp hβ) ^ m) f) := by
      rw [deflate_apply, h1, mul_zero, zero_smul, sub_zero]
    rw [← hd]
    calc ‖deflate hβ e (((transferOp hβ) ^ m) f)‖
        ≤ ‖deflate hβ e‖ * ‖((transferOp hβ) ^ m) f‖ := (deflate hβ e).le_opNorm _
      _ ≤ ‖deflate hβ e‖ * (‖deflate hβ e‖ ^ m * ‖f‖) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖deflate hβ e‖ ^ (m + 1) * ‖f‖ := by ring

/-! ## The criterion -/

theorem transferOp_isSelfAdjoint {β : ℝ} (hβ : 0 ≤ β) :
    IsSelfAdjoint (transferOp (L := L) hβ) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 (transferOp_isSymmetric hβ)

/-- `T' f = T f^⊥`. -/
theorem deflate_eq_perp {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L}
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) (f : SliceHilbert L) :
    deflate hβ e f = transferOp hβ (perp e f) :=
  deflate_eq hβ he f

/-- **Decay of `⟨v, Tⁿ v⟩` at rate `q λ₀` on a total family of `e^⊥` gives `λ₁ ≤ q λ₀`.** -/
theorem deflate_le_of_inner_decay {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) {q : ℝ} (hq : 0 ≤ q)
    (D : Set (SliceHilbert L))
    (hD : ∀ w : SliceHilbert L, inner ℂ e w = 0 → w ∈ closure (Submodule.span ℂ D : Set _))
    (hdecay : ∀ v ∈ D, ∃ C : ℝ, ∀ n : ℕ,
      RCLike.re (inner ℂ v (((transferOp hβ) ^ n) v)) ≤ C * (q * ‖transferOp (L := L) hβ‖) ^ n) :
    ‖deflate hβ e‖ ≤ q * ‖transferOp (L := L) hβ‖ := by
  have hr : 0 ≤ q * ‖transferOp (L := L) hβ‖ := mul_nonneg hq (norm_nonneg _)
  have hstep := Transfer.norm_apply_le_of_inner_clustering (transferOp_isSelfAdjoint hβ) e D hD
    hr hdecay
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun f => ?_
  rw [deflate_eq_perp hβ he f]
  calc ‖transferOp hβ (perp e f)‖ ≤ q * ‖transferOp (L := L) hβ‖ * ‖perp e f‖ :=
        hstep _ (inner_perp he1 f)
    _ ≤ q * ‖transferOp (L := L) hβ‖ * ‖f‖ :=
        mul_le_mul_of_nonneg_left (norm_perp_le he1 f) hr

/-- **Conversely**, on `e^⊥`, `Re ⟪v, Tⁿ v⟫ ≤ ‖v‖² λ₁ⁿ`. -/
theorem re_inner_pow_le_of_orth {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L}
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) {v : SliceHilbert L}
    (hv : inner ℂ e v = 0) (n : ℕ) :
    RCLike.re (inner ℂ v (((transferOp hβ) ^ n) v)) ≤ ‖v‖ ^ 2 * ‖deflate hβ e‖ ^ n := by
  have hb := (pow_orth_bound hβ he hv n).2
  calc RCLike.re (inner ℂ v (((transferOp hβ) ^ n) v))
      ≤ ‖inner ℂ v (((transferOp hβ) ^ n) v)‖ := RCLike.re_le_norm _
    _ ≤ ‖v‖ * ‖((transferOp hβ) ^ n) v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖deflate hβ e‖ ^ n * ‖v‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = ‖v‖ ^ 2 * ‖deflate hβ e‖ ^ n := by ring

/-- **`λ₁ ≤ q λ₀` iff every `v ⊥ e` has `Re ⟪v, Tⁿ v⟫ ≤ C_v (q λ₀)ⁿ`.** -/
theorem deflate_le_iff_inner_decay {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) {q : ℝ} (hq : 0 ≤ q) :
    ‖deflate hβ e‖ ≤ q * ‖transferOp (L := L) hβ‖ ↔
      ∀ v : SliceHilbert L, inner ℂ e v = 0 → ∃ C : ℝ, ∀ n : ℕ,
        RCLike.re (inner ℂ v (((transferOp hβ) ^ n) v)) ≤
          C * (q * ‖transferOp (L := L) hβ‖) ^ n := by
  constructor
  · intro h v hv
    refine ⟨‖v‖ ^ 2, fun n => (re_inner_pow_le_of_orth hβ he hv n).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h n) (sq_nonneg _)
  · intro h
    refine deflate_le_of_inner_decay hβ he1 he hq {v | inner ℂ e v = 0} (fun w hw => ?_)
      (fun v hv => h v hv)
    exact subset_closure (Submodule.subset_span hw)

/-- **Uniform-in-volume form.** If for every lattice size `L`, every unit eigenvector `e` of
`λ₀(L) = ‖T_L‖` and every `v ⊥ e`, `Re ⟪v, T_Lⁿ v⟫ ≤ C (q λ₀(L))ⁿ` with a rate `q` that does not
depend on `L`, then `λ₁(L) ≤ q λ₀(L)` for every `L`. -/
theorem uniform_ratio_of_uniform_inner_decay {β : ℝ} (hβ : 0 ≤ β) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ (L : ℕ) [NeZero L] (e : SliceHilbert L), ‖e‖ = 1 →
      transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e →
      ∀ v : SliceHilbert L, inner ℂ e v = 0 → ∃ C : ℝ, ∀ n : ℕ,
        RCLike.re (inner ℂ v (((transferOp hβ) ^ n) v)) ≤
          C * (q * ‖transferOp (L := L) hβ‖) ^ n)
    (L : ℕ) [NeZero L] (e : SliceHilbert L) (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) :
    ‖deflate hβ e‖ ≤ q * ‖transferOp (L := L) hβ‖ :=
  (deflate_le_iff_inner_decay hβ he1 he hq).2 (h L e he1 he)

end YangMillsMassGap.G5C4
