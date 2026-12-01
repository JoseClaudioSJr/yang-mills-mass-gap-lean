import YangMillsMassGap.G5C2_Orth

/-!
# G5-C3 (part 1): the transfer operator split along its ground state

Let `e` be a unit eigenvector of the transfer operator `T` for `λ₀ = ‖T‖` (G5-C2 part 5) and
`λ₁ = ‖T'‖` the norm of the deflated operator `T' = T − λ₀ ⟪e, ·⟫ e` (`deflate`), so that
`λ₁ < λ₀` when `e` is the positive ground state (`deflate_norm_lt`). With
`f^⊥ = f − ⟪e, f⟫ e` (`perp`):

* `pow_perp_bound`: `T^m f^⊥ ⊥ e` and `‖T^m f^⊥‖ ≤ λ₁^m ‖f‖`;
* `pow_apply_decomp`: `T^m f = (⟪e, f⟫ λ₀^m) e + T^m f^⊥`;
* `re_inner_pow_nonneg`: `Re ⟪g, T^m g⟫ ≥ 0` for every `m` (powers of a positive operator);
* `re_inner_pow_bounds`: `λ₀^m |⟪e, f⟫|² ≤ Re ⟪f, T^m f⟫ ≤ λ₀^m |⟪e, f⟫|² + λ₁^m ‖f‖²`;
* `inner_pow_mul_pow_sub_le`: for a bounded operator `M` with `‖M x‖ ≤ C ‖x‖`,
  `‖⟪T^p f, M T^q f⟫ − λ₀^{p+q} |⟪e, f⟫|² ⟪e, M e⟫‖
    ≤ C (λ₀^p |⟪e, f⟫| λ₁^q ‖f‖ + λ₀^q |⟪e, f⟫| λ₁^p ‖f‖ + λ₁^{p+q} ‖f‖²)`.

These are the operator inequalities behind the decay of correlations in finite volume
(`G5C3_TwoPoint.lean`). Nothing here is uniform in the lattice size: `λ₀`, `λ₁` and `e` depend on
`L` and `β`.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
  YangMillsMassGap.G5C2
open scoped ComplexConjugate

noncomputable section

namespace YangMillsMassGap.G5C3

variable {L : ℕ} [NeZero L]

/-! ## Orthogonal complement of the ground state -/

/-- `f^⊥ = f − ⟪e, f⟫ e`. -/
def perp (e f : SliceHilbert L) : SliceHilbert L := f - inner ℂ e f • e

theorem inner_perp {e : SliceHilbert L} (he1 : ‖e‖ = 1) (f : SliceHilbert L) :
    inner ℂ e (perp e f) = 0 := by
  rw [perp, inner_sub_right, inner_smul_right, inner_self_one he1, mul_one, sub_self]

theorem inner_perp_left {e : SliceHilbert L} (he1 : ‖e‖ = 1) (f : SliceHilbert L) :
    inner ℂ (perp e f) e = 0 := by
  rw [← inner_conj_symm, inner_perp he1, map_zero]

theorem self_eq_add_perp (e f : SliceHilbert L) : f = inner ℂ e f • e + perp e f := by
  unfold perp
  abel

theorem norm_perp_le {e : SliceHilbert L} (he1 : ‖e‖ = 1) (f : SliceHilbert L) :
    ‖perp e f‖ ≤ ‖f‖ := by
  have h0 : inner ℂ (inner ℂ e f • e) (perp e f) = 0 := by
    rw [inner_smul_left, inner_perp he1, mul_zero]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [← self_eq_add_perp] at hp
  refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg f)).2 ?_
  rw [hp]
  exact le_add_of_nonneg_left (mul_self_nonneg _)


/-- `(A * B) x = A (B x)`. -/
theorem clm_mul_apply (A B : SliceHilbert L →L[ℂ] SliceHilbert L) (x : SliceHilbert L) :
    (A * B) x = A (B x) := rfl

/-! ## An abstract estimate -/

/-- `⟪a e + u, M (b e + w)⟫ = ā b ⟪e, M e⟫ + O(‖u‖, ‖w‖)` for a unit vector `e`. -/
theorem norm_inner_two_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M : E →L[ℂ] E) {C : ℝ} (hC : 0 ≤ C) (hM : ∀ x, ‖M x‖ ≤ C * ‖x‖) {e : E} (he1 : ‖e‖ = 1)
    (a b : ℂ) (u w : E) {U W : ℝ} (hu : ‖u‖ ≤ U) (hw : ‖w‖ ≤ W) :
    ‖inner ℂ (a • e + u) (M (b • e + w)) - conj a * b * inner ℂ e (M e)‖ ≤
      C * (‖a‖ * W + ‖b‖ * U + U * W) := by
  have hU : 0 ≤ U := (norm_nonneg u).trans hu
  have hW : 0 ≤ W := (norm_nonneg w).trans hw
  have hid : inner ℂ (a • e + u) (M (b • e + w)) - conj a * b * inner ℂ e (M e) =
      conj a * inner ℂ e (M w) + b * inner ℂ u (M e) + inner ℂ u (M w) := by
    rw [map_add, map_smul]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    ring
  rw [hid]
  have hMe : ‖M e‖ ≤ C := by
    have h := hM e
    rwa [he1, mul_one] at h
  have hMw : ‖M w‖ ≤ C * W := (hM w).trans (mul_le_mul_of_nonneg_left hw hC)
  have t1 : ‖conj a * inner ℂ e (M w)‖ ≤ ‖a‖ * (C * W) := by
    rw [norm_mul, RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖inner ℂ e (M w)‖ ≤ ‖e‖ * ‖M w‖ := norm_inner_le_norm _ _
      _ = ‖M w‖ := by rw [he1, one_mul]
      _ ≤ C * W := hMw
  have t2 : ‖b * inner ℂ u (M e)‖ ≤ ‖b‖ * (U * C) := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖inner ℂ u (M e)‖ ≤ ‖u‖ * ‖M e‖ := norm_inner_le_norm _ _
      _ ≤ U * C := mul_le_mul hu hMe (norm_nonneg _) hU
  have t3 : ‖inner ℂ u (M w)‖ ≤ U * (C * W) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hu hMw (norm_nonneg _) hU)
  calc ‖conj a * inner ℂ e (M w) + b * inner ℂ u (M e) + inner ℂ u (M w)‖
      ≤ ‖conj a * inner ℂ e (M w)‖ + ‖b * inner ℂ u (M e)‖ + ‖inner ℂ u (M w)‖ :=
        norm_add₃_le
    _ ≤ ‖a‖ * (C * W) + ‖b‖ * (U * C) + U * (C * W) := add_le_add (add_le_add t1 t2) t3
    _ = C * (‖a‖ * W + ‖b‖ * U + U * W) := by ring

/-! ## `T` on `e` and on `e^⊥` -/

theorem inner_transferOp_eq_zero {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L}
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) {f : SliceHilbert L}
    (hf : inner ℂ e f = 0) : inner ℂ e (transferOp hβ f) = 0 := by
  have hs : inner ℂ (transferOp hβ e) f = inner ℂ e (transferOp hβ f) :=
    transferOp_isSymmetric hβ e f
  rw [← hs, he, inner_smul_left, hf, mul_zero]

theorem deflate_apply_of_orth {β : ℝ} (hβ : 0 ≤ β) {e f : SliceHilbert L}
    (hf : inner ℂ e f = 0) : deflate hβ e f = transferOp hβ f := by
  rw [deflate_apply, hf, mul_zero, zero_smul, sub_zero]

theorem pow_apply_succ {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (f : SliceHilbert L) :
    ((transferOp hβ) ^ (m + 1)) f = transferOp hβ (((transferOp hβ) ^ m) f) := by
  rw [pow_succ', clm_mul_apply]

theorem pow_apply_succ' {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (f : SliceHilbert L) :
    ((transferOp hβ) ^ (m + 1)) f = ((transferOp hβ) ^ m) (transferOp hβ f) := by
  rw [pow_succ, clm_mul_apply]

/-- **On `e^⊥`, `T^m` stays in `e^⊥` and contracts by `λ₁^m`.** -/
theorem pow_orth_bound {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L}
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) {f : SliceHilbert L}
    (hf : inner ℂ e f = 0) :
    ∀ m : ℕ, inner ℂ e (((transferOp hβ) ^ m) f) = 0 ∧
      ‖((transferOp hβ) ^ m) f‖ ≤ ‖deflate hβ e‖ ^ m * ‖f‖
  | 0 => by simp [hf]
  | m + 1 => by
    obtain ⟨h1, h2⟩ := pow_orth_bound hβ he hf m
    rw [pow_apply_succ hβ m f]
    refine ⟨inner_transferOp_eq_zero hβ he h1, ?_⟩
    rw [← deflate_apply_of_orth hβ h1]
    calc ‖deflate hβ e (((transferOp hβ) ^ m) f)‖
        ≤ ‖deflate hβ e‖ * ‖((transferOp hβ) ^ m) f‖ := (deflate hβ e).le_opNorm _
      _ ≤ ‖deflate hβ e‖ * (‖deflate hβ e‖ ^ m * ‖f‖) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖deflate hβ e‖ ^ (m + 1) * ‖f‖ := by ring

theorem pow_perp_bound {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) (f : SliceHilbert L) (m : ℕ) :
    inner ℂ e (((transferOp hβ) ^ m) (perp e f)) = 0 ∧
      ‖((transferOp hβ) ^ m) (perp e f)‖ ≤ ‖deflate hβ e‖ ^ m * ‖f‖ := by
  obtain ⟨h1, h2⟩ := pow_orth_bound hβ he (inner_perp he1 f) m
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (norm_perp_le he1 f)
    (pow_nonneg (norm_nonneg _) m))⟩

theorem pow_apply_e {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L}
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) :
    ∀ m : ℕ, ((transferOp hβ) ^ m) e = ((‖transferOp (L := L) hβ‖ : ℂ) ^ m) • e
  | 0 => by simp
  | m + 1 => by
    rw [pow_apply_succ hβ m e, pow_apply_e hβ he m, map_smul, he, smul_smul, pow_succ]

/-- **`T^m f = (⟪e, f⟫ λ₀^m) e + T^m f^⊥`.** -/
theorem pow_apply_decomp {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L}
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) (f : SliceHilbert L) (m : ℕ) :
    ((transferOp hβ) ^ m) f =
      (inner ℂ e f * (‖transferOp (L := L) hβ‖ : ℂ) ^ m) • e +
        ((transferOp hβ) ^ m) (perp e f) := by
  conv_lhs => rw [self_eq_add_perp e f]
  rw [map_add, map_smul, pow_apply_e hβ he, smul_smul]

/-! ## Positivity of the powers of `T` -/

theorem inner_pow_symm {β : ℝ} (hβ : 0 ≤ β) : ∀ (k : ℕ) (x y : SliceHilbert L),
    inner ℂ (((transferOp hβ) ^ k) x) y = inner ℂ x (((transferOp hβ) ^ k) y)
  | 0, x, y => by simp
  | k + 1, x, y => by
    have hs : inner ℂ (transferOp hβ x) (((transferOp hβ) ^ k) y) =
        inner ℂ x (transferOp hβ (((transferOp hβ) ^ k) y)) :=
      transferOp_isSymmetric hβ _ _
    calc inner ℂ (((transferOp hβ) ^ (k + 1)) x) y
        = inner ℂ (((transferOp hβ) ^ k) (transferOp hβ x)) y := by rw [pow_apply_succ' hβ k x]
      _ = inner ℂ (transferOp hβ x) (((transferOp hβ) ^ k) y) := inner_pow_symm hβ k _ _
      _ = inner ℂ x (transferOp hβ (((transferOp hβ) ^ k) y)) := hs
      _ = inner ℂ x (((transferOp hβ) ^ (k + 1)) y) := by rw [pow_apply_succ hβ k y]

/-- **`Re ⟪g, T^m g⟫ ≥ 0`**: every power of `T` is a positive operator. -/
theorem re_inner_pow_nonneg {β : ℝ} (hβ : 0 ≤ β) (g : SliceHilbert L) (m : ℕ) :
    0 ≤ RCLike.re (inner ℂ g (((transferOp hβ) ^ m) g)) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [two_mul, pow_add, clm_mul_apply, ← inner_pow_symm hβ k g]
    exact inner_self_nonneg
  · have h : ((transferOp hβ) ^ (2 * k + 1)) g =
        ((transferOp hβ) ^ k) (transferOp hβ (((transferOp hβ) ^ k) g)) := by
      rw [show 2 * k + 1 = k + (k + 1) by ring, pow_add, clm_mul_apply,
        pow_apply_succ hβ k g]
    rw [h, ← inner_pow_symm hβ k g, ← inner_conj_symm, RCLike.conj_re]
    exact re_inner_transferOp_nonneg hβ _

/-! ## The diagonal matrix element `⟪f, T^m f⟫` -/

theorem conj_ofReal_pow (r : ℝ) (m : ℕ) : conj ((r : ℂ) ^ m) = (r : ℂ) ^ m := by
  rw [map_pow, Complex.conj_ofReal]

theorem re_conj_mul_self (c : ℂ) : RCLike.re (conj c * c) = ‖c‖ ^ 2 := by
  rw [RCLike.re_to_complex, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem re_conj_mul_self_mul_pow (c : ℂ) (r : ℝ) (m : ℕ) :
    RCLike.re (conj c * c * (r : ℂ) ^ m) = r ^ m * ‖c‖ ^ 2 := by
  rw [← Complex.ofReal_pow, RCLike.re_to_complex, Complex.re_mul_ofReal, ← RCLike.re_to_complex,
    re_conj_mul_self]
  ring

theorem inner_pow_self {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) (f : SliceHilbert L) (m : ℕ) :
    inner ℂ f (((transferOp hβ) ^ m) f) =
      conj (inner ℂ e f) * inner ℂ e f * (‖transferOp (L := L) hβ‖ : ℂ) ^ m +
        inner ℂ (perp e f) (((transferOp hβ) ^ m) (perp e f)) := by
  have h1 := (pow_perp_bound hβ he1 he f m).1
  have h2 := inner_perp_left he1 f
  have hf : inner ℂ f (((transferOp hβ) ^ m) f) =
      inner ℂ (inner ℂ e f • e + perp e f)
        ((inner ℂ e f * (‖transferOp (L := L) hβ‖ : ℂ) ^ m) • e +
          ((transferOp hβ) ^ m) (perp e f)) := by
    rw [← pow_apply_decomp hβ he f m, ← self_eq_add_perp e f]
  rw [hf]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h1, h2,
    inner_self_one he1]
  ring

/-- **`λ₀^m |⟪e, f⟫|² ≤ Re ⟪f, T^m f⟫ ≤ λ₀^m |⟪e, f⟫|² + λ₁^m ‖f‖²`.** -/
theorem re_inner_pow_bounds {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e) (f : SliceHilbert L) (m : ℕ) :
    ‖transferOp (L := L) hβ‖ ^ m * ‖inner ℂ e f‖ ^ 2 ≤
        RCLike.re (inner ℂ f (((transferOp hβ) ^ m) f)) ∧
      RCLike.re (inner ℂ f (((transferOp hβ) ^ m) f)) ≤
        ‖transferOp (L := L) hβ‖ ^ m * ‖inner ℂ e f‖ ^ 2 + ‖deflate hβ e‖ ^ m * ‖f‖ ^ 2 := by
  have hre : RCLike.re (inner ℂ f (((transferOp hβ) ^ m) f)) =
      ‖transferOp (L := L) hβ‖ ^ m * ‖inner ℂ e f‖ ^ 2 +
        RCLike.re (inner ℂ (perp e f) (((transferOp hβ) ^ m) (perp e f))) := by
    rw [inner_pow_self hβ he1 he f m, map_add, re_conj_mul_self_mul_pow]
  have hpos := re_inner_pow_nonneg hβ (perp e f) m
  have hup : RCLike.re (inner ℂ (perp e f) (((transferOp hβ) ^ m) (perp e f))) ≤
      ‖deflate hβ e‖ ^ m * ‖f‖ ^ 2 := by
    have hb := (pow_perp_bound hβ he1 he f m).2
    calc RCLike.re (inner ℂ (perp e f) (((transferOp hβ) ^ m) (perp e f)))
        ≤ ‖inner ℂ (perp e f) (((transferOp hβ) ^ m) (perp e f))‖ := RCLike.re_le_norm _
      _ ≤ ‖perp e f‖ * ‖((transferOp hβ) ^ m) (perp e f)‖ := norm_inner_le_norm _ _
      _ ≤ ‖f‖ * (‖deflate hβ e‖ ^ m * ‖f‖) :=
          mul_le_mul (norm_perp_le he1 f) hb (norm_nonneg _) (norm_nonneg _)
      _ = ‖deflate hβ e‖ ^ m * ‖f‖ ^ 2 := by ring
  constructor <;> linarith

/-! ## Two powers around a bounded operator -/

/-- **`⟪T^p f, M T^q f⟫ = λ₀^{p+q} |⟪e, f⟫|² ⟪e, M e⟫ + O(λ₁)`.** -/
theorem inner_pow_mul_pow_sub_le {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e)
    (M : SliceHilbert L →L[ℂ] SliceHilbert L) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ x, ‖M x‖ ≤ C * ‖x‖) (f : SliceHilbert L) (p q : ℕ) :
    ‖inner ℂ (((transferOp hβ) ^ p) f) (M (((transferOp hβ) ^ q) f)) -
        conj (inner ℂ e f) * inner ℂ e f * (‖transferOp (L := L) hβ‖ : ℂ) ^ (p + q) *
          inner ℂ e (M e)‖ ≤
      C * (‖transferOp (L := L) hβ‖ ^ p * ‖inner ℂ e f‖ * ‖deflate hβ e‖ ^ q * ‖f‖ +
        ‖transferOp (L := L) hβ‖ ^ q * ‖inner ℂ e f‖ * ‖deflate hβ e‖ ^ p * ‖f‖ +
          ‖deflate hβ e‖ ^ (p + q) * ‖f‖ ^ 2) := by
  have hlam0 : 0 ≤ ‖transferOp (L := L) hβ‖ := norm_nonneg _
  have key := norm_inner_two_sub_le M hC hM he1
    (inner ℂ e f * (‖transferOp (L := L) hβ‖ : ℂ) ^ p)
    (inner ℂ e f * (‖transferOp (L := L) hβ‖ : ℂ) ^ q)
    (((transferOp hβ) ^ p) (perp e f)) (((transferOp hβ) ^ q) (perp e f))
    (pow_perp_bound hβ he1 he f p).2 (pow_perp_bound hβ he1 he f q).2
  have hab : conj (inner ℂ e f * (‖transferOp (L := L) hβ‖ : ℂ) ^ p) *
      (inner ℂ e f * (‖transferOp (L := L) hβ‖ : ℂ) ^ q) =
        conj (inner ℂ e f) * inner ℂ e f * (‖transferOp (L := L) hβ‖ : ℂ) ^ (p + q) := by
    rw [map_mul, conj_ofReal_pow, pow_add]
    ring
  have hn : ∀ k : ℕ, ‖inner ℂ e f * (‖transferOp (L := L) hβ‖ : ℂ) ^ k‖ =
      ‖inner ℂ e f‖ * ‖transferOp (L := L) hβ‖ ^ k := fun k => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlam0]
  rw [hab, hn p, hn q, ← pow_apply_decomp hβ he f p, ← pow_apply_decomp hβ he f q] at key
  refine key.trans (le_of_eq ?_)
  rw [pow_add]
  ring

end YangMillsMassGap.G5C3
