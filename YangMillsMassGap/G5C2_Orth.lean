import YangMillsMassGap.G5C2_HS

/-!
# G5-C2 (non-vacuity): the slice Hilbert space has two orthogonal nonzero vectors

Audit point (external review of the G5-C2 dossier): in a one-dimensional Hilbert space the gap
bound `∀ f, ⟪e, f⟫ = 0 → Re ⟪T f, f⟫ ≤ λ₁ ‖f‖²` of `transferOp_spectral_gap` would hold vacuously.
This file rules that out at the level of types:

* `slice_exists_two_orthogonal`: the constant `1` and `φ(V) = Re tr V_{e₀}` (one fixed spatial
  link `e₀`) are nonzero and orthogonal in `L²(sHaar; ℂ)`. Orthogonality: `∫ Re tr u du = 0` on
  SU(2), because `u ↦ −u` preserves Haar (`−1 ∈ SU(2)`); `φ ≠ 0` because `φ > 1` on the nonempty
  open set `{Re tr V_{e₀} > 1}`, which has positive Haar measure;
* `exists_orth_ne_zero`: for every `e` there is `f ≠ 0` with `⟪e, f⟫ = 0`;
* `transferOp_spectral_gap_nonvacuous`: the gap statement together with a nonzero `f ⊥ e`.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C

noncomputable section

namespace YangMillsMassGap.G5C2

/-- `−1 ∈ SU(2)`. -/
def negOneSU2 : SU2 :=
  ⟨-1, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨by simp, ?_⟩
    rw [Matrix.det_neg, Fintype.card_fin, Matrix.det_one]
    norm_num⟩

theorem reTr_neg_mul (u : SU2) : reTr (negOneSU2 * u) = -reTr u := by
  unfold reTr
  rw [Submonoid.coe_mul]
  show (Matrix.trace ((-1 : Matrix (Fin 2) (Fin 2) ℂ) * (u : Matrix (Fin 2) (Fin 2) ℂ))).re = _
  rw [neg_one_mul, Matrix.trace_neg, Complex.neg_re]

theorem reTr_one : reTr (1 : SU2) = 2 := by
  simp [reTr]

/-- `∫ Re tr u du = 0` for the Haar measure on SU(2). -/
theorem integral_reTr_haar : ∫ u, reTr u ∂haarSU2 = 0 := by
  have hm : Measurable fun u : SU2 => negOneSU2 * u :=
    (continuous_const.mul continuous_id).measurable
  have h := integral_map (μ := haarSU2) hm.aemeasurable continuous_reTr.aestronglyMeasurable
  rw [haarSU2_map_mul_left] at h
  simp only [reTr_neg_mul, integral_neg] at h
  linarith

variable {L : ℕ} [NeZero L]

/-- A fixed spatial link. -/
def e0 : SLink L := (fun _ => 0, 0)

/-- `φ(V) = Re tr V_{e₀}`. -/
def phiC : C(SConfig L, ℝ) :=
  ⟨fun V => reTr (V e0), continuous_reTr.comp (continuous_apply _)⟩

theorem inner_toL2 (a b : C(SConfig L, ℝ)) :
    inner ℂ (toL2 a) (toL2 b) = ((∫ V, a V * b V ∂(sHaar (L := L)) : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 a, coeFn_toL2 b] with V e1 e2
  show inner ℂ ((toL2 a) V) ((toL2 b) V) = ((a V * b V : ℝ) : ℂ)
  rw [e1, e2, RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_mul]

theorem inner_one_phi : inner ℂ (toL2 (L := L) 1) (toL2 (phiC (L := L))) = 0 := by
  rw [inner_toL2]
  have h : ∫ V, (1 : C(SConfig L, ℝ)) V * phiC V ∂(sHaar (L := L)) = 0 := by
    have e : (fun V : SConfig L => (1 : C(SConfig L, ℝ)) V * phiC V) =
        fun V => reTr (V e0) := by
      funext V
      simp [phiC]
    rw [e]
    unfold sHaar
    rw [integral_comp_eval continuous_reTr.aestronglyMeasurable]
    exact integral_reTr_haar
  rw [h, Complex.ofReal_zero]

theorem toL2_one_ne_zero : toL2 (L := L) 1 ≠ 0 := by
  intro h
  have hi := inner_toL2 (L := L) 1 1
  rw [h, inner_zero_left] at hi
  simp at hi

theorem toL2_phi_ne_zero : toL2 (phiC (L := L)) ≠ 0 := by
  intro h
  have hi := inner_toL2 (L := L) phiC phiC
  rw [h, inner_zero_left] at hi
  have hφ : Continuous fun V : SConfig L => reTr (V e0) :=
    continuous_reTr.comp (continuous_apply _)
  have hpos : 0 < ∫ V, phiC V * phiC V ∂(sHaar (L := L)) := by
    have hnn : 0 ≤ fun V : SConfig L => phiC V * phiC V := fun V => mul_self_nonneg _
    have hint : Integrable (fun V : SConfig L => phiC V * phiC V) (sHaar (L := L)) := by
      refine Integrable.of_bound (hφ.mul hφ).aestronglyMeasurable 4
        (Filter.Eventually.of_forall fun V => ?_)
      have hb := re_trace_bounds (V e0)
      have h1 : -2 ≤ reTr (V e0) := hb.1
      have h2 : reTr (V e0) ≤ 2 := hb.2
      show ‖reTr (V e0) * reTr (V e0)‖ ≤ 4
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    rw [integral_pos_iff_support_of_nonneg hnn hint]
    have hS : IsOpen {V : SConfig L | 1 < reTr (V e0)} := isOpen_lt continuous_const hφ
    have hne : ({V : SConfig L | 1 < reTr (V e0)}).Nonempty :=
      ⟨fun _ => 1, by
        show 1 < reTr 1
        rw [reTr_one]
        norm_num⟩
    haveI : (sHaar (L := L)).IsOpenPosMeasure := by
      unfold sHaar
      infer_instance
    refine lt_of_lt_of_le (hS.measure_pos _ hne) (measure_mono fun V hV => ?_)
    have h1 : 1 < reTr (V e0) := hV
    show reTr (V e0) * reTr (V e0) ≠ 0
    nlinarith
  rw [← Complex.ofReal_zero] at hi
  have := Complex.ofReal_injective hi
  linarith

/-- **The slice Hilbert space has two nonzero orthogonal vectors** (so it is not
one-dimensional). -/
theorem slice_exists_two_orthogonal :
    ∃ f g : SliceHilbert L, f ≠ 0 ∧ g ≠ 0 ∧ inner ℂ f g = 0 :=
  ⟨_, _, toL2_one_ne_zero, toL2_phi_ne_zero, inner_one_phi⟩

/-- **Every vector has a nonzero orthogonal vector.** -/
theorem exists_orth_ne_zero (e : SliceHilbert L) :
    ∃ f : SliceHilbert L, f ≠ 0 ∧ inner ℂ e f = 0 := by
  by_cases h1 : inner ℂ e (toL2 (L := L) 1) = 0
  · exact ⟨_, toL2_one_ne_zero, h1⟩
  · refine ⟨inner ℂ e (toL2 (phiC (L := L))) • toL2 (L := L) 1 -
      inner ℂ e (toL2 (L := L) 1) • toL2 (phiC (L := L)), ?_, ?_⟩
    · intro h0
      have h := congrArg (fun f : SliceHilbert L => inner ℂ (toL2 (phiC (L := L))) f) h0
      simp only [inner_sub_right, inner_smul_right, inner_zero_right] at h
      have h21 : inner ℂ (toL2 (phiC (L := L))) (toL2 (L := L) 1) = 0 := by
        rw [← inner_conj_symm, inner_one_phi, map_zero]
      rw [h21, mul_zero, zero_sub, neg_eq_zero] at h
      rcases mul_eq_zero.1 h with h' | h'
      · exact h1 h'
      · exact toL2_phi_ne_zero (inner_self_eq_zero.1 h')
    · rw [inner_sub_right, inner_smul_right, inner_smul_right]
      ring

/-- **The finite-volume gap, with a nonzero test vector orthogonal to the ground state**: the
bound on `e^⊥` is not vacuous. -/
theorem transferOp_spectral_gap_nonvacuous {β : ℝ} (hβ : 0 ≤ β) :
    ∃ e : SliceHilbert L, ‖e‖ = 1 ∧
      transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e ∧
      (∀ᵐ V ∂(sHaar (L := L)), 0 < (e V).re ∧ (e V).im = 0) ∧
      (∃ f : SliceHilbert L, f ≠ 0 ∧ inner ℂ e f = 0) ∧
      ∃ lam1 : ℝ, 0 ≤ lam1 ∧ lam1 < ‖transferOp (L := L) hβ‖ ∧
        ∀ f : SliceHilbert L, inner ℂ e f = 0 →
          RCLike.re (inner ℂ (transferOp hβ f) f) ≤ lam1 * ‖f‖ ^ 2 := by
  obtain ⟨-, e, he1, he, hepos, hgap⟩ := transferOp_spectral_gap (L := L) hβ
  exact ⟨e, he1, he, hepos, exists_orth_ne_zero e, hgap⟩

end YangMillsMassGap.G5C2
