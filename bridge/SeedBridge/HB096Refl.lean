import HB096CS

/-! # HB-096r (A): independent reflection `F'_L = conj ∘ F_L ∘ Θ` and `Σ ‖T bᵢ‖² < ∞` -/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5

noncomputable section

namespace MassGapBridge.Slab

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}
local notation "transferOp" => YangMillsMassGap.R5.transferOpG G
local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

omit [∀ k, NeZero (S k)] in
/-- `Θ` is an involution on slab variables. -/
theorem thetaObs_thetaObs {m : ℕ} (x : SlabObs G S m) : thetaObs (thetaObs x) = x := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => funext fun y => ?_)
  · simp [thetaObs]
  · simp [thetaObs, thetaW]

/-- The reflected observable `(ΘF)(x) = conj F(Θx)`. -/
def reflC {m : ℕ} (F : SlabObs G S m → ℂ) : SlabObs G S m → ℂ :=
  (starRingEnd ℂ ∘ F) ∘ thetaObs

omit [∀ k, NeZero (S k)] in
theorem reflC_reflC {m : ℕ} (F : SlabObs G S m → ℂ) : reflC (reflC F) = F := by
  funext x
  simp [reflC, thetaObs_thetaObs]

omit [∀ k, NeZero (S k)] in
theorem measurable_reflC {m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F) :
    Measurable (reflC F) :=
  (Complex.continuous_conj.measurable.comp hF).comp (measurable_thetaObs m)

/-- **`A_F = (A_{ΘF})†`.** The left observable is the adjoint of its own reflection; no relation
with the right observable is required. -/
theorem slabOpC_eq_adjoint_reflC {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℂ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    slabOpC hβ hF hC =
      ContinuousLinearMap.adjoint (slabOpC hβ (measurable_reflC hF) (norm_reflect_le hC)) := by
  rw [← slabOpC_reflect hβ (measurable_reflC hF) (norm_reflect_le hC)]
  exact slabOpC_congr hβ (reflC_reflC F).symm _ _ _ _

theorem transfer_symm {β : ℝ} (hβ : 0 ≤ β) (x y : SliceHilbert S) :
    inner ℂ ((transferOp hβ) x) y = inner ℂ x ((transferOp hβ) y) :=
  transferOp_isSymmetric hβ x y

/-- **`Σᵢ ‖T bᵢ‖² < ∞`** (`T` is Hilbert–Schmidt), from the trace identity with `F = 1`. -/
theorem summable_norm_sq_transfer {β : ℝ} (hβ : 0 ≤ β) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    Summable fun i => ‖(transferOp hβ) (b i)‖ ^ 2 := by
  have h := hasSum_trace_torus_slabC hβ (m := 0) (r := 0)
    (measurable_const : Measurable fun _ : SlabObs G S 0 => (1 : ℂ)) (C := 1) (fun _ => by simp) b
  rw [slabOpC_one hβ 0] at h
  have e : ∀ i, inner ℂ (b i) (((transferOp hβ) ^ (0 + 1)) (((transferOp hβ) ^ (0 + 1)) (b i))) =
      ((‖(transferOp hβ) (b i)‖ ^ 2 : ℝ) : ℂ) := fun i => by
    simp only [zero_add, pow_one]
    rw [← transfer_symm hβ, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  simp only [e] at h
  exact Complex.summable_ofReal.mp h.summable

end MassGapBridge.Slab
