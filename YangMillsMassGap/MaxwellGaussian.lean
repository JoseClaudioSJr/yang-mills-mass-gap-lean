import YangMillsMassGap.MaxwellUniformResponse
import YangMillsMassGap.GaussianConditioning

/-!
# G4-C: the Maxwell response `R` from a Gaussian conditional mean

**Gauge.** The variables are the free links `I` and the boundary links `B` of the
axial gauge: the forest links `T` are fixed to `0` (gauge fixing), and no residual
gauge mode survives on `I`: `D_I` is injective (`Cube.DI_injective`, G2-A, proved
from the definitions via `Cube.eq_zero_of_closed`, `d ≥ 2`). This file does not
prove that every configuration is gauge equivalent to one vanishing on `T`; it
works in the gauge-fixed slice.

**Regularization.** The Maxwell energy `½ ‖D_I x + D_B b‖²` does not fix `b`
(boundary gradients cost nothing), so we add `½ bᵀ P b`, `P > 0`:

  `Q = Dᵀ D + diag(0, P)`,  `D = [D_I | D_B]`.

* `Qmax_posDef`: `Q` is positive definite (`P > 0` on `b`, `D_I` injective on `x`);
* `Qmax_block11`, `Qmax_block12`: `Q_II = D_Iᵀ D_I`, `Q_IB = D_Iᵀ D_B` — **independent
  of `P`**, so the conditional law of `x` given `b` does not depend on `P`
  (the marginal law of `b` does: `P` is a regularization, not physics);
* `maxwell_condExp_links`: `𝔼[x | b] = −(D_Iᵀ D_I)⁻¹ D_Iᵀ D_B b`;
* `maxwell_condExp_field`: the plaquette field `F = D_I x + D_B b` has
  `𝔼[F | b] = R b`, the matrix `R` of G2.

`R` is not the conditional mean of the links: it is the field obtained by
replacing the free links by their conditional mean.
-/

set_option autoImplicit false

open scoped Classical
open Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace YangMillsMassGap.MaxwellGauss

open YangMillsMassGap.Cube YangMillsMassGap.GaussianCond

variable {m n : ℕ}

variable (m n) in
/-- `D = [D_I | D_B]`: all links (free ⊕ boundary) → plaquettes. -/
def Dmat : Matrix (Plaq m n) (FreeLink m n ⊕ BLink m n) ℝ := Matrix.fromCols (DI m n) (DB m n)

variable (m n) in
/-- Regularized Maxwell precision `Dᵀ D + diag(0, P)`. -/
def Qmax (P : Matrix (BLink m n) (BLink m n) ℝ) :
    Matrix (FreeLink m n ⊕ BLink m n) (FreeLink m n ⊕ BLink m n) ℝ :=
  (Dmat m n)ᵀ * Dmat m n + Matrix.fromBlocks 0 0 0 P

theorem Qmax_isHermitian {P : Matrix (BLink m n) (BLink m n) ℝ} (hP : P.IsHermitian) :
    (Qmax m n P).IsHermitian := by
  refine Matrix.IsHermitian.add ?_ ?_
  · have h := Matrix.isHermitian_conjTranspose_mul_self (Dmat m n)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · exact Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero (by simp) hP

/-- `xᵀ Q x = ‖D x‖² + x_Bᵀ P x_B`. -/
theorem quad_eq (P : Matrix (BLink m n) (BLink m n) ℝ) (x : FreeLink m n ⊕ BLink m n → ℝ) :
    x ⬝ᵥ (Qmax m n P *ᵥ x) =
      (Dmat m n *ᵥ x) ⬝ᵥ (Dmat m n *ᵥ x) + (x ∘ Sum.inr) ⬝ᵥ (P *ᵥ (x ∘ Sum.inr)) := by
  rw [Qmax, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Matrix.fromBlocks_mulVec]
  congr 1
  simp [dotProduct, Fintype.sum_sum_type]

/-- **The regularized Maxwell precision is positive definite** (`d ≥ 2`, `P > 0`). -/
theorem Qmax_posDef (hm : 1 ≤ m) {P : Matrix (BLink m n) (BLink m n) ℝ} (hP : P.PosDef) :
    (Qmax m n P).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Qmax_isHermitian hP.isHermitian) fun x hx => ?_
  rw [star_trivial, quad_eq]
  have h1 : 0 ≤ (Dmat m n *ᵥ x) ⬝ᵥ (Dmat m n *ᵥ x) :=
    Finset.sum_nonneg fun p _ => mul_self_nonneg _
  by_cases hB : x ∘ Sum.inr = 0
  · -- the boundary part vanishes, so the interior part does not
    have hI : x ∘ Sum.inl ≠ 0 := by
      intro hI
      apply hx
      funext u
      cases u with
      | inl i => exact congrFun hI i
      | inr c => exact congrFun hB c
    have hDx : Dmat m n *ᵥ x = DI m n *ᵥ (x ∘ Sum.inl) := by
      rw [Dmat, Matrix.fromCols_mulVec, hB, Matrix.mulVec_zero, add_zero]
    have hne : DI m n *ᵥ (x ∘ Sum.inl) ≠ 0 := fun h =>
      hI (DI_injective hm (h.trans (Matrix.mulVec_zero _).symm))
    have hpos : 0 < (Dmat m n *ᵥ x) ⬝ᵥ (Dmat m n *ᵥ x) := by
      refine lt_of_le_of_ne h1 fun h => hne ?_
      rw [← hDx]
      exact dotProduct_self_eq_zero.1 h.symm
    rw [hB, Matrix.mulVec_zero, dotProduct_zero, add_zero]
    exact hpos
  · have h2 := hP.dotProduct_mulVec_pos hB
    rw [star_trivial] at h2
    linarith

/-- **`Q_II = D_Iᵀ D_I`** (independent of `P`). -/
theorem Qmax_block11 (P : Matrix (BLink m n) (BLink m n) ℝ) :
    (Qmax m n P).toBlocks₁₁ = (DI m n)ᵀ * DI m n := by
  ext i j
  simp [Qmax, Dmat, Matrix.toBlocks₁₁, Matrix.mul_apply]

/-- **`Q_IB = D_Iᵀ D_B`** (independent of `P`). -/
theorem Qmax_block12 (P : Matrix (BLink m n) (BLink m n) ℝ) :
    (Qmax m n P).toBlocks₁₂ = (DI m n)ᵀ * DB m n := by
  ext i c
  simp [Qmax, Dmat, Matrix.toBlocks₁₂, Matrix.mul_apply]

theorem regMat_max (P : Matrix (BLink m n) (BLink m n) ℝ) :
    regMat (Qmax m n P) = ((DI m n)ᵀ * DI m n)⁻¹ * ((DI m n)ᵀ * DB m n) := by
  rw [regMat, Qmax_block11, Qmax_block12]

/-- **Conditional mean of the free links:** `𝔼[x | b] = −(D_Iᵀ D_I)⁻¹ D_Iᵀ D_B b`. -/
theorem maxwell_condExp_links (hm : 1 ≤ m) {P : Matrix (BLink m n) (BLink m n) ℝ}
    (hP : P.PosDef) (i : FreeLink m n) :
    (gaussPrec (Qmax m n P))[fun ω => ω (Sum.inl i) |
        MeasurableSpace.comap (fun ω (c : BLink m n) => ω (Sum.inr c)) MeasurableSpace.pi]
      =ᵐ[gaussPrec (Qmax m n P)]
      fun ω => -∑ c, (((DI m n)ᵀ * DI m n)⁻¹ * ((DI m n)ᵀ * DB m n)) i c * ω (Sum.inr c) := by
  have h := condExp_interior (Qmax_posDef hm hP) i
  rw [regMat_max] at h
  exact h

theorem R_eq_regMat (P : Matrix (BLink m n) (BLink m n) ℝ) :
    R m n = DB m n - DI m n * regMat (Qmax m n P) := by
  rw [regMat_max, R]
  simp only [Matrix.mul_assoc]

/-- `−∑_i D_I(p,i) (K b)_i + ∑_c D_B(p,c) b_c = ∑_c (D_B − D_I K)(p,c) b_c`. -/
theorem field_algebra (K : Matrix (FreeLink m n) (BLink m n) ℝ) (p : Plaq m n)
    (b : BLink m n → ℝ) :
    -∑ i, DI m n p i * ∑ c, K i c * b c + ∑ c, DB m n p c * b c =
      ∑ c, (DB m n - DI m n * K) p c * b c := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm (f := fun c i => DI m n p i * K i c * b c)]
  have : ∀ i c, DI m n p i * (K i c * b c) = DI m n p i * K i c * b c := fun i c => by ring
  simp only [this]
  ring

/-- **G4-C: the conditional mean of the plaquette field is `R b`.** For
`F_p = ∑_i D_I(p,i) x_i + ∑_c D_B(p,c) b_c`, `𝔼[F_p | σ(b)] = (R b)_p` a.e., where
`R = D_B − D_I (D_Iᵀ D_I)⁻¹ D_Iᵀ D_B` is the response matrix of G2 (independent of `P`). -/
theorem maxwell_condExp_field (hm : 1 ≤ m) {P : Matrix (BLink m n) (BLink m n) ℝ}
    (hP : P.PosDef) (p : Plaq m n) :
    (gaussPrec (Qmax m n P))[fun ω =>
        ∑ i, DI m n p i * ω (Sum.inl i) + ∑ c, DB m n p c * ω (Sum.inr c) |
        MeasurableSpace.comap (fun ω (c : BLink m n) => ω (Sum.inr c)) MeasurableSpace.pi]
      =ᵐ[gaussPrec (Qmax m n P)] fun ω => ∑ c, R m n p c * ω (Sum.inr c) := by
  have hlin := condExp_interior_lin (Qmax_posDef hm hP) (fun i => DI m n p i)
  have hcoord : ∀ j, Integrable (fun ω : EuclideanSpace ℝ (FreeLink m n ⊕ BLink m n) => ω j)
      (gaussPrec (Qmax m n P)) := fun j => by
    have h := (innerSL ℝ (e j)).integrable_comp
      (IsGaussian.integrable_id (μ := gaussPrec (Qmax m n P)))
    simpa only [id, he] using h
  have hIint : Integrable (fun ω : EuclideanSpace ℝ (FreeLink m n ⊕ BLink m n) =>
      ∑ i, DI m n p i * ω (Sum.inl i)) (gaussPrec (Qmax m n P)) :=
    integrable_finset_sum _ fun i _ => (hcoord _).const_mul _
  have hBint : Integrable (fun ω : EuclideanSpace ℝ (FreeLink m n ⊕ BLink m n) =>
      ∑ c, DB m n p c * ω (Sum.inr c)) (gaussPrec (Qmax m n P)) :=
    integrable_finset_sum _ fun c _ => (hcoord _).const_mul _
  have hmB : Measurable fun ω : EuclideanSpace ℝ (FreeLink m n ⊕ BLink m n) =>
      fun c : BLink m n => ω (Sum.inr c) := by
    fun_prop
  have hcont : Continuous fun v : BLink m n → ℝ => ∑ c, DB m n p c * v c :=
    continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)
  have hBsm : StronglyMeasurable[MeasurableSpace.comap
      (fun ω : EuclideanSpace ℝ (FreeLink m n ⊕ BLink m n) => fun c : BLink m n => ω (Sum.inr c))
      MeasurableSpace.pi]
      (fun ω : EuclideanSpace ℝ (FreeLink m n ⊕ BLink m n) => ∑ c, DB m n p c * ω (Sum.inr c)) :=
    (hcont.measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hB := condExp_of_stronglyMeasurable hmB.comap_le hBsm hBint
  show (gaussPrec (Qmax m n P))[(fun ω => ∑ i, DI m n p i * ω (Sum.inl i)) +
      (fun ω => ∑ c, DB m n p c * ω (Sum.inr c)) |
      MeasurableSpace.comap (fun ω (c : BLink m n) => ω (Sum.inr c)) MeasurableSpace.pi] =ᵐ[_] _
  filter_upwards [condExp_add hIint hBint
    (MeasurableSpace.comap (fun ω : EuclideanSpace ℝ (FreeLink m n ⊕ BLink m n) =>
      fun c : BLink m n => ω (Sum.inr c)) MeasurableSpace.pi), hlin] with ω h1 h2
  rw [h1, Pi.add_apply, h2, hB, R_eq_regMat P]
  exact field_algebra _ p (fun c => ω (Sum.inr c))

end YangMillsMassGap.MaxwellGauss
