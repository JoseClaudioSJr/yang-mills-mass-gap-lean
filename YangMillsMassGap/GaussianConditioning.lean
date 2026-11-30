import Mathlib

/-!
# G4-A: conditioning a finite-dimensional Gaussian on a block of coordinates

Coordinates `I ⊕ B` (interior, boundary). Precision `Q` symmetric positive
definite, covariance `S = Q⁻¹`, law `X ∼ N(0, S)` = Mathlib's
`multivariateGaussian 0 S` (normalized there). With `K = Q_II⁻¹ Q_IB`:

* `cov_posDef`: `S` is a valid (positive definite) covariance;
* `block_identity`: `S_IB + K S_BB = 0` (from `Q S = 1`);
* `isGaussianProcess_clm`: any family of continuous linear functionals of a
  Gaussian vector is a Gaussian process (joint Gaussianity);
* `indep_residual`: the residual `Y = X_I + K X_B` is independent of `X_B`
  (jointly Gaussian and uncorrelated, `IsGaussianProcess.indepFun_of_covariance_eq_zero`);
* `condExp_interior`: `𝔼[X_i | σ(X_B)] = −∑_b K_{ib} X_b` almost everywhere.

The conditional mean formula is derived, not assumed. The conditional covariance
`Q_II⁻¹` is a separate step (not in this file). No dependence on
`BochnerMinlos` / `OSforGFF`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace YangMillsMassGap.GaussianCond

variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]

/-- Regression matrix `K = Q_II⁻¹ Q_IB`. -/
def regMat (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) : Matrix I B ℝ := Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂

/-- The centered Gaussian with precision `Q` (covariance `Q⁻¹`). -/
abbrev gaussPrec (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) : Measure (EuclideanSpace ℝ (I ⊕ B)) :=
  multivariateGaussian 0 Q⁻¹

/-- `S = Q⁻¹` is a valid covariance. -/
theorem cov_posDef {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) : (Q⁻¹).PosDef := hQ.inv

omit [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B] in
theorem block11_posDef {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) : Q.toBlocks₁₁.PosDef :=
  hQ.submatrix Sum.inl_injective

/-- **`S_IB + K S_BB = 0`.** -/
theorem block_identity {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) :
    (Q⁻¹).toBlocks₁₂ + regMat Q * (Q⁻¹).toBlocks₂₂ = 0 := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have hQS : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdet
  have h11 : IsUnit Q.toBlocks₁₁.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (block11_posDef hQ).isUnit
  have h0 : Q.toBlocks₁₁ * (Q⁻¹).toBlocks₁₂ + Q.toBlocks₁₂ * (Q⁻¹).toBlocks₂₂ = 0 := by
    ext i b
    have := congrFun (congrFun hQS (Sum.inl i)) (Sum.inr b)
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply_ne Sum.inl_ne_inr] at this
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₂] using this
  calc (Q⁻¹).toBlocks₁₂ + regMat Q * (Q⁻¹).toBlocks₂₂
      = Q.toBlocks₁₁⁻¹ * (Q.toBlocks₁₁ * (Q⁻¹).toBlocks₁₂ + Q.toBlocks₁₂ * (Q⁻¹).toBlocks₂₂) := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h11, Matrix.one_mul,
          regMat, ← Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.mul_zero]

/-- **`S_II + K S_BI = Q_II⁻¹`** (block `(I, I)` of `Q S = 1`). -/
theorem block_identity_II {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) :
    (Q⁻¹).toBlocks₁₁ + regMat Q * (Q⁻¹).toBlocks₂₁ = Q.toBlocks₁₁⁻¹ := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have hQS : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdet
  have h11 : IsUnit Q.toBlocks₁₁.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (block11_posDef hQ).isUnit
  have h0 : Q.toBlocks₁₁ * (Q⁻¹).toBlocks₁₁ + Q.toBlocks₁₂ * (Q⁻¹).toBlocks₂₁ = 1 := by
    ext i j
    have := congrFun (congrFun hQS (Sum.inl i)) (Sum.inl j)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at this
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.one_apply] using this
  calc (Q⁻¹).toBlocks₁₁ + regMat Q * (Q⁻¹).toBlocks₂₁
      = Q.toBlocks₁₁⁻¹ * (Q.toBlocks₁₁ * (Q⁻¹).toBlocks₁₁ + Q.toBlocks₁₂ * (Q⁻¹).toBlocks₂₁) := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h11, Matrix.one_mul,
          regMat, ← Matrix.mul_assoc]
    _ = Q.toBlocks₁₁⁻¹ := by rw [h0, Matrix.mul_one]

/-! ## Joint Gaussianity -/

omit [DecidableEq I] [DecidableEq B] in
/-- **Continuous linear functionals of a Gaussian vector form a Gaussian process.** -/
theorem isGaussianProcess_clm {T : Type*} (P : Measure (EuclideanSpace ℝ (I ⊕ B)))
    [IsGaussian P] (L : T → EuclideanSpace ℝ (I ⊕ B) →L[ℝ] ℝ) :
    IsGaussianProcess (fun t x => L t x) P :=
  ⟨fun J => IsGaussian.hasGaussianLaw_id.map_fun (ContinuousLinearMap.pi fun t : J => L t)⟩

/-! ## The residual and its independence from the boundary -/

/-- Unit vector of the coordinate `j`. -/
def e (j : I ⊕ B) : EuclideanSpace ℝ (I ⊕ B) := EuclideanSpace.basisFun (I ⊕ B) ℝ j

/-- `∑_b K_{ib} e_b`. -/
def kvec (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) (i : I) : EuclideanSpace ℝ (I ⊕ B) :=
  ∑ c, regMat Q i c • e (Sum.inr c)

/-- Residual direction: `Y_i = X_i + ∑_b K_{ib} X_b`. -/
def yvec (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) (i : I) : EuclideanSpace ℝ (I ⊕ B) :=
  e (Sum.inl i) + kvec Q i

theorem he (j : I ⊕ B) (x : EuclideanSpace ℝ (I ⊕ B)) : innerSL ℝ (e j) x = x j := by
  rw [innerSL_apply_apply]
  simp [e, EuclideanSpace.inner_single_left]

theorem hk (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) (i : I) (x : EuclideanSpace ℝ (I ⊕ B)) :
    innerSL ℝ (kvec Q i) x = ∑ c, regMat Q i c * x (Sum.inr c) := by
  rw [innerSL_apply_apply, kvec, sum_inner]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [real_inner_smul_left, ← innerSL_apply_apply, he]

theorem covBilin_e {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) (j k : I ⊕ B) :
    covarianceBilin (gaussPrec Q) (e j) (e k) = Q⁻¹ j k := by
  rw [gaussPrec, covarianceBilin_multivariateGaussian hQ.inv.posSemidef]
  simp [e]

/-- `Cov(Y_s, X_t) = 0` for boundary `t`. -/
theorem cov_yvec_inr {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) (s : I) (t : B) :
    covarianceBilin (gaussPrec Q) (yvec Q s) (e (Sum.inr t)) = 0 := by
  rw [yvec, kvec]
  simp only [map_add, map_sum, map_smul, _root_.add_apply, FunLike.coe_sum,
    Finset.sum_apply, _root_.smul_apply, smul_eq_mul, covBilin_e hQ]
  have := congrFun (congrFun (block_identity hQ) s) t
  simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂] using this

/-- `Cov(Y_s, X_j) = (Q_II⁻¹)_{sj}` for interior `j`. -/
theorem cov_yvec_inl {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) (s j : I) :
    covarianceBilin (gaussPrec Q) (yvec Q s) (e (Sum.inl j)) = Q.toBlocks₁₁⁻¹ s j := by
  rw [yvec, kvec]
  simp only [map_add, map_sum, map_smul, _root_.add_apply, FunLike.coe_sum,
    Finset.sum_apply, _root_.smul_apply, smul_eq_mul, covBilin_e hQ]
  have := congrFun (congrFun (block_identity_II hQ) s) j
  simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁] using this

/-- **`Cov(Y_s, Y_j) = (Q_II⁻¹)_{sj}`.** -/
theorem cov_yvec {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) (s j : I) :
    covarianceBilin (gaussPrec Q) (yvec Q s) (yvec Q j) = Q.toBlocks₁₁⁻¹ s j := by
  have hy : yvec Q j = e (Sum.inl j) + ∑ c, regMat Q j c • e (Sum.inr c) := rfl
  rw [hy, map_add, map_sum]
  simp only [map_smul, smul_eq_mul, cov_yvec_inl hQ, cov_yvec_inr hQ, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- `𝔼[Y_i] = 0`. -/
theorem integral_residual (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) (i : I) :
    ∫ x, innerSL ℝ (yvec Q i) x ∂(gaussPrec Q) = 0 := by
  calc ∫ x, innerSL ℝ (yvec Q i) x ∂(gaussPrec Q)
      = ∫ x, innerSL ℝ (yvec Q i) (id x) ∂(gaussPrec Q) := rfl
    _ = innerSL ℝ (yvec Q i) (∫ x, id x ∂(gaussPrec Q)) :=
        ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_id
    _ = 0 := by simp [gaussPrec]

/-- **The residual `Y = X_I + K X_B` is independent of `X_B`.** -/
theorem indep_residual {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) :
    IndepFun (fun x (s : I) => innerSL ℝ (yvec Q s) x) (fun x (t : B) => x (Sum.inr t))
      (gaussPrec Q) := by
  have hGP := isGaussianProcess_clm (gaussPrec Q)
    (Sum.elim (fun s => innerSL ℝ (yvec Q s)) (fun t => innerSL ℝ (e (Sum.inr t))))
  have hsplit : (fun t x => Sum.elim (fun s => innerSL ℝ (yvec Q s))
      (fun t => innerSL ℝ (e (Sum.inr t))) t x) =
      Sum.elim (fun s x => innerSL ℝ (yvec Q s) x) (fun t x => innerSL ℝ (e (Sum.inr t)) x) := by
    funext t
    cases t <;> rfl
  rw [hsplit] at hGP
  have h := hGP.indepFun_of_covariance_eq_zero
    (fun s => (innerSL ℝ (yvec Q s)).continuous.measurable.aemeasurable)
    (fun t => (innerSL ℝ (e (Sum.inr t))).continuous.measurable.aemeasurable)
    (fun s t => by
      simp only [innerSL_apply_apply]
      rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
      exact cov_yvec_inr hQ s t)
  have hB : (fun (ω : EuclideanSpace ℝ (I ⊕ B)) (t : B) => innerSL ℝ (e (Sum.inr t)) ω) =
      fun (ω : EuclideanSpace ℝ (I ⊕ B)) (t : B) => ω (Sum.inr t) := by
    funext ω t
    exact he _ _
  rw [hB] at h
  exact h

/-! ## The conditional mean -/

/-- **G4-A: `𝔼[X_i | σ(X_B)] = −∑_b K_{ib} X_b` almost everywhere**, `K = Q_II⁻¹ Q_IB`. -/
theorem condExp_interior {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) (i : I) :
    (gaussPrec Q)[fun x => x (Sum.inl i) |
        MeasurableSpace.comap (fun x (t : B) => x (Sum.inr t)) MeasurableSpace.pi] =ᵐ[gaussPrec Q]
      fun x => -∑ c, regMat Q i c * x (Sum.inr c) := by
  have hmB : Measurable fun x : EuclideanSpace ℝ (I ⊕ B) => fun t : B => x (Sum.inr t) := by
    fun_prop
  have hmY : Measurable fun x : EuclideanSpace ℝ (I ⊕ B) => fun s : I => innerSL ℝ (yvec Q s) x :=
    measurable_pi_lambda _ fun s => (innerSL ℝ (yvec Q s)).continuous.measurable
  have hind := (IndepFun_iff_Indep _ _ _).1 (indep_residual hQ)
  -- the residual: conditional expectation = expectation = 0
  have hmY' : Measurable[MeasurableSpace.comap
      (fun x : EuclideanSpace ℝ (I ⊕ B) => fun s : I => innerSL ℝ (yvec Q s) x) MeasurableSpace.pi]
      (fun x : EuclideanSpace ℝ (I ⊕ B) => fun s : I => innerSL ℝ (yvec Q s) x) :=
    Measurable.of_comap_le le_rfl
  have hYsm : StronglyMeasurable[MeasurableSpace.comap
      (fun x : EuclideanSpace ℝ (I ⊕ B) => fun s : I => innerSL ℝ (yvec Q s) x) MeasurableSpace.pi]
      (fun x => innerSL ℝ (yvec Q i) x) :=
    ((continuous_apply i).measurable.comp hmY').stronglyMeasurable
  have hY := condExp_indep_eq hmY.comap_le hmB.comap_le hYsm hind
  have hint0 := integral_residual Q i
  -- the boundary part `g = ∑_b K_{ib} X_b` is measurable for the conditioning σ-algebra
  have hg_eq : (fun x => innerSL ℝ (kvec Q i) x) =
      fun x : EuclideanSpace ℝ (I ⊕ B) => ∑ c, regMat Q i c * x (Sum.inr c) :=
    funext fun x => hk Q i x
  have hcont : Continuous fun v : B → ℝ => ∑ c, regMat Q i c * v c :=
    continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)
  have hgsm : StronglyMeasurable[MeasurableSpace.comap
      (fun x : EuclideanSpace ℝ (I ⊕ B) => fun t : B => x (Sum.inr t)) MeasurableSpace.pi]
      (fun x : EuclideanSpace ℝ (I ⊕ B) => ∑ c, regMat Q i c * x (Sum.inr c)) :=
    (hcont.measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hgint : Integrable (fun x : EuclideanSpace ℝ (I ⊕ B) => ∑ c, regMat Q i c * x (Sum.inr c))
      (gaussPrec Q) := by
    rw [← hg_eq]
    exact (innerSL ℝ (kvec Q i)).integrable_comp IsGaussian.integrable_id
  have hYint : Integrable (fun x => innerSL ℝ (yvec Q i) x) (gaussPrec Q) :=
    (innerSL ℝ (yvec Q i)).integrable_comp IsGaussian.integrable_id
  have hg := condExp_of_stronglyMeasurable hmB.comap_le hgsm hgint
  -- `X_i = Y_i − g`
  have hf : (fun x : EuclideanSpace ℝ (I ⊕ B) => x (Sum.inl i)) =
      (fun x => innerSL ℝ (yvec Q i) x) -
        fun x : EuclideanSpace ℝ (I ⊕ B) => ∑ c, regMat Q i c * x (Sum.inr c) := by
    funext x
    show x (Sum.inl i) = innerSL ℝ (yvec Q i) x - ∑ c, regMat Q i c * x (Sum.inr c)
    rw [yvec, map_add, _root_.add_apply, he, hk]
    ring
  rw [hf]
  filter_upwards [condExp_sub hYint hgint
    (MeasurableSpace.comap (fun x : EuclideanSpace ℝ (I ⊕ B) => fun t : B => x (Sum.inr t))
      MeasurableSpace.pi), hY] with x h1 h2
  simp only [h1, Pi.sub_apply, h2, hg, hint0, zero_sub]

/-- **Linear combinations:** `𝔼[∑_i c_i X_i | σ(X_B)] = −∑_i c_i (K X_B)_i` a.e. -/
theorem condExp_interior_lin {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) (c : I → ℝ) :
    (gaussPrec Q)[fun x => ∑ i, c i * x (Sum.inl i) |
        MeasurableSpace.comap (fun x (t : B) => x (Sum.inr t)) MeasurableSpace.pi] =ᵐ[gaussPrec Q]
      fun x => -∑ i, c i * ∑ b, regMat Q i b * x (Sum.inr b) := by
  have hres : ∀ (k : I) (x : EuclideanSpace ℝ (I ⊕ B)),
      innerSL ℝ (yvec Q k) x = x (Sum.inl k) + ∑ b, regMat Q k b * x (Sum.inr b) :=
    fun k x => by rw [yvec, map_add, _root_.add_apply, he, hk]
  have hmB : Measurable fun x : EuclideanSpace ℝ (I ⊕ B) => fun t : B => x (Sum.inr t) := by
    fun_prop
  have hmY : Measurable fun x : EuclideanSpace ℝ (I ⊕ B) => fun s : I => innerSL ℝ (yvec Q s) x :=
    measurable_pi_lambda _ fun s => (innerSL ℝ (yvec Q s)).continuous.measurable
  have hmY' : Measurable[MeasurableSpace.comap
      (fun x : EuclideanSpace ℝ (I ⊕ B) => fun s : I => innerSL ℝ (yvec Q s) x) MeasurableSpace.pi]
      (fun x : EuclideanSpace ℝ (I ⊕ B) => fun s : I => innerSL ℝ (yvec Q s) x) :=
    Measurable.of_comap_le le_rfl
  have hind := (IndepFun_iff_Indep _ _ _).1 (indep_residual hQ)
  -- the residual combination
  have hYsm : StronglyMeasurable[MeasurableSpace.comap
      (fun x : EuclideanSpace ℝ (I ⊕ B) => fun s : I => innerSL ℝ (yvec Q s) x) MeasurableSpace.pi]
      (fun x => ∑ i, c i * innerSL ℝ (yvec Q i) x) :=
    ((continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).measurable.comp
      hmY').stronglyMeasurable
  have hY := condExp_indep_eq hmY.comap_le hmB.comap_le hYsm hind
  have hYint : ∀ i, Integrable (fun x => innerSL ℝ (yvec Q i) x) (gaussPrec Q) :=
    fun i => (innerSL ℝ (yvec Q i)).integrable_comp IsGaussian.integrable_id
  have hint0 : ∫ x, ∑ i, c i * innerSL ℝ (yvec Q i) x ∂(gaussPrec Q) = 0 := by
    rw [integral_finsetSum _ fun i _ => (hYint i).const_mul (c i)]
    simp only [integral_const_mul, integral_residual, mul_zero, Finset.sum_const_zero]
  have hYcint : Integrable (fun x => ∑ i, c i * innerSL ℝ (yvec Q i) x) (gaussPrec Q) :=
    integrable_finsetSum _ fun i _ => (hYint i).const_mul (c i)
  -- the boundary part
  have hcont : Continuous fun v : B → ℝ => ∑ i, c i * ∑ b, regMat Q i b * v b :=
    continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_finsetSum _ fun b _ => continuous_const.mul (continuous_apply b))
  have hgsm : StronglyMeasurable[MeasurableSpace.comap
      (fun x : EuclideanSpace ℝ (I ⊕ B) => fun t : B => x (Sum.inr t)) MeasurableSpace.pi]
      (fun x : EuclideanSpace ℝ (I ⊕ B) => ∑ i, c i * ∑ b, regMat Q i b * x (Sum.inr b)) :=
    (hcont.measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hgint : Integrable
      (fun x : EuclideanSpace ℝ (I ⊕ B) => ∑ i, c i * ∑ b, regMat Q i b * x (Sum.inr b))
      (gaussPrec Q) := by
    have hg_eq : (fun x : EuclideanSpace ℝ (I ⊕ B) => ∑ i, c i * innerSL ℝ (kvec Q i) x) =
        fun x => ∑ i, c i * ∑ b, regMat Q i b * x (Sum.inr b) := by
      funext x
      simp only [hk]
    rw [← hg_eq]
    exact integrable_finsetSum _ fun i _ =>
      ((innerSL ℝ (kvec Q i)).integrable_comp IsGaussian.integrable_id).const_mul (c i)
  have hg := condExp_of_stronglyMeasurable hmB.comap_le hgsm hgint
  -- `∑ c_i X_i = ∑ c_i Y_i − g`
  have hf : (fun x : EuclideanSpace ℝ (I ⊕ B) => ∑ i, c i * x (Sum.inl i)) =
      (fun x => ∑ i, c i * innerSL ℝ (yvec Q i) x) -
        fun x : EuclideanSpace ℝ (I ⊕ B) => ∑ i, c i * ∑ b, regMat Q i b * x (Sum.inr b) := by
    funext x
    show ∑ i, c i * x (Sum.inl i) = ∑ i, c i * innerSL ℝ (yvec Q i) x -
      ∑ i, c i * ∑ b, regMat Q i b * x (Sum.inr b)
    simp only [hres]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hf]
  filter_upwards [condExp_sub hYcint hgint
    (MeasurableSpace.comap (fun x : EuclideanSpace ℝ (I ⊕ B) => fun t : B => x (Sum.inr t))
      MeasurableSpace.pi), hY] with x h1 h2
  simp only [h1, Pi.sub_apply, h2, hg, hint0, zero_sub]

/-! ## The conditional covariance -/

/-- **Conditional covariance `Cov(X_I | X_B) = Q_II⁻¹`:** with
`X_i − 𝔼[X_i | X_B] = X_i + ∑_b K_{ib} X_b` (`condExp_interior`),
`𝔼[(X_i + K X_B)_i (X_j + K X_B)_j | σ(X_B)] = (Q_II⁻¹)_{ij}` almost everywhere. -/
theorem condCov_interior {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) (i j : I) :
    (gaussPrec Q)[fun x => (x (Sum.inl i) + ∑ c, regMat Q i c * x (Sum.inr c)) *
        (x (Sum.inl j) + ∑ c, regMat Q j c * x (Sum.inr c)) |
        MeasurableSpace.comap (fun x (t : B) => x (Sum.inr t)) MeasurableSpace.pi] =ᵐ[gaussPrec Q]
      fun _ => Q.toBlocks₁₁⁻¹ i j := by
  have hres : ∀ (k : I) (x : EuclideanSpace ℝ (I ⊕ B)),
      innerSL ℝ (yvec Q k) x = x (Sum.inl k) + ∑ c, regMat Q k c * x (Sum.inr c) :=
    fun k x => by rw [yvec, map_add, _root_.add_apply, he, hk]
  have hfun : (fun x : EuclideanSpace ℝ (I ⊕ B) =>
      (x (Sum.inl i) + ∑ c, regMat Q i c * x (Sum.inr c)) *
        (x (Sum.inl j) + ∑ c, regMat Q j c * x (Sum.inr c))) =
      fun x => innerSL ℝ (yvec Q i) x * innerSL ℝ (yvec Q j) x := by
    funext x
    rw [hres, hres]
  rw [hfun]
  have hmB : Measurable fun x : EuclideanSpace ℝ (I ⊕ B) => fun t : B => x (Sum.inr t) := by
    fun_prop
  have hmY : Measurable fun x : EuclideanSpace ℝ (I ⊕ B) => fun s : I => innerSL ℝ (yvec Q s) x :=
    measurable_pi_lambda _ fun s => (innerSL ℝ (yvec Q s)).continuous.measurable
  have hmY' : Measurable[MeasurableSpace.comap
      (fun x : EuclideanSpace ℝ (I ⊕ B) => fun s : I => innerSL ℝ (yvec Q s) x) MeasurableSpace.pi]
      (fun x : EuclideanSpace ℝ (I ⊕ B) => fun s : I => innerSL ℝ (yvec Q s) x) :=
    Measurable.of_comap_le le_rfl
  have hind := (IndepFun_iff_Indep _ _ _).1 (indep_residual hQ)
  have hsm : StronglyMeasurable[MeasurableSpace.comap
      (fun x : EuclideanSpace ℝ (I ⊕ B) => fun s : I => innerSL ℝ (yvec Q s) x) MeasurableSpace.pi]
      (fun x => innerSL ℝ (yvec Q i) x * innerSL ℝ (yvec Q j) x) :=
    (((continuous_apply i).measurable.comp hmY').mul
      ((continuous_apply j).measurable.comp hmY')).stronglyMeasurable
  have h := condExp_indep_eq hmY.comap_le hmB.comap_le hsm hind
  have hcov : cov[fun x => innerSL ℝ (yvec Q i) x, fun x => innerSL ℝ (yvec Q j) x;
      gaussPrec Q] = ∫ x, innerSL ℝ (yvec Q i) x * innerSL ℝ (yvec Q j) x ∂(gaussPrec Q) := by
    rw [covariance]
    simp only [integral_residual, sub_zero]
  have hcb : covarianceBilin (gaussPrec Q) (yvec Q i) (yvec Q j) =
      cov[fun x => innerSL ℝ (yvec Q i) x, fun x => innerSL ℝ (yvec Q j) x; gaussPrec Q] := by
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
    simp only [innerSL_apply_apply]
  have hval : ∫ x, innerSL ℝ (yvec Q i) x * innerSL ℝ (yvec Q j) x ∂(gaussPrec Q) =
      Q.toBlocks₁₁⁻¹ i j := by
    rw [← hcov, ← hcb, cov_yvec hQ]
  rw [hval] at h
  exact h

end YangMillsMassGap.GaussianCond
