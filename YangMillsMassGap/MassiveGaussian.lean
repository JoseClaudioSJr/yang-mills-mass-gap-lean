import YangMillsMassGap.MassiveScalarBenchmark
import YangMillsMassGap.GaussianConditioning

/-!
# G4-B: the massive kernel `H_m` is a Gaussian conditional mean

Precision of the massive scalar field on the cube `{0, …, n}^d`:

  `Q(u, v) = (2d + m²) [u = v] − N(u, v)`,

where `N(u, v) = ∑_μ ([v = u + e_μ] + [u = v + e_μ])` counts the lattice edges
between `u` and `v` inside the cube (`N` is symmetric by construction). Reindexed
along interior ⊕ boundary (`Qs`):

* `Qf_posDef`: `Q` is positive definite for `m² > 0` (`xᵀQx ≥ m² ‖x‖²`, from
  `2|x_u x_v| ≤ x_u² + x_v²` and at most `2d` edges at each vertex);
* `block11_eq`: `Q_II = A_m` (the matrix `Amat` of the operator `Aop` of G3);
* `block12_eq`: `Q_IB = −C` (`Cmat`, the incidence `Cop` of G3);
* `regMat_eq`: `Q_II⁻¹ Q_IB = −H_m`;
* `massive_condExp`: `𝔼[φ_x | σ(φ_B)] = ∑_z H_m(x, z) φ_z` (G4-A, `condExp_interior`);
* `massive_condCov`: conditional covariance `A_m⁻¹`.

The identifications come from the definitions of `Aop`, `Cop` (G3), not from
assumptions.
-/

set_option autoImplicit false

open scoped Classical
open Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace YangMillsMassGap.MassiveGauss

open YangMillsMassGap.Cube YangMillsMassGap.Massive YangMillsMassGap.GaussianCond

variable {m n : ℕ}

/-! ## Indicator bookkeeping -/

theorem ite_eq_comm' {α : Type*} [DecidableEq α] (a b : α) :
    (if a = b then (1 : ℝ) else 0) = if b = a then 1 else 0 := by
  by_cases h : a = b
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem ite_congr_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℝ) else 0) = if Q then 1 else 0 := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg fun hq => hp (h.2 hq)]

theorem sum_ite_inj_le_one {α β : Type*} [Fintype α] [DecidableEq β] (g : α → β)
    (hg : Function.Injective g) (w : β) : ∑ a, (if g a = w then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  exact_mod_cast Finset.card_le_one.2 fun a ha b hb => by
    rw [Finset.mem_filter] at ha hb
    exact hg (ha.2.trans hb.2.symm)

theorem toNat_injective : Function.Injective (toNat : FVert m n → Vert m) :=
  fun _ _ h => funext fun i => Fin.ext (congrFun h i)

theorem shift_injective (μ : Fin (m + 1)) : Function.Injective fun v : Vert m => shift v μ := by
  intro a b h
  funext i
  have := congrFun h i
  simp only [shift_apply] at this
  split_ifs at this <;> omega

theorem unshift_eq_iff {w z : Vert m} {μ : Fin (m + 1)} (h : 1 ≤ w μ) :
    unshift w μ = z ↔ shift z μ = w := by
  constructor
  · rintro rfl
    funext i
    by_cases hi : i = μ
    · subst hi
      simp only [shift_apply, unshift, Function.update_self, if_true]
      omega
    · simp only [shift_apply, if_neg hi, add_zero, unshift, Function.update_of_ne hi]
  · rintro rfl
    funext i
    by_cases hi : i = μ
    · subst hi
      simp only [unshift, Function.update_self, shift_apply, if_true]
      omega
    · simp only [unshift, Function.update_of_ne hi, shift_apply, if_neg hi, add_zero]

/-! ## The precision matrix -/

/-- Lattice edges between `u` and `v` inside the cube. -/
def nbr (u v : FVert m n) : ℝ :=
  ∑ μ, ((if toNat v = shift (toNat u) μ then 1 else 0) +
    (if shift (toNat v) μ = toNat u then 1 else 0))

theorem nbr_symm (u v : FVert m n) : nbr u v = nbr v u := by
  unfold nbr
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [ite_eq_comm' (toNat v) (shift (toNat u) μ), ite_eq_comm' (shift (toNat v) μ) (toNat u)]
  ring

theorem nbr_nonneg (u v : FVert m n) : 0 ≤ nbr u v :=
  Finset.sum_nonneg fun μ _ =>
    add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)

/-- At most `2d` edges at each vertex. -/
theorem nbr_row_le (u : FVert m n) : ∑ v, nbr u v ≤ 2 * ((m : ℝ) + 1) := by
  unfold nbr
  rw [Finset.sum_comm]
  calc ∑ μ, ∑ v : FVert m n, ((if toNat v = shift (toNat u) μ then (1 : ℝ) else 0) +
        (if shift (toNat v) μ = toNat u then 1 else 0))
      ≤ ∑ _μ : Fin (m + 1), ((1 : ℝ) + 1) := Finset.sum_le_sum fun μ _ => by
        rw [Finset.sum_add_distrib]
        exact add_le_add (sum_ite_inj_le_one toNat toNat_injective _)
          (sum_ite_inj_le_one (fun v : FVert m n => shift (toNat v) μ)
            ((shift_injective μ).comp toNat_injective) _)
    _ = 2 * ((m : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

variable (m n) in
/-- Precision of the massive scalar field on the cube: `(2d + m²) [u = v] − N(u, v)`. -/
def Qf (massSq : ℝ) : Matrix (FVert m n) (FVert m n) ℝ :=
  fun u v => kappa m massSq * (if u = v then 1 else 0) - nbr u v

theorem Qf_symm (massSq : ℝ) (u v : FVert m n) : Qf m n massSq u v = Qf m n massSq v u := by
  unfold Qf
  rw [nbr_symm, ite_eq_comm' u v]

theorem Qf_isHermitian (massSq : ℝ) : (Qf m n massSq).IsHermitian :=
  Matrix.IsHermitian.ext fun u v => by
    rw [star_trivial]
    exact Qf_symm massSq v u

/-- **The precision of the whole cube is positive definite** (`m² > 0`). -/
theorem Qf_posDef {massSq : ℝ} (hmass : 0 < massSq) : (Qf m n massSq).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Qf_isHermitian massSq) fun x hx => ?_
  rw [star_trivial]
  -- row by row: `x_u (Qx)_u = κ x_u² − ∑_v N(u,v) x_u x_v`
  have hrow : ∀ u, x u * (Qf m n massSq *ᵥ x) u =
      kappa m massSq * x u ^ 2 - ∑ v, nbr u v * (x u * x v) := by
    intro u
    have hd : (Qf m n massSq *ᵥ x) u = kappa m massSq * x u - ∑ v, nbr u v * x v := by
      simp only [Matrix.mulVec, dotProduct, Qf, sub_mul, Finset.sum_sub_distrib]
      congr 1
      simp
    rw [hd, mul_sub, Finset.mul_sum]
    have : ∀ v, x u * (nbr u v * x v) = nbr u v * (x u * x v) := fun v => by ring
    simp only [this]
    ring
  have hquad : x ⬝ᵥ (Qf m n massSq *ᵥ x) =
      kappa m massSq * ∑ u, x u ^ 2 - ∑ u, ∑ v, nbr u v * (x u * x v) := by
    rw [dotProduct]
    simp only [hrow]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  -- `2 x_u x_v ≤ x_u² + x_v²`
  have hT : ∑ u, ∑ v, nbr u v * (x u * x v) ≤
      (∑ u, ∑ v, nbr u v * x u ^ 2 + ∑ u, ∑ v, nbr u v * x v ^ 2) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun v _ => ?_
    nlinarith [mul_nonneg (nbr_nonneg u v) (sq_nonneg (x u - x v))]
  -- symmetry of `N`
  have hsym : ∑ u, ∑ v, nbr u v * x v ^ 2 = ∑ u, ∑ v, nbr u v * x u ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [nbr_symm]
  -- degree `≤ 2d`
  have hdeg : ∑ u, ∑ v, nbr u v * x u ^ 2 ≤ 2 * ((m : ℝ) + 1) * ∑ u, x u ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (nbr_row_le u) (sq_nonneg _)
  -- `‖x‖² > 0`
  have hpos : 0 < ∑ u, x u ^ 2 := by
    obtain ⟨u, hu⟩ := Function.ne_iff.1 hx
    exact Finset.sum_pos' (fun v _ => sq_nonneg _)
      ⟨u, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hu))⟩
  have hm2 := mul_pos hmass hpos
  rw [hquad]
  unfold kappa
  linarith

/-! ## Interior ⊕ boundary -/

/-- Interior ⊕ boundary ≃ vertices of the cube. -/
def ibSplit : IV m n ⊕ BV m n ≃ FVert m n := Equiv.sumCompl fun v => Interior n (toNat v)

variable (m n) in
/-- The precision reindexed along interior ⊕ boundary. -/
def Qs (massSq : ℝ) : Matrix (IV m n ⊕ BV m n) (IV m n ⊕ BV m n) ℝ :=
  (Qf m n massSq).submatrix ibSplit ibSplit

theorem Qs_posDef {massSq : ℝ} (hmass : 0 < massSq) : (Qs m n massSq).PosDef :=
  (Qf_posDef hmass).submatrix ibSplit.injective

theorem extI_single (y : IV m n) (w : Vert m) :
    extI (Pi.single y (1 : ℝ)) w = if w = toNat y.1 then 1 else 0 := by
  unfold extI
  by_cases h1 : InCube n w ∧ Interior n w
  · rw [dif_pos h1, Pi.single_apply]
    exact ite_congr_iff ⟨fun h => congrArg (fun v : IV m n => toNat v.1) h,
      fun h => Subtype.ext (funext fun i => Fin.ext (congrFun h i))⟩
  · rw [dif_neg h1, if_neg]
    rintro rfl
    exact h1 ⟨toNat_inCube _, y.2⟩

theorem extBV_single (z : BV m n) (w : Vert m) :
    extBV (Pi.single z (1 : ℝ)) w = if w = toNat z.1 then 1 else 0 := by
  unfold extBV
  by_cases h1 : InCube n w ∧ ¬ Interior n w
  · rw [dif_pos h1, Pi.single_apply]
    exact ite_congr_iff ⟨fun h => congrArg (fun v : BV m n => toNat v.1) h,
      fun h => Subtype.ext (funext fun i => Fin.ext (congrFun h i))⟩
  · rw [dif_neg h1, if_neg]
    rintro rfl
    exact h1 ⟨toNat_inCube _, z.2⟩

/-- The neighbour sum of a unit mass, at an interior point. -/
theorem nbrSum_unit {x : FVert m n} (hx : Interior n (toNat x)) (w : FVert m n) :
    ∑ μ, ((if shift (toNat x) μ = toNat w then (1 : ℝ) else 0) +
        (if unshift (toNat x) μ = toNat w then 1 else 0)) = nbr x w := by
  unfold nbr
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [ite_eq_comm' (shift (toNat x) μ), ite_congr_iff (unshift_eq_iff (hx μ).1)]

/-- **`Q_II = A_m`.** -/
theorem block11_eq (massSq : ℝ) : (Qs m n massSq).toBlocks₁₁ = Amat m n massSq := by
  ext x y
  show Qf m n massSq x.1 y.1 = kappa m massSq * extI (Pi.single y 1) (toNat x.1)
    - nbrSum (extI (Pi.single y 1)) (toNat x.1)
  unfold nbrSum
  simp only [extI_single]
  rw [nbrSum_unit x.2 y.1]
  unfold Qf
  rw [ite_congr_iff (toNat_injective.eq_iff (a := x.1) (b := y.1)).symm]

/-- **`Q_IB = −C`.** -/
theorem block12_eq (massSq : ℝ) : (Qs m n massSq).toBlocks₁₂ = -Cmat m n := by
  ext x z
  show Qf m n massSq x.1 z.1 = -nbrSum (extBV (Pi.single z 1)) (toNat x.1)
  unfold nbrSum
  simp only [extBV_single]
  rw [nbrSum_unit x.2 z.1]
  unfold Qf
  have hne : x.1 ≠ z.1 := fun h => z.2 (h ▸ x.2)
  rw [if_neg hne]
  ring

/-- **`Q_II⁻¹ Q_IB = −H_m`.** -/
theorem regMat_eq (massSq : ℝ) : regMat (Qs m n massSq) = -Hmat m n massSq := by
  rw [regMat, block11_eq, block12_eq, Matrix.mul_neg]
  rfl

/-! ## The Gaussian conditional mean and covariance -/

/-- **G4-B: `𝔼[φ_x | σ(φ_B)] = (H_m φ_B)(x)` almost everywhere**, for the centered
Gaussian with the massive precision. -/
theorem massive_condExp {massSq : ℝ} (hmass : 0 < massSq) (x : IV m n) :
    (gaussPrec (Qs m n massSq))[fun φ => φ (Sum.inl x) |
        MeasurableSpace.comap (fun φ (z : BV m n) => φ (Sum.inr z)) MeasurableSpace.pi]
      =ᵐ[gaussPrec (Qs m n massSq)] fun φ => ∑ z, Hmat m n massSq x z * φ (Sum.inr z) := by
  refine (condExp_interior (Qs_posDef hmass) x).trans (Filter.Eventually.of_forall fun φ => ?_)
  show -∑ c, regMat (Qs m n massSq) x c * φ (Sum.inr c) = ∑ z, Hmat m n massSq x z * φ (Sum.inr z)
  rw [regMat_eq]
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]

/-- **Conditional covariance `A_m⁻¹`.** -/
theorem massive_condCov {massSq : ℝ} (hmass : 0 < massSq) (i j : IV m n) :
    (gaussPrec (Qs m n massSq))[fun φ =>
        (φ (Sum.inl i) + ∑ c, regMat (Qs m n massSq) i c * φ (Sum.inr c)) *
        (φ (Sum.inl j) + ∑ c, regMat (Qs m n massSq) j c * φ (Sum.inr c)) |
        MeasurableSpace.comap (fun φ (z : BV m n) => φ (Sum.inr z)) MeasurableSpace.pi]
      =ᵐ[gaussPrec (Qs m n massSq)] fun _ => (Amat m n massSq)⁻¹ i j := by
  have h := condCov_interior (Qs_posDef hmass) i j
  rw [block11_eq] at h
  exact h

end YangMillsMassGap.MassiveGauss
