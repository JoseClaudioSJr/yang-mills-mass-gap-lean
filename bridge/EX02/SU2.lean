import YangMills.Geometry
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# EX-02B: SU(2) is a `GaugeGroup` with `IsSimple`

Non-vacuity witness for `YangMills.jointExistence` (upstream `c1bb5a5`, read-only).

Mathlib (pinned `81a5d257`) does not yet have `det (exp A) = exp (trace A)`
(it is listed as a TODO in `MatrixExponential.lean`). We therefore present SU(2)
inside U(2) by its quaternionic structure `J ū = u J`, i.e.
`u = !![a, -conj b; b, conj a]`, and prove separately (`su2_det_one_iff`) that,
for unitary `2 × 2` matrices, this is exactly `det u = 1`.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills.EX02
open Matrix Complex
open scoped Matrix.Norms.Frobenius

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- Entrywise complex conjugation. -/
abbrev cj (A : M2) : M2 := A.map (starRingEnd ℂ)

/-- Quaternionic shape: `A = !![a, -conj c; c, conj a]`. -/
def Quat (A : M2) : Prop := A 0 1 = -(starRingEnd ℂ) (A 1 0) ∧ A 1 1 = (starRingEnd ℂ) (A 0 0)

def Jq : M2 := !![0, -1; 1, 0]
def Jinv : M2 := !![0, 1; -1, 0]

lemma Jq_mul_Jinv : Jq * Jinv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jq, Jinv, Matrix.mul_apply, Fin.sum_univ_two]

lemma Jinv_mul_Jq : Jinv * Jq = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jq, Jinv, Matrix.mul_apply, Fin.sum_univ_two]

def Junit : M2ˣ := ⟨Jq, Jinv, Jq_mul_Jinv, Jinv_mul_Jq⟩

lemma quat_iff_J (A : M2) : Quat A ↔ Jq * cj A = A * Jq := by
  unfold Quat
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Jq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [h1, h2]
  · rintro ⟨⟨h00, h01⟩, h10, h11⟩
    simp at h00 h10
    exact ⟨h00.symm, h10.symm⟩

lemma cj_eq (A : M2) : cj A = (Aᴴ)ᵀ := by
  ext i j; simp [Matrix.conjTranspose_apply]

lemma exp_cj (A : M2) : NormedSpace.exp (cj A) = cj (NormedSpace.exp A) := by
  rw [cj_eq, cj_eq, Matrix.exp_transpose, Matrix.exp_conjTranspose]

/-! ## The group -/

def su2Image : Subgroup (UnitaryRepresentation 1) where
  carrier := {u | Quat (u : M2)}
  one_mem' := by
    show Quat (1 : M2)
    simp [Quat]
  mul_mem' := by
    intro a b ha hb
    show Quat ((a : M2) * (b : M2))
    have ha' : Quat (a : M2) := ha
    have hb' : Quat (b : M2) := hb
    rw [quat_iff_J] at ha' hb' ⊢
    have hmap : cj ((a : M2) * (b : M2)) = cj (a : M2) * cj (b : M2) := Matrix.map_mul
    rw [hmap, ← mul_assoc, ha', mul_assoc, hb', mul_assoc]
  inv_mem' := by
    intro a ha
    show Quat (((a⁻¹ : UnitaryRepresentation 1)) : M2)
    have hinv : ((a⁻¹ : UnitaryRepresentation 1) : M2) = (a : M2)ᴴ := by
      rw [← Matrix.star_eq_conjTranspose]; rfl
    rw [hinv]
    obtain ⟨h1, h2⟩ := (ha : Quat (a : M2))
    constructor
    · simp [Matrix.conjTranspose_apply, h1]
    · simp [Matrix.conjTranspose_apply, h2]

lemma su2Image_closed : IsClosed (su2Image : Set (UnitaryRepresentation 1)) := by
  have hc : ∀ i j : Fin 2, Continuous fun u : UnitaryRepresentation 1 => (u : M2) i j :=
    fun i j => (continuous_apply_apply i j).comp continuous_subtype_val
  show IsClosed {u : UnitaryRepresentation 1 | (u : M2) 0 1 = -star ((u : M2) 1 0) ∧
    (u : M2) 1 1 = star ((u : M2) 0 0)}
  exact (isClosed_eq (hc 0 1) ((hc 1 0).star.neg)).inter (isClosed_eq (hc 1 1) (hc 0 0).star)

/-- Fidelity: inside U(2) the quaternionic shape is exactly `det = 1`. -/
theorem su2_det_one_iff (u : UnitaryRepresentation 1) :
    Quat (u : M2) ↔ (u : M2).det = 1 := by
  have hu : star (u : M2) * (u : M2) = 1 := Matrix.mem_unitaryGroup_iff'.mp u.2
  have hu' : (u : M2) * star (u : M2) = 1 := Matrix.mem_unitaryGroup_iff.mp u.2
  rw [Matrix.star_eq_conjTranspose] at hu hu'
  have e := fun i j => congrFun (congrFun hu i) j
  have e' := fun i j => congrFun (congrFun hu' i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.one_apply] at e e'
  set a := (u : M2) 0 0; set b := (u : M2) 0 1
  set c := (u : M2) 1 0; set d := (u : M2) 1 1
  have h00 := e 0 0; have h01 := e 0 1; have h11 := e 1 1
  have k00 := e' 0 0; have k01 := e' 0 1
  simp at h00 h01 h11 k00 k01
  unfold Quat
  constructor
  · rintro ⟨hb, hd⟩
    rw [Matrix.det_fin_two, hb, hd]
    -- a * conj a + c * conj c = 1 (first column has norm one)
    linear_combination h00
  · intro hdet
    -- u⁻¹ = adj u (det = 1) and u⁻¹ = uᴴ give the shape
    have hinv : (u : M2)ᴴ = Matrix.adjugate (u : M2) := by
      have h1 : (u : M2)ᴴ * (u : M2) = 1 := hu
      have h2 : Matrix.adjugate (u : M2) * (u : M2) = 1 := by
        rw [Matrix.adjugate_mul, hdet, one_smul]
      have hU : IsUnit (u : M2) := by
        rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact isUnit_one
      calc (u : M2)ᴴ = (u : M2)ᴴ * ((u : M2) * Matrix.adjugate (u : M2)) := by
              rw [Matrix.mul_adjugate, hdet, one_smul, mul_one]
        _ = ((u : M2)ᴴ * (u : M2)) * Matrix.adjugate (u : M2) := by rw [mul_assoc]
        _ = Matrix.adjugate (u : M2) := by rw [h1, one_mul]
    rw [Matrix.adjugate_fin_two] at hinv
    have f10 := congrFun (congrFun hinv 1) 0
    have f11 := congrFun (congrFun hinv 1) 1
    simp [Matrix.conjTranspose_apply] at f10 f11
    constructor
    · have := congrArg (starRingEnd ℂ) f10
      simp at this
      rw [this]
    · have := congrArg (starRingEnd ℂ) f11
      simp at this
      exact this

/-! ## The Lie algebra -/

def su2Lie : Submodule ℝ M2 where
  carrier := {X | Xᴴ = -X ∧ Quat X}
  zero_mem' := by simp [Quat]
  add_mem' := by
    rintro X Y ⟨hX, qX⟩ ⟨hY, qY⟩
    refine ⟨by rw [Matrix.conjTranspose_add, hX, hY, neg_add], ?_, ?_⟩
    · simp [qX.1, qY.1]; ring
    · simp [qX.2, qY.2]
  smul_mem' := by
    rintro r X ⟨hX, qX⟩
    refine ⟨by rw [Matrix.conjTranspose_smul, hX, smul_neg]; simp, ?_, ?_⟩
    · simp [qX.1, Complex.real_smul]
    · simp [qX.2, Complex.real_smul]

/-- Two exponential curves related by constant factors have related generators. -/
lemma generator_eq (P Q R S A B : M2)
    (h : ∀ t : ℝ, P * NormedSpace.exp (t • A) * Q = R * NormedSpace.exp (t • B) * S) :
    P * A * Q = R * B * S := by
  have hA := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)).const_mul P).mul_const Q
  have hB := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) B (0 : ℝ)).const_mul R).mul_const S
  have := hA.unique (hB.congr_of_eventuallyEq (Filter.Eventually.of_forall h))
  simpa using this

lemma exp_mem_range_iff (Y : M2) :
    Y ∈ Set.range (fun u : su2Image => ((u.1 : UnitaryRepresentation 1) : M2)) ↔
      Y ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ Quat Y := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.1.2, u.2⟩
  · rintro ⟨hU, hQ⟩
    exact ⟨⟨⟨Y, hU⟩, hQ⟩, rfl⟩

def su2Gauge : GaugeGroup where
  n := 1
  image := su2Image
  imageClosed := su2Image_closed
  lieAlgebra := su2Lie
  generates := by
    intro X
    rw [show (∀ t : ℝ, NormedSpace.exp (t • X) ∈ Set.range
        (fun u : su2Image => ((u.1 : UnitaryRepresentation 1) : M2))) ↔
        ∀ t : ℝ, NormedSpace.exp (t • X) ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
          Quat (NormedSpace.exp (t • X)) from forall_congr' fun t => exp_mem_range_iff _]
    constructor
    · rintro ⟨hX, qX⟩ t
      have hY : (t • X)ᴴ = -(t • X) := by
        rw [Matrix.conjTranspose_smul, hX, smul_neg]; simp
      have qY : Jq * cj (t • X) = (t • X) * Jq := (quat_iff_J _).mp (su2Lie.smul_mem t ⟨hX, qX⟩).2
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
          ← Matrix.exp_conjTranspose, hY, Matrix.exp_neg]
        exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))
      · rw [quat_iff_J, ← exp_cj]
        have hc : cj (t • X) = Jinv * (t • X) * Jq := by
          calc cj (t • X) = (Jinv * Jq) * cj (t • X) := by rw [Jinv_mul_Jq, one_mul]
            _ = Jinv * (Jq * cj (t • X)) := by rw [mul_assoc]
            _ = Jinv * (t • X) * Jq := by rw [qY, mul_assoc]
        have hconj := Matrix.exp_units_conj' Junit (t • X)
        have hJ1 : ((Junit⁻¹ : M2ˣ) : M2) = Jinv := rfl
        have hJ2 : ((Junit : M2ˣ) : M2) = Jq := rfl
        rw [hJ1, hJ2] at hconj
        rw [hc, hconj, ← mul_assoc, ← mul_assoc, Jq_mul_Jinv, one_mul]
    · intro h
      have hU : ∀ t : ℝ, NormedSpace.exp (t • Xᴴ) * NormedSpace.exp (t • X) = 1 := by
        intro t
        have := Matrix.mem_unitaryGroup_iff'.mp (h t).1
        rwa [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
          Matrix.conjTranspose_smul, star_trivial] at this
      have hQ : ∀ t : ℝ, Jq * NormedSpace.exp (t • cj X) * 1 = 1 * NormedSpace.exp (t • X) * Jq := by
        intro t
        have := (quat_iff_J _).mp (h t).2
        have hcs : cj (t • X) = t • cj X := by
          ext i j; simp [Complex.real_smul]
        rw [← exp_cj, hcs] at this
        simpa using this
      have gQ := generator_eq Jq 1 1 Jq (cj X) X hQ
      simp only [mul_one, one_mul] at gQ
      refine ⟨?_, (quat_iff_J X).mpr gQ⟩
      -- derivative of t ↦ exp(t Xᴴ) exp(t X) at 0
      have hd := (hasDerivAt_exp_smul_const (𝕂 := ℝ) Xᴴ (0 : ℝ)).mul
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ))
      have hc := (hasDerivAt_const (0 : ℝ) (1 : M2)).congr_of_eventuallyEq
        (f₁ := (fun u : ℝ => NormedSpace.exp (u • Xᴴ)) * fun u : ℝ => NormedSpace.exp (u • X))
        (Filter.Eventually.of_forall fun t => by simp only [Pi.mul_apply]; exact hU t)
      have := hd.unique hc
      simp at this
      exact eq_neg_of_add_eq_zero_left this

/-! ## Simplicity -/

def E1 : M2 := !![I, 0; 0, -I]
def E2 : M2 := !![0, 1; -1, 0]
def E3 : M2 := !![0, I; I, 0]

lemma E1_mem : E1 ∈ su2Lie := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E1, Matrix.conjTranspose_apply]
  · simp [E1]
  · simp [E1]

lemma E2_mem : E2 ∈ su2Lie := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E2, Matrix.conjTranspose_apply]
  · simp [E2]
  · simp [E2]

lemma E3_mem : E3 ∈ su2Lie := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E3, Matrix.conjTranspose_apply]
  · simp [E3]
  · simp [E3]

abbrev br (A B : M2) : M2 := A * B - B * A

lemma br12 : br E1 E2 = (2 : ℝ) • E3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [E1, E2, E3, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma br23 : br E2 E3 = (2 : ℝ) • E1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [E1, E2, E3, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf

lemma br31 : br E3 E1 = (2 : ℝ) • E2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [E1, E2, E3, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf

/-- Entry description of `su(2)`. -/
lemma mem_entries {X : M2} (hX : X ∈ su2Lie) :
    (X 0 0).re = 0 ∧ X 1 1 = -X 0 0 ∧ X 1 0 = -star (X 0 1) := by
  obtain ⟨hH, q1, q2⟩ := hX
  have h00 := congrFun (congrFun hH 0) 0
  simp [Matrix.conjTranspose_apply] at h00
  have hre : (X 0 0).re = 0 := by
    have := congrArg Complex.re h00; simp at this; linarith
  refine ⟨hre, ?_, ?_⟩
  · rw [q2]; apply Complex.ext <;> simp [hre]
  · rw [q1]; simp

lemma decomp {X : M2} (hX : X ∈ su2Lie) :
    X = (X 0 0).im • E1 + (X 0 1).re • E2 + (X 0 1).im • E3 := by
  obtain ⟨hre, h11, h10⟩ := mem_entries hX
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [E1, E2, E3, Complex.real_smul, h11, h10] <;> apply Complex.ext <;> simp [hre]

lemma proj1 {X : M2} (hX : X ∈ su2Lie) :
    X + (1/4 : ℝ) • br E1 (br E1 X) = (X 0 0).im • E1 := by
  obtain ⟨hre, h11, h10⟩ := mem_entries hX
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [E1, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul, h11, h10] <;>
    apply Complex.ext <;> simp [hre] <;> ring

lemma proj2 {X : M2} (hX : X ∈ su2Lie) :
    X + (1/4 : ℝ) • br E2 (br E2 X) = (X 0 1).re • E2 := by
  obtain ⟨hre, h11, h10⟩ := mem_entries hX
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [E2, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul, h11, h10] <;>
    apply Complex.ext <;> simp [hre] <;> ring

lemma proj3 {X : M2} (hX : X ∈ su2Lie) :
    X + (1/4 : ℝ) • br E3 (br E3 X) = (X 0 1).im • E3 := by
  obtain ⟨hre, h11, h10⟩ := mem_entries hX
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [E3, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul, h11, h10] <;>
    apply Complex.ext <;> simp [hre] <;> ring

theorem su2Gauge_isSimple : su2Gauge.IsSimple := by
  refine ⟨⟨E1, E1_mem, E2, E2_mem, ?_⟩, ?_⟩
  · show br E1 E2 ≠ 0
    rw [br12]
    intro h
    have := congrFun (congrFun h 0) 1
    simp [E3] at this
  · show ∀ ideal : Submodule ℝ M2, ideal ≤ su2Lie →
        (∀ X ∈ su2Lie, ∀ Y ∈ ideal, X * Y - Y * X ∈ ideal) → ideal = ⊥ ∨ ideal = su2Lie
    intro ideal hle hbr
    have hbr' : ∀ X ∈ su2Lie, ∀ Y ∈ ideal, br X Y ∈ ideal := hbr
    by_cases hbot : ideal = ⊥
    · exact Or.inl hbot
    right
    apply le_antisymm hle
    obtain ⟨Y, hY, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hYl : Y ∈ su2Lie := hle hY
    have twice : ∀ {A : M2}, A ∈ su2Lie → br A (br A Y) ∈ ideal :=
      fun hA => hbr' _ hA _ (hbr' _ hA _ hY)
    have c1 : (Y 0 0).im • E1 ∈ ideal := by
      rw [← proj1 hYl]; exact ideal.add_mem hY (ideal.smul_mem _ (twice E1_mem))
    have c2 : (Y 0 1).re • E2 ∈ ideal := by
      rw [← proj2 hYl]; exact ideal.add_mem hY (ideal.smul_mem _ (twice E2_mem))
    have c3 : (Y 0 1).im • E3 ∈ ideal := by
      rw [← proj3 hYl]; exact ideal.add_mem hY (ideal.smul_mem _ (twice E3_mem))
    have half : ∀ {A B C : M2}, br A B = (2 : ℝ) • C → A ∈ su2Lie → B ∈ ideal → C ∈ ideal := by
      intro A B C h hA hB
      have := ideal.smul_mem (1/2 : ℝ) (hbr' A hA B hB)
      rw [h, smul_smul] at this
      norm_num at this
      exact this
    have of_smul : ∀ {r : ℝ} {A : M2}, r ≠ 0 → r • A ∈ ideal → A ∈ ideal := by
      intro r A hr h
      have := ideal.smul_mem r⁻¹ h
      rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at this
    -- one basis element lies in the ideal, hence all three do
    have all : E1 ∈ ideal ∧ E2 ∈ ideal ∧ E3 ∈ ideal := by
      by_cases a0 : (Y 0 0).im = 0
      · by_cases b0 : (Y 0 1).re = 0
        · by_cases c0 : (Y 0 1).im = 0
          · exfalso; apply hY0
            rw [decomp hYl, a0, b0, c0]; simp
          · have h3 := of_smul c0 c3
            have h1 := half br23 E2_mem h3
            exact ⟨h1, half br31 E3_mem h1, h3⟩
        · have h2 := of_smul b0 c2
          have h3 := half br12 E1_mem h2
          exact ⟨half br23 E2_mem h3, h2, h3⟩
      · have h1 := of_smul a0 c1
        have h2 := half br31 E3_mem h1
        exact ⟨h1, h2, half br12 E1_mem h2⟩
    intro X hX
    rw [decomp hX]
    exact ideal.add_mem (ideal.add_mem (ideal.smul_mem _ all.1) (ideal.smul_mem _ all.2.1))
      (ideal.smul_mem _ all.2.2)

/-- Non-vacuity of the existence statement: a compact simple gauge group exists. -/
theorem exists_simple_gauge : ∃ g : GaugeGroup, g.IsSimple := ⟨su2Gauge, su2Gauge_isSimple⟩

end YangMills.EX02
