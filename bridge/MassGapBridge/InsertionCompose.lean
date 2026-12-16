import MassGapBridge.InsertionReflection

/-!
# Phase 2.3c, item 4 — composition of adjacent slabs (O-2.3b-3)

Two slabs of widths `m₁` and `m₂` sharing the boundary slice `c` (no temporal gap between
them) compose into one slab of width `M = m₁ + (m₂ + 1)`:

  `A_F ∘ A_G = A_{F ⊠ G}`,  `(F ⊠ G)(V, W) = F(V|_{[0, m₁+1]}, W|_{[0, m₁]}) ·
                                               G(V|_{[m₁+1, M+1]}, W|_{[m₁+1, M]})`.

The shared slice `c` becomes an interior slice of the composite slab and is integrated with
`sHaar`. With `F = 1` or `G = 1` this covers `K^u A_F`, `A_F K^v` (`slabOp_one`), so any word
in slab operators and powers of `T` is a single slab operator. No seed is used.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5

noncomputable section

namespace MassGapBridge.Slab

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}
local notation "SConfig" => YangMillsMassGap.R5.SConfigG G
local notation "TConfig" => YangMillsMassGap.R5.TConfigG G
local notation "slabWeight" => slabWeightG G
local notation "slabKer" => slabKerG G
local notation "slabMeasure" => slabMeasureG G
local notation "sHaar" => YangMillsMassGap.R5.sHaarG G
local notation "tHaar" => YangMillsMassGap.R5.tHaarG G
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-! ## Index bookkeeping -/

section Index

variable {X : Type*}

theorem path_eval_zero {m : ℕ} (a : X) (z : Fin m → X) (b : X) (h : 0 < m + 2) :
    (Fin.cons a (Fin.snoc z b) : Fin (m + 2) → X) ⟨0, h⟩ = a := rfl

theorem path_eval_mid {m : ℕ} (a : X) (z : Fin m → X) (b : X) (k : ℕ) (hk : k < m) :
    (Fin.cons a (Fin.snoc z b) : Fin (m + 2) → X) ⟨k + 1, by omega⟩ = z ⟨k, hk⟩ := by
  have e : (⟨k + 1, by omega⟩ : Fin (m + 2)) = (Fin.castSucc (⟨k, hk⟩ : Fin m)).succ :=
    Fin.ext (by simp)
  rw [e, Fin.cons_succ, Fin.snoc_castSucc]

theorem path_eval_last {m : ℕ} (a : X) (z : Fin m → X) (b : X) :
    (Fin.cons a (Fin.snoc z b) : Fin (m + 2) → X) ⟨m + 1, by omega⟩ = b := by
  have e : (⟨m + 1, by omega⟩ : Fin (m + 2)) = (Fin.last m).succ := Fin.ext (by simp)
  rw [e, Fin.cons_succ, Fin.snoc_last]

theorem append_eval_left {a b : ℕ} (u : Fin a → X) (v : Fin b → X) (k : ℕ) (hk : k < a) :
    (Fin.append u v : Fin (a + b) → X) ⟨k, by omega⟩ = u ⟨k, hk⟩ := by
  have e : (⟨k, by omega⟩ : Fin (a + b)) = Fin.castAdd b (⟨k, hk⟩ : Fin a) := Fin.ext rfl
  rw [e, Fin.append_left]

theorem append_eval_right {a b : ℕ} (u : Fin a → X) (v : Fin b → X) (k : ℕ) (hk : k < b) :
    (Fin.append u v : Fin (a + b) → X) ⟨a + k, by omega⟩ = v ⟨k, hk⟩ := by
  have e : (⟨a + k, by omega⟩ : Fin (a + b)) = Fin.natAdd a (⟨k, hk⟩ : Fin b) := Fin.ext rfl
  rw [e, Fin.append_right]

theorem cons_eval_zero {k : ℕ} (c : X) (z : Fin k → X) (h : 0 < k + 1) :
    (Fin.cons c z : Fin (k + 1) → X) ⟨0, h⟩ = c := rfl

theorem cons_eval_succ {k : ℕ} (c : X) (z : Fin k → X) (j : ℕ) (hj : j < k) :
    (Fin.cons c z : Fin (k + 1) → X) ⟨j + 1, by omega⟩ = z ⟨j, hj⟩ := by
  have e : (⟨j + 1, by omega⟩ : Fin (k + 1)) = (⟨j, hj⟩ : Fin k).succ := Fin.ext rfl
  rw [e, Fin.cons_succ]

end Index

/-! ## Splitting a composite slab -/

/-- Join of temporal layers: `m₁ + 1` layers, then `m₂ + 1` layers. -/
def joinW {m₁ m₂ : ℕ} (W₁ : Fin (m₁ + 1) → TConfig S) (W₂ : Fin (m₂ + 1) → TConfig S) :
    Fin (m₁ + (m₂ + 1) + 1) → TConfig S :=
  fun i => Fin.append W₁ W₂ (Fin.cast (show m₁ + (m₂ + 1) + 1 = m₁ + 1 + (m₂ + 1) by omega) i)

/-- Left part of a composite slab observable argument. -/
def splitL {m₁ m₂ : ℕ} (x : SlabObs G S (m₁ + (m₂ + 1))) : SlabObs G S m₁ :=
  (fun t => x.1 ⟨t.val, by omega⟩, fun t => x.2 ⟨t.val, by omega⟩)

/-- Right part of a composite slab observable argument. -/
def splitR {m₁ m₂ : ℕ} (x : SlabObs G S (m₁ + (m₂ + 1))) : SlabObs G S m₂ :=
  (fun t => x.1 ⟨t.val + (m₁ + 1), by omega⟩, fun t => x.2 ⟨t.val + (m₁ + 1), by omega⟩)

/-- **Composite observable** `(F ⊠ G)(x) = F(x|left) · G(x|right)`. -/
def prodObs {m₁ m₂ : ℕ} (F : SlabObs G S m₁ → ℝ) (F' : SlabObs G S m₂ → ℝ)
    (x : SlabObs G S (m₁ + (m₂ + 1))) : ℝ :=
  F (splitL x) * F' (splitR x)

omit [∀ k, NeZero (S k)] in
theorem splitL_path {m₁ m₂ : ℕ} (a c b : SConfig S) (z₁ : Fin m₁ → SConfig S)
    (z₂ : Fin m₂ → SConfig S) (W₁ : Fin (m₁ + 1) → TConfig S) (W₂ : Fin (m₂ + 1) → TConfig S) :
    splitL (m₂ := m₂) (path a (Fin.append z₁ (Fin.cons c z₂)) b, joinW W₁ W₂) =
      (path a z₁ c, W₁) := by
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
  · obtain ⟨k, hk⟩ := t
    show (Fin.cons a (Fin.snoc (Fin.append z₁ (Fin.cons c z₂)) b) : Fin (m₁ + (m₂ + 1) + 2) → _)
        ⟨k, by omega⟩ = (Fin.cons a (Fin.snoc z₁ c) : Fin (m₁ + 2) → _) ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rfl
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rcases Nat.lt_or_ge j m₁ with hj | hj
    · rw [path_eval_mid _ _ _ j (by omega), path_eval_mid _ _ _ j hj, append_eval_left _ _ j hj]
    · have hjm : j = m₁ := by omega
      subst j
      rw [path_eval_mid _ _ _ m₁ (by omega), path_eval_last]
      have e : (⟨m₁, by omega⟩ : Fin (m₁ + (m₂ + 1))) = ⟨m₁ + 0, by omega⟩ := rfl
      rw [e, append_eval_right _ _ 0 (by omega)]
      rfl
  · obtain ⟨k, hk⟩ := t
    show Fin.append W₁ W₂ (Fin.cast (show m₁ + (m₂ + 1) + 1 = m₁ + 1 + (m₂ + 1) by omega) ⟨k, by omega⟩) = W₁ ⟨k, hk⟩
    exact append_eval_left W₁ W₂ k hk

omit [∀ k, NeZero (S k)] in
theorem splitR_path {m₁ m₂ : ℕ} (a c b : SConfig S) (z₁ : Fin m₁ → SConfig S)
    (z₂ : Fin m₂ → SConfig S) (W₁ : Fin (m₁ + 1) → TConfig S) (W₂ : Fin (m₂ + 1) → TConfig S) :
    splitR (m₂ := m₂) (path a (Fin.append z₁ (Fin.cons c z₂)) b, joinW W₁ W₂) =
      (path c z₂ b, W₂) := by
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
  · obtain ⟨k, hk⟩ := t
    show (Fin.cons a (Fin.snoc (Fin.append z₁ (Fin.cons c z₂)) b) : Fin (m₁ + (m₂ + 1) + 2) → _)
        ⟨k + (m₁ + 1), by omega⟩ = (Fin.cons c (Fin.snoc z₂ b) : Fin (m₂ + 2) → _) ⟨k, hk⟩
    have e0 : (⟨k + (m₁ + 1), by omega⟩ : Fin (m₁ + (m₂ + 1) + 2)) =
        ⟨(m₁ + k) + 1, by omega⟩ := Fin.ext (by simp only; omega)
    rw [e0]
    rcases Nat.lt_or_ge k (m₂ + 1) with hk' | hk'
    · rw [path_eval_mid _ _ _ (m₁ + k) (by omega), append_eval_right _ _ k hk']
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rfl
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [cons_eval_succ _ _ j (by omega), path_eval_mid _ _ _ j (by omega)]
    · obtain rfl : k = m₂ + 1 := by omega
      have e1 : (⟨m₁ + (m₂ + 1) + 1, by omega⟩ : Fin (m₁ + (m₂ + 1) + 2)) =
          ⟨m₁ + (m₂ + 1) + 1, by omega⟩ := rfl
      rw [e1, path_eval_last, path_eval_last]
  · obtain ⟨k, hk⟩ := t
    show Fin.append W₁ W₂ (Fin.cast (show m₁ + (m₂ + 1) + 1 = m₁ + 1 + (m₂ + 1) by omega) ⟨k + (m₁ + 1), by omega⟩) = W₂ ⟨k, hk⟩
    have e : (Fin.cast (show m₁ + (m₂ + 1) + 1 = m₁ + 1 + (m₂ + 1) by omega) ⟨k + (m₁ + 1), by omega⟩ : Fin (m₁ + 1 + (m₂ + 1))) =
        ⟨(m₁ + 1) + k, by omega⟩ := Fin.ext (by simp only [Fin.val_cast]; omega)
    rw [e, append_eval_right W₁ W₂ k hk]


/-! ## Generic measure-theoretic tools -/

section GenericTools

variable {X : Type*} [MeasurableSpace X]

theorem abs_mul_le_of {a b C₁ C₂ : ℝ} (h₁ : |a| ≤ C₁) (h₂ : |b| ≤ C₂) : |a * b| ≤ C₁ * C₂ := by
  rw [abs_mul]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

theorem integrable_of_bdd (ν : Measure X) [IsFiniteMeasure ν] {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hC x))

theorem abs_integral_le_of_bdd (ν : Measure X) [IsProbabilityMeasure ν] {f : X → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : |∫ x, f x ∂ν| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := ν)
    (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hC x))
  rw [probReal_univ, mul_one] at h
  rw [← Real.norm_eq_abs]
  exact h

theorem measurePreserving_cons_pair (μ : Measure X) [IsProbabilityMeasure μ] {k : ℕ} :
    MeasurePreserving (fun p : X × (Fin k → X) => (Fin.cons p.1 p.2 : Fin (k + 1) → X))
      (μ.prod (Measure.pi fun _ : Fin k => μ)) (Measure.pi fun _ : Fin (k + 1) => μ) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).symm
  have hf : (fun p : X × (Fin k → X) => (Fin.cons p.1 p.2 : Fin (k + 1) → X)) =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => X) 0).symm := by
    funext p
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero', Equiv.coe_fn_mk]
  rw [hf]
  exact h

theorem measurePreserving_append (μ : Measure X) [IsProbabilityMeasure μ] {a b : ℕ} :
    MeasurePreserving (fun p : (Fin a → X) × (Fin b → X) => (Fin.append p.1 p.2 : Fin (a + b) → X))
      ((Measure.pi fun _ : Fin a => μ).prod (Measure.pi fun _ : Fin b => μ))
      (Measure.pi fun _ : Fin (a + b) => μ) := by
  let e : (Fin (a + b) → X) ≃ᵐ (Fin a → X) × (Fin b → X) :=
    (MeasurableEquiv.piCongrLeft (fun _ => X) finSumFinEquiv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin a ⊕ Fin b => X)
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin (a + b) => μ) finSumFinEquiv
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => μ)
  have h : MeasurePreserving e (Measure.pi fun _ : Fin (a + b) => μ)
      ((Measure.pi fun _ : Fin a => μ).prod (Measure.pi fun _ : Fin b => μ)) := h2.comp h1.symm
  have hf : (fun p : (Fin a → X) × (Fin b → X) => (Fin.append p.1 p.2 : Fin (a + b) → X)) =
      ⇑e.symm := by
    funext p i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [e, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    · simp [e, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [hf]
  exact h.symm e

theorem measurePreserving_cast_pi (μ : Measure X) [IsProbabilityMeasure μ] {n n' : ℕ}
    (h : n = n') :
    MeasurePreserving (fun y : Fin n' → X => fun i : Fin n => y (Fin.cast h i))
      (Measure.pi fun _ : Fin n' => μ) (Measure.pi fun _ : Fin n => μ) := by
  subst h
  exact MeasurePreserving.id _

end GenericTools

section GenericFubini

variable {X Z₁ Z₂ W₁ W₂ : Type*} [MeasurableSpace X] [MeasurableSpace Z₁] [MeasurableSpace Z₂]
  [MeasurableSpace W₁] [MeasurableSpace W₂]

/-- **Fubini rearrangement.** Integrating `f₁(c, z₁, w₁) f₂(c, z₂, w₂)` over all five variables,
with `c` the shared variable, equals `∫ c, (∫ f₁(c,·,·)) (∫ f₂(c,·,·)) dc`. -/
theorem integral_rearrange_mul (μ : Measure X) (ζ₁ : Measure Z₁) (ζ₂ : Measure Z₂)
    (ω₁ : Measure W₁) (ω₂ : Measure W₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ζ₁]
    [IsProbabilityMeasure ζ₂] [IsProbabilityMeasure ω₁] [IsProbabilityMeasure ω₂]
    {f₁ : X → Z₁ → W₁ → ℝ} {f₂ : X → Z₂ → W₂ → ℝ}
    (hf₁ : Measurable fun q : (X × Z₁) × W₁ => f₁ q.1.1 q.1.2 q.2)
    (hf₂ : Measurable fun q : (X × Z₂) × W₂ => f₂ q.1.1 q.1.2 q.2)
    {C₁ C₂ : ℝ} (hC₁ : ∀ c z w, |f₁ c z w| ≤ C₁) (hC₂ : ∀ c z w, |f₂ c z w| ≤ C₂) :
    ∫ q, f₁ q.1.2.1 q.1.1 q.2.1 * f₂ q.1.2.1 q.1.2.2 q.2.2
        ∂((ζ₁.prod (μ.prod ζ₂)).prod (ω₁.prod ω₂)) =
      ∫ c, (∫ p, f₁ c p.1 p.2 ∂(ζ₁.prod ω₁)) * (∫ p, f₂ c p.1 p.2 ∂(ζ₂.prod ω₂)) ∂μ := by
  -- temporal integrals
  have ht₁ : Measurable fun p : X × Z₁ => ∫ w, f₁ p.1 p.2 w ∂ω₁ :=
    (hf₁.stronglyMeasurable.integral_prod_right' (ν := ω₁)).measurable
  have ht₂ : Measurable fun p : X × Z₂ => ∫ w, f₂ p.1 p.2 w ∂ω₂ :=
    (hf₂.stronglyMeasurable.integral_prod_right' (ν := ω₂)).measurable
  have hT₂ : Measurable fun c : X => ∫ z, ∫ w, f₂ c z w ∂ω₂ ∂ζ₂ :=
    (ht₂.stronglyMeasurable.integral_prod_right' (ν := ζ₂)).measurable
  have hb₁ : ∀ c z, |∫ w, f₁ c z w ∂ω₁| ≤ C₁ := fun c z => abs_integral_le_of_bdd ω₁ (hC₁ c z)
  have hb₂ : ∀ c z, |∫ w, f₂ c z w ∂ω₂| ≤ C₂ := fun c z => abs_integral_le_of_bdd ω₂ (hC₂ c z)
  have hB₂ : ∀ c, |∫ z, ∫ w, f₂ c z w ∂ω₂ ∂ζ₂| ≤ C₂ := fun c => abs_integral_le_of_bdd ζ₂ (hb₂ c)
  -- integrability side conditions
  have hJ : Integrable (fun q : (Z₁ × (X × Z₂)) × (W₁ × W₂) =>
      f₁ q.1.2.1 q.1.1 q.2.1 * f₂ q.1.2.1 q.1.2.2 q.2.2)
      ((ζ₁.prod (μ.prod ζ₂)).prod (ω₁.prod ω₂)) :=
    integrable_of_bdd _
      ((hf₁.comp (by fun_prop : Measurable fun q : (Z₁ × (X × Z₂)) × (W₁ × W₂) =>
          ((q.1.2.1, q.1.1), q.2.1))).mul
        (hf₂.comp (by fun_prop : Measurable fun q : (Z₁ × (X × Z₂)) × (W₁ × W₂) =>
          ((q.1.2.1, q.1.2.2), q.2.2))))
      (fun q => abs_mul_le_of (hC₁ _ _ _) (hC₂ _ _ _))
  have hK : Integrable (fun x : Z₁ × (X × Z₂) =>
      (∫ w, f₁ x.2.1 x.1 w ∂ω₁) * ∫ w, f₂ x.2.1 x.2.2 w ∂ω₂) (ζ₁.prod (μ.prod ζ₂)) :=
    integrable_of_bdd _
      ((ht₁.comp (by fun_prop : Measurable fun x : Z₁ × (X × Z₂) => (x.2.1, x.1))).mul
        (ht₂.comp (by fun_prop : Measurable fun x : Z₁ × (X × Z₂) => (x.2.1, x.2.2))))
      (fun x => abs_mul_le_of (hb₁ _ _) (hb₂ _ _))
  have hK' : ∀ z : Z₁, Integrable (fun y : X × Z₂ =>
      (∫ w, f₁ y.1 z w ∂ω₁) * ∫ w, f₂ y.1 y.2 w ∂ω₂) (μ.prod ζ₂) := fun z =>
    integrable_of_bdd _
      ((ht₁.comp (by fun_prop : Measurable fun y : X × Z₂ => (y.1, z))).mul ht₂)
      (fun y => abs_mul_le_of (hb₁ _ _) (hb₂ _ _))
  have hL : Integrable (Function.uncurry fun (z : Z₁) (c : X) =>
      (∫ w, f₁ c z w ∂ω₁) * ∫ z', ∫ w, f₂ c z' w ∂ω₂ ∂ζ₂) (ζ₁.prod μ) :=
    integrable_of_bdd _
      ((ht₁.comp (by fun_prop : Measurable fun x : Z₁ × X => (x.2, x.1))).mul
        (hT₂.comp measurable_snd))
      (fun x => abs_mul_le_of (hb₁ _ _) (hB₂ _))
  have hI₁ : ∀ c : X, Integrable (fun p : Z₁ × W₁ => f₁ c p.1 p.2) (ζ₁.prod ω₁) := fun c =>
    integrable_of_bdd _ (hf₁.comp (by fun_prop : Measurable fun p : Z₁ × W₁ => ((c, p.1), p.2)))
      (fun p => hC₁ _ _ _)
  have hI₂ : ∀ c : X, Integrable (fun p : Z₂ × W₂ => f₂ c p.1 p.2) (ζ₂.prod ω₂) := fun c =>
    integrable_of_bdd _ (hf₂.comp (by fun_prop : Measurable fun p : Z₂ × W₂ => ((c, p.1), p.2)))
      (fun p => hC₂ _ _ _)
  calc ∫ q, f₁ q.1.2.1 q.1.1 q.2.1 * f₂ q.1.2.1 q.1.2.2 q.2.2
          ∂((ζ₁.prod (μ.prod ζ₂)).prod (ω₁.prod ω₂))
      = ∫ x, (∫ w, f₁ x.2.1 x.1 w ∂ω₁) * (∫ w, f₂ x.2.1 x.2.2 w ∂ω₂) ∂(ζ₁.prod (μ.prod ζ₂)) := by
        rw [integral_prod _ hJ]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
          integral_prod_mul (fun w => f₁ x.2.1 x.1 w) (fun w => f₂ x.2.1 x.2.2 w))
    _ = ∫ z, ∫ c, (∫ w, f₁ c z w ∂ω₁) * ∫ z', ∫ w, f₂ c z' w ∂ω₂ ∂ζ₂ ∂μ ∂ζ₁ := by
        rw [integral_prod _ hK]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        show ∫ y, (∫ w, f₁ y.1 z w ∂ω₁) * (∫ w, f₂ y.1 y.2 w ∂ω₂) ∂(μ.prod ζ₂) = _
        rw [integral_prod _ (hK' z)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
        dsimp only
        exact integral_const_mul _ _
    _ = ∫ c, ∫ z, (∫ w, f₁ c z w ∂ω₁) * ∫ z', ∫ w, f₂ c z' w ∂ω₂ ∂ζ₂ ∂ζ₁ ∂μ :=
        integral_integral_swap hL
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
        dsimp only
        rw [integral_mul_const, integral_prod _ (hI₁ c), integral_prod _ (hI₂ c)]

end GenericFubini

/-! ## The weight of a composite slab factorizes -/

theorem slabWeight_split (β : ℝ) {m₁ m₂ : ℕ} (x : SlabObs G S (m₁ + (m₂ + 1))) :
    slabWeight β x.1 x.2 =
      slabWeight β (splitL (m₂ := m₂) x).1 (splitL (m₂ := m₂) x).2 *
        slabWeight β (splitR (m₁ := m₁) x).1 (splitR (m₁ := m₁) x).2 := by
  have key : ∀ {A A' C C' : SConfig S} {B B' : TConfig S}, A = A' → B = B' → C = C' →
      rho β A B C = rho β A' B' C' := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  unfold slabWeightG
  rw [← Fin.prod_congr' (fun t : Fin (m₁ + (m₂ + 1) + 1) =>
      rho β (x.1 t.castSucc) (x.2 t) (x.1 t.succ)) (show m₁ + 1 + (m₂ + 1) = _ by omega),
    Fin.prod_univ_add]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (Finset.prod_congr rfl fun i _ => ?_)
  · exact key (congrArg x.1 (Fin.ext (by simp))) (congrArg x.2 (Fin.ext (by simp)))
      (congrArg x.1 (Fin.ext (by simp)))
  · exact key (congrArg x.1 (Fin.ext (by simp; omega)))
      (congrArg x.2 (Fin.ext (by simp; omega)))
      (congrArg x.1 (Fin.ext (by simp; omega)))

theorem slabWeight_path_join (β : ℝ) {m₁ m₂ : ℕ} (a c b : SConfig S) (z₁ : Fin m₁ → SConfig S)
    (z₂ : Fin m₂ → SConfig S) (W₁ : Fin (m₁ + 1) → TConfig S) (W₂ : Fin (m₂ + 1) → TConfig S) :
    slabWeight β (path a (Fin.append z₁ (Fin.cons c z₂)) b) (joinW W₁ W₂) =
      slabWeight β (path a z₁ c) W₁ * slabWeight β (path c z₂ b) W₂ := by
  have h := slabWeight_split (G := G) β (m₁ := m₁) (m₂ := m₂)
    (path a (Fin.append z₁ (Fin.cons c z₂)) b, joinW W₁ W₂)
  rw [splitL_path, splitR_path] at h
  exact h

/-! ## The composition identity -/

omit [∀ k, NeZero (S k)] in
theorem measurable_splitL {m₁ m₂ : ℕ} :
    Measurable (splitL (G := G) (S := S) (m₁ := m₁) (m₂ := m₂)) :=
  (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp measurable_snd)

omit [∀ k, NeZero (S k)] in
theorem measurable_splitR {m₁ m₂ : ℕ} :
    Measurable (splitR (G := G) (S := S) (m₁ := m₁) (m₂ := m₂)) :=
  (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp measurable_snd)

omit [∀ k, NeZero (S k)] in
theorem measurable_prodObs {m₁ m₂ : ℕ} {F : SlabObs G S m₁ → ℝ} {F' : SlabObs G S m₂ → ℝ}
    (hF : Measurable F) (hF' : Measurable F') : Measurable (prodObs F F') :=
  (hF.comp measurable_splitL).mul (hF'.comp measurable_splitR)

omit [∀ k, NeZero (S k)] in
theorem abs_prodObs_le {m₁ m₂ : ℕ} {F : SlabObs G S m₁ → ℝ} {F' : SlabObs G S m₂ → ℝ}
    {C C' : ℝ} (hC : ∀ x, |F x| ≤ C) (hC' : ∀ x, |F' x| ≤ C')
    (x : SlabObs G S (m₁ + (m₂ + 1))) : |prodObs F F' x| ≤ C * C' :=
  abs_mul_le_of (hC _) (hC' _)

/-- **Kernel of a composite slab.** `k_{F ⊠ F'} = k_F ⋆ k_{F'}`: the shared boundary slice of two
adjacent slabs is integrated against `sHaar`. -/
theorem slabKer_prodObs {β : ℝ} (hβ : 0 ≤ β) {m₁ m₂ : ℕ} {F : SlabObs G S m₁ → ℝ}
    {F' : SlabObs G S m₂ → ℝ} (hF : Measurable F) (hF' : Measurable F') {C C' : ℝ}
    (hC : ∀ x, |F x| ≤ C) (hC' : ∀ x, |F' x| ≤ C') (p : SConfig S × SConfig S) :
    slabKer β (prodObs F F') p = kcomp (slabKer β F) (slabKer β F') p := by
  obtain ⟨a, b⟩ := p
  have hZ := (measurePreserving_append (YangMillsMassGap.R5.sHaarG G (S := S))
      (a := m₁) (b := m₂ + 1)).comp
    ((MeasurePreserving.id (Measure.pi fun _ : Fin m₁ => YangMillsMassGap.R5.sHaarG G (S := S))).prod
      (measurePreserving_cons_pair (YangMillsMassGap.R5.sHaarG G (S := S)) (k := m₂)))
  have hW := (measurePreserving_cast_pi (YangMillsMassGap.R5.tHaarG G (S := S))
      (show m₁ + (m₂ + 1) + 1 = m₁ + 1 + (m₂ + 1) by omega)).comp
    (measurePreserving_append (YangMillsMassGap.R5.tHaarG G (S := S)) (a := m₁ + 1) (b := m₂ + 1))
  have hΦ : MeasurePreserving
      (fun q : ((Fin m₁ → SConfig S) × (SConfig S × (Fin m₂ → SConfig S))) ×
          ((Fin (m₁ + 1) → TConfig S) × (Fin (m₂ + 1) → TConfig S)) =>
        ((Fin.append q.1.1 (Fin.cons q.1.2.1 q.1.2.2) : Fin (m₁ + (m₂ + 1)) → SConfig S),
          joinW q.2.1 q.2.2))
      (((Measure.pi fun _ : Fin m₁ => YangMillsMassGap.R5.sHaarG G (S := S)).prod
          ((YangMillsMassGap.R5.sHaarG G (S := S)).prod
            (Measure.pi fun _ : Fin m₂ => YangMillsMassGap.R5.sHaarG G (S := S)))).prod
        ((Measure.pi fun _ : Fin (m₁ + 1) => YangMillsMassGap.R5.tHaarG G (S := S)).prod
          (Measure.pi fun _ : Fin (m₂ + 1) => YangMillsMassGap.R5.tHaarG G (S := S))))
      (slabMeasure (m₁ + (m₂ + 1))) :=
    hZ.prod hW
  have hg : Measurable fun z : SlabVar G S (m₁ + (m₂ + 1)) =>
      prodObs F F' (path a z.1 b, z.2) * slabWeight β (path a z.1 b) z.2 :=
    (measurable_slabIntegrand β (measurable_prodObs hF hF')).comp
      (by fun_prop : Measurable fun z : SlabVar G S (m₁ + (m₂ + 1)) => ((a, b), z))
  have hf₁ : Measurable fun q : (SConfig S × (Fin m₁ → SConfig S)) × (Fin (m₁ + 1) → TConfig S) =>
      F (path a q.1.2 q.1.1, q.2) * slabWeight β (path a q.1.2 q.1.1) q.2 :=
    (measurable_slabIntegrand β hF).comp (by fun_prop :
      Measurable fun q : (SConfig S × (Fin m₁ → SConfig S)) × (Fin (m₁ + 1) → TConfig S) =>
        ((a, q.1.1), (q.1.2, q.2)))
  have hf₂ : Measurable fun q : (SConfig S × (Fin m₂ → SConfig S)) × (Fin (m₂ + 1) → TConfig S) =>
      F' (path q.1.1 q.1.2 b, q.2) * slabWeight β (path q.1.1 q.1.2 b) q.2 :=
    (measurable_slabIntegrand β hF').comp (by fun_prop :
      Measurable fun q : (SConfig S × (Fin m₂ → SConfig S)) × (Fin (m₂ + 1) → TConfig S) =>
        ((q.1.1, b), (q.1.2, q.2)))
  have hw : ∀ {m : ℕ} (V : Fin (m + 2) → SConfig S) (W : Fin (m + 1) → TConfig S),
      |slabWeight β V W| ≤ 1 := fun V W => by
    rw [abs_of_nonneg (slabWeight_nonneg β V W)]; exact slabWeight_le_one hβ V W
  show ∫ z, prodObs F F' (path a z.1 b, z.2) * slabWeight β (path a z.1 b) z.2
      ∂(slabMeasure (m₁ + (m₂ + 1))) =
    ∫ c, slabKer β F (a, c) * slabKer β F' (c, b) ∂(YangMillsMassGap.R5.sHaarG G (S := S))
  rw [← hΦ.map_eq, integral_map hΦ.measurable.aemeasurable hg.aestronglyMeasurable]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)).trans
    (integral_rearrange_mul (YangMillsMassGap.R5.sHaarG G (S := S))
      (Measure.pi fun _ : Fin m₁ => YangMillsMassGap.R5.sHaarG G (S := S))
      (Measure.pi fun _ : Fin m₂ => YangMillsMassGap.R5.sHaarG G (S := S))
      (Measure.pi fun _ : Fin (m₁ + 1) => YangMillsMassGap.R5.tHaarG G (S := S))
      (Measure.pi fun _ : Fin (m₂ + 1) => YangMillsMassGap.R5.tHaarG G (S := S))
      (f₁ := fun c z W => F (path a z c, W) * slabWeight β (path a z c) W)
      (f₂ := fun c z W => F' (path c z b, W) * slabWeight β (path c z b) W)
      hf₁ hf₂ (fun _ _ _ => abs_mul_le_of (hC _) (hw _ _))
      (fun _ _ _ => abs_mul_le_of (hC' _) (hw _ _)))
  obtain ⟨⟨z₁, c, z₂⟩, W₁, W₂⟩ := q
  show prodObs F F' (path a (Fin.append z₁ (Fin.cons c z₂)) b, joinW W₁ W₂) *
      slabWeight β (path a (Fin.append z₁ (Fin.cons c z₂)) b) (joinW W₁ W₂) =
    (F (path a z₁ c, W₁) * slabWeight β (path a z₁ c) W₁) *
      (F' (path c z₂ b, W₂) * slabWeight β (path c z₂ b) W₂)
  rw [slabWeight_path_join, prodObs, splitL_path, splitR_path]
  ring

/-- **Composition of adjacent slabs (O-2.3b-3).** `A_F ∘ A_{F'} = A_{F ⊠ F'}`, with no temporal
gap between the two slabs: the shared slice becomes an interior slice of the composite slab. -/
theorem slabOp_comp {β : ℝ} (hβ : 0 ≤ β) {m₁ m₂ : ℕ} {F : SlabObs G S m₁ → ℝ}
    {F' : SlabObs G S m₂ → ℝ} (hF : Measurable F) (hF' : Measurable F') {C C' : ℝ}
    (hC : ∀ x, |F x| ≤ C) (hC' : ∀ x, |F' x| ≤ C') :
    (slabOp hβ hF hC).comp (slabOp hβ hF' hC') =
      slabOp hβ (measurable_prodObs hF hF') (abs_prodObs_le hC hC') := by
  unfold slabOp
  rw [kOp_comp]
  exact kOp_congr (funext fun p => (slabKer_prodObs hβ hF hF' hC hC' p).symm) _ _ _ _

/-- `T^{m₁+1} ∘ A_{F'}` is a single slab operator (the left slab carries `F = 1`). -/
theorem pow_comp_slabOp {β : ℝ} (hβ : 0 ≤ β) (m₁ : ℕ) {m₂ : ℕ} {F' : SlabObs G S m₂ → ℝ}
    (hF' : Measurable F') {C' : ℝ} (hC' : ∀ x, |F' x| ≤ C') :
    ((YangMillsMassGap.R5.transferOpG G (S := S) hβ) ^ (m₁ + 1)).comp (slabOp hβ hF' hC') =
      slabOp hβ (measurable_prodObs (measurable_const : Measurable fun _ : SlabObs G S m₁ => (1 : ℝ)) hF')
        (abs_prodObs_le (C := 1) (fun _ => by simp) hC') := by
  rw [← slabOp_one hβ m₁]
  exact slabOp_comp hβ _ hF' _ hC'

/-- `A_F ∘ T^{m₂+1}` is a single slab operator (the right slab carries `F' = 1`). -/
theorem slabOp_comp_pow {β : ℝ} (hβ : 0 ≤ β) {m₁ : ℕ} (m₂ : ℕ) {F : SlabObs G S m₁ → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    (slabOp hβ hF hC).comp ((YangMillsMassGap.R5.transferOpG G (S := S) hβ) ^ (m₂ + 1)) =
      slabOp hβ (measurable_prodObs hF (measurable_const : Measurable fun _ : SlabObs G S m₂ => (1 : ℝ)))
        (abs_prodObs_le (C' := 1) hC (fun _ => by simp)) := by
  rw [← slabOp_one hβ m₂]
  exact slabOp_comp hβ hF _ hC _

/-! ## Complex observables -/

/-- `A_H = A_{F₁} - A_{F₂}` whenever `H = F₁ - F₂` pointwise. -/
theorem slabOp_eq_sub {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {H F₁ F₂ : SlabObs G S m → ℝ}
    (hH : Measurable H) (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ x, |H x| ≤ C₀) (hC₁ : ∀ x, |F₁ x| ≤ C₁) (hC₂ : ∀ x, |F₂ x| ≤ C₂)
    (e : ∀ x, H x = F₁ x - F₂ x) :
    slabOp hβ hH hC₀ = slabOp hβ hF₁ hC₁ - slabOp hβ hF₂ hC₂ := by
  have e' : F₁ = H + F₂ := funext fun x => by rw [Pi.add_apply, e]; ring
  subst e'
  have h : slabOp hβ hF₁ hC₁ = slabOp hβ (hH.add hF₂) (abs_add_le_of hC₀ hC₂) :=
    kOp_congr rfl _ _ _ _
  rw [h, slabOp_add hβ hH hF₂ hC₀ hC₂, add_sub_cancel_right]

/-- `A_H = A_{F₁} + A_{F₂}` whenever `H = F₁ + F₂` pointwise. -/
theorem slabOp_eq_add {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {H F₁ F₂ : SlabObs G S m → ℝ}
    (hH : Measurable H) (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ x, |H x| ≤ C₀) (hC₁ : ∀ x, |F₁ x| ≤ C₁) (hC₂ : ∀ x, |F₂ x| ≤ C₂)
    (e : ∀ x, H x = F₁ x + F₂ x) :
    slabOp hβ hH hC₀ = slabOp hβ hF₁ hC₁ + slabOp hβ hF₂ hC₂ := by
  have e' : H = F₁ + F₂ := funext e
  subst e'
  rw [← slabOp_add hβ hF₁ hF₂ hC₁ hC₂]
  exact kOp_congr rfl _ _ _ _

/-- Complex composite observable `(F ⊠ F')(x) = F(x|left) · F'(x|right)`. -/
def prodObsC {m₁ m₂ : ℕ} (F : SlabObs G S m₁ → ℂ) (F' : SlabObs G S m₂ → ℂ)
    (x : SlabObs G S (m₁ + (m₂ + 1))) : ℂ :=
  F (splitL x) * F' (splitR x)

omit [∀ k, NeZero (S k)] in
theorem measurable_prodObsC {m₁ m₂ : ℕ} {F : SlabObs G S m₁ → ℂ} {F' : SlabObs G S m₂ → ℂ}
    (hF : Measurable F) (hF' : Measurable F') : Measurable (prodObsC F F') :=
  (hF.comp measurable_splitL).mul (hF'.comp measurable_splitR)

omit [∀ k, NeZero (S k)] in
theorem norm_prodObsC_le {m₁ m₂ : ℕ} {F : SlabObs G S m₁ → ℂ} {F' : SlabObs G S m₂ → ℂ}
    {C C' : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) (hC' : ∀ x, ‖F' x‖ ≤ C')
    (x : SlabObs G S (m₁ + (m₂ + 1))) : ‖prodObsC F F' x‖ ≤ C * C' := by
  unfold prodObsC
  rw [norm_mul]
  exact mul_le_mul (hC _) (hC' _) (norm_nonneg _) ((norm_nonneg _).trans (hC (splitL x)))

/-- **Composition of adjacent slabs, complex observables.**
`A_F ∘ A_{F'} = A_{F ⊠ F'}` for complex `F, F'`. -/
theorem slabOpC_comp {β : ℝ} (hβ : 0 ≤ β) {m₁ m₂ : ℕ} {F : SlabObs G S m₁ → ℂ}
    {F' : SlabObs G S m₂ → ℂ} (hF : Measurable F) (hF' : Measurable F') {C C' : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) (hC' : ∀ x, ‖F' x‖ ≤ C') :
    (slabOpC hβ hF hC).comp (slabOpC hβ hF' hC') =
      slabOpC hβ (measurable_prodObsC hF hF') (norm_prodObsC_le hC hC') := by
  have hr := Complex.measurable_re.comp hF
  have hi := Complex.measurable_im.comp hF
  have hr' := Complex.measurable_re.comp hF'
  have hi' := Complex.measurable_im.comp hF'
  have bR := abs_re_le_of hC
  have bI := abs_im_le_of hC
  have bR' := abs_re_le_of hC'
  have bI' := abs_im_le_of hC'
  have eRe : ∀ x, (Complex.re ∘ prodObsC F F') x =
      prodObs (Complex.re ∘ F) (Complex.re ∘ F') x - prodObs (Complex.im ∘ F) (Complex.im ∘ F') x :=
    fun x => Complex.mul_re _ _
  have eIm : ∀ x, (Complex.im ∘ prodObsC F F') x =
      prodObs (Complex.re ∘ F) (Complex.im ∘ F') x + prodObs (Complex.im ∘ F) (Complex.re ∘ F') x :=
    fun x => Complex.mul_im _ _
  unfold slabOpC
  rw [slabOp_eq_sub hβ _ (measurable_prodObs hr hr') (measurable_prodObs hi hi') _
      (abs_prodObs_le bR bR') (abs_prodObs_le bI bI') eRe,
    slabOp_eq_add hβ _ (measurable_prodObs hr hi') (measurable_prodObs hi hr') _
      (abs_prodObs_le bR bI') (abs_prodObs_le bI bR') eIm,
    ← slabOp_comp hβ hr hr' bR bR', ← slabOp_comp hβ hi hi' bI bI',
    ← slabOp_comp hβ hr hi' bR bI', ← slabOp_comp hβ hi hr' bI bR']
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, Complex.I_mul_I,
    neg_one_smul, smul_add]
  abel

end MassGapBridge.Slab
