import YangMillsMassGap.BlockDrift

set_option autoImplicit false

namespace YangMillsMassGap.GaussianScalarBenchmark

/-!
# Bloco G1 — Benchmark Gaussiano Escalar e Obstrução à Contração Síncrona

Nova redação de referência para um campo escalar livre sem massa em uma rede
periódica finita `Site`, sob cubos transladados `V_x = x + I` e acoplamento síncrono.
-/

variable {Site : Type*} [AddCommGroup Site] [Fintype Site] [DecidableEq Site]

/-- Dados geométricos e do núcleo harmônico discreto no cubo de referência. -/
structure ScalarHarmonicData (Site : Type*) [AddCommGroup Site] [Fintype Site] [DecidableEq Site] where
  /-- Conjunto de posições internas `I` do cubo na origem. -/
  I : Finset Site
  /-- Conjunto de posições de fronteira `B` do cubo na origem. -/
  B : Finset Site
  /-- Núcleo harmônico discreto `H(y, z)` de `z ∈ B` para `y ∈ I`. -/
  H : Site → Site → ℝ
  H_nonneg : ∀ y ∈ I, ∀ z ∈ B, 0 ≤ H y z
  /-- Soma unitária por linha: `∑_{z ∈ B} H(y, z) = 1`. -/
  H_row_sum_eq_one : ∀ y ∈ I, (∑ z ∈ B, H y z) = 1

/-- Cubo transladado `V_x = x + I` como `Finset Site`. -/
def translatedCube (D : ScalarHarmonicData Site) (x : Site) : Finset Site :=
  D.I.image (fun y => x + y)

/-- Coeficiente de influência síncrono associado ao cubo transladado `x`. -/
def C_Gauss (D : ScalarHarmonicData Site) (x e e' : Site) : ℝ :=
  if e - x ∈ D.I ∧ e' - x ∈ D.B then D.H (e - x) (e' - x) else 0

/-- Multiplicidade geométrica por translação usando `e' - x ∈ I`. -/
def translationMult (D : ScalarHarmonicData Site) (e' : Site) : ℝ :=
  ∑ x : Site, if e' - x ∈ D.I then (1 : ℝ) else 0

/-- Soma na coluna `e'` da matriz de influências gaussianas (pesos unitários). -/
def gaussianColumn (D : ScalarHarmonicData Site) (e' : Site) : ℝ :=
  ∑ x : Site, ∑ e : Site, if e - x ∈ D.I then C_Gauss D x e e' else 0

/-- 1. Controle Lipschitz do acoplamento síncrono via `H(y, z) ≥ 0`. -/
theorem gaussian_sync_coupling_lipschitz
    (D : ScalarHarmonicData Site) (y : Site) (hy : y ∈ D.I) (η η' : Site → ℝ) :
    |∑ z ∈ D.B, D.H y z * (η z - η' z)|
      ≤ ∑ z ∈ D.B, D.H y z * |η z - η' z| := by
  calc |∑ z ∈ D.B, D.H y z * (η z - η' z)|
      ≤ ∑ z ∈ D.B, |D.H y z * (η z - η' z)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z ∈ D.B, D.H y z * |η z - η' z| := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [abs_mul, abs_of_nonneg (D.H_nonneg y hy z hz)]

/-- 2. A soma na coluna `e'` vale `|I|`. -/
theorem gaussian_column_sum_eq_card (D : ScalarHarmonicData Site) (e' : Site) :
    gaussianColumn D e' = (D.I.card : ℝ) := by
  unfold gaussianColumn
  have h_inner : ∀ x : Site,
      (∑ e : Site, if e - x ∈ D.I then C_Gauss D x e e' else 0)
        = if e' - x ∈ D.B then ∑ y ∈ D.I, D.H y (e' - x) else 0 := by
    intro x
    have h1 : (∑ e : Site, if e - x ∈ D.I then C_Gauss D x e e' else 0)
        = ∑ y : Site, if y ∈ D.I then (if e' - x ∈ D.B then D.H y (e' - x) else 0) else 0 :=
      Fintype.sum_equiv (Equiv.subRight x) _ _ fun e => by
        simp only [C_Gauss, Equiv.subRight_apply]
        by_cases hI : e - x ∈ D.I <;> by_cases hB : e' - x ∈ D.B <;> simp [hI, hB]
    rw [h1, Finset.sum_ite_mem_eq]
    by_cases hB : e' - x ∈ D.B <;> simp [hB]
  simp_rw [h_inner]
  have h2 : (∑ x : Site, if e' - x ∈ D.B then ∑ y ∈ D.I, D.H y (e' - x) else 0)
      = ∑ z : Site, if z ∈ D.B then ∑ y ∈ D.I, D.H y z else 0 :=
    Fintype.sum_equiv (Equiv.subLeft e') _ _ fun _ => rfl
  rw [h2, Finset.sum_ite_mem_eq, Finset.sum_comm]
  have h_ones : (∑ y ∈ D.I, ∑ z ∈ D.B, D.H y z) = ∑ _y ∈ D.I, (1 : ℝ) :=
    Finset.sum_congr rfl fun y hy => D.H_row_sum_eq_one y hy
  rw [h_ones, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- 3. A multiplicidade de translação vale `|I|`. -/
theorem translation_mult_eq_card (D : ScalarHarmonicData Site) (e' : Site) :
    translationMult D e' = (D.I.card : ℝ) := by
  unfold translationMult
  have h : (∑ x : Site, if e' - x ∈ D.I then (1 : ℝ) else 0)
      = ∑ y : Site, if y ∈ D.I then (1 : ℝ) else 0 :=
    Fintype.sum_equiv (Equiv.subLeft e') _ _ fun _ => rfl
  rw [h, Finset.sum_ite_mem_eq, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- 4. Identidade entre coluna gaussiana e multiplicidade de translação. -/
theorem gaussian_column_eq_mult (D : ScalarHarmonicData Site) (e' : Site) :
    gaussianColumn D e' = translationMult D e' := by
  rw [gaussian_column_sum_eq_card, translation_mult_eq_card]

/-- 5. Caracterização de pertinência ao cubo transladado `V_x`. -/
theorem mem_translatedCube (D : ScalarHarmonicData Site) (x e : Site) :
    e ∈ translatedCube D x ↔ e - x ∈ D.I := by
  simp only [translatedCube, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨e - x, h, by abel⟩

/-- 6. Igualdade explícita com `YangMillsMassGap.Block.mult`. -/
theorem translationMult_eq_BlockMult
    (D : ScalarHarmonicData Site) (e' : Site) :
    translationMult D e' =
      YangMillsMassGap.Block.mult (translatedCube D) e' := by
  unfold translationMult YangMillsMassGap.Block.mult
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : e' - x ∈ D.I
  · have hm : e' ∈ translatedCube D x := (mem_translatedCube D x e').2 h
    simp [h, hm]
  · have hm : e' ∉ translatedCube D x := fun hm => h ((mem_translatedCube D x e').1 hm)
    simp [h, hm]

/-- 7. Reescrita da coluna na soma sobre `translatedCube D x`. -/
theorem gaussianColumn_eq_finsetSum (D : ScalarHarmonicData Site) (e' : Site) :
    gaussianColumn D e' =
      ∑ x : Site, ∑ e ∈ translatedCube D x, C_Gauss D x e e' := by
  unfold gaussianColumn
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_ite_mem_eq (translatedCube D x)]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : e - x ∈ D.I
  · rw [if_pos h, if_pos ((mem_translatedCube D x e).2 h)]
  · rw [if_neg h, if_neg fun hm => h ((mem_translatedCube D x e).1 hm)]

/-- 8. Obstrução à contração positiva sob pesos uniformes para `I` não vazio. -/
theorem no_positive_weighted_contraction_of_gaussian
    (D : ScalarHarmonicData Site) (hI : D.I.Nonempty) (omegaBar : ℝ)
    (hCol : ∀ e' : Site,
      (∑ x : Site, ∑ e ∈ translatedCube D x, C_Gauss D x e e')
        ≤ (1 - omegaBar) * YangMillsMassGap.Block.mult (translatedCube D) e') :
    omegaBar ≤ 0 := by
  have hCard_pos : (0 : ℝ) < (D.I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  obtain ⟨e₀, _⟩ := hI
  have h0 := hCol e₀
  rw [← gaussianColumn_eq_finsetSum, ← translationMult_eq_BlockMult,
      gaussian_column_sum_eq_card, translation_mult_eq_card] at h0
  nlinarith

end YangMillsMassGap.GaussianScalarBenchmark

