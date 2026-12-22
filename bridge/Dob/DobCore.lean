import Mathlib

/-!
# Núcleo abstrato de Dobrushin (FECHO, D1)

Espaço de configurações `I → S`, com `I` finito e `S` métrico compacto.

* `OscBound g δ`: `δ i` limita a oscilação de `g` na coordenada `i`.
* `diff_le_sum`: `|g x − g y| ≤ Σ δ`.
* `integral_diff_le`: `|∫g dμ − ∫g dν| ≤ Σ δ` para medidas de probabilidade.
* `Kop`: núcleo de um sítio `x ↦ ∫ g(x[i:=s]) k(x,s) dσ(s)`.
* `oscBound_Kop`: propagação `δ ↦ (δ_i := 0, δ_j := δ_j + c_j δ_i)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory Function

namespace Dob

variable {I : Type*} [Fintype I] [DecidableEq I] {S : Type*}

/-- `δ i` limita a oscilação de `g` na coordenada `i`. -/
def OscBound (g : (I → S) → ℝ) (δ : I → ℝ) : Prop :=
  ∀ x i s, |g (update x i s) - g x| ≤ δ i

theorem diff_le_sum {g : (I → S) → ℝ} {δ : I → ℝ} (h : OscBound g δ) (x y : I → S) :
    |g x - g y| ≤ ∑ i, δ i := by
  classical
  have key : ∀ T : Finset I,
      |g x - g (fun i => if i ∈ T then y i else x i)| ≤ ∑ i ∈ T, δ i := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      set z : I → S := fun i => if i ∈ T then y i else x i with hzdef
      have hz : (fun i => if i ∈ insert a T then y i else x i) = update z a (y a) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp
        · simp [Finset.mem_insert, hi, update_apply, hzdef]
      rw [hz, Finset.sum_insert ha]
      have h1 := h z a (y a)
      have h2 : |g x - g (update z a (y a))| ≤ |g x - g z| + |g (update z a (y a)) - g z| := by
        have := abs_sub_le (g x) (g z) (g (update z a (y a)))
        rwa [abs_sub_comm (g z)] at this
      linarith
  have := key Finset.univ
  simpa using this

variable [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]

theorem integrable_of_continuous {μ : Measure (I → S)} [IsFiniteMeasure μ]
    {g : (I → S) → ℝ} (hg : Continuous g) : Integrable g μ := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hg).isBounded.exists_norm_le
  exact Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC _ ⟨x, trivial, rfl⟩)

theorem integral_diff_le {μ ν : Measure (I → S)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {g : (I → S) → ℝ} (hg : Continuous g) {c : ℝ}
    (h : ∀ x y, |g x - g y| ≤ c) :
    |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ c := by
  have hμ : Integrable g μ := integrable_of_continuous hg
  have hν : Integrable g ν := integrable_of_continuous hg
  -- ∫g dμ ≤ g y + c para todo y, e g y ≤ ∫g dμ + c
  have up : ∀ y, ∫ x, g x ∂μ ≤ g y + c := by
    intro y
    have : ∫ x, g x ∂μ ≤ ∫ _x, (g y + c) ∂μ :=
      integral_mono hμ (integrable_const _) fun x => by
        have := (abs_le.mp (h x y)).2; linarith
    simpa using this
  have lo : ∀ y, g y - c ≤ ∫ x, g x ∂μ := by
    intro y
    have : ∫ _x, (g y - c) ∂μ ≤ ∫ x, g x ∂μ :=
      integral_mono (integrable_const _) hμ fun x => by
        have := (abs_le.mp (h x y)).1; linarith
    simpa using this
  have a1 : ∫ x, g x ∂μ - c ≤ ∫ y, g y ∂ν := by
    have : ∫ _y, (∫ x, g x ∂μ - c) ∂ν ≤ ∫ y, g y ∂ν :=
      integral_mono (integrable_const _) hν fun y => by have := up y; linarith
    simpa using this
  have a2 : ∫ y, g y ∂ν ≤ ∫ x, g x ∂μ + c := by
    have : ∫ y, g y ∂ν ≤ ∫ _y, (∫ x, g x ∂μ + c) ∂ν :=
      integral_mono hν (integrable_const _) fun y => by have := lo y; linarith
    simpa using this
  rw [abs_le]; constructor <;> linarith

/-- Núcleo de um sítio. -/
noncomputable def Kop (σ : Measure S) (k : (I → S) → S → ℝ) (i : I)
    (g : (I → S) → ℝ) : (I → S) → ℝ :=
  fun x => ∫ s, g (update x i s) * k x s ∂σ

theorem continuous_update_uncurry (i : I) :
    Continuous (fun p : (I → S) × S => update p.1 i p.2) :=
  continuous_fst.update i continuous_snd

theorem continuous_Kop (σ : Measure S) [IsFiniteMeasure σ] {k : (I → S) → S → ℝ}
    (hk : Continuous k.uncurry) (i : I) {g : (I → S) → ℝ} (hg : Continuous g) :
    Continuous (Kop σ k i g) := by
  have hF : Continuous (fun x : I → S => fun s : S => g (update x i s) * k x s).uncurry := by
    have h1 : Continuous (fun p : (I → S) × S => g (update p.1 i p.2)) :=
      hg.comp (continuous_update_uncurry i)
    exact h1.mul hk
  have := continuous_parametric_integral_of_continuous (μ := σ) hF isCompact_univ
  simp only [Measure.restrict_univ] at this
  show Continuous (fun x => ∫ s, g (update x i s) * k x s ∂σ)
  exact this

theorem integrable_cont_S {σ : Measure S} [IsFiniteMeasure σ] {f : S → ℝ}
    (hf : Continuous f) : Integrable f σ := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC _ ⟨x, trivial, rfl⟩)

/-- **Propagação da oscilação por um núcleo de um sítio.** -/
theorem oscBound_Kop (σ : Measure S) [IsProbabilityMeasure σ] {k : (I → S) → S → ℝ}
    (hkc : Continuous k.uncurry) (hk0 : ∀ x s, 0 ≤ k x s) (hk1 : ∀ x, ∫ s, k x s ∂σ = 1)
    (i : I) (hki : ∀ x t, k (update x i t) = k x) (c : I → ℝ)
    (hc : ∀ x j t, j ≠ i → ∫ s, |k (update x j t) s - k x s| ∂σ ≤ c j)
    {g : (I → S) → ℝ} (hg : Continuous g) {δ : I → ℝ} (hδ : OscBound g δ) :
    OscBound (Kop σ k i g) (fun j => if j = i then 0 else δ j + c j * δ i) := by
  intro x j t
  by_cases hji : j = i
  · subst hji
    simp only [if_true]
    have : Kop σ k j g (update x j t) = Kop σ k j g x := by
      simp only [Kop, update_idem, hki]
    rw [this, sub_self, abs_zero]
  · simp only [hji, if_false]
    set y := update x j t with hy
    have hcont : ∀ z : I → S, Continuous (fun s => g (update z i s)) := fun z =>
      hg.comp (continuous_const.update i continuous_id)
    have hkz : ∀ z : I → S, Continuous (k z) := fun z =>
      hkc.comp (continuous_const.prodMk continuous_id)
    have hupd : ∀ s, update y i s = update (update x i s) j t := by
      intro s; rw [hy]; exact update_comm hji t s x
    -- decomposição
    have e1 : Kop σ k i g y - Kop σ k i g x
        = ∫ s, (g (update y i s) - g (update x i s)) * k y s ∂σ
          + ∫ s, (g (update x i s) - g x) * (k y s - k x s) ∂σ := by
      have iA := integrable_cont_S (σ := σ) (f := fun s => g (update y i s) * k y s) ((hcont y).mul (hkz y))
      have iB := integrable_cont_S (σ := σ) (f := fun s => g (update x i s) * k x s) ((hcont x).mul (hkz x))
      have iC := integrable_cont_S (σ := σ) (f := fun s => g (update x i s) * k y s) ((hcont x).mul (hkz y))
      have iky := integrable_cont_S (σ := σ) (f := fun s => k y s) (hkz y)
      have ikx := integrable_cont_S (σ := σ) (f := fun s => k x s) (hkz x)
      have r1 : ∫ s, (g (update y i s) - g (update x i s)) * k y s ∂σ
          = ∫ s, g (update y i s) * k y s ∂σ - ∫ s, g (update x i s) * k y s ∂σ := by
        rw [← integral_sub iA iC]; congr 1; funext s; ring
      have r2 : ∫ s, (g (update x i s) - g x) * (k y s - k x s) ∂σ
          = ∫ s, g (update x i s) * k y s ∂σ - ∫ s, g (update x i s) * k x s ∂σ
            - g x * (∫ s, k y s ∂σ - ∫ s, k x s ∂σ) := by
        have : (fun s => (g (update x i s) - g x) * (k y s - k x s))
            = fun s => (g (update x i s) * k y s - g (update x i s) * k x s)
                - g x * (k y s - k x s) := by funext s; ring
        have iD : Integrable (fun s => g (update x i s) * k y s - g (update x i s) * k x s) σ :=
          iC.sub iB
        have iE : Integrable (fun s => g x * (k y s - k x s)) σ := (iky.sub ikx).const_mul _
        have iF : Integrable (fun s => k y s - k x s) σ := iky.sub ikx
        rw [this, integral_sub iD iE, integral_sub iC iB, integral_const_mul,
          integral_sub iky ikx]
      rw [r1, r2, hk1 y, hk1 x]; simp only [Kop]; ring
    rw [e1]
    have b1 : |∫ s, (g (update y i s) - g (update x i s)) * k y s ∂σ| ≤ δ j := by
      calc |∫ s, (g (update y i s) - g (update x i s)) * k y s ∂σ|
          ≤ ∫ s, |(g (update y i s) - g (update x i s)) * k y s| ∂σ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ s, δ j * k y s ∂σ := by
            apply integral_mono
            · exact integrable_cont_S (((hcont y).sub (hcont x)).mul (hkz y)).abs
            · exact (integrable_cont_S (hkz y)).const_mul _
            · intro s
              show |(g (update y i s) - g (update x i s)) * k y s| ≤ δ j * k y s
              rw [abs_mul, abs_of_nonneg (hk0 y s), hupd s]
              exact mul_le_mul_of_nonneg_right (hδ _ j t) (hk0 y s)
        _ = δ j := by rw [integral_const_mul, hk1 y, mul_one]
    have b2 : |∫ s, (g (update x i s) - g x) * (k y s - k x s) ∂σ| ≤ c j * δ i := by
      calc |∫ s, (g (update x i s) - g x) * (k y s - k x s) ∂σ|
          ≤ ∫ s, |(g (update x i s) - g x) * (k y s - k x s)| ∂σ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ s, δ i * |k y s - k x s| ∂σ := by
            apply integral_mono
            · exact integrable_cont_S
                (((hcont x).sub continuous_const).mul ((hkz y).sub (hkz x))).abs
            · exact (integrable_cont_S ((hkz y).sub (hkz x)).abs).const_mul _
            · intro s
              show |(g (update x i s) - g x) * (k y s - k x s)| ≤ δ i * |k y s - k x s|
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hδ x i s) (abs_nonneg _)
        _ = δ i * ∫ s, |k y s - k x s| ∂σ := integral_const_mul _ _
        _ ≤ δ i * c j := by
            apply mul_le_mul_of_nonneg_left (hc x j t hji)
            exact le_trans (abs_nonneg _) (hδ x i (x i))
        _ = c j * δ i := mul_comm _ _
    calc _ ≤ |∫ s, (g (update y i s) - g (update x i s)) * k y s ∂σ|
          + |∫ s, (g (update x i s) - g x) * (k y s - k x s) ∂σ| := abs_add_le _ _
      _ ≤ δ j + c j * δ i := add_le_add b1 b2

/-! ## Núcleo médio, potencial ponderado e comparação -/

theorem oscBound_sum {ι : Type*} (T : Finset ι) {g : ι → (I → S) → ℝ} {δ : ι → I → ℝ}
    (h : ∀ a ∈ T, OscBound (g a) (δ a)) :
    OscBound (fun x => ∑ a ∈ T, g a x) (fun j => ∑ a ∈ T, δ a j) := by
  intro x j t
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => h a ha x j t)

theorem oscBound_smul {g : (I → S) → ℝ} {δ : I → ℝ} (h : OscBound g δ) {r : ℝ} (hr : 0 ≤ r) :
    OscBound (fun x => r * g x) (fun j => r * δ j) := by
  intro x j t
  rw [← mul_sub, abs_mul, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (h x j t) hr

/-- Núcleo médio sobre o interior `J`. -/
noncomputable def Kavg (σ : Measure S) (k : I → (I → S) → S → ℝ) (J : Finset I)
    (g : (I → S) → ℝ) : (I → S) → ℝ :=
  fun x => (J.card : ℝ)⁻¹ * ∑ i ∈ J, Kop σ (k i) i g x

/-- Atualização do vetor de oscilações. -/
noncomputable def Avec (c : I → I → ℝ) (J : Finset I) (δ : I → ℝ) : I → ℝ :=
  fun j => (J.card : ℝ)⁻¹ * ∑ i ∈ J, (if j = i then 0 else δ j + c i j * δ i)

/-- Hipóteses sobre os núcleos do interior. -/
structure KerData (σ : Measure S) (k : I → (I → S) → S → ℝ) (J : Finset I)
    (c : I → I → ℝ) : Prop where
  cont : ∀ i ∈ J, Continuous (k i).uncurry
  nonneg : ∀ i ∈ J, ∀ x s, 0 ≤ k i x s
  norm : ∀ i ∈ J, ∀ x, ∫ s, k i x s ∂σ = 1
  indep : ∀ i ∈ J, ∀ x t, k i (update x i t) = k i x
  infl : ∀ i ∈ J, ∀ x j t, j ≠ i → ∫ s, |k i (update x j t) s - k i x s| ∂σ ≤ c i j
  cnonneg : ∀ i j, 0 ≤ c i j

theorem continuous_Kavg (σ : Measure S) [IsFiniteMeasure σ] {k : I → (I → S) → S → ℝ}
    {J : Finset I} (hk : ∀ i ∈ J, Continuous (k i).uncurry) {g : (I → S) → ℝ}
    (hg : Continuous g) : Continuous (Kavg σ k J g) := by
  unfold Kavg
  exact continuous_const.mul (continuous_finset_sum _ fun i hi => continuous_Kop σ (hk i hi) i hg)

theorem oscBound_Kavg (σ : Measure S) [IsProbabilityMeasure σ] {k : I → (I → S) → S → ℝ}
    {J : Finset I} {c : I → I → ℝ} (hK : KerData σ k J c) {g : (I → S) → ℝ}
    (hg : Continuous g) {δ : I → ℝ} (hδ : OscBound g δ) :
    OscBound (Kavg σ k J g) (Avec c J δ) := by
  have h1 := oscBound_sum J (g := fun i => Kop σ (k i) i g)
    (δ := fun i j => if j = i then 0 else δ j + c i j * δ i)
    (fun i hi => oscBound_Kop σ (hK.cont i hi) (hK.nonneg i hi) (hK.norm i hi) i
      (hK.indep i hi) (c i) (hK.infl i hi) hg hδ)
  exact oscBound_smul h1 (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem Avec_nonneg {c : I → I → ℝ} (hc : ∀ i j, 0 ≤ c i j) (J : Finset I) {δ : I → ℝ}
    (hδ : ∀ j, 0 ≤ δ j) : ∀ j, 0 ≤ Avec c J δ j := by
  intro j
  unfold Avec
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact le_rfl
  · exact add_nonneg (hδ j) (mul_nonneg (hc i j) (hδ i))

/-- Potencial ponderado. -/
def Phi (w δ : I → ℝ) : ℝ := ∑ j, w j * δ j

/-- **Queda do potencial.** -/
theorem Phi_Avec_le {c : I → I → ℝ} (hc : ∀ i j, 0 ≤ c i j) {J : Finset I} (hJ : J.Nonempty)
    {w : I → ℝ} {θ : ℝ} (hθ : ∀ i ∈ J, ∑ j, c i j * w j ≤ θ * w i) (hw : ∀ j, 0 ≤ w j)
    {δ : I → ℝ} (hδ : ∀ j, 0 ≤ δ j) :
    Phi w (Avec c J δ) ≤ Phi w δ - (1 - θ) / J.card * ∑ i ∈ J, w i * δ i := by
  have hn : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  -- termo a termo em i
  have per : ∀ i ∈ J, ∑ j, w j * (if j = i then 0 else δ j + c i j * δ i)
      ≤ Phi w δ - (1 - θ) * (w i * δ i) := by
    intro i hi
    have e : ∑ j, w j * (if j = i then 0 else δ j + c i j * δ i)
        = (Phi w δ - w i * δ i) + δ i * ∑ j ∈ Finset.univ.erase i, c i j * w j := by
      unfold Phi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j => w j * δ j) (Finset.mem_univ i)]
      simp only [if_true, mul_zero, zero_add]
      rw [Finset.mul_sum, add_sub_cancel_left, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_neg (Finset.ne_of_mem_erase hj)]; ring
    rw [e]
    have hsub : ∑ j ∈ Finset.univ.erase i, c i j * w j ≤ ∑ j, c i j * w j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun j _ _ => mul_nonneg (hc i j) (hw j))
    have := mul_le_mul_of_nonneg_left (hsub.trans (hθ i hi)) (hδ i)
    nlinarith
  unfold Phi Avec
  have e2 : ∑ j, w j * ((J.card : ℝ)⁻¹ * ∑ i ∈ J, (if j = i then 0 else δ j + c i j * δ i))
      = (J.card : ℝ)⁻¹ * ∑ i ∈ J, ∑ j, w j * (if j = i then 0 else δ j + c i j * δ i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  rw [e2]
  have s1 := Finset.sum_le_sum per
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at s1
  have : (J.card : ℝ)⁻¹ * ∑ i ∈ J, ∑ j, w j * (if j = i then 0 else δ j + c i j * δ i)
      ≤ (J.card : ℝ)⁻¹ * (J.card * Phi w δ - (1 - θ) * ∑ i ∈ J, w i * δ i) :=
    mul_le_mul_of_nonneg_left s1 (inv_nonneg.mpr hn.le)
  refine this.trans (le_of_eq ?_)
  unfold Phi
  field_simp

/-- **Comparação de Dobrushin (sem fator 1/(1−Q)).** Duas medidas invariantes pelos mesmos
núcleos interiores diferem em `∫g` no máximo `Σ_j w_j δ_j`, se os pesos satisfazem
`Σ_j c_ij w_j ≤ θ w_i` no interior, `θ < 1`, `w ≥ 1` fora do interior e `w > 0`. -/
theorem compare (σ : Measure S) [IsProbabilityMeasure σ] {k : I → (I → S) → S → ℝ}
    {J : Finset I} (hJ : J.Nonempty) {c : I → I → ℝ} (hK : KerData σ k J c)
    {w : I → ℝ} {θ : ℝ} (hθ1 : θ < 1) (hθ : ∀ i ∈ J, ∑ j, c i j * w j ≤ θ * w i)
    (hwpos : ∀ j, 0 < w j) (hwb : ∀ j ∉ J, 1 ≤ w j)
    (μ ν : Measure (I → S)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ i ∈ J, ∀ g : (I → S) → ℝ, Continuous g →
      ∫ x, Kop σ (k i) i g x ∂μ = ∫ x, g x ∂μ)
    (hν : ∀ i ∈ J, ∀ g : (I → S) → ℝ, Continuous g →
      ∫ x, Kop σ (k i) i g x ∂ν = ∫ x, g x ∂ν)
    {g : (I → S) → ℝ} (hg : Continuous g) {δ : I → ℝ} (hδ0 : ∀ j, 0 ≤ δ j)
    (hδ : OscBound g δ) :
    |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ Phi w δ := by
  have hw0 : ∀ j, 0 ≤ w j := fun j => (hwpos j).le
  -- iterados
  let gs : ℕ → (I → S) → ℝ := fun m => (Kavg σ k J)^[m] g
  let ds : ℕ → I → ℝ := fun m => (Avec c J)^[m] δ
  have gs_succ : ∀ m, gs (m + 1) = Kavg σ k J (gs m) := fun m =>
    Function.iterate_succ_apply' _ _ _
  have ds_succ : ∀ m, ds (m + 1) = Avec c J (ds m) := fun m =>
    Function.iterate_succ_apply' _ _ _
  have gs_cont : ∀ m, Continuous (gs m) := by
    intro m; induction m with
    | zero => exact hg
    | succ m ih => rw [gs_succ]; exact continuous_Kavg σ hK.cont ih
  have ds_nonneg : ∀ m j, 0 ≤ ds m j := by
    intro m; induction m with
    | zero => exact hδ0
    | succ m ih => rw [ds_succ]; exact Avec_nonneg hK.cnonneg J ih
  have osc : ∀ m, OscBound (gs m) (ds m) := by
    intro m; induction m with
    | zero => exact hδ
    | succ m ih => rw [gs_succ, ds_succ]; exact oscBound_Kavg σ hK (gs_cont m) ih
  -- invariância do núcleo médio
  have invK : ∀ (ρ : Measure (I → S)) [IsProbabilityMeasure ρ],
      (∀ i ∈ J, ∀ g : (I → S) → ℝ, Continuous g →
        ∫ x, Kop σ (k i) i g x ∂ρ = ∫ x, g x ∂ρ) →
      ∀ g : (I → S) → ℝ, Continuous g → ∫ x, Kavg σ k J g x ∂ρ = ∫ x, g x ∂ρ := by
    intro ρ _ hρ g hg
    have hn : (J.card : ℝ) ≠ 0 := by exact_mod_cast hJ.card_pos.ne'
    unfold Kavg
    rw [integral_const_mul, integral_finset_sum _ (fun i hi =>
      integrable_of_continuous (continuous_Kop σ (hK.cont i hi) i hg))]
    rw [Finset.sum_congr rfl (fun i hi => hρ i hi g hg), Finset.sum_const, nsmul_eq_mul]
    field_simp
  have inv_iter : ∀ (ρ : Measure (I → S)) [IsProbabilityMeasure ρ],
      (∀ i ∈ J, ∀ g : (I → S) → ℝ, Continuous g →
        ∫ x, Kop σ (k i) i g x ∂ρ = ∫ x, g x ∂ρ) →
      ∀ m, ∫ x, gs m x ∂ρ = ∫ x, g x ∂ρ := by
    intro ρ _ hρ m
    induction m with
    | zero => rfl
    | succ m ih => rw [gs_succ, invK ρ hρ _ (gs_cont m), ih]
  -- cota em cada passo
  have step : ∀ m, |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ ∑ j, ds m j := by
    intro m
    rw [← inv_iter μ hμ m, ← inv_iter ν hν m]
    exact integral_diff_le (gs_cont m) (diff_le_sum (osc m))
  -- queda do potencial
  set n : ℝ := (J.card : ℝ) with hndef
  have hn : 0 < n := by rw [hndef]; exact_mod_cast hJ.card_pos
  set PJ : ℕ → ℝ := fun m => ∑ i ∈ J, w i * ds m i with hPJ
  have PJ_nonneg : ∀ m, 0 ≤ PJ m := fun m =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (ds_nonneg m i)
  have Phi_step : ∀ m, Phi w (ds (m + 1)) ≤ Phi w (ds m) - (1 - θ) / n * PJ m := by
    intro m; rw [ds_succ]; exact Phi_Avec_le hK.cnonneg hJ hθ hw0 (ds_nonneg m)
  have Phi_tele : ∀ M, Phi w (ds M) + (1 - θ) / n * ∑ m ∈ Finset.range M, PJ m
      ≤ Phi w δ := by
    intro M; induction M with
    | zero => simp [ds]
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := Phi_step M
      linarith
  have Phi_nonneg : ∀ m, 0 ≤ Phi w (ds m) := fun m =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (ds_nonneg m j)
  have hc1 : 0 < (1 - θ) / n := div_pos (by linarith) hn
  have Phi_mono : ∀ m, Phi w (ds m) ≤ Phi w δ := fun m => by
    have := Phi_tele m
    have : 0 ≤ (1 - θ) / n * ∑ k ∈ Finset.range m, PJ k :=
      mul_nonneg hc1.le (Finset.sum_nonneg fun k _ => PJ_nonneg k)
    linarith
  -- peso mínimo no interior
  obtain ⟨wm, hwm0, hwm⟩ : ∃ wm : ℝ, 0 < wm ∧ ∀ j, wm ≤ w j := by
    haveI : Nonempty I := ⟨hJ.choose⟩
    obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
    exact ⟨w j0, hwpos j0, fun j => hj0 j (Finset.mem_univ j)⟩
  -- soma bruta ≤ Φ + PJ / wm
  have raw : ∀ m, ∑ j, ds m j ≤ Phi w (ds m) + PJ m / wm := by
    intro m
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ J)
      (fun j => ds m j)).symm
    have hb : ∑ j ∈ Finset.univ.filter (fun j => j ∉ J), ds m j
        ≤ ∑ j ∈ Finset.univ.filter (fun j => j ∉ J), w j * ds m j := by
      apply Finset.sum_le_sum; intro j hj
      have := hwb j (Finset.mem_filter.mp hj).2
      nlinarith [ds_nonneg m j]
    have hi : ∑ j ∈ Finset.univ.filter (fun j => j ∈ J), ds m j ≤ PJ m / wm := by
      rw [le_div_iff₀ hwm0, Finset.sum_mul]
      have hfJ : Finset.univ.filter (fun j => j ∈ J) = J := by ext; simp
      rw [hfJ]
      apply Finset.sum_le_sum; intro j _
      nlinarith [ds_nonneg m j, hwm j]
    have hPhi : ∑ j ∈ Finset.univ.filter (fun j => j ∉ J), w j * ds m j ≤ Phi w (ds m) := by
      unfold Phi
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => mul_nonneg (hw0 j) (ds_nonneg m j))
    linarith
  -- conclusão por ε
  apply le_of_forall_pos_le_add
  intro ε hε
  set B := Phi w δ / ((1 - θ) / n) with hB
  have hB0 : 0 ≤ B := div_nonneg (by
    have := Phi_mono 0; have := Phi_nonneg 0; linarith) hc1.le
  obtain ⟨M, hM⟩ := exists_nat_gt (B / (ε * wm))
  have hMpos : 0 < (M : ℝ) := lt_of_le_of_lt (div_nonneg hB0 (mul_pos hε hwm0).le) hM
  have hMne : (Finset.range M).Nonempty := Finset.nonempty_range_iff.mpr (by exact_mod_cast hMpos.ne')
  have hsum : ∑ m ∈ Finset.range M, PJ m ≤ ∑ _m ∈ Finset.range M, B / M := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hMpos.ne']
    have := Phi_tele M
    have h0 := Phi_nonneg M
    rw [hB, le_div_iff₀ hc1]
    nlinarith
  obtain ⟨m, -, hm⟩ := Finset.exists_le_of_sum_le hMne hsum
  have hPJm : PJ m / wm ≤ ε := by
    rw [div_le_iff₀ hwm0]
    have : B / M < ε * wm := by
      rw [div_lt_iff₀ hMpos]
      rw [div_lt_iff₀ (mul_pos hε hwm0)] at hM
      linarith
    linarith
  calc |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ ∑ j, ds m j := step m
    _ ≤ Phi w (ds m) + PJ m / wm := raw m
    _ ≤ Phi w δ + ε := add_le_add (Phi_mono m) hPJm

end Dob

