import DobTV

/-!
# Núcleos condicionais de Gibbs (FECHO, D2 abstrato)

Espaço `I → S`, `S` compacto (carrier de qualquer `UGroup`), medida a priori produto
`ρ = Measure.pi (fun _ => σ)`, potencial contínuo `V`.

* `measurePreserving_update`, `integral_resample`: reamostrar uma coordenada preserva `ρ`.
* `condK σ V i`: núcleo condicional `e^{−V(x[i:=s])} / ∫ e^{−V(x[i:=s'])} dσ(s')`.
* `condK_invariant`: `∫ (Kop condK g) e^{−V} dρ = ∫ g e^{−V} dρ`.
* `tv_tilt`: **TV ≤ osc/4** sob inclinação exponencial: se `f₂ − f₁` oscila no máximo `ω`,
  então `∫|e^{−f₁}/Z₁ − e^{−f₂}/Z₂| dσ ≤ ω/2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory Function

namespace Dob

/-! ## Desigualdade real: `2(e^z − 1) ≤ z(e^z + 1)` para `z ≥ 0` -/

theorem two_exp_sub_one_le {z : ℝ} (hz : 0 ≤ z) :
    2 * (Real.exp z - 1) ≤ z * (Real.exp z + 1) := by
  let f : ℝ → ℝ := fun z => z * (Real.exp z + 1) - 2 * (Real.exp z - 1)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun z => 1 + Real.exp z * (z - 1))
    · exact (by fun_prop : Continuous f).continuousOn
    · intro x _
      have h1 : HasDerivAt f (1 * (Real.exp x + 1) + x * Real.exp x - 2 * Real.exp x) x := by
        have := ((hasDerivAt_id' x).fun_mul ((Real.hasDerivAt_exp x).add_const 1)).fun_sub
          (((Real.hasDerivAt_exp x).sub_const 1).const_mul 2)
        exact this
      have e : 1 * (Real.exp x + 1) + x * Real.exp x - 2 * Real.exp x
          = 1 + Real.exp x * (x - 1) := by ring
      rw [e] at h1
      exact h1.hasDerivWithinAt
    · intro x _
      -- e^x (1 − x) ≤ 1  ⇔  1 − x ≤ e^{−x}
      have h := Real.add_one_le_exp (-x)
      have hp := Real.exp_pos x
      have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  simp only [f, Real.exp_zero] at this
  linarith

/-- `2(y−1)/(y+1) ≤ z` quando `1 ≤ y ≤ e^z`, escrito sem divisão. -/
theorem two_mul_sub_le {y z : ℝ} (hy1 : 1 ≤ y) (hz : 0 ≤ z) (hyz : y ≤ Real.exp z) :
    2 * (y - 1) ≤ z * (y + 1) := by
  have h := two_exp_sub_one_le hz
  -- (y−1)/(y+1) é crescente em y
  have hY : 1 ≤ Real.exp z := hy1.trans hyz
  -- 2(y−1)(Y+1) ≤ 2(Y−1)(y+1)  ⇔  4y ≤ 4Y
  have hmon : 2 * (y - 1) * (Real.exp z + 1) ≤ 2 * (Real.exp z - 1) * (y + 1) := by nlinarith
  have hpos : 0 < Real.exp z + 1 := by linarith
  have : 2 * (y - 1) * (Real.exp z + 1) ≤ z * (y + 1) * (Real.exp z + 1) := by
    calc 2 * (y - 1) * (Real.exp z + 1) ≤ 2 * (Real.exp z - 1) * (y + 1) := hmon
      _ = (2 * (Real.exp z - 1)) * (y + 1) := by ring
      _ ≤ (z * (Real.exp z + 1)) * (y + 1) :=
          mul_le_mul_of_nonneg_right h (by linarith)
      _ = z * (y + 1) * (Real.exp z + 1) := by ring
  exact le_of_mul_le_mul_right this hpos

variable {I : Type*} [Fintype I] [DecidableEq I] {S : Type*}
variable [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-! ## Reamostragem de uma coordenada -/

theorem measurePreserving_update (σ : Measure S) [IsProbabilityMeasure σ] (i : I) :
    MeasurePreserving (fun p : (I → S) × S => update p.1 i p.2)
      ((Measure.pi fun _ : I => σ).prod σ) (Measure.pi fun _ : I => σ) := by
  refine ⟨measurable_update', ?_⟩
  symm
  apply Measure.pi_eq
  intro A hA
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hA)]
  have hpre : (fun p : (I → S) × S => update p.1 i p.2) ⁻¹' Set.univ.pi A
      = (Set.univ.pi (update A i Set.univ)) ×ˢ A i := by
    ext ⟨x, s⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · have := h j; simp only [update_of_ne hj] at this ⊢; exact this
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · have := h1 j; simp only [update_of_ne hj] at this ⊢; exact this
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => σ (A j)) (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => σ (update A i Set.univ j))
    (Finset.mem_univ i)]
  simp only [update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [update_of_ne (Finset.ne_of_mem_erase hj)]

theorem integral_resample (σ : Measure S) [IsProbabilityMeasure σ] (i : I)
    {f : (I → S) → ℝ} (hf : Continuous f) :
    ∫ x, (∫ s, f (update x i s) ∂σ) ∂(Measure.pi fun _ : I => σ)
      = ∫ x, f x ∂(Measure.pi fun _ : I => σ) := by
  have hmp := measurePreserving_update σ i
  have hc : Continuous (fun p : (I → S) × S => f (update p.1 i p.2)) :=
    hf.comp (continuous_fst.update i continuous_snd)
  have hint : Integrable (fun p : (I → S) × S => f (update p.1 i p.2))
      ((Measure.pi fun _ : I => σ).prod σ) := by
    obtain ⟨C, hC⟩ := (isCompact_univ.image hc).isBounded.exists_norm_le
    exact Integrable.of_bound hc.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => hC _ ⟨x, trivial, rfl⟩)
  rw [← integral_prod _ hint]
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]

/-! ## Núcleo condicional -/

/-- Normalização local. -/
noncomputable def condZ (σ : Measure S) (V : (I → S) → ℝ) (i : I) (x : I → S) : ℝ :=
  ∫ s, Real.exp (-V (update x i s)) ∂σ

/-- Núcleo condicional de Gibbs no sítio `i`. -/
noncomputable def condK (σ : Measure S) (V : (I → S) → ℝ) (i : I) :
    (I → S) → S → ℝ :=
  fun x s => Real.exp (-V (update x i s)) / condZ σ V i x

section Cond

variable (σ : Measure S) [IsProbabilityMeasure σ] {V : (I → S) → ℝ} (hV : Continuous V)
include hV

theorem condZ_pos (i : I) (x : I → S) : 0 < condZ σ V i x := by
  have hc : Continuous (fun s => Real.exp (-V (update x i s))) :=
    (hV.comp (continuous_const.update i continuous_id)).neg.rexp
  haveI : Nonempty S := ⟨x i⟩
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have : ∫ _s, Real.exp (-V (update x i a)) ∂σ ≤ condZ σ V i x :=
    integral_mono (integrable_const _) (integrable_cont_S' hc) fun s => ha (Set.mem_univ s)
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at this
  exact lt_of_lt_of_le (Real.exp_pos _) this

theorem continuous_condZ (i : I) : Continuous (condZ σ V i) := by
  have hF : Continuous (fun x : I → S => fun s : S => Real.exp (-V (update x i s))).uncurry :=
    (hV.comp (continuous_fst.update i continuous_snd)).neg.rexp
  have := continuous_parametric_integral_of_continuous (μ := σ) hF isCompact_univ
  simp only [Measure.restrict_univ] at this
  exact this

theorem continuous_condK (i : I) : Continuous (condK σ V i).uncurry := by
  have hn : Continuous (fun p : (I → S) × S => Real.exp (-V (update p.1 i p.2))) :=
    (hV.comp (continuous_fst.update i continuous_snd)).neg.rexp
  have hd : Continuous (fun p : (I → S) × S => condZ σ V i p.1) :=
    (continuous_condZ σ hV i).comp continuous_fst
  exact hn.div hd fun p => (condZ_pos σ hV i p.1).ne'

theorem condK_nonneg (i : I) (x : I → S) (s : S) : 0 ≤ condK σ V i x s :=
  div_nonneg (Real.exp_pos _).le (condZ_pos σ hV i x).le

theorem condK_norm (i : I) (x : I → S) : ∫ s, condK σ V i x s ∂σ = 1 := by
  simp only [condK]
  rw [integral_div]
  exact div_self (condZ_pos σ hV i x).ne'

omit hV in
theorem condK_indep (i : I) (x : I → S) (t : S) : condK σ V i (update x i t) = condK σ V i x := by
  funext s; simp only [condK, condZ, update_idem]

/-- **Invariância.** A medida `e^{−V} ρ` (não normalizada) é invariante pelo núcleo `condK`. -/
theorem condK_invariant (i : I) {g : (I → S) → ℝ} (hg : Continuous g) :
    ∫ x, Kop σ (condK σ V i) i g x * Real.exp (-V x) ∂(Measure.pi fun _ : I => σ)
      = ∫ x, g x * Real.exp (-V x) ∂(Measure.pi fun _ : I => σ) := by
  have hK : Continuous (Kop σ (condK σ V i) i g) := continuous_Kop' σ (continuous_condK σ hV i) i hg
  have hF : Continuous (fun x => Kop σ (condK σ V i) i g x * Real.exp (-V x)) :=
    hK.mul hV.neg.rexp
  have hG : Continuous (fun x => g x * Real.exp (-V x)) := hg.mul hV.neg.rexp
  rw [← integral_resample σ i hF, ← integral_resample σ i hG]
  congr 1
  funext x
  have hKx : ∀ s, Kop σ (condK σ V i) i g (update x i s) = Kop σ (condK σ V i) i g x := by
    intro s; simp only [Kop, update_idem, condK_indep]
  simp only [hKx]
  rw [integral_const_mul]
  have hZ := (condZ_pos σ hV i x).ne'
  show Kop σ (condK σ V i) i g x * condZ σ V i x = _
  simp only [Kop, condK]
  rw [← integral_mul_const]
  congr 1; funext s
  field_simp

end Cond

/-! ## TV ≤ osc/4 sob inclinação exponencial -/

/-- **Desigualdade de inclinação.** Se `f₂ − f₁` oscila no máximo `ω`, então
`∫ |e^{−f₁}/Z₁ − e^{−f₂}/Z₂| dσ ≤ ω/2` (isto é, `TV ≤ ω/4`). -/
theorem tv_tilt (σ : Measure S) [IsProbabilityMeasure σ] {f₁ f₂ : S → ℝ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) {ω : ℝ} (hω : 0 ≤ ω)
    (hosc : ∀ s s', (f₂ s - f₁ s) - (f₂ s' - f₁ s') ≤ ω) :
    ∫ s, |Real.exp (-f₁ s) / (∫ r, Real.exp (-f₁ r) ∂σ)
        - Real.exp (-f₂ s) / (∫ r, Real.exp (-f₂ r) ∂σ)| ∂σ ≤ ω / 2 := by
  haveI : Nonempty S := by
    by_contra hS; rw [not_nonempty_iff] at hS
    have h := measure_univ (μ := σ)
    rw [Set.univ_eq_empty_iff.mpr hS, measure_empty] at h
    exact zero_ne_one h
  have Zpos : ∀ {f : S → ℝ}, Continuous f → 0 < ∫ r, Real.exp (-f r) ∂σ := by
    intro f hf
    have hc : Continuous fun s => Real.exp (-f s) := hf.neg.rexp
    obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    have : ∫ _s, Real.exp (-f a) ∂σ ≤ ∫ r, Real.exp (-f r) ∂σ :=
      integral_mono (integrable_const _) (integrable_cont_S' hc) fun s => ha (Set.mem_univ s)
    simp only [integral_const, measureReal_univ_eq_one, one_smul] at this
    exact lt_of_lt_of_le (Real.exp_pos _) this
  set Z₁ := ∫ r, Real.exp (-f₁ r) ∂σ with hZ₁def
  set Z₂ := ∫ r, Real.exp (-f₂ r) ∂σ with hZ₂def
  have hZ₁ : 0 < Z₁ := Zpos h₁
  have hZ₂ : 0 < Z₂ := Zpos h₂
  have hh : Continuous fun s => f₂ s - f₁ s := h₂.sub h₁
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh.continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh.continuousOn
  set c := Z₁ / Z₂ with hcdef
  have hc : 0 < c := div_pos hZ₁ hZ₂
  set k₁ : S → ℝ := fun s => Real.exp (-f₁ s) / Z₁ with hk₁def
  set ρ : S → ℝ := fun s => c * Real.exp (-(f₂ s - f₁ s)) with hρdef
  have hk₁c : Continuous k₁ := h₁.neg.rexp.div_const _
  have hρc : Continuous ρ := continuous_const.mul hh.neg.rexp
  have hk₁0 : ∀ s, 0 ≤ k₁ s := fun s => div_nonneg (Real.exp_pos _).le hZ₁.le
  have hk2 : ∀ s, Real.exp (-f₂ s) / Z₂ = k₁ s * ρ s := by
    intro s
    have e : Real.exp (-f₂ s) = Real.exp (-f₁ s) * Real.exp (-(f₂ s - f₁ s)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hk₁def, hρdef, hcdef, e]
    field_simp
  have int1 : ∫ s, k₁ s ∂σ = 1 := by
    simp only [hk₁def]; rw [integral_div]; exact div_self hZ₁.ne'
  have int2 : ∫ s, k₁ s * ρ s ∂σ = 1 := by
    rw [← integral_congr_ae (Filter.Eventually.of_forall hk2)]
    rw [integral_div]; exact div_self hZ₂.ne'
  set u := c * Real.exp (-(f₂ b - f₁ b)) with hudef
  set v := c * Real.exp (-(f₂ a - f₁ a)) with hvdef
  have hu : 0 < u := mul_pos hc (Real.exp_pos _)
  have hρu : ∀ s, u ≤ ρ s := fun s => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (hb (Set.mem_univ s)))) hc.le
  have hρv : ∀ s, ρ s ≤ v := fun s => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (ha (Set.mem_univ s)))) hc.le
  have iK : Integrable (fun s => k₁ s) σ := integrable_cont_S' hk₁c
  have iKρ : Integrable (fun s => k₁ s * ρ s) σ := integrable_cont_S' (hk₁c.mul hρc)
  have hu1 : u ≤ 1 := by
    have : ∫ s, k₁ s * u ∂σ ≤ ∫ s, k₁ s * ρ s ∂σ :=
      integral_mono (iK.mul_const _) iKρ fun s => mul_le_mul_of_nonneg_left (hρu s) (hk₁0 s)
    rw [integral_mul_const, int1, int2, one_mul] at this; exact this
  have hv1 : 1 ≤ v := by
    have : ∫ s, k₁ s * ρ s ∂σ ≤ ∫ s, k₁ s * v ∂σ :=
      integral_mono iKρ (iK.mul_const _) fun s => mul_le_mul_of_nonneg_left (hρv s) (hk₁0 s)
    rw [integral_mul_const, int1, int2, one_mul] at this; exact this
  -- o integrando
  set X := ∫ s, |k₁ s - k₁ s * ρ s| ∂σ with hXdef
  have hgoal : ∫ s, |Real.exp (-f₁ s) / Z₁ - Real.exp (-f₂ s) / Z₂| ∂σ = X := by
    apply integral_congr_ae; exact Filter.Eventually.of_forall fun s => by
      show |Real.exp (-f₁ s) / Z₁ - Real.exp (-f₂ s) / Z₂| = |k₁ s - k₁ s * ρ s|
      rw [hk2 s]
  rw [hgoal]
  have iX : Integrable (fun s => |k₁ s - k₁ s * ρ s|) σ :=
    integrable_cont_S' (hk₁c.sub (hk₁c.mul hρc)).abs
  have hX0 : 0 ≤ X := integral_nonneg fun s => abs_nonneg _
  -- cota pela corda
  have chord : (v - u) * X ≤ 2 * (1 - u) * (v - 1) := by
    have pw : ∀ s, (v - u) * |k₁ s - k₁ s * ρ s|
        ≤ ((1 - u) * v - (v - 1) * u) * k₁ s + ((v - 1) - (1 - u)) * (k₁ s * ρ s) := by
      intro s
      have e : |k₁ s - k₁ s * ρ s| = k₁ s * |1 - ρ s| := by
        rw [← mul_one_sub, abs_mul, abs_of_nonneg (hk₁0 s)]
      rw [e]
      have h1 := hρu s; have h2 := hρv s; have h0 := hk₁0 s
      rcases le_total (ρ s) 1 with hr | hr
      · rw [abs_of_nonneg (by linarith)]
        nlinarith [mul_nonneg h0 (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hv1))]
      · rw [abs_of_nonpos (by linarith)]
        nlinarith [mul_nonneg h0 (mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hu1))]
    have iA : Integrable (fun s => ((1 - u) * v - (v - 1) * u) * k₁ s) σ := iK.const_mul _
    have iB : Integrable (fun s => ((v - 1) - (1 - u)) * (k₁ s * ρ s)) σ := iKρ.const_mul _
    have iL : Integrable (fun s => (v - u) * |k₁ s - k₁ s * ρ s|) σ := iX.const_mul _
    have iAB : Integrable (fun s => ((1 - u) * v - (v - 1) * u) * k₁ s
        + ((v - 1) - (1 - u)) * (k₁ s * ρ s)) σ := iA.add iB
    have := integral_mono iL iAB pw
    rw [integral_const_mul, integral_add iA iB,
      integral_const_mul, integral_const_mul, int1, int2] at this
    linarith
  -- v = u y²
  set y := Real.exp (((f₂ b - f₁ b) - (f₂ a - f₁ a)) / 2) with hydef
  have hy1 : 1 ≤ y := Real.one_le_exp (div_nonneg (sub_nonneg.mpr (hb (Set.mem_univ a))) two_pos.le)
  have hvy : v = u * y ^ 2 := by
    rw [hvdef, hudef, hydef, mul_assoc, sq, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have hyω : y ≤ Real.exp (ω / 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hosc b a) two_pos.le)
  have key := two_mul_sub_le hy1 (div_nonneg hω two_pos.le) hyω
  rcases eq_or_lt_of_le hy1 with hy | hy
  · -- y = 1: ρ ≡ 1 e X = 0
    have huv : u = v := by rw [hvy, ← hy]; ring
    have hu' : u = 1 := le_antisymm hu1 (huv ▸ hv1)
    have : X = 0 := by
      rw [hXdef]
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall fun s => by
        have hr : ρ s = 1 := le_antisymm (hu' ▸ huv ▸ hρv s) (hu' ▸ hρu s)
        simp [hr]
    rw [this]; linarith
  · have hsq : (1 - u) * (v - 1) ≤ u * (y - 1) ^ 2 := by
      rw [hvy]; nlinarith [sq_nonneg (u * y - 1)]
    have hvu : v - u = u * (y - 1) * (y + 1) := by rw [hvy]; ring
    have hpos : 0 < u * (y - 1) := mul_pos hu (by linarith)
    have : X * (u * (y - 1)) * (y + 1) ≤ (ω / 2) * (u * (y - 1)) * (y + 1) := by
      have h3 : (u * (y - 1) * (y + 1)) * X ≤ 2 * (u * (y - 1) ^ 2) := by
        rw [← hvu]; linarith
      have h4 : 2 * (u * (y - 1) ^ 2) = (u * (y - 1)) * (2 * (y - 1)) := by ring
      have h5 : (u * (y - 1)) * (2 * (y - 1)) ≤ (u * (y - 1)) * (ω / 2 * (y + 1)) :=
        mul_le_mul_of_nonneg_left key hpos.le
      nlinarith
    have hy0 : 0 < y + 1 := by linarith
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_right this hy0) hpos

/-! ## Influência do núcleo condicional -/

/-- Se a diferença de potenciais em `s` oscila no máximo `ω`, a influência L¹ é `≤ ω/2`. -/
theorem condK_infl (σ : Measure S) [IsProbabilityMeasure σ] {V : (I → S) → ℝ}
    (hV : Continuous V) (i j : I) {ω : ℝ} (hω : 0 ≤ ω)
    (hosc : ∀ x t s s', (V (update (update x j t) i s) - V (update x i s))
      - (V (update (update x j t) i s') - V (update x i s')) ≤ ω)
    (x : I → S) (t : S) :
    ∫ s, |condK σ V i (update x j t) s - condK σ V i x s| ∂σ ≤ ω / 2 := by
  have h₁ : Continuous fun s => V (update x i s) := hV.comp (continuous_const.update i continuous_id)
  have h₂ : Continuous fun s => V (update (update x j t) i s) :=
    hV.comp (continuous_const.update i continuous_id)
  have := tv_tilt σ h₁ h₂ hω (hosc x t)
  simp only [condK, condZ]
  calc _ = ∫ s, |Real.exp (-V (update x i s)) / (∫ r, Real.exp (-V (update x i r)) ∂σ)
        - Real.exp (-V (update (update x j t) i s))
          / (∫ r, Real.exp (-V (update (update x j t) i r)) ∂σ)| ∂σ := by
          congr 1; funext s; rw [abs_sub_comm]
    _ ≤ ω / 2 := this

/-! ## Potenciais locais -/

omit [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] in
/-- Oscilação da diferença para `V = β Σ_p φ_p`, `0 ≤ φ_p ≤ B`, `φ_p` local em `supp p`:
`ω = 2Bβ · #{p : i, j ∈ supp p}`. -/
theorem osc_local {P : Type*} [Fintype P] (φ : P → (I → S) → ℝ) (supp : P → Finset I)
    {B β : ℝ} (hβ : 0 ≤ β) (hφ0 : ∀ p x, 0 ≤ φ p x) (hφB : ∀ p x, φ p x ≤ B)
    (hloc : ∀ p x j t, j ∉ supp p → φ p (update x j t) = φ p x)
    {i j : I} (hji : j ≠ i) (x : I → S) (t s s' : S) :
    let V : (I → S) → ℝ := fun y => β * ∑ p, φ p y
    (V (update (update x j t) i s) - V (update x i s))
      - (V (update (update x j t) i s') - V (update x i s'))
      ≤ 2 * B * β * ((Finset.univ.filter fun p => i ∈ supp p ∧ j ∈ supp p).card : ℝ) := by
  intro V
  have e : (V (update (update x j t) i s) - V (update x i s))
      - (V (update (update x j t) i s') - V (update x i s'))
      = β * ∑ p, ((φ p (update (update x j t) i s) - φ p (update x i s))
          - (φ p (update (update x j t) i s') - φ p (update x i s'))) := by
    simp only [V, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [e]
  have hterm : ∀ p, ((φ p (update (update x j t) i s) - φ p (update x i s))
        - (φ p (update (update x j t) i s') - φ p (update x i s')))
      ≤ if i ∈ supp p ∧ j ∈ supp p then 2 * B else 0 := by
    intro p
    have hc : ∀ r, update (update x j t) i r = update (update x i r) j t := fun r =>
      update_comm hji t r x
    split_ifs with h
    · linarith [hφB p (update (update x j t) i s), hφ0 p (update (update x j t) i s'),
        hφB p (update x i s'), hφ0 p (update x i s)]
    · rcases not_and_or.mp h with hi | hj
      · rw [hloc p _ i s hi, hloc p _ i s' hi, hloc p _ i s hi, hloc p _ i s' hi]; simp
      · rw [hc s, hc s', hloc p _ j t hj, hloc p _ j t hj]; simp
  calc β * ∑ p, _ ≤ β * ∑ p : P, (if i ∈ supp p ∧ j ∈ supp p then 2 * B else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hterm p) hβ
    _ = 2 * B * β * ((Finset.univ.filter fun p => i ∈ supp p ∧ j ∈ supp p).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring

end Dob

