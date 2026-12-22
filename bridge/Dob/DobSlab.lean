import DobGeom

/-!
# Comparação por plaqueta numa laje temporal (FECHO, D4)

Toros `X₂ = RTorus (2L) S` e `X₁ = RTorus L S`, recobrimento `cov`.
Para uma plaqueta `p₀` de `X₂`, laje de raio `R` em torno do tempo de `p₀`
(`kk ℓ = (t_ℓ − t_{p₀} + R).val ≤ 2R`), pesos `w = s^{−dist}`.

`plaq_compare`: `|⟨plaq p₀⟩_{X₂} − ⟨plaq (cov p₀)⟩_{X₁}| ≤ 8 s^{−(R−1)}`
se `0 ≤ β`, `18 β s < 1`, `1 ≤ s`, `2 ≤ R`, `2R + 1 ≤ L`, lados espaciais `≥ 2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory Function
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Dob.Wilson Dob.Geom

namespace Dob.Slab

variable {d : ℕ} {G : UGroup d}
variable {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-! ## Aritmética de `val` -/

theorem val_add_one_eq {m : ℕ} [NeZero m] (a : ZMod m) (h : a.val + 1 < m) :
    (a + 1).val = a.val + 1 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [show ((a.val : ZMod m) + 1) = ((a.val + 1 : ℕ) : ZMod m) by push_cast; rfl]
  exact ZMod.val_cast_of_lt h

theorem val_sub_one_eq {m : ℕ} [NeZero m] (a : ZMod m) (h : 1 ≤ a.val) :
    (a - 1).val = a.val - 1 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [show ((a.val : ZMod m) - 1) = ((a.val - 1 : ℕ) : ZMod m) by
    rw [Nat.cast_sub h]; simp]
  exact ZMod.val_cast_of_lt (by have := ZMod.val_lt a; omega)

/-! ## Coordenada da laje -/

/-- Posição temporal relativa na laje centrada em `t₀`. -/
def kk (t₀ : ZMod (2 * L)) (R : ℕ) (ℓ : Link (RTorus (2 * L) S)) : ℕ :=
  (ℓ.site.1 - t₀ + (R : ZMod (2 * L))).val

theorem kk_neighbor {t₀ : ZMod (2 * L)} {R : ℕ} (hRL : 2 * R < 2 * L)
    {i j : Link (RTorus (2 * L) S)} (hi1 : 1 ≤ kk t₀ R i) (hi2 : kk t₀ R i ≤ 2 * R - 1)
    (ht : j.site.1 = i.site.1 ∨ j.site.1 = i.site.1 + 1 ∨ j.site.1 = i.site.1 - 1) :
    kk t₀ R j = kk t₀ R i ∨ kk t₀ R j = kk t₀ R i + 1 ∨ kk t₀ R j = kk t₀ R i - 1 := by
  unfold kk at *
  rcases ht with h | h | h <;> rw [h]
  · left; rfl
  · right; left
    rw [show i.site.1 + 1 - t₀ + (R : ZMod (2 * L)) = (i.site.1 - t₀ + R) + 1 by ring]
    exact val_add_one_eq _ (by omega)
  · right; right
    rw [show i.site.1 - 1 - t₀ + (R : ZMod (2 * L)) = (i.site.1 - t₀ + R) - 1 by ring]
    exact val_sub_one_eq _ hi1

/-- `cov` é injetivo na laje (`2R < L`). -/
theorem cov_inj_slab {t₀ : ZMod (2 * L)} {R : ℕ} (hRL : 2 * R < L)
    {ℓ ℓ' : Link (RTorus (2 * L) S)} (h : kk t₀ R ℓ ≤ 2 * R) (h' : kk t₀ R ℓ' ≤ 2 * R)
    (he : homL cov ℓ = homL cov ℓ') : ℓ = ℓ' := by
  simp only [homL, Link.mk.injEq, cov, Prod.mk.injEq] at he
  obtain ⟨⟨h1, h2⟩, h3⟩ := he
  set a := ℓ.site.1 - t₀ + (R : ZMod (2 * L)) with ha
  set a' := ℓ'.site.1 - t₀ + (R : ZMod (2 * L)) with ha'
  have hc : ZMod.castHom dvdL (ZMod L) a = ZMod.castHom dvdL (ZMod L) a' := by
    simp only [ha, ha', map_add, map_sub, h1]
  have hv : ∀ b : ZMod (2 * L), ZMod.castHom dvdL (ZMod L) b = (b.val : ZMod L) := by
    intro b
    conv_lhs => rw [← ZMod.natCast_zmod_val b]
    exact map_natCast _ _
  rw [hv, hv] at hc
  have hval : a.val = a'.val := by
    have hka : a.val ≤ 2 * R := h
    have hka' : a'.val ≤ 2 * R := h'
    have e1 := ZMod.val_cast_of_lt (n := L) (show a.val < L by omega)
    have e2 := ZMod.val_cast_of_lt (n := L) (show a'.val < L by omega)
    rw [← e1, ← e2, hc]
  have haa : a = a' := ZMod.val_injective _ hval
  have ht : ℓ.site.1 = ℓ'.site.1 := by
    have := haa; simp only [ha, ha'] at this
    linear_combination this
  cases ℓ; cases ℓ'
  simp only [Link.mk.injEq] at *
  exact ⟨Prod.ext ht h2, h3⟩

/-! ## Mapa da laje -/

/-- Configuração de `X₂` que copia `U ∘ cov` na laje e vale `1` fora. -/
def slabMap (t₀ : ZMod (2 * L)) (R : ℕ) (U : GaugeConfig G (RTorus L S)) :
    GaugeConfig G (RTorus (2 * L) S) :=
  fun ℓ => if kk t₀ R ℓ ≤ 2 * R then U (homL cov ℓ) else 1

theorem continuous_slabMap (t₀ : ZMod (2 * L)) (R : ℕ) :
    Continuous (slabMap (G := G) (S := S) t₀ R) := by
  apply continuous_pi; intro ℓ
  unfold slabMap
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem slabMap_update {t₀ : ZMod (2 * L)} {R : ℕ} (hRL : 2 * R < L)
    (U : GaugeConfig G (RTorus L S)) {i : Link (RTorus (2 * L) S)} (hi : kk t₀ R i ≤ 2 * R)
    (s : G.carrier) :
    update (slabMap t₀ R U) i s = slabMap t₀ R (update U (homL cov i) s) := by
  funext ℓ
  by_cases he : ℓ = i
  · subst he; simp [slabMap, hi]
  · rw [update_of_ne he]
    unfold slabMap
    split_ifs with hℓ
    · have hc : homL cov ℓ ≠ homL cov i := fun h => he (cov_inj_slab hRL hℓ hi h)
      rw [update_of_ne hc]
    · rfl

/-! ## Comparação por plaqueta -/

theorem plaq_compare {β s : ℝ} (hβ : 0 ≤ β) (hs : 1 ≤ s) (hθ : 18 * β * s < 1)
    {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) (hS : ∀ k, 1 < S k)
    (p₀ : Plaquette (RTorus (2 * L) S)) :
    |∫ U, plaqTerm U p₀ ∂(ymMeasureG G (Site := RTorus (2 * L) S) β)
      - ∫ U, plaqTerm U (homP cov p₀) ∂(ymMeasureG G (Site := RTorus L S) β)|
      ≤ 8 * (s⁻¹) ^ (R - 1) := by
  haveI := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus (2 * L) S) hβ
  haveI := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus L S) hβ
  have hL1 : 1 < L := by omega
  have hRL' : 2 * R < L := by omega
  have hR2 : 2 * R < 2 * L := by omega
  have hs0 : s ≠ 0 := by positivity
  have hsinv0 : 0 < s⁻¹ := inv_pos.mpr (by linarith)
  have hsinv1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hk0 : ∀ ℓ ∈ plaqSupp p₀, kk p₀.site.1 R ℓ = R ∨ kk p₀.site.1 R ℓ = R + 1 := by
    intro ℓ hℓ
    unfold kk
    rcases time_of_mem_supp hℓ with h | h <;> rw [h]
    · left; rw [sub_self, zero_add]; exact ZMod.val_cast_of_lt (by omega)
    · right
      rw [show p₀.site.1 + 1 - p₀.site.1 + (R : ZMod (2 * L)) = ((R + 1 : ℕ) : ZMod (2 * L)) by
        push_cast; ring]
      exact ZMod.val_cast_of_lt (by omega)
  let J : Finset (Link (RTorus (2 * L) S)) :=
    Finset.univ.filter fun ℓ => 1 ≤ kk p₀.site.1 R ℓ ∧ kk p₀.site.1 R ℓ ≤ 2 * R - 1
  let dist : Link (RTorus (2 * L) S) → ℕ :=
    fun ℓ => min (kk p₀.site.1 R ℓ) (2 * R - kk p₀.site.1 R ℓ)
  let w : Link (RTorus (2 * L) S) → ℝ :=
    fun ℓ => if kk p₀.site.1 R ℓ ≤ 2 * R then (s⁻¹) ^ dist ℓ else 1
  let δ : Link (RTorus (2 * L) S) → ℝ := fun ℓ => if ℓ ∈ plaqSupp p₀ then 2 else 0
  let ν := (ymMeasureG G (Site := RTorus L S) β).map (slabMap p₀.site.1 R)
  haveI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (continuous_slabMap _ _).measurable.aemeasurable
  have hℓ0 : (⟨p₀.site, p₀.dir1⟩ : Link (RTorus (2 * L) S)) ∈ plaqSupp p₀ := by
    simp [plaqSupp]
  have hJ : J.Nonempty := ⟨⟨p₀.site, p₀.dir1⟩, by
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hk0 _ hℓ0 with h | h <;> rw [h] <;> omega⟩
  have hK := wilson_kerDataTV (G := G) (Site := RTorus (2 * L) S) hβ J
  have hwpos : ∀ j, 0 < w j := by
    intro j; simp only [w]; split_ifs
    · exact pow_pos hsinv0 _
    · exact one_pos
  have hwb : ∀ j ∉ J, 1 ≤ w j := by
    intro j hj
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hj
    simp only [w, dist]
    split_ifs with h
    · have : min (kk p₀.site.1 R j) (2 * R - kk p₀.site.1 R j) = 0 := by omega
      rw [this, pow_zero]
    · exact le_rfl
  have hstep : ∀ i ∈ J, ∀ j, coef β i j ≠ 0 → w j ≤ s * w i := by
    intro i hi j hc
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hn := kk_neighbor hR2 hi.1 hi.2 (time_of_coef_ne hc)
    have hj2 : kk p₀.site.1 R j ≤ 2 * R := by omega
    have hi2 : kk p₀.site.1 R i ≤ 2 * R := by omega
    simp only [w, dist, if_pos hj2, if_pos hi2]
    obtain ⟨e, he⟩ : ∃ e, min (kk p₀.site.1 R i) (2 * R - kk p₀.site.1 R i) = e + 1 :=
      ⟨min (kk p₀.site.1 R i) (2 * R - kk p₀.site.1 R i) - 1, by omega⟩
    rw [he]
    calc (s⁻¹) ^ min (kk p₀.site.1 R j) (2 * R - kk p₀.site.1 R j) ≤ (s⁻¹) ^ e :=
          pow_le_pow_of_le_one hsinv0.le hsinv1 (by omega)
      _ = s * (s⁻¹) ^ (e + 1) := by
          rw [pow_succ, mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  have hθ' : ∀ i ∈ J, ∑ j, coef β i j * w j ≤ (18 * β * s) * w i := by
    intro i hi
    calc ∑ j, coef β i j * w j ≤ ∑ j, coef β i j * (s * w i) := by
          apply Finset.sum_le_sum; intro j _
          by_cases hc : coef β i j = 0
          · rw [hc, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hstep i hi j hc) (hK.cnonneg i j)
      _ = (∑ j, coef β i j) * (s * w i) := by rw [Finset.sum_mul]
      _ ≤ (18 * β) * (s * w i) :=
          mul_le_mul_of_nonneg_right (sum_coef_le hβ i)
            (mul_nonneg (by linarith) (hwpos i).le)
      _ = (18 * β * s) * w i := by ring
  have hμ : ∀ i ∈ J, ∀ g : GaugeConfig G (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ x, Kop (haarG G) (wilsonK β i) i g x ∂(ymMeasureG G (Site := RTorus (2 * L) S) β)
        = ∫ x, g x ∂(ymMeasureG G (Site := RTorus (2 * L) S) β) :=
    fun i _ g hg => ym_invariant i hg
  have hν : ∀ i ∈ J, ∀ g : GaugeConfig G (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ x, Kop (haarG G) (wilsonK β i) i g x ∂ν = ∫ x, g x ∂ν := by
    intro i hi g hg
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi2 : kk p₀.site.1 R i ≤ 2 * R := by omega
    have hKc : Continuous (Kop (haarG G) (wilsonK β i) i g) :=
      continuous_Kop' _ ((wilson_kerDataTV (G := G) hβ {i}).cont i
        (Finset.mem_singleton_self i)) i hg
    rw [integral_map (continuous_slabMap _ _).measurable.aemeasurable hKc.aestronglyMeasurable,
      integral_map (continuous_slabMap _ _).measurable.aemeasurable hg.aestronglyMeasurable]
    have hpt : ∀ U, Kop (haarG G) (wilsonK β i) i g (slabMap p₀.site.1 R U)
        = Kop (haarG G) (wilsonK β (homL cov i)) (homL cov i)
            (fun U => g (slabMap p₀.site.1 R U)) U := by
      intro U
      have hk : wilsonK (G := G) β i (slabMap p₀.site.1 R U) = wilsonK β (homL cov i) U := by
        apply wilsonK_cover hL1 hS
        intro p hp ℓ' hℓ'
        have ht := time_diff_of_mem_supp hp hℓ'
        have hn := kk_neighbor hR2 hi.1 hi.2 ht
        have : kk p₀.site.1 R ℓ' ≤ 2 * R := by omega
        simp only [slabMap, if_pos this]
      simp only [Kop, hk, slabMap_update hRL' U hi2]
    simp only [hpt]
    exact ym_invariant (homL cov i) (hg.comp (continuous_slabMap _ _))
  have hg : Continuous fun U : GaugeConfig G (RTorus (2 * L) S) => plaqTerm U p₀ :=
    continuous_plaqTerm p₀
  have hδ0 : ∀ j, 0 ≤ δ j := by intro j; simp only [δ]; split_ifs <;> norm_num
  have hosc : OscBound (fun U : GaugeConfig G (RTorus (2 * L) S) => plaqTerm U p₀) δ := by
    intro x j t
    simp only [δ]
    split_ifs with hj
    · have := plaqTerm_nonneg (update x j t) p₀; have := plaqTerm_le_two (update x j t) p₀
      have := plaqTerm_nonneg x p₀; have := plaqTerm_le_two x p₀
      rw [abs_le]; constructor <;> linarith
    · rw [plaqTerm_update_of_not_mem p₀ x j t hj, sub_self, abs_zero]
  have key := compare_tv (haarG G) hJ hK hθ hθ' hwpos hwb _ ν hμ hν hg hδ0 hosc
  have hνg : ∫ x, plaqTerm x p₀ ∂ν
      = ∫ U, plaqTerm U (homP cov p₀) ∂(ymMeasureG G (Site := RTorus L S) β) := by
    rw [integral_map (continuous_slabMap _ _).measurable.aemeasurable hg.aestronglyMeasurable]
    congr 1; funext U
    rw [← plaqTerm_pullback cov_shift]
    apply plaqTerm_congr; intro ℓ hℓ
    have : kk p₀.site.1 R ℓ ≤ 2 * R := by rcases hk0 ℓ hℓ with h | h <;> omega
    simp only [slabMap, if_pos this]
  rw [hνg] at key
  refine key.trans ?_
  unfold Phi
  have hsub := Finset.sum_subset (Finset.subset_univ (plaqSupp p₀)) (f := fun j => w j * δ j)
    (fun j _ hj => by simp only [δ, if_neg hj, mul_zero])
  rw [← hsub]
  calc ∑ j ∈ plaqSupp p₀, w j * δ j ≤ ∑ j ∈ plaqSupp p₀, (s⁻¹) ^ (R - 1) * 2 := by
        apply Finset.sum_le_sum; intro j hj
        simp only [δ, if_pos hj]
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        have hk := hk0 j hj
        have h2 : kk p₀.site.1 R j ≤ 2 * R := by omega
        simp only [w, dist, if_pos h2]
        exact pow_le_pow_of_le_one hsinv0.le hsinv1 (by omega)
    _ = (plaqSupp p₀).card * ((s⁻¹) ^ (R - 1) * 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * ((s⁻¹) ^ (R - 1) * 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_plaqSupp_le p₀
    _ = 8 * (s⁻¹) ^ (R - 1) := by ring

end Dob.Slab

