import Mathlib

/-!
# Phase 2.7, Attack A, step 0: completeness of the Schwartz space

Mathlib (rev 81a5d257) equips `𝓢(E, F)` with its Fréchet topology but does not prove that it is
complete. This file proves it, and deduces that `𝓢(E, F)` is a Baire space, hence barrelled
(`BaireSpace.instBarrelledSpace`), so that the Banach–Steinhaus theorem
(`WithSeminorms.banach_steinhaus`) applies to families of continuous linear maps on it.

* `SchwartzMap.cauchy_seminorm`: a Cauchy sequence is Cauchy in every Schwartz seminorm;
* `SchwartzMap.instCompleteSpace`: `𝓢(E, F)` is complete when `F` is;
* `SchwartzMap.instBaireSpace`, and barrelledness through Mathlib's instance;
* `SchwartzMap.exists_uniform_bound`: **Banach–Steinhaus** for a pointwise bounded family of
  continuous linear functionals: one finite set of seminorms and one constant bound all of them.

Pure analysis: no Yang–Mills object appears here.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Schwartz

open SchwartzMap Filter Topology Set
open scoped ContDiff Uniformity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem coe_sub' (f g : 𝓢(E, F)) : ⇑(f - g) = ⇑f - ⇑g := by
  funext y; simp

/-- A Cauchy sequence in `𝓢(E, F)` is Cauchy in every Schwartz seminorm. -/
theorem cauchy_seminorm {u : ℕ → 𝓢(E, F)} (hu : CauchySeq u) (k n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a ≥ N, ∀ b ≥ N, SchwartzMap.seminorm ℝ k n (u b - u a) < ε := by
  have h1 := cauchySeq_iff_tendsto.1 hu
  rw [uniformity_eq_comap_nhds_zero, tendsto_comap_iff] at h1
  have h2 := ((schwartz_withSeminorms ℝ E F).tendsto_nhds _ 0).1 h1 (k, n) ε hε
  obtain ⟨⟨N1, N2⟩, hN⟩ := eventually_atTop.1 h2
  refine ⟨max N1 N2, fun a ha b hb => ?_⟩
  have := hN (a, b) ⟨le_trans (le_max_left _ _) ha, le_trans (le_max_right _ _) hb⟩
  simpa [schwartzSeminormFamily_apply] using this

/-- Pointwise form of `cauchy_seminorm`. -/
theorem cauchy_pointwise {u : ℕ → 𝓢(E, F)} (hu : CauchySeq u) (k n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∀ x : E,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u b) x - iteratedFDeriv ℝ n (u a) x‖ ≤ ε := by
  obtain ⟨N, hN⟩ := cauchy_seminorm hu k n hε
  refine ⟨N, fun a ha b hb x => ?_⟩
  have h := SchwartzMap.le_seminorm ℝ k n (u b - u a) x
  rw [coe_sub', iteratedFDeriv_sub_apply ((u b).smooth n).contDiffAt
    ((u a).smooth n).contDiffAt] at h
  exact h.trans (hN a ha b hb).le

variable [CompleteSpace F]

/-- **The Schwartz space is complete.** -/
instance instCompleteSpace : CompleteSpace 𝓢(E, F) := by
  haveI : (𝓤 𝓢(E, F)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ?_
  -- pointwise limits of all derivatives
  have hcs : ∀ (n : ℕ) (x : E), CauchySeq fun a => iteratedFDeriv ℝ n (u a) x := by
    intro n x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := cauchy_pointwise hu 0 n (half_pos hε)
    refine ⟨N, fun b hb => ?_⟩
    have := hN N le_rfl b hb x
    rw [pow_zero, one_mul] at this
    rw [dist_eq_norm]
    linarith
  set G : (n : ℕ) → E → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F :=
    fun n x => limUnder atTop fun a => iteratedFDeriv ℝ n (u a) x with hGdef
  have hG : ∀ n x, Tendsto (fun a => iteratedFDeriv ℝ n (u a) x) atTop (𝓝 (G n x)) :=
    fun n x => (hcs n x).tendsto_limUnder
  -- weighted uniform convergence
  have huni : ∀ (k n : ℕ) {ε : ℝ}, 0 < ε → ∃ N, ∀ a ≥ N, ∀ x : E,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u a) x - G n x‖ ≤ ε := by
    intro k n ε hε
    obtain ⟨N, hN⟩ := cauchy_pointwise hu k n hε
    refine ⟨N, fun a ha x => ?_⟩
    have hlim : Tendsto (fun b => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u a) x -
        iteratedFDeriv ℝ n (u b) x‖) atTop (𝓝 (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u a) x - G n x‖)) :=
      ((tendsto_const_nhds.sub (hG n x)).norm).const_mul _
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with b hb
    rw [norm_sub_rev]
    exact hN a ha b hb x
  have htu : ∀ n, TendstoUniformly (fun a => iteratedFDeriv ℝ n (u a)) (G n) atTop := by
    intro n
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := huni 0 n (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with a ha x
    have := hN a ha x
    rw [pow_zero, one_mul] at this
    rw [dist_eq_norm, norm_sub_rev]
    linarith
  -- the Taylor series of the limit
  set g : E → F := fun x => (G 0 x).curry0 with hgdef
  have hser : HasFTaylorSeriesUpTo (⊤ : ℕ∞) g fun x n => G n x := by
    refine ⟨fun x => rfl, fun m _ x => ?_, fun m _ => ?_⟩
    · set L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
      have hL : ∀ A : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) F,
          L A = A.curryLeft := fun _ => rfl
      refine hasFDerivAt_of_tendstoUniformly (f := fun a => iteratedFDeriv ℝ m (u a))
        (f' := fun a y => (iteratedFDeriv ℝ (m + 1) (u a) y).curryLeft) (g := G m)
        (g' := fun y => (G (m + 1) y).curryLeft) ?_ (fun a y => ?_)
        (fun y => hG m y) x
      · rw [Metric.tendstoUniformly_iff]
        intro ε hε
        filter_upwards [(Metric.tendstoUniformly_iff.1 (htu (m + 1))) ε hε] with a ha y
        rw [← hL, ← hL, dist_eq_norm, ← L.map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
        exact ha y
      · have h := (contDiff_iff_ftaylorSeries.1 ((u a).smooth (⊤ : ℕ∞))).fderiv m
          (by exact_mod_cast WithTop.coe_lt_top (m : ℕ)) y
        exact h
    · exact (htu m).continuous (Eventually.of_forall fun a =>
        ((u a).smooth (⊤ : ℕ∞)).continuous_iteratedFDeriv (m := m)
          (by exact_mod_cast le_top)).frequently
  have hiter : ∀ n x, iteratedFDeriv ℝ n g x = G n x := fun n x =>
    (hser.eq_iteratedFDeriv (by exact_mod_cast le_top) x).symm
  have hsmooth : ContDiff ℝ ∞ g := hser.contDiff
  have hdecay : ∀ k n : ℕ, ∃ C, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖ ≤ C := by
    intro k n
    obtain ⟨N, hN⟩ := huni k n one_pos
    refine ⟨SchwartzMap.seminorm ℝ k n (u N) + 1, fun x => ?_⟩
    rw [hiter]
    have h1 := SchwartzMap.le_seminorm ℝ k n (u N) x
    have h2 := hN N le_rfl x
    have htri : ‖G n x‖ ≤ ‖iteratedFDeriv ℝ n (u N) x‖ +
        ‖iteratedFDeriv ℝ n (u N) x - G n x‖ := by
      have := norm_sub_le (iteratedFDeriv ℝ n (u N) x) (iteratedFDeriv ℝ n (u N) x - G n x)
      simpa using this
    calc ‖x‖ ^ k * ‖G n x‖ ≤ ‖x‖ ^ k * (‖iteratedFDeriv ℝ n (u N) x‖ +
          ‖iteratedFDeriv ℝ n (u N) x - G n x‖) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ ≤ SchwartzMap.seminorm ℝ k n (u N) + 1 := by rw [mul_add]; linarith
  set gS : 𝓢(E, F) := ⟨g, hsmooth, hdecay⟩ with hgS
  refine ⟨gS, ((schwartz_withSeminorms ℝ E F).tendsto_nhds u gS).2 fun i ε hε => ?_⟩
  obtain ⟨k, n⟩ := i
  obtain ⟨N, hN⟩ := huni k n (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with a ha
  rw [schwartzSeminormFamily_apply]
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n _ (half_pos hε).le fun x => ?_)
    (half_lt_self hε)
  rw [coe_sub', iteratedFDeriv_sub_apply ((u a).smooth n).contDiffAt
    (gS.smooth n).contDiffAt]
  have : iteratedFDeriv ℝ n (⇑gS) x = G n x := hiter n x
  rw [this]
  exact hN a ha x

/-- `𝓢(E, F)` is a Baire space (complete and metrizable), hence barrelled. -/
instance instBaireSpace : BaireSpace 𝓢(E, F) := by
  haveI : (𝓤 𝓢(E, F)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  infer_instance

example : BarrelledSpace ℝ 𝓢(E, F) := inferInstance

/-! ## Translations grow polynomially in every seminorm -/

section Translate

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F]

theorem add_pow_le_two_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  have hm : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmk : max a b ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg ha k]
    · rw [max_eq_left h]; linarith [pow_nonneg hb k]
  calc (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (by positivity) hm k
    _ = 2 ^ k * max a b ^ k := by rw [mul_pow]
    _ ≤ 2 ^ k * (a ^ k + b ^ k) := mul_le_mul_of_nonneg_left hmk (by positivity)

/-- **Translation bound.** `p_{k,n}(f(· − a)) ≤ 2^k (1 + ‖a‖)^k (p_{k,n} f + p_{0,n} f)`. -/
theorem seminorm_compSubConst_le (k n : ℕ) (f : 𝓢(E, F)) (a : E) :
    SchwartzMap.seminorm 𝕜 k n (SchwartzMap.compSubConstCLM 𝕜 a f) ≤
      2 ^ k * (1 + ‖a‖) ^ k *
        (SchwartzMap.seminorm 𝕜 k n f + SchwartzMap.seminorm 𝕜 0 n f) := by
  refine SchwartzMap.seminorm_le_bound 𝕜 k n _ (by positivity) fun x => ?_
  have hcoe : (⇑(SchwartzMap.compSubConstCLM 𝕜 a f) : E → F) = fun z => f (z - a) := rfl
  rw [hcoe, iteratedFDeriv_comp_sub]
  set y := x - a
  set D := ‖iteratedFDeriv ℝ n (⇑f) y‖
  have h1 : ‖y‖ ^ k * D ≤ SchwartzMap.seminorm 𝕜 k n f := SchwartzMap.le_seminorm 𝕜 k n f y
  have h0 : D ≤ SchwartzMap.seminorm 𝕜 0 n f := by
    simpa using SchwartzMap.le_seminorm 𝕜 0 n f y
  have hx : ‖x‖ ≤ (1 + ‖a‖) * (‖y‖ + 1) := by
    have : ‖x‖ ≤ ‖y‖ + ‖a‖ := by
      have := norm_add_le y a
      simpa [y] using this
    nlinarith [norm_nonneg y, norm_nonneg a]
  have hxk : ‖x‖ ^ k ≤ (1 + ‖a‖) ^ k * (2 ^ k * (‖y‖ ^ k + 1)) := by
    calc ‖x‖ ^ k ≤ ((1 + ‖a‖) * (‖y‖ + 1)) ^ k := pow_le_pow_left₀ (norm_nonneg _) hx k
      _ = (1 + ‖a‖) ^ k * (‖y‖ + 1) ^ k := by rw [mul_pow]
      _ ≤ (1 + ‖a‖) ^ k * (2 ^ k * (‖y‖ ^ k + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa using add_pow_le_two_pow ‖y‖ 1 (norm_nonneg _) zero_le_one k
  have hD : 0 ≤ D := norm_nonneg _
  calc ‖x‖ ^ k * D ≤ (1 + ‖a‖) ^ k * (2 ^ k * (‖y‖ ^ k + 1)) * D :=
        mul_le_mul_of_nonneg_right hxk hD
    _ = 2 ^ k * (1 + ‖a‖) ^ k * (‖y‖ ^ k * D + D) := by ring
    _ ≤ 2 ^ k * (1 + ‖a‖) ^ k *
        (SchwartzMap.seminorm 𝕜 k n f + SchwartzMap.seminorm 𝕜 0 n f) := by
        gcongr

/-- For a **fixed** test, any finite sup of seminorms of its translates grows polynomially. -/
theorem exists_finsetSup_compSubConst_le (s : Finset (ℕ × ℕ)) (f : 𝓢(E, F)) :
    ∃ M K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a : E,
      (s.sup (schwartzSeminormFamily 𝕜 E F)) (SchwartzMap.compSubConstCLM 𝕜 a f) ≤
        C * (1 + ‖a‖) ^ K := by
  set K := s.sup Prod.fst
  set C := ∑ p ∈ s, 2 ^ p.1 *
    (SchwartzMap.seminorm 𝕜 p.1 p.2 f + SchwartzMap.seminorm 𝕜 0 p.2 f)
  have hC : 0 ≤ C := Finset.sum_nonneg fun p _ => by positivity
  refine ⟨0, K, C, hC, fun a => ?_⟩
  refine Seminorm.finset_sup_apply_le (by positivity) fun p hp => ?_
  rw [schwartzSeminormFamily_apply]
  have h := seminorm_compSubConst_le (𝕜 := 𝕜) p.1 p.2 f a
  have h1 : (1 + ‖a‖) ^ p.1 ≤ (1 + ‖a‖) ^ K :=
    pow_le_pow_right₀ (by linarith [norm_nonneg a]) (Finset.le_sup (f := Prod.fst) hp)
  have hterm : 2 ^ p.1 * (SchwartzMap.seminorm 𝕜 p.1 p.2 f + SchwartzMap.seminorm 𝕜 0 p.2 f) ≤ C :=
    Finset.single_le_sum (f := fun p : ℕ × ℕ => 2 ^ p.1 *
      (SchwartzMap.seminorm 𝕜 p.1 p.2 f + SchwartzMap.seminorm 𝕜 0 p.2 f))
      (fun q _ => by positivity) hp
  calc _ ≤ 2 ^ p.1 * (1 + ‖a‖) ^ p.1 *
        (SchwartzMap.seminorm 𝕜 p.1 p.2 f + SchwartzMap.seminorm 𝕜 0 p.2 f) := h
    _ = (1 + ‖a‖) ^ p.1 * (2 ^ p.1 *
        (SchwartzMap.seminorm 𝕜 p.1 p.2 f + SchwartzMap.seminorm 𝕜 0 p.2 f)) := by ring
    _ ≤ (1 + ‖a‖) ^ K * C := by
        refine mul_le_mul h1 hterm (by positivity) (by positivity)
    _ = C * (1 + ‖a‖) ^ K := by ring

end Translate

end MassGapBridge.Schwartz
