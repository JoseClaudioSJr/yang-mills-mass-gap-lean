import MassGapBridge.OSTotal

/-!
# Phase 2.6, Mission A (part 1): sharp OS vectors with real time shifts

`OSSharp.lean` built the sharp OS vectors `χ_u` with all letters at real time `0`. Here the
letters additionally carry **real time shifts** `d j` (the base offset of `osAux`):

* `inner_osAux_tube`: the Gram element of two shifted OS vectors is the strict-tube integral
  of the public `wave` at the complex offsets `offN d' d + i·osCuts0` (real shifts in the
  real parts, Euclidean separations in the imaginary parts).
* `osSharpB u as d`: the sharp-time limit with real shifts `d`; its existence
  (`tendsto_osSharpB`) and Gram form (`inner_osSharpB`).
* `inner_osAux_osSharpB`: the **half-sharp** Gram element against an unrescaled OS vector,
  as a tube integral at the compressed-right configuration. This is the scalar object whose
  holomorphy in the complex separations is used for totality (`OSHolo.lean`).

Matrix elements with real shifts are **not** Euclidean correlations (the times are complex);
these vectors are a tool for the totality of the time-zero family.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set Real YangMills YangMills.Hierarchy
  YangMillsMassGap MassGapBridge.Tube

/-! ## A. Base-shifted Gram elements as tube integrals -/

section Base

/-- `ℕ`-indexed joint real offset: reversed `d'` on the left block, `d` on the right. -/
def offN (m : ℕ) (d' d : ℕ → ℝ) (p : ℕ) : ℝ := if p < m then d' (m - 1 - p) else d (p - m)

theorem Separated.add_real {n : ℕ} {o : Fin n → ℂ} {δ : ℝ} (h : Separated o δ)
    (c : Fin n → ℝ) : Separated ((fun j => (c j : ℂ)) + o) δ := by
  refine ⟨h.1, fun a b hab => ?_⟩
  have := h.2 a b hab
  simpa using this

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

theorem extO_gap_real_base {n : ℕ} (v : Fin n → T.labels.carrier)
    (f : Reconstruction.JointTest n) (l : List (ℕ × ℝ)) (hl : ∀ p ∈ l, 0 < p.2)
    (c : Fin n → ℝ) :
    extO S v f ((fun j => (c j : ℂ)) + gapOff (imagL l)) =
      cauchyAvgR (fun c => S.surface n v (SchwartzMap.compSubConstCLM ℂ (timeShift c) f))
        l c := by
  rw [extO_gap_poisson S v f l hl _ (monoIm_real c), cauchyAvg_extO_real]

theorem joinN_eq_offN (v u : List (T.labels.carrier × TestFunction)) (d' d : ℕ → ℝ) :
    joinN A v u (fun j => d' j) (fun j => d j) =
      fun p : Fin (jWord v u (A := A)).length => offN v.length d' d p := by
  funext p
  have hp : (p : ℕ) < v.length + u.length := by
    have := p.isLt; simpa [jWord, leftWord, adjWord] using this
  simp only [joinN, offN, extShift]
  split_ifs with h1 h2 h3 <;> first | rfl | omega

/-- **Base-shifted Gram element = strict-tube integral.** -/
theorem inner_osAux_tube (v u : List (T.labels.carrier × TestFunction)) (as' as : List ℝ)
    (hlen' : as'.length = v.length) (hlen : as.length = u.length)
    (has' : ∀ a ∈ as', 0 < a) (has : ∀ a ∈ as, 0 < a) (d' d : ℕ → ℝ) :
    inner ℂ (osAux A v as' 0 (fun j => d' j)) (osAux A u as 0 (fun j => d j)) =
      tubeInt S (wLabels (jWord v u (A := A))) (wTests (jWord v u (A := A)))
        (fun p => (offN v.length d' d p : ℂ) + gapOff (imagL (osCuts0 v.length as' as)) p) := by
  obtain ⟨δ, hδ⟩ := osCuts0_separated (n := (jWord v u (A := A)).length) hlen' hlen has' has
    (length_jWord v u)
  rw [inner_osAux_osAux S v u as' as has' has, joinN_eq_offN, jPsi_eq_surface]
  change cauchyAvgR _ (osCuts0 v.length as' as) _ = _
  rw [← extO_gap_real_base S _ _ _ (osCuts0_pos v.length has' has)]
  have hsep := hδ.add_real fun p : Fin (jWord v u (A := A)).length => offN v.length d' d p
  rw [extO_strict S _ _ hsep]
  unfold tubeInt
  simp_rw [wTest_eq_tensor S]
  rfl

end Base

/-! ## B. Rescaled words with general offsets -/

section Rescaled

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (u u' : List (T.labels.carrier × TestFunction))

theorem rsc_one (h : TestFunction) : rsc 1 h = h := by
  ext y; simp [rsc_apply one_ne_zero, tscL_one]

theorem scW_one {L : FieldLabels} (u : List (L.carrier × TestFunction)) : scW 1 u = u := by
  simp [scW, rsc_one]

/-- Transfer with an arbitrary `ℕ`-indexed offset. -/
theorem tubeInt_scW_gen (a b : ℝ) (F : ℕ → ℂ) :
    tubeInt S (wLabels (jWord (scW a u) (scW b u') (A := A)))
        (wTests (jWord (scW a u) (scW b u') (A := A))) (fun p => F p) =
      tubeInt S (wLabels (jWord u u' (A := A)))
        (fun j => rsc (wt u.length a b j) (wTests (jWord u u' (A := A)) j)) (fun p => F p) := by
  rw [tubeInt_cast S (length_jWord_scW u u' a b)]
  have hl : (leftWord A u).length = u.length := by simp [leftWord, adjWord]
  congr 1
  · funext j
    simp only [Function.comp, wLabels, List.get_eq_getElem, Fin.val_cast, leftWord, adjWord,
      List.getElem_append, scW, List.getElem_map, List.length_map, List.getElem_reverse,
      List.length_reverse]
    split_ifs <;> rfl
  · funext j
    simp only [Function.comp, wTests, List.get_eq_getElem, Fin.val_cast, leftWord, adjWord,
      List.getElem_append, scW, List.getElem_map, List.length_map, List.getElem_reverse,
      List.length_reverse, wt]
    split_ifs <;> simp [conjugateTest_rsc]

end Rescaled

/-! ## C. Limits at a general scale profile -/

section GenLimit

theorem tendsto_integral_scaleL_at {N : ℕ} {Φ : Points N → ℂ} (hΦ : Continuous Φ) {B : ℝ}
    (hB : ∀ x, ‖Φ x‖ ≤ B) {G : Points N → ℂ} (hG : Integrable G) (c₀ : Fin N → ℝ) :
    Tendsto (fun c : Fin N → ℝ => ∫ y : Points N, Φ (scaleL N c y) * G y) (𝓝 c₀)
      (𝓝 (∫ y : Points N, Φ (scaleL N c₀ y) * G y)) := by
  haveI : ContinuousSMul ℝ (Points N) := IsBoundedSMul.continuousSMul
  refine tendsto_integral_filter_of_dominated_convergence (fun y => B * ‖G y‖) ?_ ?_
    (hG.norm.const_mul B) ?_
  · refine Eventually.of_forall fun c => ?_
    exact ((hΦ.comp (LinearMap.continuous_of_finiteDimensional _)).aestronglyMeasurable).mul
      hG.aestronglyMeasurable
  · refine Eventually.of_forall fun c => Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  · refine Eventually.of_forall fun y => ?_
    exact ((hΦ.comp (continuous_scaleL_param y)).tendsto c₀).mul_const _

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) {n : ℕ} (v : Fin n → T.labels.carrier)

/-- **Tube integral at a general limit profile `w₀`** (positive scales approaching `w₀`). -/
theorem tendsto_tubeInt_rsc_at {o : Fin n → ℂ} {δ : ℝ} (h : Separated o δ)
    (k : Fin n → TestFunction) (w₀ : Fin n → ℝ) :
    Tendsto (fun w : Fin n → ℝ => tubeInt S v (fun j => rsc (w j) (k j)) o)
      (𝓝[{w | ∀ j, 0 < w j}] w₀)
      (𝓝 (∫ y : Points n, S.wave n (cfg (scaleL n w₀ y) 0 o)
        (spatialPoints (scaleL n w₀ y)) v * tensorTest k y)) := by
  obtain ⟨B, hB⟩ := exists_wave_sep_bound S v h
  have hint : Integrable (tensorTest k) := by
    obtain ⟨f, hf, -⟩ := S.tensor n v k
    have : tensorTest k = f := funext fun x => (hf x).symm
    rw [this]; exact f.integrable
  have ht := tendsto_integral_scaleL_at (continuous_wave_sep S v h) hB hint w₀
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (tubeInt_rsc S v hw k o).symm

end GenLimit

/-! ## D. Sharp vectors with real shifts -/

section SharpB

/-- `ℕ`-level version of `gapOff`. -/
def gapN : List (ℕ × ℂ) → ℕ → ℂ
  | [], _ => 0
  | q :: l, p => q.2 * (((if q.1 ≤ p then 1 else 0 : ℝ)) : ℂ) + gapN l p

theorem gapOff_eq_gapN {n : ℕ} (l : List (ℕ × ℂ)) (j : Fin n) : gapOff l j = gapN l j := by
  induction l with
  | nil => simp [gapOff, gapN]
  | cons q l ih =>
    simp only [gapOff, gapN, Pi.add_apply, blockOff, rightInd, ih]

/-- The complex offset of two shifted OS words (`ℕ`-level). -/
def osOff (m : ℕ) (d' d : ℕ → ℝ) (as' as : List ℝ) (p : ℕ) : ℂ :=
  (offN m d' d p : ℂ) + gapN (imagL (osCuts0 m as' as)) p

theorem tendsto_wt_at (m N : ℕ) :
    Tendsto (fun c : ℝ => fun j : Fin N => wt m 1 c j) (𝓝[>] 0)
      (𝓝[{w | ∀ j, 0 < w j}] fun j : Fin N => wt m 1 0 j) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · rw [tendsto_pi_nhds]
    intro j
    by_cases hj : (j : ℕ) < m
    · simp only [wt, hj, if_true]; exact tendsto_const_nhds
    · simp only [wt, hj, if_false]; exact tendsto_id.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with c hc
    intro j
    by_cases hj : (j : ℕ) < m
    · simp only [wt, hj, if_true]; exact one_pos
    · simp only [wt, hj, if_false]; exact hc

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (v u : List (T.labels.carrier × TestFunction))

theorem osOff_separated (as' as : List ℝ) (hlen' : as'.length = v.length)
    (hlen : as.length = u.length) (has' : ∀ a ∈ as', 0 < a) (has : ∀ a ∈ as, 0 < a)
    (d' d : ℕ → ℝ) :
    ∃ δ, Separated (fun p : Fin (jWord v u (A := A)).length => osOff v.length d' d as' as p) δ := by
  obtain ⟨δ, hδ⟩ := osCuts0_separated (n := (jWord v u (A := A)).length) hlen' hlen has' has
    (length_jWord v u)
  refine ⟨δ, ?_⟩
  have h := hδ.add_real fun p : Fin (jWord v u (A := A)).length => offN v.length d' d p
  convert h using 1
  funext p
  simp [osOff, gapOff_eq_gapN]

theorem inner_osAux_tube' (as' as : List ℝ) (hlen' : as'.length = v.length)
    (hlen : as.length = u.length) (has' : ∀ a ∈ as', 0 < a) (has : ∀ a ∈ as, 0 < a)
    (d' d : ℕ → ℝ) :
    inner ℂ (osAux A v as' 0 (fun j => d' j)) (osAux A u as 0 (fun j => d j)) =
      tubeInt S (wLabels (jWord v u (A := A))) (wTests (jWord v u (A := A)))
        (fun p => osOff v.length d' d as' as p) := by
  rw [inner_osAux_tube S v u as' as hlen' hlen has' has d' d]
  congr 1
  funext p
  simp [osOff, gapOff_eq_gapN]

/-- Rescaled shifted Gram element as a tube integral of the unscaled joint word. -/
theorem inner_osAux_scW (as' as : List ℝ) (hlen' : as'.length = v.length)
    (hlen : as.length = u.length) (has' : ∀ a ∈ as', 0 < a) (has : ∀ a ∈ as, 0 < a)
    (d' d : ℕ → ℝ) (a b : ℝ) :
    inner ℂ (osAux A (scW a v) as' 0 (fun j => d' j)) (osAux A (scW b u) as 0 (fun j => d j)) =
      tubeInt S (wLabels (jWord v u (A := A)))
        (fun j => rsc (wt v.length a b j) (wTests (jWord v u (A := A)) j))
        (fun p => osOff v.length d' d as' as p) := by
  rw [inner_osAux_tube' S (scW a v) (scW b u) as' as (by rw [length_scW]; exact hlen')
    (by rw [length_scW]; exact hlen) has' has d' d, length_scW]
  exact tubeInt_scW_gen S v u a b (fun p => osOff v.length d' d as' as p)

/-- **Sharp shifted Gram limit.** -/
theorem tendsto_osAux_sharp (as' as : List ℝ) (hlen' : as'.length = v.length)
    (hlen : as.length = u.length) (has' : ∀ a ∈ as', 0 < a) (has : ∀ a ∈ as, 0 < a)
    (d' d : ℕ → ℝ) :
    Tendsto (fun p : ℝ × ℝ =>
        inner ℂ (osAux A (scW p.1 v) as' 0 (fun j => d' j)) (osAux A (scW p.2 u) as 0 (fun j => d j)))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (∫ y : Points (jWord v u (A := A)).length,
        S.wave _ (fun p => osOff v.length d' d as' as p) (spatialPoints y)
          (wLabels (jWord v u (A := A))) * tensorTest (wTests (jWord v u (A := A))) y)) := by
  obtain ⟨δ, hδ⟩ := osOff_separated v u as' as hlen' hlen has' has d' d
  have hlim := tendsto_tubeInt_rsc S (wLabels (jWord v u (A := A))) hδ
    (wTests (jWord v u (A := A)))
  simp only [cfg_scaleL_zero, spatialPoints_scaleL] at hlim
  refine (hlim.comp (tendsto_wt_scaleFilter v.length _)).congr' ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  rw [inner_osAux_scW S v u as' as hlen' hlen has' has d' d]
  rfl

/-- **Half-sharp Gram limit** (left word unscaled). -/
theorem tendsto_osAux_halfSharp (as' as : List ℝ) (hlen' : as'.length = v.length)
    (hlen : as.length = u.length) (has' : ∀ a ∈ as', 0 < a) (has : ∀ a ∈ as, 0 < a)
    (d' d : ℕ → ℝ) :
    Tendsto (fun c : ℝ =>
        inner ℂ (osAux A v as' 0 (fun j => d' j)) (osAux A (scW c u) as 0 (fun j => d j)))
      (𝓝[>] 0)
      (𝓝 (∫ y : Points (jWord v u (A := A)).length,
        S.wave _ (cfg (scaleL _ (fun j => wt v.length 1 0 j) y) 0
            (fun p => osOff v.length d' d as' as p))
          (spatialPoints y) (wLabels (jWord v u (A := A))) *
          tensorTest (wTests (jWord v u (A := A))) y)) := by
  obtain ⟨δ, hδ⟩ := osOff_separated v u as' as hlen' hlen has' has d' d
  have hlim := tendsto_tubeInt_rsc_at S (wLabels (jWord v u (A := A))) hδ
    (wTests (jWord v u (A := A))) (fun j => wt v.length 1 0 j)
  simp only [spatialPoints_scaleL] at hlim
  refine (hlim.comp (tendsto_wt_at v.length _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have h := inner_osAux_scW S v u as' as hlen' hlen has' has d' d 1 c
  rw [scW_one] at h
  rw [h]
  rfl

/-- **Sharp OS vector with real shifts** `d`. -/
def osSharpB (A : WightmanTheory H T.labels) (u : List (T.labels.carrier × TestFunction))
    (as : List ℝ) (d : ℕ → ℝ) : H.carrier :=
  limUnder (𝓝[>] (0 : ℝ)) fun c => osAux A (scW c u) as 0 (fun j => d j)

include S in
theorem tendsto_osSharpB (as : List ℝ) (hlen : as.length = u.length) (has : ∀ a ∈ as, 0 < a)
    (d : ℕ → ℝ) :
    Tendsto (fun c => osAux A (scW c u) as 0 (fun j => d j)) (𝓝[>] 0)
      (𝓝 (osSharpB A u as d)) := by
  obtain ⟨x, hx⟩ := exists_tendsto_of_gram (fun c => osAux A (scW c u) as 0 (fun j => d j))
    (tendsto_osAux_sharp S u u as as hlen hlen has has d d)
  rw [osSharpB, hx.limUnder_eq]
  exact hx

/-- Gram form of the shifted sharp vectors. -/
theorem inner_osSharpB (as' as : List ℝ) (hlen' : as'.length = v.length)
    (hlen : as.length = u.length) (has' : ∀ a ∈ as', 0 < a) (has : ∀ a ∈ as, 0 < a)
    (d' d : ℕ → ℝ) :
    inner ℂ (osSharpB A v as' d') (osSharpB A u as d) =
      ∫ y : Points (jWord v u (A := A)).length,
        S.wave _ (fun p => osOff v.length d' d as' as p) (spatialPoints y)
          (wLabels (jWord v u (A := A))) * tensorTest (wTests (jWord v u (A := A))) y := by
  have h1 := (tendsto_osSharpB S v as' hlen' has' d').comp
    (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have h2 := (tendsto_osSharpB S u as hlen has d).comp
    (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have hlim := Filter.Tendsto.inner (𝕜 := ℂ) h1 h2
  simp only [Function.comp_def] at hlim
  exact tendsto_nhds_unique hlim (tendsto_osAux_sharp S v u as' as hlen' hlen has' has d' d)

/-- **Half-sharp Gram element.** -/
theorem inner_osAux_osSharpB (as' as : List ℝ) (hlen' : as'.length = v.length)
    (hlen : as.length = u.length) (has' : ∀ a ∈ as', 0 < a) (has : ∀ a ∈ as, 0 < a)
    (d' d : ℕ → ℝ) :
    inner ℂ (osAux A v as' 0 (fun j => d' j)) (osSharpB A u as d) =
      ∫ y : Points (jWord v u (A := A)).length,
        S.wave _ (cfg (scaleL _ (fun j => wt v.length 1 0 j) y) 0
            (fun p => osOff v.length d' d as' as p))
          (spatialPoints y) (wLabels (jWord v u (A := A))) *
          tensorTest (wTests (jWord v u (A := A))) y := by
  have h2 := (tendsto_osSharpB S u as hlen has d)
  have hlim := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds
    (x := osAux A v as' 0 (fun j => d' j)) (f := 𝓝[>] (0 : ℝ))) h2
  exact tendsto_nhds_unique hlim (tendsto_osAux_halfSharp S v u as' as hlen' hlen has' has d' d)

theorem osSharpB_zero (as : List ℝ) : osSharpB A u as (fun _ => 0) = osSharp A u as := rfl

end SharpB

end MassGapBridge.Euclid
