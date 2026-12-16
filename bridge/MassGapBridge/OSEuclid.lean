import MassGapBridge.OSVector

/-!
# Phase 2.5, step 3 (part 3): OS heat matrix elements as strict-tube integrals

`OSVector.lean` expressed `⟨osVec u as, e^{-sH} osVec u' as'⟩` as an iterated Cauchy average
of the vacuum functional of the joint word. Here:

* `inner_osVec_heat_extO`: that matrix element **is** the multi-gap object
  `extO (gapOff (imagL L))` at the purely imaginary offset given by the cuts `L`
  (`extO_gap_real` + `extO_real`).
* `gapOff_im_strict`: when `as.length = u.length`, `as'.length = u'.length` and all
  separations are positive, these imaginary offsets have a **uniform positive spacing**:
  every relative time of the joint word is separated.
* `extO_strict`: on such strictly separated offsets the boundary limit is unnecessary,
  `extO o = ∫ wave(time x + o; spatial x) f(x) dx` (dominated convergence with the public
  `sliceGrowth` bound).
* `inner_osVec_heat_wave`: combination. The OS heat matrix element is a genuine
  Euclidean-tube integral of the public `wave`, smeared only in **real** times by the
  tests.

Seed-independent; no Wilson / Euclidean correlation yet (that needs the sharp-time limit).
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set Real YangMills YangMills.Hierarchy
  YangMillsMassGap MassGapBridge.Tube

/-! ## A. Strict tube: `extO` without the boundary limit -/

section Strict

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) {n : ℕ} (v : Fin n → T.labels.carrier)
  (f : Reconstruction.JointTest n)

/-- Uniformly separated imaginary parts. -/
def Separated (o : Fin n → ℂ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ a b : Fin n, a < b → δ ≤ (o b).im - (o a).im

theorem Separated.monoIm {o : Fin n → ℂ} {δ : ℝ} (h : Separated o δ) : MonoIm o := by
  intro a b hab
  rcases hab.lt_or_eq with hlt | heq
  · have := h.2 a b hlt; linarith [h.1]
  · rw [heq]

theorem cfg_zero_mem_orderedTube (x : Points n) {o : Fin n → ℂ} {δ : ℝ} (h : Separated o δ) :
    cfg x 0 o ∈ orderedTube n := by
  intro a b hab
  have := h.2 a b hab
  simp only [cfg, zero_mul, add_zero, add_im, ofReal_im, zero_add]
  linarith [h.1]

/-- **Strict-tube formula.** For uniformly separated offsets, `extO` is the direct integral
of the public `wave` at `time x + o`. -/
theorem extO_strict {o : Fin n → ℂ} {δ : ℝ} (h : Separated o δ) :
    extO S v f o = ∫ x : Points n, S.wave n (cfg x 0 o) (spatialPoints x) v * f x := by
  obtain ⟨m, K, hK, hb⟩ := S.sliceGrowth n v
  have hmono := h.monoIm
  set γ := min δ 1 with hγ
  have hγ1 : γ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min h.1 one_pos, min_le_right _ _⟩
  have hbd : ∀ y : ℝ, 0 ≤ y → ∀ x : Points n,
      ‖S.wave n (cfg x ((y : ℂ) * I) o) (spatialPoints x) v‖ ≤ K * γ⁻¹ ^ m := by
    intro y hy x
    have hg := hb (cfgHeight ((y : ℂ) * I) o) γ hγ1 (fun a b hab => by
        have h1 := h.2 a b hab
        have h2 : ((a : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hab.le
        simp only [cfgHeight, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, mul_one]
        have : y * (a : ℕ) ≤ y * (b : ℕ) := mul_le_mul_of_nonneg_left h2 hy
        linarith [min_le_left δ 1])
      (x + timeShift (cfgShift ((y : ℂ) * I) o))
    rwa [← cfg_eq_complexShift, spatialPoints_add_timeShift] at hg
  have ht : Tendsto (fun y : ℝ => waveInt S v o f ((y : ℂ) * I)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x : Points n, S.wave n (cfg x 0 o) (spatialPoints x) v * f x)) := by
    unfold waveInt
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => K * γ⁻¹ ^ m * ‖f x‖) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ((continuous_wave_cfg S v (by simpa using hy) hmono).mul
        f.continuous).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbd y (le_of_lt hy) x) (norm_nonneg _)
    · exact f.integrable.norm.const_mul _
    · refine Eventually.of_forall fun x => ?_
      refine Tendsto.mul_const _ ?_
      have hopen : IsOpen (orderedTube n ×ˢ (univ : Set (SpatialPoints n))) :=
        isOpen_orderedTube.prod isOpen_univ
      have hcat := (S.continuous n v).continuousAt (hopen.mem_nhds
        (show (cfg x 0 o, spatialPoints x) ∈ orderedTube n ×ˢ (univ : Set (SpatialPoints n))
          from ⟨cfg_zero_mem_orderedTube x h, trivial⟩))
      have hc : Continuous fun y : ℝ => (cfg x ((y : ℂ) * I) o, spatialPoints x) := by
        refine Continuous.prodMk ?_ continuous_const
        refine continuous_pi fun j => ?_
        simp only [cfg]
        fun_prop
      have h0 := hc.tendsto 0
      simp only [ofReal_zero, zero_mul] at h0
      exact (hcat.tendsto.comp h0).mono_left nhdsWithin_le_nhds
  exact ht.limUnder_eq

end Strict

/-! ## B. Separation of the OS offsets -/

section Offsets

variable {n : ℕ}

theorem mem_leftCuts (m : ℕ) (as : List ℝ) :
    ∀ (k : ℕ) (p : ℕ × ℝ), p ∈ leftCuts m k as → p.2 ∈ as := by
  induction as with
  | nil => intro k p hp; simp [leftCuts] at hp
  | cons a as ih =>
    intro k p hp
    simp only [leftCuts, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · exact List.mem_cons_of_mem _ (ih _ _ hp)

theorem mem_cutsFrom (as : List ℝ) :
    ∀ (k : ℕ) (p : ℕ × ℝ), p ∈ cutsFrom k as → p.2 ∈ as := by
  induction as with
  | nil => intro k p hp; simp [cutsFrom] at hp
  | cons a as ih =>
    intro k p hp
    simp only [cutsFrom, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · exact List.mem_cons_of_mem _ (ih _ _ hp)

theorem getElem_mem_leftCuts (m : ℕ) (as : List ℝ) :
    ∀ (k j : ℕ) (hj : j < as.length), (m - (k + j), as[j]) ∈ leftCuts m k as := by
  induction as with
  | nil => intro k j hj; simp at hj
  | cons a as ih =>
    intro k j hj
    cases j with
    | zero => simp [leftCuts]
    | succ j =>
      simp only [leftCuts, List.getElem_cons_succ, List.mem_cons]
      right
      have := ih (k + 1) j (by simpa using hj)
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

theorem getElem_mem_cutsFrom (as : List ℝ) :
    ∀ (k j : ℕ) (hj : j < as.length), (k + j, as[j]) ∈ cutsFrom k as := by
  induction as with
  | nil => intro k j hj; simp at hj
  | cons a as ih =>
    intro k j hj
    cases j with
    | zero => simp [cutsFrom]
    | succ j =>
      simp only [cutsFrom, List.getElem_cons_succ, List.mem_cons]
      right
      have := ih (k + 1) j (by simpa using hj)
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

/-- The cut list of `⟨osVec u as, e^{-sH} osVec u' as'⟩`. -/
def osCuts (m : ℕ) (as as' : List ℝ) (s : ℝ) : List (ℕ × ℝ) :=
  leftCuts m 0 as ++ ((0, s) :: cutsFrom 0 as').map fun p => (m + p.1, p.2)

theorem osCuts_pos (m : ℕ) {as as' : List ℝ} (has : ∀ a ∈ as, 0 < a)
    (has' : ∀ a ∈ as', 0 < a) {s : ℝ} (hs : 0 < s) : ∀ p ∈ osCuts m as as' s, 0 < p.2 := by
  intro p hp
  simp only [osCuts, List.mem_append, List.map_cons, List.mem_cons, List.mem_map] at hp
  rcases hp with hp | rfl | ⟨q, hq, rfl⟩
  · exact has _ (mem_leftCuts m as 0 p hp)
  · exact hs
  · exact has' _ (mem_cutsFrom as' 0 q hq)

theorem im_gapOff_imagL (l : List (ℕ × ℝ)) (j : Fin n) :
    (gapOff (imagL l) j).im = (l.map fun p => p.2 * rightInd p.1 j).sum := by
  induction l with
  | nil => simp [gapOff, imagL]
  | cons p l ih =>
    simp only [imagL, List.map_cons] at ih ⊢
    simp only [gapOff, Pi.add_apply, add_im, blockOff, List.sum_cons]
    rw [ih]
    simp

/-- One positive cut strictly between `a` and `b` separates them. -/
theorem gapOff_im_sep (l : List (ℕ × ℝ)) (hl : ∀ p ∈ l, 0 ≤ p.2) {a b : Fin n} (hab : a ≤ b)
    {δ : ℝ} (hw : ∃ p ∈ l, (a : ℕ) < p.1 ∧ p.1 ≤ (b : ℕ) ∧ δ ≤ p.2) :
    δ ≤ (gapOff (imagL l) b).im - (gapOff (imagL l) a).im := by
  simp only [im_gapOff_imagL]
  induction l with
  | nil => simp at hw
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hp0 := hl p (by simp)
    have hmono : p.2 * rightInd p.1 a ≤ p.2 * rightInd p.1 b :=
      mul_le_mul_of_nonneg_left (rightInd_mono p.1 hab) hp0
    have hrest : ∀ l' : List (ℕ × ℝ), (∀ q ∈ l', 0 ≤ q.2) →
        (l'.map fun q => q.2 * rightInd q.1 a).sum ≤ (l'.map fun q => q.2 * rightInd q.1 b).sum := by
      intro l' hl'
      induction l' with
      | nil => simp
      | cons q l' ihq =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (mul_le_mul_of_nonneg_left (rightInd_mono q.1 hab) (hl' q (by simp)))
          (ihq fun r hr => hl' r (by simp [hr]))
    obtain ⟨q, hq, hqa, hqb, hqδ⟩ := hw
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · have h1 : rightInd (n := n) q.1 a = 0 := by simp [rightInd]; omega
      have h2 : rightInd (n := n) q.1 b = 1 := by simp [rightInd]; omega
      have := hrest l fun r hr => hl r (by simp [hr])
      rw [h1, h2] at hmono ⊢
      linarith
    · have := ih (fun r hr => hl r (by simp [hr])) ⟨q, hq, hqa, hqb, hqδ⟩
      linarith

theorem exists_lower_bound (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) :
    ∃ δ, 0 < δ ∧ ∀ a ∈ l, δ ≤ a := by
  induction l with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons a l ih =>
    obtain ⟨δ, hδ, h⟩ := ih fun b hb => hl b (by simp [hb])
    refine ⟨min a δ, lt_min (hl a (by simp)) hδ, fun b hb => ?_⟩
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h b hb)

/-- **Separation of the OS offsets (general form).** Any positive cut list containing the left
cuts of `as` and the right cuts of `as'` (one separation per letter on each side) separates
every relative time of the joint word by at least the smallest separation. -/
theorem cuts_separated {m m' : ℕ} {as as' : List ℝ} (hlen : as.length = m)
    (hlen' : as'.length = m') (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a)
    (L : List (ℕ × ℝ)) (hL : ∀ p ∈ L, 0 < p.2) (hleft : ∀ p ∈ leftCuts m 0 as, p ∈ L)
    (hright : ∀ p ∈ cutsFrom 0 as', (m + p.1, p.2) ∈ L) (hn : n = m + m') :
    ∃ δ, Separated (gapOff (n := n) (imagL L)) δ := by
  obtain ⟨δ, hδ, hle⟩ := exists_lower_bound (as ++ as') fun a ha => by
    rcases List.mem_append.1 ha with h | h
    · exact has a h
    · exact has' a h
  refine ⟨δ, hδ, fun a b hab => ?_⟩
  refine gapOff_im_sep _ (fun p hp => (hL p hp).le) hab.le ?_
  have hab' : (a : ℕ) < b := hab
  have hb := b.isLt
  by_cases h1 : (a : ℕ) + 1 ≤ m
  · -- left cut at `a + 1 = m - j`, `j = m - 1 - a`
    have hj : m - 1 - (a : ℕ) < as.length := by omega
    refine ⟨(m - (0 + (m - 1 - (a : ℕ))), as[m - 1 - (a : ℕ)]), ?_, ?_, ?_, ?_⟩
    · exact hleft _ (getElem_mem_leftCuts m as 0 _ hj)
    · show (a : ℕ) < m - (0 + (m - 1 - (a : ℕ))); omega
    · show m - (0 + (m - 1 - (a : ℕ))) ≤ (b : ℕ); omega
    · exact hle _ (List.mem_append_left _ (List.getElem_mem _))
  · -- right cut at `a + 1 = m + j`, `j = a + 1 - m`
    have hj : (a : ℕ) + 1 - m < as'.length := by omega
    refine ⟨(m + (0 + ((a : ℕ) + 1 - m)), as'[(a : ℕ) + 1 - m]), ?_, ?_, ?_, ?_⟩
    · exact hright _ (getElem_mem_cutsFrom as' 0 _ hj)
    · show (a : ℕ) < m + (0 + ((a : ℕ) + 1 - m)); omega
    · show m + (0 + ((a : ℕ) + 1 - m)) ≤ (b : ℕ); omega
    · exact hle _ (List.mem_append_right _ (List.getElem_mem _))

theorem osCuts_separated {m m' : ℕ} {as as' : List ℝ} (hlen : as.length = m)
    (hlen' : as'.length = m') (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a)
    {s : ℝ} (hs : 0 < s) (hn : n = m + m') :
    ∃ δ, Separated (gapOff (n := n) (imagL (osCuts m as as' s))) δ :=
  cuts_separated hlen hlen' has has' _ (osCuts_pos m has has' hs)
    (fun p hp => List.mem_append_left _ hp)
    (fun p hp => by
      simp only [osCuts, List.mem_append, List.map_cons, List.mem_cons, List.mem_map]
      exact Or.inr (Or.inr ⟨p, hp, rfl⟩)) hn

/-- The cut list of `⟨osVec u as, osVec u' as'⟩` (no heat). -/
def osCuts0 (m : ℕ) (as as' : List ℝ) : List (ℕ × ℝ) :=
  leftCuts m 0 as ++ (cutsFrom 0 as').map fun p => (m + p.1, p.2)

theorem osCuts0_pos (m : ℕ) {as as' : List ℝ} (has : ∀ a ∈ as, 0 < a)
    (has' : ∀ a ∈ as', 0 < a) : ∀ p ∈ osCuts0 m as as', 0 < p.2 := by
  intro p hp
  simp only [osCuts0, List.mem_append, List.mem_map] at hp
  rcases hp with hp | ⟨q, hq, rfl⟩
  · exact has _ (mem_leftCuts m as 0 p hp)
  · exact has' _ (mem_cutsFrom as' 0 q hq)

theorem osCuts0_separated {m m' : ℕ} {as as' : List ℝ} (hlen : as.length = m)
    (hlen' : as'.length = m') (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a)
    (hn : n = m + m') :
    ∃ δ, Separated (gapOff (n := n) (imagL (osCuts0 m as as'))) δ :=
  cuts_separated hlen hlen' has has' _ (osCuts0_pos m has has')
    (fun p hp => List.mem_append_left _ hp)
    (fun p hp => by
      simp only [osCuts0, List.mem_append, List.mem_map]
      exact Or.inr ⟨p, hp, rfl⟩) hn

end Offsets

/-! ## C. The OS heat matrix element as a strict-tube integral -/

section Matrix

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (u : List (T.labels.carrier × TestFunction))

theorem joinN_zero (u' : List (T.labels.carrier × TestFunction)) :
    joinN A u u' 0 0 = 0 := by
  funext j
  simp only [joinN, extShift, Pi.zero_apply]
  split_ifs <;> rfl

theorem jPsi_eq_surface (u' : List (T.labels.carrier × TestFunction)) :
    jPsi S u u' = fun c => S.surface _ (wLabels (jWord u u' (A := A)))
      (SchwartzMap.compSubConstCLM ℂ (timeShift c) (wTest S (jWord u u' (A := A)))) := by
  funext c
  rw [jPsi, extO_real]

include S in
/-- **OS heat matrix element = multi-gap object at imaginary offsets.** -/
theorem inner_osVec_heat_extO (u' : List (T.labels.carrier × TestFunction)) (as as' : List ℝ)
    (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a) {s : ℝ} (hs : 0 < s) :
    inner ℂ (osVec A u as) (heatOp A s (osVec A u' as')) =
      extO S (wLabels (jWord u u' (A := A))) (wTest S (jWord u u' (A := A)))
        (gapOff (imagL (osCuts u.length as as' s))) := by
  rw [osVec, osVec, inner_osAux_heat S u u' as as' has has' hs 0 0, joinN_zero,
    extO_gap_real S _ _ _ (osCuts_pos u.length has has' hs), jPsi_eq_surface]
  rfl

include S in
/-- **OS heat matrix element as a Euclidean-tube integral.** With one separation per
letter, the matrix element is the direct integral of the public `wave` at the strictly
ordered imaginary times `osCuts`, smeared in real times and space by the tests. -/
theorem inner_osVec_heat_wave (u' : List (T.labels.carrier × TestFunction)) (as as' : List ℝ)
    (hlen : as.length = u.length) (hlen' : as'.length = u'.length)
    (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a) {s : ℝ} (hs : 0 < s) :
    inner ℂ (osVec A u as) (heatOp A s (osVec A u' as')) =
      ∫ x : Points (jWord u u' (A := A)).length,
        S.wave _ (cfg x 0 (gapOff (imagL (osCuts u.length as as' s))))
          (spatialPoints x) (wLabels (jWord u u' (A := A))) *
          wTest S (jWord u u' (A := A)) x := by
  obtain ⟨δ, hδ⟩ := osCuts_separated (n := (jWord u u' (A := A)).length) hlen hlen' has has' hs
    (length_jWord u u')
  rw [inner_osVec_heat_extO S u u' as as' has has' hs, extO_strict S _ _ hδ]

include S in
/-- **OS Gram element = multi-gap object at imaginary offsets** (no heat). -/
theorem inner_osVec_extO (u' : List (T.labels.carrier × TestFunction)) (as as' : List ℝ)
    (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a) :
    inner ℂ (osVec A u as) (osVec A u' as') =
      extO S (wLabels (jWord u u' (A := A))) (wTest S (jWord u u' (A := A)))
        (gapOff (imagL (osCuts0 u.length as as'))) := by
  rw [osVec, osVec, inner_osAux_osAux S u u' as as' has has' 0 0, joinN_zero,
    extO_gap_real S _ _ _ (osCuts0_pos u.length has has'), jPsi_eq_surface]
  rfl

include S in
/-- **OS Gram element as a Euclidean-tube integral** (no heat). -/
theorem inner_osVec_wave (u' : List (T.labels.carrier × TestFunction)) (as as' : List ℝ)
    (hlen : as.length = u.length) (hlen' : as'.length = u'.length)
    (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a) :
    inner ℂ (osVec A u as) (osVec A u' as') =
      ∫ x : Points (jWord u u' (A := A)).length,
        S.wave _ (cfg x 0 (gapOff (imagL (osCuts0 u.length as as'))))
          (spatialPoints x) (wLabels (jWord u u' (A := A))) *
          wTest S (jWord u u' (A := A)) x := by
  obtain ⟨δ, hδ⟩ := osCuts0_separated (n := (jWord u u' (A := A)).length) hlen hlen' has has'
    (length_jWord u u')
  rw [inner_osVec_extO S u u' as as' has has', extO_strict S _ _ hδ]

end Matrix

end MassGapBridge.Euclid
