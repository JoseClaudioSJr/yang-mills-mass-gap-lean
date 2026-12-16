import MassGapBridge.PhaseContinuity
import MassGapBridge.PhaseTransfer
import MassGapBridge.OSSharp

/-!
# Phase 2.7: input (I1) for the OS vectors

For the phase family `P : Phases T` and the time-smeared OS vectors `osVec`:

* `continuous_inner_osVec_heat`: `i ↦ ⟨osVec_i(u, as), e^{-sH_i} osVec_i(u', as')⟩` is continuous;
* `continuous_inner_osVec`, `continuous_inner_vacuum_osVec`: Gram elements and vacuum overlaps;
* `continuous_heat_osVecCent`: **(I1)** for the centered OS vectors
  `osVec − ⟨Ω, osVec⟩ Ω`: `i ↦ ⟨ψ_i, e^{-sH_i} ψ_i⟩` is continuous for `s > 0`. This is exactly
  the hypothesis `hcont` of `PhaseTransfer.heat_le_all_phases`;
* `heat_le_all_phases_osVec`: the transfer of `PhaseTransfer` with (I1) **discharged**: the
  integrated rate (I2) for a centered OS vector gives the rate at every phase.

Proof: the matrix element is the multi-gap object `extO` at imaginary offsets
(`inner_osVec_heat_extO`); the joint word and its test do not depend on the phase
(`PhaseSource.commonAdjoint`, uniqueness of the tensor test); `PhaseContinuity.extO_gap_uniform`
gives continuity in the phase. Only the public API is used.

(I2) is **not** addressed here.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set Real YangMills YangMills.Hierarchy
  MassGapBridge.Tube YangMillsMassGap

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (P : Reconstruction.Phases T)

/-- The left block of a joint word does not depend on the phase. -/
theorem leftWord_phase (i : T.Character) (u : List (T.labels.carrier × TestFunction)) :
    leftWord (P.phaseTheory i).2 u = leftWord T.theory u := by
  simp only [leftWord, adjWord, (P.source i).commonAdjoint]

/-- The joint test of a word does not depend on the phase. -/
theorem wTest_phase (i j : T.Character) (W : List (T.labels.carrier × TestFunction)) :
    wTest (P.source i) W = wTest (P.source j) W := by
  ext x
  unfold wTest
  rw [((P.source i).tensor _ (wLabels W) (wTests W)).choose_spec.1 x,
    ((P.source j).tensor _ (wLabels W) (wTests W)).choose_spec.1 x]

theorem extO_word_congr {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    (S : Reconstruction.PhaseSource T χ H A) {W W0 : List (T.labels.carrier × TestFunction)}
    (h : W = W0) (L : List (ℕ × ℝ)) :
    extO S (wLabels W) (wTest S W) (gapOff (imagL L)) =
      extO S (wLabels W0) (wTest S W0) (gapOff (imagL L)) := by
  subst h; rfl

/-- A phase-independent multi-gap value, continuous in the phase. -/
theorem continuous_extO_word (W0 : List (T.labels.carrier × TestFunction)) (L : List (ℕ × ℝ))
    (hL : ∀ p ∈ L, 0 < p.2) :
    Continuous fun i : T.Character =>
      extO (P.source i) (wLabels W0) (wTest (P.source i) W0) (gapOff (imagL L)) := by
  obtain ⟨K, D, -, -, hc⟩ := extO_gap_uniform P (wLabels W0) (wTest (P.source T.selected) W0) L hL
  refine (hc 0).congr fun i => ?_
  rw [wTest_phase P i T.selected]
  congr 1
  funext j
  simp

/-- **Continuity in the phase of the OS heat matrix elements.** -/
theorem continuous_inner_osVec_heat (u u' : List (T.labels.carrier × TestFunction))
    (as as' : List ℝ) (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a) {s : ℝ} (hs : 0 < s) :
    Continuous fun i : T.Character =>
      inner ℂ (osVec (P.phaseTheory i).2 u as)
        (heatOp (P.phaseTheory i).2 s (osVec (P.phaseTheory i).2 u' as')) := by
  refine (continuous_extO_word P (leftWord T.theory u ++ u') (osCuts u.length as as' s)
    (osCuts_pos u.length has has' hs)).congr fun i => ?_
  rw [inner_osVec_heat_extO (P.source i) u u' as as' has has' hs]
  exact (extO_word_congr (P.source i) (by rw [jWord, leftWord_phase]) _).symm

/-- **Continuity in the phase of the OS Gram elements.** -/
theorem continuous_inner_osVec (u u' : List (T.labels.carrier × TestFunction))
    (as as' : List ℝ) (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a) :
    Continuous fun i : T.Character =>
      inner ℂ (osVec (P.phaseTheory i).2 u as) (osVec (P.phaseTheory i).2 u' as') := by
  refine (continuous_extO_word P (leftWord T.theory u ++ u') (osCuts0 u.length as as')
    (osCuts0_pos u.length has has')).congr fun i => ?_
  rw [inner_osVec_extO (P.source i) u u' as as' has has']
  exact (extO_word_congr (P.source i) (by rw [jWord, leftWord_phase]) _).symm

/-- **Continuity in the phase of the vacuum overlaps** `⟨Ω_i, osVec_i⟩`. -/
theorem continuous_inner_vacuum_osVec (u' : List (T.labels.carrier × TestFunction))
    (as' : List ℝ) (has' : ∀ a ∈ as', 0 < a) :
    Continuous fun i : T.Character =>
      inner ℂ (P.phaseTheory i).2.fields.vacuum.1 (osVec (P.phaseTheory i).2 u' as') := by
  have h := continuous_inner_osVec P [] u' [] as' (by simp) has'
  simpa [osVec_nil] using h

/-- The centered time-smeared OS vector `osVec − ⟨Ω, osVec⟩ Ω`. -/
def osVecCent {H : HilbertSpace} (A : WightmanTheory H T.labels)
    (u : List (T.labels.carrier × TestFunction)) (as : List ℝ) : H.carrier :=
  osVec A u as - inner ℂ A.fields.vacuum.1 (osVec A u as) • A.fields.vacuum.1

/-- Truncation for the centered time-smeared OS vectors. -/
theorem inner_osVecCent_heat {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    (S : Reconstruction.PhaseSource T χ H A) (u : List (T.labels.carrier × TestFunction))
    (as : List ℝ) {s : ℝ} (hs : 0 < s) :
    inner ℂ (osVecCent A u as) (heatOp A s (osVecCent A u as)) =
      inner ℂ (osVec A u as) (heatOp A s (osVec A u as)) -
        (starRingEnd ℂ) (inner ℂ A.fields.vacuum.1 (osVec A u as)) *
          inner ℂ A.fields.vacuum.1 (osVec A u as) := by
  have hΩ1 : inner ℂ A.fields.vacuum.1 A.fields.vacuum.1 = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, S.axioms.w1.domain.normalizedVacuum]; simp
  have hEΩ1 := heatOp_vacuum S hs
  have hsym : ∀ v w : H.carrier, inner ℂ (heatOp A s v) w = inner ℂ v (heatOp A s w) := by
    intro v w
    have := heatCLM_isSymmetric S.axioms.w0 hs v w
    simpa [heatCLM_apply] using this
  rw [osVecCent]
  generalize A.fields.vacuum.1 = Ω at hΩ1 hEΩ1 ⊢
  generalize osVec A u as = x
  have hlin : heatOp A s (x - inner ℂ Ω x • Ω) = heatOp A s x - inner ℂ Ω x • Ω := by
    rw [← heatCLM_apply hs, map_sub, map_smul, heatCLM_apply, heatCLM_apply, hEΩ1]
  have hΩx : inner ℂ Ω (heatOp A s x) = inner ℂ Ω x := by rw [← hsym, hEΩ1]
  have hxΩ : inner ℂ x Ω = (starRingEnd ℂ) (inner ℂ Ω x) := (inner_conj_symm x Ω).symm
  rw [hlin]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hΩ1, hΩx, hxΩ]
  ring

/-- **(I1) for the centered OS vectors.** -/
theorem continuous_heat_osVecCent (u : List (T.labels.carrier × TestFunction)) (as : List ℝ)
    (has : ∀ a ∈ as, 0 < a) {s : ℝ} (hs : 0 < s) :
    Continuous fun i : T.Character =>
      heat (P.phaseTheory i).2 (osVecCent (P.phaseTheory i).2 u as) s := by
  have hc : Continuous fun i : T.Character =>
      inner ℂ (osVecCent (P.phaseTheory i).2 u as)
        (heatOp (P.phaseTheory i).2 s (osVecCent (P.phaseTheory i).2 u as)) := by
    have h1 := continuous_inner_osVec_heat P u u as as has has hs
    have h2 := continuous_inner_vacuum_osVec P u as has
    refine ((h1.sub ((Complex.continuous_conj.comp h2).mul h2))).congr fun i => ?_
    rw [inner_osVecCent_heat (P.source i) u as hs]
    rfl
  refine (Complex.continuous_re.comp hc).congr fun i => ?_
  simp only [Function.comp_apply]
  rw [inner_heatOp (P.source i).axioms.w0 hs]
  simp

/-- **Transfer with (I1) discharged.** If the phase average of the heat function of a centered
OS vector has the rate `Δ' < Δ` along some sequence (input (I2), open), every phase has the
rate `Δ`. No atom, no uniqueness of the phase, no continuity hypothesis. -/
theorem heat_le_all_phases_osVec [T.phaseMeasure.IsOpenPosMeasure] [IsFiniteMeasure T.phaseMeasure]
    (u : List (T.labels.carrier × TestFunction)) (as : List ℝ) (has : ∀ a ∈ as, 0 < a) {Δ : ℝ}
    (hdecay : ∀ Δ' < Δ, ∃ A : ℝ, ∃ᶠ s in atTop,
      ∫ i, heat (P.phaseTheory i).2 (osVecCent (P.phaseTheory i).2 u as) s ∂T.phaseMeasure ≤
        A * Real.exp (-(Δ' * s)))
    (i : T.Character) {s : ℝ} (hs : 0 ≤ s) :
    heat (P.phaseTheory i).2 (osVecCent (P.phaseTheory i).2 u as) s ≤
      ((P.phaseTheory i).2.energyMomentum.diagonal
        (osVecCent (P.phaseTheory i).2 u as)).real univ * Real.exp (-(Δ * s)) :=
  heat_le_all_phases T.phaseMeasure P.phaseTheory (fun i => osVecCent (P.phaseTheory i).2 u as)
    (fun i => (P.source i).axioms.w0) (fun s hs => continuous_heat_osVecCent P u as has hs)
    hdecay i hs

end MassGapBridge.Euclid
