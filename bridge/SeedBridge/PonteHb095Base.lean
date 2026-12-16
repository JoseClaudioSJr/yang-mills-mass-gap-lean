import MassGapBridge.OSDense
import MassGapBridge.PhaseOS
import MassGapBridge.RegionGlue
import MassGapBridge.OSTotal
import MassGapBridge.OSSharp
import MassGapBridge.GaugeProjection
import MassGapBridge.PublicReplica
import MassGapBridge.ReplicaWilson
import MassGapBridge.InsertionWindow
import MassGapBridge.ThermalSeed
import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
import Mathlib
import YangMillsMassGap.LemaRPrime
import MassGapBridge.OSShift
import MassGapBridge.InsertionCompose
import MassGapBridge.InsertionMulti
import MassGapBridge.PublicReplica

/-! Scratch R3 (NOT part of the package). Part A: abstract transfer from a countable
family, with integrability (not continuity) in the phase. -/

set_option autoImplicit false

noncomputable section

namespace ScratchR3

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge

/-! ## A1. Spectral closure -/

section Spectral

variable {H : HilbertSpace} {Labels : FieldLabels} (T : WightmanTheory H Labels)

theorem measurableSet_low (Δ : ℝ) : MeasurableSet {p : Spacetime | time p < Δ} :=
  measurableSet_lt continuous_time.measurable measurable_const

theorem diag_low_eq_zero_iff (Δ : ℝ) (φ : H.carrier) :
    T.energyMomentum.diagonal φ {p | time p < Δ} = 0 ↔
      T.energyMomentum.projection {p | time p < Δ} φ = 0 := by
  have h := Spectral.diagonal_real_eq T.energyMomentum (measurableSet_low Δ) φ
  haveI := T.energyMomentum.finite φ
  constructor
  · intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at h
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h.symm)
  · intro h0
    rw [h0, norm_zero] at h
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (by simpa using h)

/-- The low-null vectors form a closed subspace. -/
theorem low_null_of_mem_closure (Δ : ℝ) (D : Set H.carrier)
    (hD : ∀ x ∈ D, T.energyMomentum.diagonal x {p | time p < Δ} = 0) {φ : H.carrier}
    (hφ : φ ∈ closure (Submodule.span ℂ D : Set H.carrier)) :
    T.energyMomentum.diagonal φ {p | time p < Δ} = 0 := by
  rw [diag_low_eq_zero_iff]
  set P := T.energyMomentum.projection {p : Spacetime | time p < Δ}
  have hspan : (Submodule.span ℂ D : Set H.carrier) ⊆ {φ | P φ = 0} := fun φ hφ =>
    (Submodule.span_le (p := LinearMap.ker (P : H.carrier →ₗ[ℂ] H.carrier))).2
      (fun ψ hψ => (diag_low_eq_zero_iff T Δ ψ).1 (hD ψ hψ)) hφ
  exact closure_minimal hspan (isClosed_eq P.continuous continuous_const) hφ

end Spectral

/-! ## A2. Integrated rate ⇒ a.e. phase, with integrability only -/

section Phases

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]
  {Labels : FieldLabels} (θ : X → Σ H : HilbertSpace, WightmanTheory H Labels)
  (ψ : ∀ i, (θ i).1.carrier)

theorem ae_low_null_of_integrated_rate' (hW0 : ∀ i, (θ i).2.W0)
    (hint : ∀ s : ℝ, 0 < s → Integrable (fun i => heat (θ i).2 (ψ i) s) μ)
    {Δ'' Δ' : ℝ} (hlt : Δ'' < Δ') {A : ℝ}
    (hdecay : ∃ᶠ s in atTop, ∫ i, heat (θ i).2 (ψ i) s ∂μ ≤ A * Real.exp (-(Δ' * s))) :
    ∀ᵐ i ∂μ, ((θ i).2.energyMomentum.diagonal (ψ i)) {p | time p < Δ''} = 0 := by
  set E : ℕ → Set X := fun k =>
    {i | 1 / ((k : ℝ) + 1) ≤ ((θ i).2.energyMomentum.diagonal (ψ i)).real {p | time p < Δ''}}
    with hEdef
  have hE : ∀ k, μ (E k) = 0 := by
    intro k
    have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
    refine measure_null_of_markov_rate (E k) (fun s i => heat (θ i).2 (ψ i) s)
      (fun s => 1 / ((k : ℝ) + 1) * Real.exp (-(s * Δ'')))
      (fun s => A / (1 / ((k : ℝ) + 1)) * Real.exp (-((Δ' - Δ'') * s))) ?_ ?_
    · refine (hdecay.and_eventually (eventually_gt_atTop 0)).mono fun s ⟨hs, hs0⟩ => ?_
      refine ⟨by positivity, fun i => heat_nonneg' _ _ _, hint s hs0, fun i hi => ?_, ?_⟩
      · have hlow := measure_low_le_heat (hW0 i) (ψ i) Δ'' hs0.le
        exact (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le).trans hlow
      · refine hs.trans (le_of_eq ?_)
        have hexp : Real.exp (-(Δ' * s)) =
            Real.exp (-(s * Δ'')) * Real.exp (-((Δ' - Δ'') * s)) := by
          rw [← Real.exp_add]; ring_nf
        rw [hexp]
        field_simp
    · have h1 : Tendsto (fun s : ℝ => (Δ' - Δ'') * s) atTop atTop :=
        tendsto_id.const_mul_atTop (sub_pos.2 hlt)
      have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      simpa using h2.const_mul (A / (1 / ((k : ℝ) + 1)))
  have hU : μ (⋃ k, E k) = 0 := measure_iUnion_null hE
  rw [ae_iff]
  refine measure_mono_null (fun i hi => ?_) hU
  simp only [mem_setOf_eq] at hi
  haveI := (θ i).2.energyMomentum.finite (ψ i)
  have hpos : 0 < ((θ i).2.energyMomentum.diagonal (ψ i)).real {p | time p < Δ''} := by
    refine lt_of_le_of_ne measureReal_nonneg (Ne.symm ?_)
    rw [Ne, measureReal_eq_zero_iff]
    exact hi
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  exact mem_iUnion.2 ⟨k, hk.le⟩

omit [IsFiniteMeasure μ] in
/-- **From a.e. low-null to every phase.** -/
theorem heat_le_all_of_ae_low [μ.IsOpenPosMeasure] (hW0 : ∀ i, (θ i).2.W0)
    (hcont : ∀ s : ℝ, 0 < s → Continuous fun i => heat (θ i).2 (ψ i) s) {Δ : ℝ}
    (hlow : ∀ Δ'' < Δ, ∀ᵐ i ∂μ, ((θ i).2.energyMomentum.diagonal (ψ i)) {p | time p < Δ''} = 0)
    (i : X) {s : ℝ} (hs : 0 ≤ s) :
    heat (θ i).2 (ψ i) s ≤
      ((θ i).2.energyMomentum.diagonal (ψ i)).real univ * Real.exp (-(Δ * s)) := by
  refine heat_le_of_frequently (hW0 i) (ψ i) (fun Δ'' hΔ'' => ?_) hs
  refine ⟨heat (θ i).2 (ψ i) 1 * Real.exp Δ'', Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr
  have h : heat (θ i).2 (ψ i) (1 + (r - 1)) ≤
      Real.exp (-(Δ'' * (r - 1))) * heat (θ i).2 (ψ i) 1 := by
    refine le_of_ae_le_of_continuous (μ := μ) (hcont (1 + (r - 1)) (by linarith))
      (continuous_const.mul (hcont 1 one_pos)) ?_ i
    filter_upwards [hlow Δ'' hΔ''] with j hj
    exact heat_add_le_of_low_null (hW0 j) (ψ j) hj zero_le_one (by linarith)
  rw [show (1 : ℝ) + (r - 1) = r by ring] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_comm, mul_assoc, ← Real.exp_add]
  ring_nf

end Phases

/-! ## A3. Gap of the selected theory from a.e. low-null of the centered smeared family -/

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem hasGapsAt_selected_of_ae_low (P : Reconstruction.Phases T)
    [T.phaseMeasure.IsOpenPosMeasure] [IsFiniteMeasure T.phaseMeasure] {Δ : ℝ} (hΔ : 0 < Δ)
    (hlow : ∀ (u : List (T.labels.carrier × TestFunction)) (as : List ℝ),
      as.length = u.length → (∀ a ∈ as, 0 < a) → ∀ Δ'' < Δ, ∀ᵐ i ∂T.phaseMeasure,
        ((P.phaseTheory i).2.energyMomentum.diagonal
          (osVecCent (P.phaseTheory i).2 u as)) {p | time p < Δ''} = 0) :
    HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ := by
  haveI := T.characterCompact
  haveI := T.characterBorel
  refine gaps_of_sigma_eq P.selectedTheory ?_
  refine MassGapBridge.RegionGlue.hasGapsAt_of_decay (P.source T.selected).axioms hΔ
    {x | ∃ (u : List (T.labels.carrier × TestFunction)) (as : List ℝ),
      as.length = u.length ∧ (∀ a ∈ as, 0 < a) ∧
        x = osVecCent (P.phaseTheory T.selected).2 u as} ?_ ?_
  · intro φ hφ
    have hcl : φ ∈ closure (Submodule.span ℂ (osSet (P.phaseTheory T.selected).2) :
        Set (P.phaseTheory T.selected).1.carrier) := by
      rw [← Submodule.topologicalClosure_coe, topologicalClosure_span_osSet (P.source T.selected)]
      trivial
    have hφ' : centerL (P.phaseTheory T.selected).2.fields.vacuum.1 φ = φ := by
      rw [centerL_apply, hφ, zero_smul, sub_zero]
    rw [← hφ']
    refine map_mem_closure (centerL _).continuous hcl ?_
    intro x hx
    have hm : (centerL (P.phaseTheory T.selected).2.fields.vacuum.1) x ∈
        Submodule.map ((centerL (P.phaseTheory T.selected).2.fields.vacuum.1 :
          _ →L[ℂ] _) : _ →ₗ[ℂ] _) (Submodule.span ℂ (osSet (P.phaseTheory T.selected).2)) :=
      ⟨x, hx, rfl⟩
    rw [Submodule.map_span] at hm
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨y, ⟨u, as, hl, hp, rfl⟩, rfl⟩
    exact ⟨u, as, hl, hp, by simp [centerL_apply, osVecCent]⟩
  · rintro _ ⟨u, as, hl, hp, rfl⟩
    exact ⟨_, fun t ht => heat_le_all_of_ae_low T.phaseMeasure P.phaseTheory
      (fun i => osVecCent (P.phaseTheory i).2 u as) (fun i => (P.source i).axioms.w0)
      (fun s hs => continuous_heat_osVecCent P u as hp hs) (hlow u as hl hp) T.selected ht⟩


end ScratchR3

namespace ScratchR3

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge

/-! ## C1. Continuity of the offsets in the separations -/

theorem gapOff_append {n : ℕ} (l₁ l₂ : List (ℕ × ℂ)) :
    gapOff (n := n) (l₁ ++ l₂) = gapOff l₁ + gapOff l₂ := by
  induction l₁ with
  | nil => simp [gapOff]
  | cons p l ih => simp only [List.cons_append, gapOff, ih, add_assoc]

theorem continuous_blockOff_real {n : ℕ} (k : ℕ) :
    Continuous fun r : ℝ => blockOff (n := n) k ((r : ℂ) * I) := by
  refine continuous_pi fun j => ?_
  simp only [blockOff]
  fun_prop

theorem continuous_gapOff_leftCuts {n : ℕ} (m : ℕ) :
    ∀ (l k : ℕ), Continuous fun a : Fin l → ℝ =>
      gapOff (n := n) (imagL (leftCuts m k (List.ofFn a)))
  | 0, k => by simpa [leftCuts, imagL, gapOff] using continuous_const
  | l + 1, k => by
    have e : (fun a : Fin (l + 1) → ℝ => gapOff (n := n) (imagL (leftCuts m k (List.ofFn a)))) =
        fun a => blockOff (m - k) (((a 0 : ℝ) : ℂ) * I) +
          gapOff (n := n) (imagL (leftCuts m (k + 1) (List.ofFn fun i => a i.succ))) := by
      funext a
      rw [List.ofFn_succ]
      rfl
    rw [e]
    exact ((continuous_blockOff_real (m - k)).comp (continuous_apply 0)).add
      ((continuous_gapOff_leftCuts m l (k + 1)).comp
        (continuous_pi fun i => continuous_apply i.succ))

theorem continuous_gapOff_cutsFrom {n : ℕ} (m : ℕ) :
    ∀ (l k : ℕ), Continuous fun a : Fin l → ℝ =>
      gapOff (n := n) (imagL ((cutsFrom k (List.ofFn a)).map fun p => (m + p.1, p.2)))
  | 0, k => by simpa [cutsFrom, imagL, gapOff] using continuous_const
  | l + 1, k => by
    have e : (fun a : Fin (l + 1) → ℝ =>
        gapOff (n := n) (imagL ((cutsFrom k (List.ofFn a)).map fun p => (m + p.1, p.2)))) =
        fun a => blockOff (m + k) (((a 0 : ℝ) : ℂ) * I) +
          gapOff (n := n) (imagL ((cutsFrom (k + 1) (List.ofFn fun i => a i.succ)).map
            fun p => (m + p.1, p.2))) := by
      funext a
      rw [List.ofFn_succ]
      rfl
    rw [e]
    exact ((continuous_blockOff_real (m + k)).comp (continuous_apply 0)).add
      ((continuous_gapOff_cutsFrom m l (k + 1)).comp
        (continuous_pi fun i => continuous_apply i.succ))

theorem continuous_gapOff_osCuts0 {n : ℕ} (m l l' : ℕ) :
    Continuous fun p : (Fin l → ℝ) × (Fin l' → ℝ) =>
      gapOff (n := n) (imagL (osCuts0 m (List.ofFn p.1) (List.ofFn p.2))) := by
  have e : (fun p : (Fin l → ℝ) × (Fin l' → ℝ) =>
      gapOff (n := n) (imagL (osCuts0 m (List.ofFn p.1) (List.ofFn p.2)))) =
      fun p => gapOff (n := n) (imagL (leftCuts m 0 (List.ofFn p.1))) +
        gapOff (n := n) (imagL ((cutsFrom 0 (List.ofFn p.2)).map fun q => (m + q.1, q.2))) := by
    funext p
    rw [osCuts0, imagL, List.map_append, gapOff_append]
    rfl
  rw [e]
  exact ((continuous_gapOff_leftCuts m l 0).comp continuous_fst).add
    ((continuous_gapOff_cutsFrom m l' 0).comp continuous_snd)

theorem mem_ofFn_le {l : ℕ} {a : Fin l → ℝ} {δ : ℝ} (h : ∀ j, δ ≤ a j) :
    ∀ x ∈ List.ofFn a, δ ≤ x := by
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  exact h j

theorem length_ofFn' {l : ℕ} (a : Fin l → ℝ) : (List.ofFn a).length = l := List.length_ofFn

/-! ## C2. Gram continuity and norm continuity of sharp vectors in the separations -/

section Sharp

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (u : List (T.labels.carrier × TestFunction))

/-- The sharp Gram integral as a function of the two separation vectors. -/
def GI (p : (Fin u.length → ℝ) × (Fin u.length → ℝ)) : ℂ :=
  ∫ y : Points (jWord u u (A := A)).length,
    S.wave _ (gapOff (imagL (osCuts0 u.length (List.ofFn p.1) (List.ofFn p.2))))
      (spatialPoints y) (wLabels (jWord u u (A := A))) *
      tensorTest (wTests (jWord u u (A := A))) y

theorem continuous_spatialPoints' (N : ℕ) : Continuous (spatialPoints : Points N → _) := by
  refine continuous_pi fun j => ?_
  simp only [spatialPoints, spatial]
  fun_prop

theorem continuousAt_GI (p0 : (Fin u.length → ℝ) × (Fin u.length → ℝ))
    (h0 : ∀ j, 0 < p0.1 j ∧ 0 < p0.2 j) : ContinuousAt (GI S u) p0 := by
  set N := (jWord u u (A := A)).length with hNdef
  set L := wLabels (jWord u u (A := A))
  set Tt : Points N → ℂ := tensorTest (wTests (jWord u u (A := A))) with hTtdef
  set O : (Fin u.length → ℝ) × (Fin u.length → ℝ) → Fin N → ℂ := fun p =>
    gapOff (n := N) (imagL (osCuts0 u.length (List.ofFn p.1) (List.ofFn p.2))) with hOdef
  have hOc : Continuous O := continuous_gapOff_osCuts0 u.length u.length u.length
  obtain ⟨δ1, hδ1, hle1⟩ := exists_lower_bound (List.ofFn p0.1 ++ List.ofFn p0.2) fun a ha => by
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h; exact (h0 j).1
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h; exact (h0 j).2
  set δ := δ1 / 2 with hδdef
  have hδ : 0 < δ := by positivity
  set U : Set ((Fin u.length → ℝ) × (Fin u.length → ℝ)) := {p | ∀ j, δ < p.1 j ∧ δ < p.2 j}
  have hU : U ∈ 𝓝 p0 := by
    refine Filter.eventually_all.2 fun j => ?_
    have h1 : δ < p0.1 j := by
      have := hle1 _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨j, rfl⟩)); linarith
    have h2 : δ < p0.2 j := by
      have := hle1 _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩)); linarith
    exact (((continuous_apply j).comp continuous_fst).continuousAt.eventually
      (lt_mem_nhds h1)).and
      (((continuous_apply j).comp continuous_snd).continuousAt.eventually (lt_mem_nhds h2))
  have hsep : ∀ p ∈ U, Separated (O p) δ := by
    intro p hp
    have hle : ∀ a ∈ List.ofFn p.1 ++ List.ofFn p.2, δ ≤ a := by
      intro a ha
      rcases List.mem_append.1 ha with h | h
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h; exact (hp j).1.le
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h; exact (hp j).2.le
    have hpos : ∀ a ∈ List.ofFn p.1, 0 < a := fun a ha =>
      hδ.trans_le (hle a (List.mem_append_left _ ha))
    have hpos' : ∀ a ∈ List.ofFn p.2, 0 < a := fun a ha =>
      hδ.trans_le (hle a (List.mem_append_right _ ha))
    exact cuts_separated_le List.length_ofFn List.length_ofFn hδ hle _
      (osCuts0_pos u.length hpos hpos') (fun q hq => List.mem_append_left _ hq)
      (fun q hq => by
        simp only [osCuts0, List.mem_append, List.mem_map]
        exact Or.inr ⟨q, hq, rfl⟩) (length_jWord u u)
  obtain ⟨K, mm, hK, hbd⟩ := wave_sep_bound_unif S L
  set B := K * (min δ 1)⁻¹ ^ mm with hBdef
  have hwb : ∀ p ∈ U, ∀ y : Points N, ‖S.wave N (O p) (spatialPoints y) L‖ ≤ B := by
    intro p hp y
    have := hbd (O p) δ (hsep p hp) (scaleL N 0 y)
    rwa [cfg_scaleL_zero, spatialPoints_scaleL] at this
  have hmem : ∀ p ∈ U, O p ∈ orderedTube N := by
    intro p hp
    have := cfg_zero_mem_orderedTube (scaleL N 0 (0 : Points N)) (hsep p hp)
    rwa [cfg_scaleL_zero] at this
  have hTc : Continuous Tt := continuous_tensorTest _
  have hcy : ∀ p ∈ U, Continuous fun y : Points N => S.wave N (O p) (spatialPoints y) L :=
    fun p hp => (S.continuous N L).comp_continuous
      (continuous_const.prodMk (continuous_spatialPoints' N)) fun y => ⟨hmem p hp, trivial⟩
  have hcp : ∀ y : Points N, ContinuousAt (fun p => S.wave N (O p) (spatialPoints y) L) p0 := by
    intro y
    have hon : ContinuousOn (fun p => S.wave N (O p) (spatialPoints y) L) U :=
      (S.continuous N L).comp (hOc.continuousOn.prodMk continuousOn_const)
        fun p hp => ⟨hmem p hp, trivial⟩
    exact hon.continuousAt hU
  refine continuousAt_of_dominated (bound := fun y => B * ‖Tt y‖) ?_ ?_
    ((integrable_tensor_jWord S u u).norm.const_mul B) ?_
  · filter_upwards [hU] with p hp
    exact ((hcy p hp).mul hTc).aestronglyMeasurable
  · filter_upwards [hU] with p hp
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hwb p hp y) (norm_nonneg _)
  · exact Eventually.of_forall fun y => (hcp y).mul continuousAt_const

/-- The sharp vector as a function of the separation vector. -/
def osA {H' : HilbertSpace} (A' : WightmanTheory H' T.labels)
    (u' : List (T.labels.carrier × TestFunction)) (a : Fin u'.length → ℝ) : H'.carrier :=
  osSharp A' u' (List.ofFn a)

theorem inner_osA {a b : Fin u.length → ℝ} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    inner ℂ (osA A u a) (osA A u b) = GI S u (a, b) := by
  have hpa : ∀ x ∈ List.ofFn a, 0 < x := fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; exact ha j
  have hpb : ∀ x ∈ List.ofFn b, 0 < x := fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; exact hb j
  exact inner_osSharp S u u (List.ofFn a) (List.ofFn b) List.length_ofFn List.length_ofFn hpa hpb

include S in
/-- **Norm continuity of the sharp vector in the separations**, per phase. -/
theorem tendsto_osA (a0 : Fin u.length → ℝ) (h0 : ∀ j, 0 < a0 j) :
    Tendsto (osA A u) (𝓝 a0) (𝓝 (osA A u a0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpos : ∀ᶠ a in 𝓝 a0, ∀ j, 0 < a j := Filter.eventually_all.2 fun j =>
    (continuous_apply j).continuousAt.eventually (lt_mem_nhds (h0 j))
  have key : ∀ᶠ a in 𝓝 a0, ‖osA A u a - osA A u a0‖ ^ 2 =
      (GI S u (a, a) - GI S u (a, a0) - GI S u (a0, a) + GI S u (a0, a0)).re := by
    filter_upwards [hpos] with a ha
    rw [@norm_sq_eq_re_inner ℂ, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_osA S u ha ha, inner_osA S u ha h0, inner_osA S u h0 ha, inner_osA S u h0 h0]
    rw [RCLike.re_to_complex]
    congr 1
    ring
  have hc := continuousAt_GI S u (a0, a0) fun j => ⟨h0 j, h0 j⟩
  have t1 : Tendsto (fun a => GI S u (a, a)) (𝓝 a0) (𝓝 (GI S u (a0, a0))) :=
    hc.tendsto.comp ((continuous_id.prodMk continuous_id).tendsto a0)
  have t2 : Tendsto (fun a => GI S u (a, a0)) (𝓝 a0) (𝓝 (GI S u (a0, a0))) :=
    hc.tendsto.comp ((continuous_id.prodMk continuous_const).tendsto a0)
  have t3 : Tendsto (fun a => GI S u (a0, a)) (𝓝 a0) (𝓝 (GI S u (a0, a0))) :=
    hc.tendsto.comp ((continuous_const.prodMk continuous_id).tendsto a0)
  have hlim : Tendsto (fun a => (GI S u (a, a) - GI S u (a, a0) - GI S u (a0, a) +
      GI S u (a0, a0)).re) (𝓝 a0) (𝓝 0) := by
    have := (Complex.continuous_re.tendsto _).comp
      (((t1.sub t2).sub t3).add (tendsto_const_nhds (x := GI S u (a0, a0))))
    have e : GI S u (a0, a0) - GI S u (a0, a0) - GI S u (a0, a0) + GI S u (a0, a0) = 0 := by ring
    rw [e, Complex.zero_re] at this
    exact this
  have hsq : Tendsto (fun a => ‖osA A u a - osA A u a0‖ ^ 2) (𝓝 a0) (𝓝 0) :=
    hlim.congr' (key.mono fun a h => h.symm)
  have := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this

include S in
/-- **Rational separations suffice**, per phase. -/
theorem inner_osA_eq_zero_of_rat (ψ : H.carrier)
    (h : ∀ q : Fin u.length → ℚ, (∀ j, 0 < q j) →
      inner ℂ ψ (osA A u (fun j => (q j : ℝ))) = 0)
    (a : Fin u.length → ℝ) (ha : ∀ j, 0 < a j) : inner ℂ ψ (osA A u a) = 0 := by
  by_contra hne
  have hcont : Tendsto (fun b => inner ℂ ψ (osA A u b)) (𝓝 a)
      (𝓝 (inner ℂ ψ (osA A u a))) :=
    Filter.Tendsto.inner tendsto_const_nhds (tendsto_osA S u a ha)
  have hV : {b : Fin u.length → ℝ | inner ℂ ψ (osA A u b) ≠ 0 ∧ ∀ j, 0 < b j} ∈ 𝓝 a :=
    (hcont.eventually (isOpen_ne.mem_nhds hne)).and
      (Filter.eventually_all.2 fun j =>
        (continuous_apply j).continuousAt.eventually (lt_mem_nhds (ha j)))
  obtain ⟨t, ht_sub, ht_open, ha_t⟩ := mem_nhds_iff.1 hV
  have hd : DenseRange (Pi.map fun _ : Fin u.length => ((↑) : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hd.exists_mem_open ht_open ⟨a, ha_t⟩
  have hq' := ht_sub hq
  have hqpos : ∀ j, 0 < q j := fun j => by
    have := hq'.2 j
    simp only [Pi.map_apply] at this
    exact_mod_cast this
  exact hq'.1 (h q hqpos)

end Sharp

/-! ## E. Continuity in the real shift of the bumped sharp vectors, against every vector -/

section Shift

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (u : List (T.labels.carrier × TestFunction))

theorem exists_σb_le (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ r, σb n r ≤ M := by
  obtain ⟨M, hM⟩ := (continuous_σb n).bddAbove_range_of_hasCompactSupport
    (bumpN n).hasCompactSupport_normed
  exact ⟨max M 0, le_max_right _ _, fun r => (hM ⟨r, rfl⟩).trans (le_max_left _ _)⟩

theorem exists_bK_le (n m : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ t : Fin m → ℝ, bK n τ t ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_σb_le n
  refine ⟨M ^ m, pow_nonneg hM0 _, fun τ t => ?_⟩
  unfold bK
  calc ∏ j, σb n (τ j - t j) ≤ ∏ _j : Fin m, M :=
        Finset.prod_le_prod (fun j _ => σb_nonneg n _) (fun j _ => hM _)
    _ = M ^ m := by simp

theorem aB_le (n : ℕ) (j : Fin u.length) {M : ℝ} (hM : ∀ r, σb n r ≤ M) (s : ℝ) :
    aB u n j s ≤ M * ∫ z, ‖(u[j]).2 z‖ := by
  unfold aB
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z =>
    mul_nonneg (norm_nonneg _) (σb_nonneg n _)) ((u[j]).2.integrable.norm.const_mul M)
    (Eventually.of_forall fun z => ?_)
  simp only
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

include S in
/-- Continuity in the shift against one time-smeared OS vector. -/
theorem continuous_inner_osVec_bump (v : List (T.labels.carrier × TestFunction))
    (as' as : List ℝ) (hlen' : as'.length = v.length)
    (hlen : as.length = u.length) (has' : ∀ a ∈ as', 0 < a) (has : ∀ a ∈ as, 0 < a) (n : ℕ) :
    Continuous fun t : Fin u.length → ℝ =>
      inner ℂ (osVec A v as') (osSharpB A (bumpWord n (extShift t) u) as (extShift t)) := by
  set N := (jWord v u (A := A)).length with hNdef
  set L := wLabels (jWord v u (A := A))
  set Tt : Points N → ℂ := tensorTest (wTests (jWord v u (A := A))) with hTtdef
  have hT : Integrable Tt := integrable_tensor_jWord S v u
  have hTc : Continuous Tt := continuous_tensorTest _
  obtain ⟨δ0, hδ0, hle0⟩ := exists_lower_bound (as' ++ as) fun a ha => by
    rcases List.mem_append.1 ha with h | h
    · exact has' a h
    · exact has a h
  obtain ⟨K, mm, hK, hbd⟩ := wave_sep_bound_unif S L
  set B := K * (min δ0 1)⁻¹ ^ mm with hBdef
  have hB0 : 0 ≤ B := mul_nonneg hK (pow_nonneg (inv_nonneg.2 (le_min hδ0.le zero_le_one)) _)
  have hsep : ∀ t : Fin u.length → ℝ, Separated
      (fun p : Fin N => osOff v.length (fun _ => 0) (extShift t) as' as p) δ0 := fun t =>
    osOff_separated_le (A := A) v u as' as hlen' hlen hδ0 hle0 _ _
  have hWb : ∀ y t, ‖Wf S v u as' as y t‖ ≤ B := fun y t => by
    have := hbd _ δ0 (hsep t) (scaleL _ (fun j => wt v.length 1 0 j) y)
    rwa [spatialPoints_scaleL] at this
  have hWc : Continuous fun p : (Fin u.length → ℝ) × Points N => Wf S v u as' as p.2 p.1 :=
    continuous_Wf S v u as' as hsep
  have hτc := continuous_tauR (A := A) v u
  obtain ⟨Mb, hMb0, hMb⟩ := exists_bK_le n u.length
  set F : (Fin u.length → ℝ) → Points N → ℂ := fun t y =>
    Wf S v u as' as y t * (Tt y * (bK n (tauR v u y) t : ℂ)) with hFdef
  have hFc : Continuous fun p : (Fin u.length → ℝ) × Points N => F p.1 p.2 := by
    have hK := (continuous_bK n).comp ((hτc.comp continuous_snd).prodMk continuous_fst)
    exact hWc.mul ((hTc.comp continuous_snd).mul (continuous_ofReal.comp hK))
  refine Continuous.congr (f := fun t => ∫ y, F t y) ?_ (fun t => ?_)
  swap
  · exact (inner_osVec_bump S v u as' as hlen' hlen has' has n t).symm
  have hbF : ∀ t y, ‖F t y‖ ≤ B * Mb * ‖Tt y‖ := by
    intro t y
    simp only [hFdef, norm_mul, norm_real, Real.norm_of_nonneg (bK_nonneg n _ _)]
    calc ‖Wf S v u as' as y t‖ * (‖Tt y‖ * bK n (tauR v u y) t) ≤ B * (‖Tt y‖ * Mb) :=
          mul_le_mul (hWb y t) (mul_le_mul_of_nonneg_left (hMb _ _) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (bK_nonneg n _ _)) hB0
      _ = B * Mb * ‖Tt y‖ := by ring
  clear_value F
  have hFt : ∀ t, Continuous (F t) := fun t => hFc.comp (Continuous.prodMk_right t)
  have hFy : ∀ y, Continuous fun t => F t y := fun y => hFc.comp (Continuous.prodMk_left y)
  exact continuous_of_dominated (fun t => (hFt t).aestronglyMeasurable)
    (fun t => Eventually.of_forall (hbF t)) (hT.norm.const_mul _) (Eventually.of_forall hFy)

include S in
theorem continuous_inner_span_bump (as : List ℝ) (hlen : as.length = u.length)
    (has : ∀ a ∈ as, 0 < a) (n : ℕ) :
    ∀ φ ∈ (Submodule.span ℂ (osSet A) : Set H.carrier),
      Continuous fun t : Fin u.length → ℝ =>
        inner ℂ φ (osSharpB A (bumpWord n (extShift t) u) as (extShift t)) := by
  intro φ hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, as', hlen', has', rfl⟩ := hx
    exact continuous_inner_osVec_bump S u v as' as hlen' hlen has' has n
  | zero => simpa using continuous_const
  | add x y _ _ hx hy => simp only [inner_add_left]; exact hx.add hy
  | smul c x _ hx => simp only [inner_smul_left]; exact continuous_const.mul hx

include S in
/-- **Continuity in the shift against every vector**, per phase. -/
theorem continuous_inner_bump (ψ : H.carrier) (as : List ℝ) (hlen : as.length = u.length)
    (has : ∀ a ∈ as, 0 < a) (n : ℕ) :
    Continuous fun t : Fin u.length → ℝ =>
      inner ℂ ψ (osSharpB A (bumpWord n (extShift t) u) as (extShift t)) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_bump_le S u as hlen has
  obtain ⟨Mσ, hMσ0, hMσ⟩ := exists_σb_le n
  set Ca : ℝ := ∏ j : Fin u.length, (Mσ * ∫ z, ‖(u[j]).2 z‖) with hCa
  have hCa0 : 0 ≤ Ca := Finset.prod_nonneg fun j _ =>
    mul_nonneg hMσ0 (integral_nonneg fun _ => norm_nonneg _)
  have hV : ∀ t : Fin u.length → ℝ,
      ‖osSharpB A (bumpWord n (extShift t) u) as (extShift t)‖ ≤ M * Ca := fun t =>
    (hM n t).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun j _ => aB_nonneg u n j _) fun j _ => aB_le u n j hMσ _) hM0)
  have hψmem : ψ ∈ closure (Submodule.span ℂ (osSet A) : Set H.carrier) := by
    rw [← Submodule.topologicalClosure_coe, topologicalClosure_span_osSet S]
    trivial
  refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  have hε' : 0 < ε / (M * Ca + 1) := div_pos hε (by positivity)
  obtain ⟨φ, hφ, hdist⟩ := Metric.mem_closure_iff.1 hψmem _ hε'
  refine ⟨_, continuous_inner_span_bump S u as hlen has n φ hφ, fun t => hεU ?_⟩
  rw [dist_eq_norm, ← inner_sub_left]
  refine lt_of_le_of_lt (norm_inner_le_norm _ _) ?_
  rw [← dist_eq_norm]
  calc dist ψ φ * ‖osSharpB A (bumpWord n (extShift t) u) as (extShift t)‖
      ≤ dist ψ φ * (M * Ca) := mul_le_mul_of_nonneg_left (hV t) dist_nonneg
    _ ≤ ε / (M * Ca + 1) * (M * Ca) :=
        mul_le_mul_of_nonneg_right hdist.le (mul_nonneg hM0 hCa0)
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [mul_nonneg hM0 hCa0]

end Shift


variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-! ## B. Countable family per time-smeared vector -/

section Countable

variable {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (u : List (T.labels.carrier × TestFunction))

include S in
/-- `inner_osSharpB_eq_zero` with the hypothesis restricted to the word itself. -/
theorem inner_osSharpB_eq_zero_w (ψ : H.carrier)
    (h0 : ∀ as : List ℝ, as.length = u.length → (∀ a ∈ as, 0 < a) →
      inner ℂ ψ (osSharp A u as) = 0)
    (as : List ℝ) (hlen : as.length = u.length) (has : ∀ a ∈ as, 0 < a) (d : ℕ → ℝ) :
    inner ℂ ψ (osSharpB A u as d) = 0 := by
  set t : ℕ → ℝ := fun i => d i - if i = 0 then 0 else d (i - 1) with htdef
  have hsum : ∀ n, ∑ i ∈ Finset.range (n + 1), t i = d n := by
    intro n
    induction n with
    | zero => simp [htdef]
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn]
      simp [htdef]
  have htel : ∀ n j, j < n → ∑ i ∈ Finset.range n, t i * tail i j = d j := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ihn =>
      intro j hj
      rw [Finset.sum_range_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · have : ¬ n ≤ j := by omega
        rw [ihn j hj]
        simp [tail, this]
      · have hc : ∀ i ∈ Finset.range j, t i * tail i j = t i := by
          intro i hi
          have : i ≤ j := (Finset.mem_range.1 hi).le
          simp [tail, this]
        rw [Finset.sum_congr rfl hc]
        simp only [tail, le_refl, if_true, mul_one]
        rw [← Finset.sum_range_succ]
        exact hsum j
  rw [osSharpB_congr u as (d' := fun j => ∑ i ∈ Finset.range u.length, t i * tail i j)
    fun j hj => (htel _ j hj).symm]
  exact inner_osSharpB_tailSum S u ψ h0 u.length as hlen has t

include S in
/-- Rational separation lists suffice for a fixed word. -/
theorem inner_osSharp_eq_zero_of_rat_list (w : List (T.labels.carrier × TestFunction))
    (ψ : H.carrier)
    (h : ∀ rs : List ℚ, rs.length = w.length → (∀ r ∈ rs, 0 < r) →
      inner ℂ ψ (osSharp A w (rs.map (↑))) = 0) :
    ∀ as : List ℝ, as.length = w.length → (∀ a ∈ as, 0 < a) →
      inner ℂ ψ (osSharp A w as) = 0 := by
  intro as hlen has
  set a : Fin w.length → ℝ := fun j => as[(j : ℕ)]'(by rw [hlen]; exact j.isLt) with hadef
  have e : List.ofFn a = as := List.ext_getElem (by simp [hlen]) (fun i h1 h2 => by simp [hadef])
  have key := inner_osA_eq_zero_of_rat S w ψ (fun q hq => by
    have := h (List.ofFn q) (by simp) (fun r hr => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hr; exact hq j)
    rw [List.map_ofFn] at this
    exact this) a (fun j => has _ (List.getElem_mem _))
  have : osA A w a = osSharp A w as := by rw [osA, e]
  rwa [this] at key

/-- The countable family attached to `u`: bumped words at rational shifts, rational
separations. Recipes are the same in every phase. -/
def famSet (A : WightmanTheory H T.labels) (u : List (T.labels.carrier × TestFunction)) :
    Set H.carrier :=
  {x | ∃ (n : ℕ) (q : Fin u.length → ℚ) (rs : List ℚ), rs.length = u.length ∧
    (∀ r ∈ rs, 0 < r) ∧ x = osSharp A (bumpWord n (extShift fun j => (q j : ℝ)) u) (rs.map (↑))}

include S in
/-- **Orthogonality to the countable family gives orthogonality to `osVec`**, per phase. -/
theorem inner_osVec_eq_zero_of_orth_fam (ψ : H.carrier)
    (h : ∀ x ∈ famSet A u, inner ℂ ψ x = 0)
    (as : List ℝ) (hlen : as.length = u.length) (has : ∀ a ∈ as, 0 < a) :
    inner ℂ ψ (osVec A u as) = 0 := by
  have hB : ∀ (n : ℕ) (t : Fin u.length → ℝ),
      inner ℂ ψ (osSharpB A (bumpWord n (extShift t) u) as (extShift t)) = 0 := by
    intro n
    have hq : ∀ q : Fin u.length → ℚ, inner ℂ ψ (osSharpB A
        (bumpWord n (extShift fun j => (q j : ℝ)) u) as (extShift fun j => (q j : ℝ))) = 0 :=
      fun q => inner_osSharpB_eq_zero_w S _ ψ
        (inner_osSharp_eq_zero_of_rat_list S _ ψ (fun rs hrs hpos =>
          h _ ⟨n, q, rs, by simpa using hrs, hpos, rfl⟩)) as (by simp [hlen]) has _
    have hd : DenseRange (Pi.map fun _ : Fin u.length => ((↑) : ℚ → ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    have := hd.equalizer (continuous_inner_bump S u ψ as hlen has n) continuous_const
      (funext fun q => hq q)
    exact fun t => congr_fun this t
  obtain ⟨M, -, hM⟩ := exists_norm_bump_le S u as hlen has
  have hP := tendsto_bump_span S u as hlen has
  have hψmem : ψ ∈ closure (Submodule.span ℂ (osSet A) : Set H.carrier) := by
    rw [← Submodule.topologicalClosure_coe, topologicalClosure_span_osSet S]
    trivial
  refine inner_eq_zero_of_dense_limit (Submodule.span ℂ (osSet A) : Set H.carrier)
    (fun n t => osSharpB A (bumpWord n (extShift t) u) as (extShift t))
    (fun n t => ∏ j : Fin u.length, aB u n j (t j)) (osVec A u as) M
    (∏ j : Fin u.length, ∫ z, ‖(u[j]).2 z‖)
    (fun n => (integrable_and_integral_prod _ (integrable_aB u n)).1)
    (fun n => ?_) hM (fun φ hφ => (hP φ hφ).1) (fun φ hφ => (hP φ hφ).2) ψ hψmem hB
  rw [(integrable_and_integral_prod _ (integrable_aB u n)).2]
  exact Finset.prod_congr rfl fun j _ => integral_aB u n j

include S in
/-- **`osVec` lies in the closed span of its countable family**, per phase. -/
theorem osVec_mem_closure_fam (as : List ℝ) (hlen : as.length = u.length)
    (has : ∀ a ∈ as, 0 < a) :
    osVec A u as ∈ closure (Submodule.span ℂ (famSet A u) : Set H.carrier) := by
  rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure]
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro ψ hψ
  refine inner_osVec_eq_zero_of_orth_fam S u ψ (fun x hx => ?_) as hlen has
  exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span hx) hψ

end Countable

/-- **R3, phase form.** If the low spectral part vanishes, for a.e. phase, on each centered
vector of the countable family of `u`, then it vanishes, for a.e. phase, on the centered
time-smeared vector `osVecCent(u, as)`. -/
theorem ae_low_osVecCent_of_fam (P : Reconstruction.Phases T) (μ : Measure T.Character)
    (u : List (T.labels.carrier × TestFunction)) (Δ'' : ℝ)
    (h : ∀ (n : ℕ) (q : Fin u.length → ℚ) (rs : List ℚ), rs.length = u.length →
      (∀ r ∈ rs, 0 < r) → ∀ᵐ i ∂μ,
        ((P.phaseTheory i).2.energyMomentum.diagonal
          (centerL (P.phaseTheory i).2.fields.vacuum.1
            (osSharp (P.phaseTheory i).2 (bumpWord n (extShift fun j => (q j : ℝ)) u)
              (rs.map (↑))))) {p | time p < Δ''} = 0)
    (as : List ℝ) (hlen : as.length = u.length) (has : ∀ a ∈ as, 0 < a) :
    ∀ᵐ i ∂μ, ((P.phaseTheory i).2.energyMomentum.diagonal
      (osVecCent (P.phaseTheory i).2 u as)) {p | time p < Δ''} = 0 := by
  have hall : ∀ᵐ i ∂μ, ∀ k : ℕ × (Fin u.length → ℚ) × List ℚ,
      k.2.2.length = u.length → (∀ r ∈ k.2.2, 0 < r) →
        ((P.phaseTheory i).2.energyMomentum.diagonal
          (centerL (P.phaseTheory i).2.fields.vacuum.1
            (osSharp (P.phaseTheory i).2 (bumpWord k.1 (extShift fun j => (k.2.1 j : ℝ)) u)
              (k.2.2.map (↑))))) {p | time p < Δ''} = 0 := by
    rw [ae_all_iff]
    intro k
    by_cases hc : k.2.2.length = u.length ∧ ∀ r ∈ k.2.2, 0 < r
    · exact (h k.1 k.2.1 k.2.2 hc.1 hc.2).mono fun i hi _ _ => hi
    · exact Eventually.of_forall fun i h1 h2 => absurd ⟨h1, h2⟩ hc
  filter_upwards [hall] with i hi
  set θ := (P.phaseTheory i).2
  set c := centerL θ.fields.vacuum.1
  have hmem : osVec θ u as ∈ closure (Submodule.span ℂ (famSet θ u) : Set _) :=
    osVec_mem_closure_fam (P.source i) u as hlen has
  have hcmem : c (osVec θ u as) ∈ closure (Submodule.span ℂ (c '' famSet θ u) : Set _) := by
    refine map_mem_closure c.continuous hmem ?_
    intro x hx
    have hm : c x ∈ Submodule.map ((c : _ →L[ℂ] _) : _ →ₗ[ℂ] _) (Submodule.span ℂ (famSet θ u)) :=
      ⟨x, hx, rfl⟩
    rwa [Submodule.map_span] at hm
  have hlow := low_null_of_mem_closure θ Δ'' (c '' famSet θ u) (by
    rintro _ ⟨x, ⟨n, q, rs, hrs, hpos, rfl⟩, rfl⟩
    exact hi (n, q, rs) hrs hpos) hcmem
  have e : c (osVec θ u as) = osVecCent θ u as := by
    simp [c, centerL_apply, osVecCent]
  rwa [e] at hlow

end ScratchR3





/-! Scratch R4.0 (NOT part of the package): a unit letter at the end of a word does not
change the OS vector (Hilbert side). -/

set_option autoImplicit false

noncomputable section

namespace ScratchR4

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real

/-! ## Integrals of translated and rescaled tests -/

theorem integral_trT {H : HilbertSpace} {L : FieldLabels} (B : WightmanTheory H L) (t : ℝ)
    (h : TestFunction) : ∫ y, trT B t h y = ∫ y, h y := by
  simp_rw [trT_apply]
  exact integral_sub_right_eq_self (fun y => h y) _

theorem integral_comp_tscL {c : ℝ} (hc : c ≠ 0) (h : Spacetime → ℂ) :
    ∫ y : Spacetime, h (tscL c y) = |c⁻¹| • ∫ x : Spacetime, h x := by
  have hdet : LinearMap.det (tscL c) ≠ 0 := by rw [det_tscL]; exact hc
  have hinj : Function.Injective (tscL c) := by
    intro x y hxy
    have := congrArg (tscL c⁻¹) hxy
    rwa [tscL_tscL, tscL_tscL, inv_mul_cancel₀ hc, tscL_one, tscL_one] at this
  have hemb := (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 hinj)).measurableEmbedding
  rw [← hemb.integral_map, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
    integral_smul_measure, det_tscL, ENNReal.toReal_ofReal (abs_nonneg _)]

theorem integral_rsc {a : ℝ} (ha : 0 < a) (h : TestFunction) :
    ∫ y, rsc a h y = ∫ y, h y := by
  simp_rw [rsc_apply ha.ne']
  rw [integral_const_mul, integral_comp_tscL (inv_ne_zero ha.ne') (fun y => h y), inv_inv,
    abs_of_pos ha, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne',
    Complex.ofReal_one, one_mul]

/-! ## Words ending with a unit letter -/

section Unit

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- The unit label. -/
abbrev unitL (T : Hierarchy C) : T.labels.carrier := T.toLabel 4 T.unitAtFour

theorem vecFrom_append (w w' : List (T.labels.carrier × TestFunction)) (b : A.fields.domain) :
    vecFrom A (w ++ w') b = vecFrom A w (vecFrom A w' b) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.cons_append, vecFrom, ih]

theorem vecFrom_smul (w : List (T.labels.carrier × TestFunction)) (c : ℂ) (b : A.fields.domain) :
    vecFrom A w (c • b) = c • vecFrom A w b := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [vecFrom, ih, map_smul]

include S in
theorem vector_append_unit (w : List (T.labels.carrier × TestFunction)) (f : TestFunction) :
    (A.fields.vector (w ++ [(unitL T, f)])).1 = (∫ x, f x) • (A.fields.vector w).1 := by
  rw [vector_eq_vecFrom, vector_eq_vecFrom, vecFrom_append]
  have h1 : vecFrom A [(unitL T, f)] A.fields.vacuum = (∫ x, f x) • A.fields.vacuum := by
    simp only [vecFrom]
    rw [S.unitOperator f]
    rfl
  rw [h1, vecFrom_smul]
  rfl

theorem shiftWord_append (c : ℕ → ℝ) (u : List (T.labels.carrier × TestFunction))
    (y : T.labels.carrier × TestFunction) :
    shiftWord A c (u ++ [y]) = shiftWord A c u ++ [(y.1, trT A (c u.length) y.2)] := by
  induction u generalizing c with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, shiftWord, List.length_cons]
    rw [ih]

theorem shiftWord_congr {c c' : ℕ → ℝ} (u : List (T.labels.carrier × TestFunction))
    (h : ∀ i < u.length, c i = c' i) : shiftWord A c u = shiftWord A c' u := by
  induction u generalizing c c' with
  | nil => rfl
  | cons a u ih =>
    simp only [shiftWord]
    rw [h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))]

/-- Restriction of a shift vector of `u ++ [y]` to `u`. -/
def rb (u : List (T.labels.carrier × TestFunction)) (y : T.labels.carrier × TestFunction)
    (b : Fin (u ++ [y]).length → ℝ) : Fin u.length → ℝ :=
  fun j => b ⟨j, by simp⟩

include S in
theorem wVec_append_unit (u : List (T.labels.carrier × TestFunction)) (f : TestFunction)
    (b : Fin (u ++ [(unitL T, f)]).length → ℝ) :
    wVec A (u ++ [(unitL T, f)]) b = (∫ x, f x) • wVec A u (rb u _ b) := by
  unfold wVec
  rw [shiftWord_append, vector_append_unit S, integral_trT]
  congr 3
  refine shiftWord_congr u fun i hi => ?_
  have h1 : i < (u ++ [(unitL T, f)]).length := by simp; omega
  simp [extShift, rb, hi, hi.le]

include S in
theorem osAux_append_unit (u : List (T.labels.carrier × TestFunction)) (f : TestFunction) :
    ∀ (as : List ℝ) (k : ℕ) (b : Fin (u ++ [(unitL T, f)]).length → ℝ),
      osAux A (u ++ [(unitL T, f)]) as k b = (∫ x, f x) • osAux A u as k (rb u _ b) := by
  intro as
  induction as with
  | nil => intro k b; exact wVec_append_unit S u f b
  | cons a as ih =>
    intro k b
    simp only [osAux]
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [ih, smul_comm]
    rfl

theorem osAux_append_sep (u : List (T.labels.carrier × TestFunction)) {c : ℝ} (hc : 0 < c) :
    ∀ (as : List ℝ) (k : ℕ), u.length ≤ k + as.length → ∀ b : Fin u.length → ℝ,
      osAux A u (as ++ [c]) k b = osAux A u as k b := by
  intro as
  induction as with
  | nil =>
    intro k hk b
    simp only [List.nil_append, osAux]
    have hz : ∀ w : ℝ, (b + fun j : Fin u.length => 2 * π * w * rightInd k j) = b := by
      intro w
      funext j
      have : ¬ k ≤ (j : ℕ) := by have := j.isLt; simp at hk; omega
      simp [rightInd, this]
    simp_rw [hz]
    rw [integral_smul_const, integral_complex_ofReal, integral_cauchyK hc, Complex.ofReal_one, one_smul]
  | cons a as ih =>
    intro k hk b
    simp only [List.cons_append, osAux]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [ih (k + 1) (by simp at hk ⊢; omega)]

include S in
/-- **A unit letter at the end does not change the time-smeared OS vector** (up to `∫ f`). -/
theorem osVec_append_unit (u : List (T.labels.carrier × TestFunction)) (f : TestFunction)
    (as : List ℝ) (hlen : as.length = u.length) {c : ℝ} (hc : 0 < c) :
    osVec A (u ++ [(unitL T, f)]) (as ++ [c]) = (∫ x, f x) • osVec A u as := by
  unfold osVec
  rw [osAux_append_unit S]
  have : rb u (unitL T, f) 0 = 0 := rfl
  rw [this, osAux_append_sep u hc as 0 (by omega)]

theorem scW_append {L : FieldLabels} (a : ℝ) (u : List (L.carrier × TestFunction))
    (y : L.carrier × TestFunction) : scW a (u ++ [y]) = scW a u ++ [(y.1, rsc a y.2)] := by
  simp [scW]

include S in
/-- **A unit letter at the end does not change the sharp OS vector** (up to `∫ f`). -/
theorem osSharp_append_unit (u : List (T.labels.carrier × TestFunction)) (f : TestFunction)
    (as : List ℝ) (hlen : as.length = u.length) (has : ∀ a ∈ as, 0 < a) {c : ℝ} (hc : 0 < c) :
    osSharp A (u ++ [(unitL T, f)]) (as ++ [c]) = (∫ x, f x) • osSharp A u as := by
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), osVec A (scW a (u ++ [(unitL T, f)])) (as ++ [c]) =
      (∫ x, f x) • osVec A (scW a u) as := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [scW_append, osVec_append_unit S (scW a u) (rsc a f) as (by rw [length_scW]; exact hlen) hc,
      integral_rsc ha]
  have ht : Tendsto (fun a => osVec A (scW a (u ++ [(unitL T, f)])) (as ++ [c])) (𝓝[>] 0)
      (𝓝 ((∫ x, f x) • osSharp A u as)) :=
    ((tendsto_osSharp S u as hlen has).const_smul _).congr' (hev.mono fun a h => h.symm)
  exact ht.limUnder_eq

include S in
/-- **The unit label is self-adjoint**, in every phase (faithfulness + adjoint identity +
`unitOperator`). -/
theorem adjointLabel_unit : A.adjointLabel (unitL T) = unitL T := by
  by_contra hne
  obtain ⟨h, hh⟩ := S.faithful _ (sub_ne_zero.2 hne)
  apply hh
  have hΩ := S.axioms.w1
  ext ψ
  set v := (A.fields.field (A.adjointLabel (unitL T) - unitL T) h ψ).1 with hv
  have key : ∀ φ : A.fields.domain, inner ℂ φ.1 v = 0 := by
    intro φ
    have hadj := hΩ.adjoint (unitL T) (conjugateTest h) φ ψ
    have hcc : conjugateTest (conjugateTest h) = h := by
      ext x; simp [conjugateTest_apply]
    rw [hcc, S.unitOperator] at hadj
    have hconj : (∫ x, conjugateTest h x) = (starRingEnd ℂ) (∫ x, h x) := by
      simp_rw [conjugateTest_apply]; exact integral_conj
    rw [hv, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, Submodule.coe_sub, inner_sub_right, ← hadj,
      S.unitOperator]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul, inner_smul_left,
      inner_smul_right, hconj, Complex.conj_conj, sub_self]
  have hcl : ∀ w : H.carrier, inner ℂ w v = 0 := by
    intro w
    have hd := hΩ.domain.denseDomain
    have hclosed : IsClosed {w : H.carrier | inner ℂ w v = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hsub : (A.fields.domain : Set H.carrier) ⊆ {w | inner ℂ w v = 0} :=
      fun w hw => key ⟨w, hw⟩
    have hm := closure_minimal hsub hclosed
    rw [hd.closure_eq] at hm
    exact hm (Set.mem_univ w)
  have := hcl v
  rw [inner_self_eq_zero] at this
  simpa using this

end Unit

end ScratchR4


namespace ScratchR4E

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real

/-! ## 1. Cuts of a word with a trailing unit -/

theorem leftCuts_append (m : ℕ) (c : ℝ) :
    ∀ (a : List ℝ) (k : ℕ), leftCuts m k (a ++ [c]) = leftCuts m k a ++ [(m - (k + a.length), c)]
  | [], k => by simp [leftCuts]
  | x :: a, k => by
    simp only [List.cons_append, leftCuts, List.length_cons]
    rw [leftCuts_append m c a (k + 1), show k + 1 + a.length = k + (a.length + 1) by omega]

theorem leftCuts_succ (m : ℕ) :
    ∀ (a : List ℝ) (k : ℕ), k + a.length ≤ m →
      leftCuts (m + 1) k a = (leftCuts m k a).map fun q => (q.1 + 1, q.2)
  | [], k, _ => by simp [leftCuts]
  | x :: a, k, h => by
    simp only [leftCuts, List.map_cons, List.length_cons] at h ⊢
    rw [leftCuts_succ m a (k + 1) (by omega)]
    congr 2
    omega

theorem cutsFrom_append (c : ℝ) :
    ∀ (b : List ℝ) (k : ℕ), cutsFrom k (b ++ [c]) = cutsFrom k b ++ [(k + b.length, c)]
  | [], k => by simp [cutsFrom]
  | x :: b, k => by
    simp only [List.cons_append, cutsFrom, List.length_cons]
    rw [cutsFrom_append c b (k + 1), show k + 1 + b.length = k + (b.length + 1) by omega]

theorem gapOff_append' {n : ℕ} (l₁ l₂ : List (ℕ × ℂ)) :
    gapOff (n := n) (l₁ ++ l₂) = gapOff l₁ + gapOff l₂ := by
  induction l₁ with
  | nil => simp [gapOff]
  | cons p l ih => simp only [List.cons_append, gapOff, ih, add_assoc]

/-- Shifting every cut index by one shifts the offset vector by one slot. -/
theorem gapOff_shift {N : ℕ} (L : List (ℕ × ℂ)) (p : ℕ) (hp : p + 1 < N + 2) (hp' : p < N) :
    gapOff (n := N + 2) (L.map fun q => (q.1 + 1, q.2)) ⟨p + 1, hp⟩ =
      gapOff (n := N) L ⟨p, hp'⟩ := by
  induction L with
  | nil => simp [gapOff]
  | cons q L ih =>
    simp only [List.map_cons, gapOff, Pi.add_apply, ih, blockOff, rightInd]
    congr 2
    simp only [Nat.add_le_add_iff_right]

theorem gapOff_eq_sum {n : ℕ} (L : List (ℕ × ℂ)) (j : Fin n) :
    gapOff (n := n) L j = (L.map fun q => q.2 * (rightInd q.1 j : ℂ)).sum := by
  induction L with
  | nil => simp [gapOff]
  | cons q L ih => simp [gapOff, ih, blockOff]

theorem rightInd_succ {N : ℕ} (k p : ℕ) (hp : p + 1 < N + 2) (hp' : p < N) :
    rightInd (n := N + 2) (k + 1) ⟨p + 1, hp⟩ = rightInd (n := N) k ⟨p, hp'⟩ := by
  simp [rightInd]

/-- **Offsets of the unit-extended configuration**: the inner slots are shifted by `c`. -/
theorem gapOff_osCuts_unit {N l : ℕ} (hN : N = l + l) (a b : List ℝ) (ha : a.length = l)
    (hb : b.length = l) (s c c' : ℝ) (p : ℕ) (hp : p + 1 < N + 2) (hp' : p < N) :
    gapOff (n := N + 2) (imagL (osCuts (l + 1) (a ++ [c]) (b ++ [c']) s)) ⟨p + 1, hp⟩ =
      (c : ℂ) * I + gapOff (n := N) (imagL (osCuts l a b s)) ⟨p, hp'⟩ := by
  rw [gapOff_eq_sum, gapOff_eq_sum]
  unfold osCuts imagL
  rw [leftCuts_append, leftCuts_succ l a 0 (by omega), cutsFrom_append]
  have h1 : rightInd (n := N + 2) 1 ⟨p + 1, hp⟩ = 1 := by simp [rightInd]
  have h2 : rightInd (n := N + 2) (l + 1 + (0 + b.length)) ⟨p + 1, hp⟩ = 0 := by
    simp [rightInd]; omega
  have h3 : ∀ x : ℕ, rightInd (n := N + 2) (l + 1 + x) ⟨p + 1, hp⟩ =
      rightInd (n := N) (l + x) ⟨p, hp'⟩ := fun x => by
    rw [show l + 1 + x = l + x + 1 by omega, rightInd_succ]
  simp only [List.map_append, List.map_map, List.sum_append, List.map_cons, List.sum_cons,
    List.map_nil, List.sum_nil, Function.comp_def, rightInd_succ (hp := hp) (hp' := hp'), h3, ha,
    zero_add, Nat.add_sub_cancel_left]
  have h4 : rightInd (n := N) 0 ⟨p, hp'⟩ = 1 := by simp [rightInd]
  have h5 : rightInd (n := N) (l + b.length) ⟨p, hp'⟩ = 0 := by simp [rightInd]; omega
  rw [h4, h5]
  have e : ∀ x : ℕ × ℝ, (x.2 : ℂ) * I * (rightInd (n := N) x.1 ⟨p, hp'⟩ : ℂ) =
      I * x.2 * (rightInd (n := N) x.1 ⟨p, hp'⟩ : ℂ) := fun x => by ring
  simp only [e]
  push_cast
  ring_nf

/-! ## 2. The two unit points split off the configuration integral -/

/-- Inner slots `1, …, n` of a configuration of `n + 2` points. -/
def innerP {n : ℕ} (z : Points (n + 2)) : Points n :=
  WithLp.toLp 2 fun p : Fin n => z.ofLp p.castSucc.succ

theorem integral_split_cons {n : ℕ} (Φ : (Fin (n + 1) → Spacetime) → ℂ) :
    ∫ x, Φ x = ∫ q : Spacetime × (Fin n → Spacetime), Φ (Fin.cons q.1 q.2) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Spacetime) 0).symm
  have h2 := h.integral_comp' (fun x => Φ x)
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
  congr 1
  simp [Fin.insertNthEquiv, Fin.insertNth_zero']

theorem integral_split_snoc {n : ℕ} (Φ : (Fin (n + 1) → Spacetime) → ℂ) :
    ∫ x, Φ x = ∫ q : Spacetime × (Fin n → Spacetime), Φ (Fin.snoc q.2 q.1) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Spacetime) (Fin.last n)).symm
  have h2 := h.integral_comp' (fun x => Φ x)
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
  congr 1
  simp [Fin.insertNthEquiv, Fin.insertNth_last']

theorem integral_points_eq_pi {N : ℕ} (Φ : (Fin N → Spacetime) → ℂ) :
    ∫ z : Points N, Φ z.ofLp = ∫ x : Fin N → Spacetime, Φ x :=
  (mp_points N).integral_comp' Φ

/-- **Fubini for the two extra points.** -/
theorem integral_points_unit {n : ℕ} (F0 F1 : Spacetime → ℂ) (G : Points n → ℂ) :
    ∫ z : Points (n + 2), F0 (z.ofLp 0) * G (innerP z) * F1 (z.ofLp (Fin.last (n + 1))) =
      (∫ y, F0 y) * (∫ z, G z) * ∫ y, F1 y := by
  have e1 := integral_points_eq_pi (N := n + 2) (fun x => F0 (x 0) *
    G (WithLp.toLp 2 fun p : Fin n => x p.castSucc.succ) * F1 (x (Fin.last (n + 1))))
  simp only at e1
  rw [show (fun z : Points (n + 2) => F0 (z.ofLp 0) * G (innerP z) *
      F1 (z.ofLp (Fin.last (n + 1)))) = fun z => F0 (z.ofLp 0) *
      G (WithLp.toLp 2 fun p : Fin n => z.ofLp p.castSucc.succ) * F1 (z.ofLp (Fin.last (n + 1)))
    from rfl, e1, integral_split_cons]
  have e2 : ∀ q : Spacetime × (Fin (n + 1) → Spacetime),
      F0 ((Fin.cons q.1 q.2 : Fin (n + 2) → Spacetime) 0) *
        G (WithLp.toLp 2 fun p : Fin n => (Fin.cons q.1 q.2 : Fin (n + 2) → Spacetime)
          p.castSucc.succ) *
        F1 ((Fin.cons q.1 q.2 : Fin (n + 2) → Spacetime) (Fin.last (n + 1))) =
      F0 q.1 * (G (WithLp.toLp 2 fun p : Fin n => q.2 p.castSucc) * F1 (q.2 (Fin.last n))) := by
    intro q
    rw [← Fin.succ_last, Fin.cons_zero, Fin.cons_succ]
    simp only [Fin.cons_succ]
    ring
  simp_rw [e2]
  rw [Measure.volume_eq_prod, integral_prod_mul (f := F0)
    (g := fun w : Fin (n + 1) → Spacetime => G (WithLp.toLp 2 fun p : Fin n => w p.castSucc) *
      F1 (w (Fin.last n)))]
  rw [integral_split_snoc]
  have e3 : ∀ q : Spacetime × (Fin n → Spacetime),
      G (WithLp.toLp 2 fun p : Fin n => (Fin.snoc q.2 q.1 : Fin (n + 1) → Spacetime) p.castSucc) *
        F1 ((Fin.snoc q.2 q.1 : Fin (n + 1) → Spacetime) (Fin.last n)) =
      F1 q.1 * G (WithLp.toLp 2 q.2) := by
    intro q
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring
  simp_rw [e3]
  rw [Measure.volume_eq_prod, integral_prod_mul (f := F1)
    (g := fun w : Fin n → Spacetime => G (WithLp.toLp 2 w)),
    ← integral_points_eq_pi (N := n) (fun x => G (WithLp.toLp 2 x))]
  simp only [WithLp.toLp_ofLp]
  ring

/-! ## 3. Removing the two unit insertions -/

section Remove

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem mem_separated_iff {n : ℕ} (x : Points n) :
    x ∈ WilsonFamily.separated n ↔ Function.Injective x.ofLp := Iff.rfl

/-- **Two unit insertions at the ends are deleted** (`TableLaws.unit`, twice). -/
theorem corr_unit_remove (hTL : Reconstruction.TableLaws T) (s : Option T.Character) {n : ℕ}
    (tg2 : Fin (n + 2) → T.Tag)
    (h0 : T.toLabel (tg2 0).1 (tg2 0).2 = T.toLabel 4 T.unitAtFour)
    (hl : T.toLabel (tg2 (Fin.last (n + 1))).1 (tg2 (Fin.last (n + 1))).2 =
      T.toLabel 4 T.unitAtFour)
    (x : Points (n + 2)) (hx : Function.Injective x.ofLp) :
    T.correlation s tg2 x = T.correlation s (fun p : Fin n => tg2 p.castSucc.succ) (innerP x) := by
  rw [hTL.unit s tg2 x hx 0 h0]
  set x' : Points (n + 1) := WithLp.toLp 2 (x.ofLp ∘ (0 : Fin (n + 2)).succAbove) with hx'
  have hx'inj : Function.Injective x'.ofLp := by
    intro a b hab
    exact Fin.succAbove_right_injective (hx hab)
  have hl' : T.toLabel ((tg2 ∘ (0 : Fin (n + 2)).succAbove) (Fin.last n)).1
      ((tg2 ∘ (0 : Fin (n + 2)).succAbove) (Fin.last n)).2 = T.toLabel 4 T.unitAtFour := by
    simp only [Function.comp_apply, Fin.succAbove_zero, Fin.succ_last]
    exact hl
  rw [hTL.unit s _ x' hx'inj (Fin.last n) hl']
  congr 1
  · funext p
    simp [Fin.succAbove_zero, Fin.succAbove_last]
  · ext p : 1
    simp [hx', innerP, Fin.succAbove_zero, Fin.succAbove_last]

end Remove

end ScratchR4E

namespace ScratchR4E

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4

open scoped ContDiff

/-! ## 4. A real unit test function -/

def bump0 : ContDiffBump (0 : Spacetime) := ⟨1, 2, one_pos, one_lt_two⟩

def unitFun (x : Spacetime) : ℂ := ((bump0.normed volume x : ℝ) : ℂ)

theorem unitFun_hasCompactSupport : HasCompactSupport unitFun :=
  bump0.hasCompactSupport_normed.comp_left Complex.ofReal_zero

theorem unitFun_contDiff : ContDiff ℝ ∞ unitFun :=
  Complex.ofRealCLM.contDiff.comp (bump0.contDiff_normed (n := ⊤))

def unitTest : TestFunction := unitFun_hasCompactSupport.toSchwartzMap unitFun_contDiff

theorem unitTest_apply (x : Spacetime) : unitTest x = ((bump0.normed volume x : ℝ) : ℂ) := rfl

theorem integral_unitTest : ∫ x, unitTest x = 1 := by
  simp only [unitTest_apply]
  rw [integral_complex_ofReal, bump0.integral_normed]
  simp

theorem conjugateTest_unitTest : conjugateTest unitTest = unitTest := by
  ext x
  simp [conjugateTest_apply, unitTest_apply]

/-! ## 5. Index bookkeeping -/

theorem consSnoc_apply {α : Type*} {n : ℕ} (a b : α) (w : Fin n → α) (i : ℕ) (hi : i < n + 2) :
    (Fin.cons a (Fin.snoc w b) : Fin (n + 2) → α) ⟨i, hi⟩ =
      if h0 : i = 0 then a else if h1 : i = n + 1 then b else w ⟨i - 1, by omega⟩ := by
  cases i with
  | zero => rfl
  | succ i =>
    have e : (⟨i + 1, hi⟩ : Fin (n + 2)) = Fin.succ ⟨i, by omega⟩ := rfl
    rw [e, Fin.cons_succ]
    by_cases h : i < n
    · have e2 : (⟨i, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨i, h⟩ := rfl
      rw [e2, Fin.snoc_castSucc]
      simp [show i ≠ n by omega]
    · have hin : i = n := by omega
      subst hin
      have e2 : (⟨i, by omega⟩ : Fin (i + 1)) = Fin.last i := rfl
      rw [e2, Fin.snoc_last]
      simp

theorem getElem_cons_snoc {β : Type*} (y : β) (V : List β) (i : ℕ)
    (hi : i < (y :: (V ++ [y])).length) :
    (y :: (V ++ [y]))[i] =
      if h0 : i = 0 then y else if h1 : i = V.length + 1 then y else
        V[i - 1]'(by simp at hi; omega) := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [List.getElem_cons_succ, Nat.add_one_ne_zero, dite_false, Nat.add_right_cancel_iff,
      Nat.add_sub_cancel]
    by_cases h : i < V.length
    · rw [List.getElem_append_left h]
      simp [show i ≠ V.length by omega]
    · have hin : i = V.length := by simp at hi; omega
      subst hin
      simp

/-! ## 6. Integrated Euclidean time-translation invariance -/

section Assembly

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- The unit letter. -/
abbrev uLet (T : Hierarchy C) : T.labels.carrier × TestFunction := (unitL T, unitTest)

/-- The unit tag. -/
abbrev uTag (T : Hierarchy C) : T.Tag := ⟨4, T.unitAtFour⟩

include S in
theorem jWord_unit (u : List (T.labels.carrier × TestFunction)) :
    jWord (u ++ [uLet T]) (u ++ [uLet T]) (A := A) = uLet T :: (jWord u u (A := A) ++ [uLet T]) := by
  have h1 := adjointLabel_unit S
  simp [jWord, leftWord, adjWord, h1, conjugateTest_unitTest]

/-- The label of a tag. -/
def tagL (t : T.Tag) : T.labels.carrier := T.toLabel t.1 t.2

theorem integral_corr_cast {N N' : ℕ} (h : N' = N) (s : Option T.Character)
    (tg' : Fin N' → T.Tag) (τ' : Fin N' → ℝ) (k' : Fin N' → TestFunction) :
    ∫ y : Points N', T.correlation s tg' (eucPt τ' y) * tensorTest k' y =
      ∫ z : Points N, T.correlation s (fun j => tg' (Fin.cast h.symm j))
        (eucPt (fun j => τ' (Fin.cast h.symm j)) z) * tensorTest (fun j => k' (Fin.cast h.symm j)) z := by
  subst h
  rfl

theorem innerP_eucPt {n : ℕ} (τ : Fin (n + 2) → ℝ) (z : Points (n + 2)) :
    innerP (eucPt τ z) = eucPt (fun p : Fin n => τ p.castSucc.succ) (innerP z) := by
  ext p : 1
  simp [innerP, eucPt]

theorem consSnoc_last' {α : Type*} {n : ℕ} (a b : α) (w : Fin n → α) :
    (Fin.cons a (Fin.snoc w b) : Fin (n + 2) → α) (Fin.last (n + 1)) = b := by
  rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

theorem tensorTest_consSnoc {n : ℕ} (a b : TestFunction) (w : Fin n → TestFunction)
    (z : Points (n + 2)) :
    tensorTest (Fin.cons a (Fin.snoc w b) : Fin (n + 2) → TestFunction) z =
      a (z.ofLp 0) * tensorTest w (innerP z) * b (z.ofLp (Fin.last (n + 1))) := by
  unfold tensorTest
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, innerP,
    WithLp.ofLp_toLp]
  rw [← Fin.succ_last]
  ring

include S in
/-- **Integrated Euclidean time-translation invariance** of the sharp OS correlation, per
phase: the inner configuration can be translated by any `c > 0`. -/
theorem corr_translate (hTL : Reconstruction.TableLaws T)
    (u : List (T.labels.carrier × TestFunction)) (a b : List ℝ)
    (ha : a.length = u.length) (hb : b.length = u.length) (hpa : ∀ x ∈ a, 0 < x)
    (hpb : ∀ x ∈ b, 0 < x) {s : ℝ} (hs : 0 < s) {c : ℝ} (hc : 0 < c)
    (tg : Fin (jWord u u (A := A)).length → T.Tag)
    (htg : wLabels (jWord u u (A := A)) = fun k => T.toLabel (tg k).1 (tg k).2) :
    ∫ y : Points (jWord u u (A := A)).length,
        T.correlation (some χ) tg
          (eucPt (fun p => c + osTimes _ u.length a b s p) y) *
          tensorTest (wTests (jWord u u (A := A))) y =
      ∫ y : Points (jWord u u (A := A)).length,
        T.correlation (some χ) tg (eucPt (osTimes _ u.length a b s) y) *
          tensorTest (wTests (jWord u u (A := A))) y := by
  have hW : jWord (u ++ [uLet T]) (u ++ [uLet T]) (A := A) =
      uLet T :: (jWord u u (A := A) ++ [uLet T]) := jWord_unit S u
  have hWlen : (jWord (u ++ [uLet T]) (u ++ [uLet T]) (A := A)).length =
      (jWord u u (A := A)).length + 2 := by rw [hW]; simp; omega
  have hnl : (jWord u u (A := A)).length = u.length + u.length := length_jWord u u
  have hu'len : (u ++ [uLet T]).length = u.length + 1 := by simp
  have ha' : (a ++ [c]).length = (u ++ [uLet T]).length := by simp [ha]
  have hb' : (b ++ [c]).length = (u ++ [uLet T]).length := by simp [hb]
  have hpa' : ∀ x ∈ a ++ [c], 0 < x := by
    intro x hx; rcases List.mem_append.1 hx with h | h
    · exact hpa x h
    · simp at h; rw [h]; exact hc
  have hpb' : ∀ x ∈ b ++ [c], 0 < x := by
    intro x hx; rcases List.mem_append.1 hx with h | h
    · exact hpb x h
    · simp at h; rw [h]; exact hc
  have htgW : wLabels (jWord (u ++ [uLet T]) (u ++ [uLet T]) (A := A)) = fun k =>
      tagL ((Fin.cons (uTag T) (Fin.snoc tg (uTag T)) :
        Fin ((jWord u u (A := A)).length + 2) → T.Tag) (Fin.cast hWlen k)) := by
    funext k
    obtain ⟨i, hi⟩ := k
    simp only [wLabels, List.get_eq_getElem, Fin.cast_mk]
    rw [List.getElem_of_eq hW, getElem_cons_snoc, consSnoc_apply]
    split_ifs with h0 h1
    · rfl
    · rfl
    · have := congrFun htg ⟨i - 1, by have := hi; rw [hWlen] at this; omega⟩
      simpa [wLabels, tagL] using this
  have hkW : wTests (jWord (u ++ [uLet T]) (u ++ [uLet T]) (A := A)) = fun k =>
      (Fin.cons unitTest (Fin.snoc (wTests (jWord u u (A := A))) unitTest) :
        Fin ((jWord u u (A := A)).length + 2) → TestFunction) (Fin.cast hWlen k) := by
    funext k
    obtain ⟨i, hi⟩ := k
    simp only [wTests, List.get_eq_getElem, Fin.cast_mk]
    rw [List.getElem_of_eq hW, getElem_cons_snoc, consSnoc_apply]
    split_ifs with h0 h1
    · rfl
    · rfl
    · simp [wTests]
  have hmain := inner_osSharp_heat_correlation S (u ++ [uLet T]) (u ++ [uLet T]) (a ++ [c])
    (b ++ [c]) ha' hb' hpa' hpb' hs _ htgW
  rw [osSharp_append_unit S u unitTest a ha hpa hc, osSharp_append_unit S u unitTest b hb hpb hc,
    integral_unitTest, one_smul, one_smul,
    inner_osSharp_heat_correlation S u u a b ha hb hpa hpb hs tg htg] at hmain
  rw [hmain, hkW, integral_corr_cast hWlen]
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  -- times of the extended configuration
  have hτ : ∀ p : Fin (jWord u u (A := A)).length,
      osTimes (jWord (u ++ [uLet T]) (u ++ [uLet T]) (A := A)).length (u ++ [uLet T]).length
        (a ++ [c]) (b ++ [c]) s (Fin.cast hWlen.symm p.castSucc.succ) =
        c + osTimes (jWord u u (A := A)).length u.length a b s p := by
    intro p
    simp only [osTimes]
    rw [hu'len, gapOff_cast]
    have hp : (p.castSucc.succ : Fin ((jWord u u (A := A)).length + 2)) =
        ⟨p.1 + 1, by omega⟩ := Fin.ext (by simp)
    rw [hp, gapOff_osCuts_unit hnl a b ha hb s c c p.1 _ p.2]
    simp
  have hmono : StrictMono fun j : Fin ((jWord u u (A := A)).length + 2) =>
      osTimes (jWord (u ++ [uLet T]) (u ++ [uLet T]) (A := A)).length (u ++ [uLet T]).length
        (a ++ [c]) (b ++ [c]) s (Fin.cast hWlen.symm j) := by
    have ha'' : (a ++ [c]).length = u.length + 1 := by simp [ha]
    have hb'' : (b ++ [c]).length = u.length + 1 := by simp [hb]
    obtain ⟨δ, hδ⟩ := osCuts_separated (n := (jWord u u (A := A)).length + 2) ha'' hb'' hpa' hpb'
      hs (by omega)
    intro i j hij
    have := hδ.strictMono_im hij
    simp only [osTimes]
    rw [hu'len, gapOff_cast, gapOff_cast]
    exact this
  have hU := integral_points_unit (n := (jWord u u (A := A)).length) (fun y => unitTest y)
    (fun y => unitTest y) (fun y => T.correlation (some χ) tg
      (eucPt (fun p => c + osTimes _ u.length a b s p) y) *
        tensorTest (wTests (jWord u u (A := A))) y)
  rw [integral_unitTest, one_mul, mul_one] at hU
  rw [← hU]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [tensorTest_consSnoc, corr_unit_remove hTL (some χ) _ rfl
    (by rw [consSnoc_last']) _ ?inj,
    innerP_eucPt]
  · simp only [Fin.cons_succ, Fin.snoc_castSucc, hτ]
    ring
  · intro i j hij
    have := congrArg time hij
    rw [time_eucPt, time_eucPt] at this
    exact hmono.injective this

end Assembly

end ScratchR4E




/-! Scratch R4 round 4 (NOT part of the package): change of variables and the separated test. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMills MassGapBridge.Tube MassGapBridge MassGapBridge.Euclid Complex

namespace R4C


/-- Times of a configuration. -/
def timesOf {n : ℕ} (x : Points n) : Fin n → ℝ := fun j => time (x.ofLp j)

/-- A pure time displacement of each point. -/
def tv {n : ℕ} (r : Fin n → ℝ) : Points n :=
  WithLp.toLp 2 fun j => EuclideanSpace.single timeAxis (r j)

theorem continuous_timesOf (n : ℕ) : Continuous (timesOf : Points n → Fin n → ℝ) := by
  refine continuous_pi fun j => ?_
  unfold timesOf time
  fun_prop

theorem continuous_tv (n : ℕ) : Continuous (tv : (Fin n → ℝ) → Points n) := by
  have h : (tv : (Fin n → ℝ) → Points n) = fun r => WithLp.toLp 2
      (fun j => WithLp.toLp 2 (fun k : Axis => if k = timeAxis then r j else 0)) := by
    funext r; ext j k; simp [tv, PiLp.single_apply]
  rw [h]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_))
  split_ifs
  · exact continuous_apply j
  · exact continuous_const

theorem eucPt_eq {n : ℕ} (τ : Fin n → ℝ) (y : Points n) :
    eucPt τ y = y + tv (τ - timesOf y) := by
  ext j k
  simp only [eucPt, tv, timesOf, time, PiLp.add_apply, tscL_apply, axW, Pi.sub_apply]
  by_cases hk : k = timeAxis
  · subst hk; simp
  · simp [hk, PiLp.single_apply]

theorem timesOf_add {n : ℕ} (x : Points n) (r : Fin n → ℝ) :
    timesOf (x + tv r) = timesOf x + r := by
  funext j
  simp [timesOf, tv, time]

theorem timesOf_sub {n : ℕ} (x : Points n) (r : Fin n → ℝ) :
    timesOf (x - tv r) = timesOf x - r := by
  funext j
  simp [timesOf, tv, time]

theorem eucPt_timesOf_sub {n : ℕ} (x : Points n) (r : Fin n → ℝ) :
    eucPt (timesOf x) (x - tv r) = x := by
  rw [eucPt_eq, timesOf_sub]
  have : tv (timesOf x - (timesOf x - r)) = tv (n := n) r := by congr 1; abel
  rw [this, sub_add_cancel]

/-- The time-swap map `(r, x) ↦ (time x, x - r e_t)`. -/
def swapE (n : ℕ) : ((Fin n → ℝ) × Points n) ≃ᵐ ((Fin n → ℝ) × Points n) where
  toFun q := (timesOf q.2, q.2 - tv q.1)
  invFun p := (p.1 - timesOf p.2, p.2 + tv (p.1 - timesOf p.2))
  left_inv q := by
    ext1
    · simp [timesOf_sub]
    · simp only
      rw [timesOf_sub]
      have : timesOf q.2 - (timesOf q.2 - q.1) = q.1 := by abel
      rw [this, sub_add_cancel]
  right_inv p := by
    ext1
    · simp only
      rw [timesOf_add]; abel
    · simp
  measurable_toFun := by
    refine Continuous.measurable ?_
    exact ((continuous_timesOf n).comp continuous_snd).prodMk
      (continuous_snd.sub ((continuous_tv n).comp continuous_fst))
  measurable_invFun := by
    refine Continuous.measurable ?_
    have h1 : Continuous fun p : (Fin n → ℝ) × Points n => p.1 - timesOf p.2 :=
      continuous_fst.sub ((continuous_timesOf n).comp continuous_snd)
    exact h1.prodMk (continuous_snd.add ((continuous_tv n).comp h1))

theorem measurePreserving_swapE (n : ℕ) :
    MeasurePreserving (swapE n) (volume.prod volume) (volume.prod volume) := by
  -- step B : (r, x) ↦ (r, x - tv r)
  have hB : MeasurePreserving (fun q : (Fin n → ℝ) × Points n => (q.1, q.2 - tv q.1))
      (volume.prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id volume).skew_product (g := fun r x => x - tv r) ?_ ?_
    · exact (continuous_snd.sub ((continuous_tv n).comp continuous_fst)).measurable
    · exact ae_of_all _ fun r => by
        simp only [sub_eq_add_neg]
        exact map_add_right_eq_self volume _
  -- step A' : (x, r) ↦ (x, r + timesOf x)
  have hA' : MeasurePreserving (fun q : Points n × (Fin n → ℝ) => (q.1, q.2 + timesOf q.1))
      (volume.prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id volume).skew_product (g := fun x r => r + timesOf x) ?_ ?_
    · exact (continuous_snd.add ((continuous_timesOf n).comp continuous_fst)).measurable
    · exact ae_of_all _ fun x => map_add_right_eq_self volume _
  have hA : MeasurePreserving
      (fun q : (Fin n → ℝ) × Points n => (q.1 + timesOf q.2, q.2))
      (volume.prod volume) (volume.prod volume) := by
    have := ((Measure.measurePreserving_swap (μ := (volume : Measure (Points n)))
      (ν := (volume : Measure (Fin n → ℝ)))).comp hA').comp
      (Measure.measurePreserving_swap (μ := (volume : Measure (Fin n → ℝ)))
        (ν := (volume : Measure (Points n))))
    exact this
  have := hA.comp hB
  convert this using 1
  funext q
  simp only [swapE, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_apply, timesOf_sub]
  ext1
  · simp
  · rfl

/-- **Time swap.** `∫_τ ∫_y K(τ) S(eucPt τ y) F(y) = ∫_x K(time x) (∫_r F(x - r e_t)) S(x)`. -/
theorem integral_time_swap {n : ℕ} (K : (Fin n → ℝ) → ℂ) (S F : Points n → ℂ)
    (hG : Integrable (fun p : (Fin n → ℝ) × Points n => K p.1 * S (eucPt p.1 p.2) * F p.2)
      (volume.prod volume)) :
    ∫ τ, ∫ y, K τ * S (eucPt τ y) * F y =
      ∫ x, (K (timesOf x) * ∫ r, F (x - tv r)) * S x := by
  rw [← integral_prod _ hG]
  have hmp := measurePreserving_swapE n
  rw [← hmp.integral_comp' (fun p : (Fin n → ℝ) × Points n => K p.1 * S (eucPt p.1 p.2) * F p.2)]
  have hG' := (hmp.integrable_comp_emb (swapE n).measurableEmbedding).2 hG
  have e : ∀ q : (Fin n → ℝ) × Points n,
      (fun p : (Fin n → ℝ) × Points n => K p.1 * S (eucPt p.1 p.2) * F p.2) (swapE n q) =
        K (timesOf q.2) * S q.2 * F (q.2 - tv q.1) := by
    intro q
    simp only [swapE, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, eucPt_timesOf_sub]
  have hG'' : Integrable (fun q : (Fin n → ℝ) × Points n =>
      K (timesOf q.2) * S q.2 * F (q.2 - tv q.1)) (volume.prod volume) := by
    convert hG' using 1; funext q; exact (e q).symm
  simp_rw [e]
  rw [integral_prod_symm _ hG'']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_const_mul]
  ring




/-! ## Cumulative sums preserve Lebesgue measure -/

def cumsumL (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLin' (Matrix.of fun i k : Fin n => if k ≤ i then (1 : ℝ) else 0)

theorem cumsumL_apply {n : ℕ} (d : Fin n → ℝ) (j : Fin n) :
    cumsumL n d j = ∑ k, if k ≤ j then d k else 0 := by
  simp [cumsumL, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

theorem det_cumsumL (n : ℕ) : LinearMap.det (cumsumL n) = 1 := by
  rw [cumsumL, LinearMap.det_toLin', Matrix.det_of_lowerTriangular]
  · simp
  · intro i j hij
    have : i < j := hij
    simp [not_le.2 this]

/-- Cumulative sums as a measurable equivalence. -/
def csE (n : ℕ) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  ((cumsumL n).equivOfDetNeZero (by rw [det_cumsumL]; norm_num)).toContinuousLinearEquiv
    |>.toHomeomorph.toMeasurableEquiv

theorem csE_apply {n : ℕ} (d : Fin n → ℝ) : csE n d = cumsumL n d := rfl

theorem mp_csE (n : ℕ) : MeasurePreserving (csE n) volume volume := by
  refine ⟨(csE n).measurable, ?_⟩
  have hdet : LinearMap.det (cumsumL n) ≠ 0 := by rw [det_cumsumL]; norm_num
  have e : (csE n : (Fin n → ℝ) → (Fin n → ℝ)) = cumsumL n := rfl
  rw [e, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, det_cumsumL]
  simp

/-! ## Concatenation preserves Lebesgue measure -/

def appendE (l l' : ℕ) : ((Fin l → ℝ) × (Fin l' → ℝ)) ≃ᵐ (Fin (l + l') → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin l ⊕ Fin l' => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (l + l') => ℝ) finSumFinEquiv)

theorem appendE_apply {l l' : ℕ} (p : (Fin l → ℝ) × (Fin l' → ℝ)) :
    appendE l l' p = Fin.append p.1 p.2 := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [appendE, MeasurableEquiv.trans_apply, Fin.append_left]
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (l + l') => ℝ)
      (e := finSumFinEquiv) ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin l ⊕ Fin l' => ℝ)).symm p)
      (Sum.inl i)
    simp only [finSumFinEquiv_apply_left] at this
    rw [this]; try rfl
  · simp only [appendE, MeasurableEquiv.trans_apply, Fin.append_right]
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (l + l') => ℝ)
      (e := finSumFinEquiv) ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin l ⊕ Fin l' => ℝ)).symm p)
      (Sum.inr i)
    simp only [finSumFinEquiv_apply_right] at this
    rw [this]; try rfl

theorem mp_appendE (l l' : ℕ) : MeasurePreserving (appendE l l') volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin l ⊕ Fin l' => ℝ)).trans
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (l + l') => ℝ) finSumFinEquiv)

theorem integral_append {l l' : ℕ} (f : (Fin (l + l') → ℝ) → ℂ) :
    ∫ p : (Fin l → ℝ) × (Fin l' → ℝ), f (Fin.append p.1 p.2) = ∫ τ, f τ := by
  rw [← (mp_appendE l l').integral_comp' f]
  simp_rw [appendE_apply]

/-! ## Reflection `σ ↦ c - σ ∘ rev` -/

theorem mp_refl (l : ℕ) (c : ℝ) :
    MeasurePreserving (fun σ : Fin l → ℝ => fun j => c - σ (Fin.rev j)) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) Fin.revPerm)
      volume volume := volume_measurePreserving_piCongrLeft (fun _ : Fin l => ℝ) Fin.revPerm
  have h2 : MeasurePreserving (fun σ : Fin l → ℝ => -σ) volume volume :=
    Measure.measurePreserving_neg volume
  have h3 : MeasurePreserving (fun σ : Fin l → ℝ => (fun _ => c) + σ) volume volume :=
    measurePreserving_add_left volume _
  convert (h3.comp h2).comp h1 using 1
  funext σ j
  simp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply]
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin l => ℝ) (e := Fin.revPerm) σ
    (Fin.rev j)
  simp only [Fin.revPerm_apply, Fin.rev_rev] at this
  rw [this]
  ring

/-! ## The change of variables `(c, a, b) ↦ (c', τᴸ, τᴿ)` -/

section CV

variable {m : ℕ}

abbrev E (m : ℕ) := ℝ × ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))

def Φ1 (m : ℕ) : E m ≃ᵐ E m :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.prodCongr (csE (m + 1)) (csE (m + 1)))

theorem Φ1_apply (p : E m) : Φ1 m p = (p.1, (cumsumL _ p.2.1, cumsumL _ p.2.2)) := rfl

theorem mp_Φ1 : MeasurePreserving (Φ1 m) volume volume := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod ((mp_csE _).prod (mp_csE _))

def Φ2 (m : ℕ) : E m ≃ᵐ E m where
  toFun p := (p.1 + p.2.1 (Fin.last m), p.2)
  invFun p := (p.1 - p.2.1 (Fin.last m), p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    show Measurable (fun p : E m => (p.1 + p.2.1 (Fin.last m), p.2)); fun_prop
  measurable_invFun := by
    show Measurable (fun p : E m => (p.1 - p.2.1 (Fin.last m), p.2)); fun_prop

theorem Φ2_apply (p : E m) : Φ2 m p = (p.1 + p.2.1 (Fin.last m), p.2) := rfl

theorem mp_Φ2 : MeasurePreserving (Φ2 m) volume volume := by
  rw [Measure.volume_eq_prod]
  have hA : MeasurePreserving
      (fun q : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) × ℝ => (q.1, q.2 + q.1.1 (Fin.last m)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun (y : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (c : ℝ) => c + y.1 (Fin.last m))
      (by fun_prop) (ae_of_all _ fun y => map_add_right_eq_self volume _)
  have := ((Measure.measurePreserving_swap (μ := (volume :
      Measure ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)))) (ν := (volume : Measure ℝ))).comp hA).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume :
      Measure ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)))))
  refine ⟨(Φ2 m).measurable, ?_⟩
  have e : (Φ2 m : E m → E m) =
      ((Prod.swap ∘ fun q : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) × ℝ =>
        (q.1, q.2 + q.1.1 (Fin.last m))) ∘ Prod.swap) := by
    funext p; rfl
  rw [e]
  exact this.map_eq

def Φ3 (m : ℕ) (s : ℝ) : E m ≃ᵐ E m where
  toFun p := (p.1, (fun j => p.1 - p.2.1 (Fin.rev j), fun k => p.2.2 k + (p.1 + s)))
  invFun p := (p.1, (fun j => p.1 - p.2.1 (Fin.rev j), fun k => p.2.2 k - (p.1 + s)))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := by
    refine Measurable.prodMk measurable_fst (Measurable.prodMk ?_ ?_) <;>
      exact measurable_pi_lambda _ fun j => by fun_prop
  measurable_invFun := by
    refine Measurable.prodMk measurable_fst (Measurable.prodMk ?_ ?_) <;>
      exact measurable_pi_lambda _ fun j => by fun_prop

theorem Φ3_apply (s : ℝ) (p : E m) :
    Φ3 m s p = (p.1, (fun j => p.1 - p.2.1 (Fin.rev j), fun k => p.2.2 k + (p.1 + s))) := rfl

theorem mp_Φ3 (s : ℝ) : MeasurePreserving (Φ3 m s) volume volume := by
  rw [Measure.volume_eq_prod]
  refine (MeasurePreserving.id volume).skew_product
    (g := fun (c : ℝ) (y : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) =>
      ((fun j => c - y.1 (Fin.rev j)), fun k => y.2 k + (c + s))) ?_ ?_
  · refine Measurable.prodMk ?_ ?_ <;> exact measurable_pi_lambda _ fun j => by fun_prop
  · refine ae_of_all _ fun c => ?_
    rw [Measure.volume_eq_prod]
    have hR : MeasurePreserving (fun σ : Fin (m + 1) → ℝ => σ + fun _ => c + s) volume volume :=
      measurePreserving_add_right volume _
    exact ((mp_refl (m + 1) c).prod hR).map_eq

/-- The kernel in the absolute times `τ = (τᴸ, τᴿ)`. -/
def Kfun (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ) (s : ℝ) (τ : Fin (m + 1 + (m + 1)) → ℝ) : ℂ :=
  h (τ (Fin.castAdd (m + 1) 0)) *
    ∫ c', (starRingEnd ℂ) (G fun j => c' - τ (Fin.castAdd (m + 1) (Fin.rev j))) *
      G fun k => τ (Fin.natAdd (m + 1) k) - (c' + s)

/-- The configuration times as a function of `(c, a, b)`. -/
def cfg (s : ℝ) (p : E m) : Fin (m + 1 + (m + 1)) → ℝ :=
  Fin.append (fun j => p.1 + cumsumL _ p.2.1 (Fin.last m) - cumsumL _ p.2.1 (Fin.rev j))
    (fun k => cumsumL _ p.2.2 k + (p.1 + cumsumL _ p.2.1 (Fin.last m) + s))

/-- **Change of variables.** -/
theorem integral_cfg (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ)
    (Q : (Fin (m + 1 + (m + 1)) → ℝ) → ℂ) (s : ℝ)
    (hint : Integrable (fun p : E m => h p.1 * (starRingEnd ℂ) (G (cumsumL _ p.2.1)) *
      G (cumsumL _ p.2.2) * Q (cfg s p))) :
    ∫ p : E m, h p.1 * (starRingEnd ℂ) (G (cumsumL _ p.2.1)) * G (cumsumL _ p.2.2) *
      Q (cfg s p) = ∫ τ, Kfun h G s τ * Q τ := by
  set g : E m → ℂ := fun q => h (q.2.1 0) *
    (starRingEnd ℂ) (G fun j => q.1 - q.2.1 (Fin.rev j)) * G (fun k => q.2.2 k - (q.1 + s)) *
      Q (Fin.append q.2.1 q.2.2) with hg
  have hcomp : ∀ p : E m, g (Φ3 m s (Φ2 m (Φ1 m p))) = h p.1 * (starRingEnd ℂ) (G (cumsumL _ p.2.1)) *
      G (cumsumL _ p.2.2) * Q (cfg s p) := by
    intro p
    simp [hg, Φ1_apply, Φ2_apply, Φ3_apply, cfg, Fin.rev_rev, Fin.rev_zero, sub_sub_cancel,
      add_sub_cancel_right]
  have hmp := ((mp_Φ3 (m := m) s).comp (mp_Φ2 (m := m))).comp (mp_Φ1 (m := m))
  have hL : ∫ p : E m, h p.1 * (starRingEnd ℂ) (G (cumsumL _ p.2.1)) * G (cumsumL _ p.2.2) *
      Q (cfg s p) = ∫ q : E m, g q := by
    simp_rw [← hcomp]
    rw [(mp_Φ1 (m := m)).integral_comp' (fun p => g (Φ3 m s (Φ2 m p))),
      (mp_Φ2 (m := m)).integral_comp' (fun p => g (Φ3 m s p)),
      (mp_Φ3 (m := m) s).integral_comp' g]
  have hgi : Integrable g := by
    have e : (fun p : E m => h p.1 * (starRingEnd ℂ) (G (cumsumL _ p.2.1)) *
        G (cumsumL _ p.2.2) * Q (cfg s p)) = g ∘ (Φ3 m s ∘ Φ2 m ∘ Φ1 m) := by
      funext p; exact (hcomp p).symm
    rw [e] at hint
    have hemb : MeasurableEmbedding (Φ3 m s ∘ Φ2 m ∘ Φ1 m) :=
      ((Φ1 m).trans ((Φ2 m).trans (Φ3 m s))).measurableEmbedding
    exact (hmp.integrable_comp_emb hemb).1 hint
  rw [hL]
  rw [Measure.volume_eq_prod] at hgi ⊢
  rw [integral_prod_symm _ hgi]
  rw [← integral_append (fun τ => Kfun h G s τ * Q τ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [hg, Kfun, Fin.append_left, Fin.append_right]
  rw [← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  simp only
  ring

end CV


section Sums

variable {n : ℕ} (j : Fin n)

theorem sum_leftCuts (M : ℕ) : ∀ (m : ℕ) (a : Fin m → ℝ) (k : ℕ),
    ((leftCuts M k (List.ofFn a)).map fun p => p.2 * rightInd p.1 j).sum =
      ∑ i : Fin m, a i * rightInd (M - (k + i)) j
  | 0, a, k => by simp [leftCuts]
  | m + 1, a, k => by
    rw [List.ofFn_succ, leftCuts, List.map_cons, List.sum_cons, sum_leftCuts M m _ (k + 1),
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show k + 1 + (i : ℕ) = k + ((i : ℕ) + 1) by omega]

theorem sum_cutsFrom : ∀ (m : ℕ) (a : Fin m → ℝ) (k : ℕ),
    ((cutsFrom k (List.ofFn a)).map fun p => p.2 * rightInd p.1 j).sum =
      ∑ i : Fin m, a i * rightInd (k + i) j
  | 0, a, k => by simp [cutsFrom]
  | m + 1, a, k => by
    rw [List.ofFn_succ, cutsFrom, List.map_cons, List.sum_cons, sum_cutsFrom m _ (k + 1),
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show k + 1 + (i : ℕ) = k + ((i : ℕ) + 1) by omega]

theorem sum_cutsFrom_shift (M : ℕ) : ∀ (m : ℕ) (a : Fin m → ℝ) (k : ℕ),
    ((cutsFrom k (List.ofFn a)).map fun p => p.2 * rightInd (M + p.1) j).sum =
      ∑ i : Fin m, a i * rightInd (M + (k + i)) j
  | 0, a, k => by simp [cutsFrom]
  | m + 1, a, k => by
    rw [List.ofFn_succ, cutsFrom, List.map_cons, List.sum_cons, sum_cutsFrom_shift M m _ (k + 1),
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show k + 1 + (i : ℕ) = k + ((i : ℕ) + 1) by omega]

theorem sum_map_shift (L : List (ℕ × ℝ)) (M : ℕ) :
    ((L.map fun p => (M + p.1, p.2)).map fun p => p.2 * rightInd p.1 j).sum =
      (L.map fun p => p.2 * rightInd (M + p.1) j).sum := by
  simp [List.map_map, Function.comp_def]

end Sums

/-- **The OS times are the change-of-variables configuration** (translated by `c`). -/
theorem osTimes_eq_cfg {m : ℕ} (s c : ℝ) (a b : Fin (m + 1) → ℝ) (j : Fin (m + 1 + (m + 1))) :
    c + osTimes (m + 1 + (m + 1)) (m + 1) (List.ofFn a) (List.ofFn b) s j = cfg s (c, (a, b)) j := by
  simp only [osTimes, im_gapOff_imagL, osCuts, List.map_append, List.sum_append]
  rw [sum_leftCuts j (m + 1) (m + 1) a 0, List.map_cons, List.map_cons, List.sum_cons,
    sum_map_shift, sum_cutsFrom_shift j (m + 1) (m + 1) b 0]
  simp only [zero_add, add_zero]
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · -- left block
    simp only [cfg, Fin.append_left, cumsumL_apply, rightInd, Fin.coe_castAdd, zero_add]
    have h1 : ¬ (m + 1 ≤ (i : ℕ)) := by have := i.isLt; omega
    simp only [h1, if_false, mul_zero, zero_add]
    have h2 : ∀ x : Fin (m + 1), ¬ (m + 1 + (x : ℕ) ≤ (i : ℕ)) := fun x => by
      have := i.isLt; omega
    simp only [h2, if_false, mul_zero, Finset.sum_const_zero, add_zero]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Fin.le_def, Fin.val_last, Fin.val_rev]
    have hx := x.isLt
    by_cases hc : (x : ℕ) ≤ m + 1 - (i + 1)
    · have : ¬ (m + 1 - (x : ℕ) ≤ (i : ℕ)) := by omega
      simp only [this, if_false, show (x : ℕ) ≤ m by omega, if_true]
      rw [if_pos (by omega)]; ring
    · have : m + 1 - (x : ℕ) ≤ (i : ℕ) := by omega
      simp only [this, if_true, show (x : ℕ) ≤ m by omega, mul_one]
      rw [if_neg (by omega)]; ring
  · -- right block
    simp only [cfg, Fin.append_right, cumsumL_apply, rightInd, Fin.coe_natAdd, zero_add]
    have h1 : ∀ x : Fin (m + 1), m + 1 - (x : ℕ) ≤ m + 1 + (k : ℕ) := fun x => by omega
    simp only [h1, if_true, mul_one, le_add_iff_nonneg_right, zero_le, one_mul]
    have h3 : ∀ x : Fin (m + 1), (m + 1 + (x : ℕ) ≤ m + 1 + (k : ℕ)) ↔ x ≤ k := fun x => by
      rw [Fin.le_def]; omega
    simp only [h3]
    have h4 : ∀ x : Fin (m + 1), x ≤ Fin.last m := fun x => Fin.le_last x
    simp only [h4, if_true]
    rw [Finset.sum_congr rfl (fun x _ => (by split_ifs <;> simp : b x * (if x ≤ k then (1:ℝ) else 0) =
      if x ≤ k then b x else 0))]
    ring



/-! ## P1. Smooth parametric integrals and the separated test -/

open scoped Convolution

section Param

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasureSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] [(volume : Measure V).IsAddHaarMeasure]

/-- **Smoothness of a parametric integral** with locally uniformly compact support. -/
theorem contDiff_integral_param (f : P → V → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f))
    (hs : ∀ p0 : P, ∃ U : Set P, IsOpen U ∧ p0 ∈ U ∧ ∃ k : Set V, IsCompact k ∧
      ∀ p ∈ U, ∀ v ∉ k, f p v = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => ∫ v, f p v) := by
  rw [contDiff_iff_contDiffAt]
  intro p0
  obtain ⟨U, hU, hp0, k, hk, hsupp⟩ := hs p0
  have h := contDiffOn_convolution_left_with_param (μ := (volume : Measure V))
    (ContinuousLinearMap.mul ℝ ℂ) (f := fun _ : V => (1 : ℂ)) (g := f) (n := ⊤) hU hk
    (fun p x hp hx => hsupp p hp x hx) (locallyIntegrable_const 1) hf.contDiffOn
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P => (f p ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
      fun _ : V => (1 : ℂ)) 0) U := by
    refine h.comp (contDiffOn_id.prodMk (contDiffOn_const (c := (0 : V)))) ?_
    intro p hp; exact ⟨hp, Set.mem_univ _⟩
  have e : (fun p : P => (f p ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fun _ : V => (1 : ℂ)) 0) =
      fun p => ∫ v, f p v := by
    funext p
    simp [convolution_def]
  rw [e] at h2
  exact h2.contDiffAt (hU.mem_nhds hp0)

end Param

section TS

variable {m : ℕ}

/-- The good region of cumulative times. -/
def Good (m : ℕ) : Set (Fin (m + 1) → ℝ) := {σ | StrictMono σ ∧ 0 < σ 0}

/-- The configuration of the change of variables, in absolute times. -/
def absT (s c' : ℝ) (σL σR : Fin (m + 1) → ℝ) : Fin (m + 1 + (m + 1)) → ℝ :=
  Fin.append (fun j => c' - σL (Fin.rev j)) (fun k => σR k + (c' + s))

theorem pos_of_good {σ : Fin (m + 1) → ℝ} (h : σ ∈ Good m) (j : Fin (m + 1)) : 0 < σ j :=
  h.2.trans_le (h.1.monotone (Fin.zero_le j))

theorem absT_strictMono {s : ℝ} (hs : 0 ≤ s) (c' : ℝ) {σL σR : Fin (m + 1) → ℝ}
    (hL : σL ∈ Good m) (hR : σR ∈ Good m) : StrictMono (absT s c' σL σR) := by
  intro i j hij
  revert hij
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · intro hij'
    simp only [absT, Fin.append_left]
    have hij2 : i' < j' := by
      rw [Fin.lt_def] at hij' ⊢; simpa using hij'
    have : Fin.rev j' < Fin.rev i' := Fin.rev_lt_rev.2 hij2
    linarith [hL.1 this]
  · intro _
    simp only [absT, Fin.append_left, Fin.append_right]
    linarith [pos_of_good hL (Fin.rev i'), pos_of_good hR j']
  · intro hij'
    exfalso
    rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij'
    have := j'.isLt
    omega
  · intro hij'
    simp only [absT, Fin.append_right]
    have : i' < j' := by
      rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hij'; exact Fin.lt_def.2 (by omega)
    linarith [hR.1 this]

theorem eucPt_mem_separated {n : ℕ} {τ : Fin n → ℝ} (hτ : Function.Injective τ) (y : Points n) :
    eucPt τ y ∈ WilsonFamily.separated n := by
  intro i j hij
  have := congrArg time hij
  rw [time_eucPt, time_eucPt] at this
  exact hτ this

variable (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ) (s : ℝ)

/-- The time marginal of a test. -/
def margF (x : Points (m + 1 + (m + 1))) : ℂ := ∫ r, F (x - tv r)

/-- The separated test function, as a plain function. -/
def tsFun (x : Points (m + 1 + (m + 1))) : ℂ := Kfun h G s (timesOf x) * margF F x

/-- Compact set containing the support of `tsFun`. -/
def tsK : Set (Points (m + 1 + (m + 1))) :=
  (fun q : ℝ × ((Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × Points (m + 1 + (m + 1)))) =>
      eucPt (absT s q.1 q.2.1 q.2.2.1) q.2.2.2) ''
    (((fun p : ℝ × (Fin (m + 1) → ℝ) => p.1 + p.2 (Fin.last m)) '' (tsupport h ×ˢ tsupport G)) ×ˢ
      (tsupport G ×ˢ (tsupport G ×ˢ tsupport F)))

theorem continuous_absT : Continuous fun q : ℝ × ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) =>
    absT s q.1 q.2.1 q.2.2 := by
  refine continuous_pi fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [absT, Fin.append_left]; fun_prop
  · simp only [absT, Fin.append_right]; fun_prop

theorem continuous_eucPt' {n : ℕ} : Continuous fun p : (Fin n → ℝ) × Points n => eucPt p.1 p.2 := by
  have : (fun p : (Fin n → ℝ) × Points n => eucPt p.1 p.2) =
      fun p => p.2 + tv (p.1 - timesOf p.2) := by funext p; exact eucPt_eq _ _
  rw [this]
  exact continuous_snd.add ((continuous_tv n).comp (continuous_fst.sub
    ((continuous_timesOf n).comp continuous_snd)))

theorem continuous_tsK_map : Continuous
    (fun q : ℝ × ((Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × Points (m + 1 + (m + 1)))) =>
      eucPt (absT s q.1 q.2.1 q.2.2.1) q.2.2.2) := by
  have h1 : Continuous
      (fun q : ℝ × ((Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × Points (m + 1 + (m + 1)))) =>
        ((q.1, (q.2.1, q.2.2.1)) : ℝ × ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)))) := by fun_prop
  have h2 := (continuous_absT (m := m) s).comp h1
  simp only [eucPt_eq]
  have h4 : Continuous
      (fun q : ℝ × ((Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × Points (m + 1 + (m + 1)))) =>
        q.2.2.2) := by fun_prop
  exact h4.add ((continuous_tv _).comp (h2.sub ((continuous_timesOf _).comp h4)))

variable (hhc : HasCompactSupport h) (hGc : HasCompactSupport G) (hFc : HasCompactSupport F)
include hhc hGc hFc

theorem isCompact_tsK : IsCompact (tsK h G F s) := by
  refine IsCompact.image ?_ ?_
  · refine IsCompact.prod ?_ (hGc.isCompact.prod (hGc.isCompact.prod hFc.isCompact))
    exact (hhc.isCompact.prod hGc.isCompact).image (by fun_prop)
  · exact continuous_tsK_map s

omit hhc hGc hFc in
theorem support_tsFun_subset : Function.support (tsFun h G F s) ⊆ tsK h G F s := by
  intro x hx
  simp only [Function.mem_support, tsFun, Kfun, margF, mul_ne_zero_iff] at hx
  obtain ⟨⟨hh0, hI⟩, hM⟩ := hx
  obtain ⟨c', hc'⟩ : ∃ c', (starRingEnd ℂ) (G fun j => c' - timesOf x (Fin.castAdd (m + 1) (Fin.rev j))) *
      G (fun k => timesOf x (Fin.natAdd (m + 1) k) - (c' + s)) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hI (integral_eq_zero_of_ae (Filter.Eventually.of_forall hcon))
  obtain ⟨r, hr⟩ : ∃ r, F (x - tv r) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hM (integral_eq_zero_of_ae (Filter.Eventually.of_forall hcon))
  rw [mul_ne_zero_iff, map_ne_zero] at hc'
  set σL : Fin (m + 1) → ℝ := fun j => c' - timesOf x (Fin.castAdd (m + 1) (Fin.rev j))
  set σR : Fin (m + 1) → ℝ := fun k => timesOf x (Fin.natAdd (m + 1) k) - (c' + s)
  refine ⟨(c', (σL, (σR, x - tv r))), ⟨⟨(timesOf x (Fin.castAdd (m + 1) 0), σL), ⟨subset_tsupport _ hh0,
    subset_tsupport _ hc'.1⟩, ?_⟩, subset_tsupport _ hc'.1, subset_tsupport _ hc'.2,
    subset_tsupport _ hr⟩, ?_⟩
  · simp only [σL, Fin.rev_last]; ring
  · simp only
    have : absT s c' σL σR = timesOf x := by
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [absT, Fin.append_left, σL, Fin.rev_rev, sub_sub_cancel]
      · simp only [absT, Fin.append_right, σR, sub_add_cancel]
    rw [this, eucPt_timesOf_sub]

theorem hasCompactSupport_tsFun : HasCompactSupport (tsFun h G F s) :=
  HasCompactSupport.intro (isCompact_tsK h G F s hhc hGc hFc) fun x hx => by
    by_contra hne; exact hx (support_tsFun_subset h G F s hne)

theorem tsupport_tsFun_subset (hGg : tsupport G ⊆ Good m) (hs : 0 ≤ s) :
    tsupport (tsFun h G F s) ⊆
      (WilsonFamily.separated (m + 1 + (m + 1)) : Set (Points (m + 1 + (m + 1)))) := by
  refine (closure_minimal (support_tsFun_subset h G F s)
    (isCompact_tsK h G F s hhc hGc hFc).isClosed).trans ?_
  rintro _ ⟨q, ⟨-, hL, hR, -⟩, rfl⟩
  exact eucPt_mem_separated (absT_strictMono hs _ (hGg hL) (hGg hR)).injective _

end TS


section Smooth

variable {m : ℕ}

theorem contDiff_tv (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (tv : (Fin n → ℝ) → Points n) := by
  rw [contDiff_piLp]
  intro j
  rw [contDiff_piLp]
  intro k
  simp only [tv, PiLp.toLp_apply, PiLp.single_apply]
  split_ifs
  · exact contDiff_apply ℝ ℝ j
  · exact contDiff_const

theorem contDiff_timesOf (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (timesOf : Points n → Fin n → ℝ) := by
  refine contDiff_pi.2 fun j => ?_
  have : (fun x : Points n => timesOf x j) =
      fun x => (EuclideanSpace.proj (𝕜 := ℝ) timeAxis) ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Spacetime) j) x) := by
    funext x; rfl
  rw [this]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) timeAxis).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Spacetime) j)).contDiff

variable (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ) (s : ℝ)

theorem contDiff_Kfun (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) : ContDiff ℝ (⊤ : ℕ∞) (Kfun h G s) := by
  unfold Kfun
  refine (hh.comp (contDiff_apply ℝ ℝ _)).mul ?_
  refine contDiff_integral_param _ ?_ ?_
  · have hconj : ContDiff ℝ (⊤ : ℕ∞) fun z : ℂ => (starRingEnd ℂ) z :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff
    refine (hconj.comp (hG.comp ?_)).mul (hG.comp ?_)
    · exact contDiff_pi.2 fun j => by
        exact contDiff_snd.sub ((contDiff_apply ℝ ℝ _).comp contDiff_fst)
    · exact contDiff_pi.2 fun k => by
        exact ((contDiff_apply ℝ ℝ _).comp contDiff_fst).sub (contDiff_snd.add contDiff_const)
  · intro τ0
    refine ⟨Metric.ball τ0 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos,
      (fun q : (Fin (m + 1 + (m + 1)) → ℝ) × (Fin (m + 1) → ℝ) =>
        q.1 (Fin.natAdd (m + 1) 0) - s - q.2 0) '' (Metric.closedBall τ0 1 ×ˢ tsupport G),
      ((isCompact_closedBall τ0 1).prod hGc.isCompact).image (by fun_prop), ?_⟩
    intro τ hτ c' hc'
    have hG0 : G (fun k => τ (Fin.natAdd (m + 1) k) - (c' + s)) = 0 := by
      by_contra hne
      refine hc' ⟨(τ, fun k => τ (Fin.natAdd (m + 1) k) - (c' + s)),
        ⟨Metric.ball_subset_closedBall hτ, subset_tsupport _ hne⟩, ?_⟩
      simp only; ring
    show (starRingEnd ℂ) (G _) * G (fun k => τ (Fin.natAdd (m + 1) k) - (c' + s)) = 0
    rw [hG0, mul_zero]

theorem contDiff_margF (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) :
    ContDiff ℝ (⊤ : ℕ∞) (margF F) := by
  unfold margF
  refine contDiff_integral_param _ ?_ ?_
  · exact hF.comp (contDiff_fst.sub ((contDiff_tv _).comp contDiff_snd))
  · intro x0
    refine ⟨Metric.ball x0 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos,
      (fun q : Points (m + 1 + (m + 1)) × Points (m + 1 + (m + 1)) => timesOf q.1 - timesOf q.2) ''
        (Metric.closedBall x0 1 ×ˢ tsupport F),
      ((isCompact_closedBall x0 1).prod hFc.isCompact).image
        (((continuous_timesOf _).comp continuous_fst).sub ((continuous_timesOf _).comp continuous_snd)),
      ?_⟩
    intro x hx r hr
    by_contra hne
    refine hr ⟨(x, x - tv r), ⟨Metric.ball_subset_closedBall hx, subset_tsupport _ hne⟩, ?_⟩
    simp only [timesOf_sub]; abel

theorem contDiff_tsFun (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) :
    ContDiff ℝ (⊤ : ℕ∞) (tsFun h G F s) :=
  ((contDiff_Kfun h G s hh hG hGc).comp (contDiff_timesOf _)).mul (contDiff_margF F hF hFc)

/-- **The separated test** `t_s`. -/
def tsTest (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) (hs : 0 ≤ s) : SeparatedTest (m + 1 + (m + 1)) where
  toFun := tsFun h G F s
  contDiff' := contDiff_tsFun h G F s hh hG hGc hF hFc
  hasCompactSupport' := hasCompactSupport_tsFun h G F s hhc hGc hFc
  tsupport_subset' := tsupport_tsFun_subset h G F s hhc hGc hFc hGg hs

end Smooth


/-! ## P2–P3. Integrability and the generic identity `∫_E h ḡ g Q_S(cfg) = ∫ t_s S` -/

section Generic

theorem continuous_mul_of_tsupport {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {U : Set X}
    (hU : IsOpen U) (hf : Continuous f) (hg : ContinuousOn g U) (hsupp : tsupport f ⊆ U) :
    Continuous fun x => f x * g x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact hf.continuousAt.mul (hg.continuousAt (hU.mem_nhds hx))
  · have h0 : f =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsupp h)
    have h1 : (fun x => f x * g x) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [h0] with y hy
      simp [hy]
    exact (continuousAt_const.congr h1.symm)

theorem isOpen_injective (n : ℕ) : IsOpen {τ : Fin n → ℝ | Function.Injective τ} := by
  classical
  have eqSet : {τ : Fin n → ℝ | Function.Injective τ} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {τ : Fin n → ℝ | τ i ≠ τ j} := by
    ext τ
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h i j hij he => hij (h he), fun h i j he => by_contra fun hij => h i j hij he⟩
  rw [eqSet]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)

variable {m : ℕ}

theorem cfg_eq_absT (s : ℝ) (p : E m) :
    cfg s p = absT s (p.1 + cumsumL _ p.2.1 (Fin.last m)) (cumsumL _ p.2.1) (cumsumL _ p.2.2) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [cfg, absT]
  · simp [cfg, absT] <;> ring

theorem continuous_cfg (s : ℝ) : Continuous (cfg (m := m) s) := by
  have hcs : Continuous (cumsumL (m + 1)) := (cumsumL (m + 1)).continuous_of_finiteDimensional
  refine continuous_pi fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [cfg, Fin.append_left]
    exact (continuous_fst.add ((continuous_apply _).comp (hcs.comp (continuous_fst.comp
      continuous_snd)))).sub ((continuous_apply _).comp (hcs.comp (continuous_fst.comp continuous_snd)))
  · simp only [cfg, Fin.append_right]
    exact ((continuous_apply _).comp (hcs.comp (continuous_snd.comp continuous_snd))).add
      ((continuous_fst.add ((continuous_apply _).comp (hcs.comp (continuous_fst.comp
        continuous_snd)))).add continuous_const)

variable (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ) (s : ℝ)

/-- Compact set containing the support of `Kfun`. -/
def KK : Set (Fin (m + 1 + (m + 1)) → ℝ) :=
  (fun q : ℝ × ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) => absT s q.1 q.2.1 q.2.2) ''
    (((fun p : ℝ × (Fin (m + 1) → ℝ) => p.1 + p.2 (Fin.last m)) '' (tsupport h ×ˢ tsupport G)) ×ˢ
      (tsupport G ×ˢ tsupport G))

theorem support_Kfun_subset : Function.support (Kfun h G s) ⊆ KK h G s := by
  intro τ hτ
  simp only [Function.mem_support, Kfun, mul_ne_zero_iff] at hτ
  obtain ⟨hh0, hI⟩ := hτ
  obtain ⟨c', hc'⟩ : ∃ c', (starRingEnd ℂ) (G fun j => c' - τ (Fin.castAdd (m + 1) (Fin.rev j))) *
      G (fun k => τ (Fin.natAdd (m + 1) k) - (c' + s)) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hI (integral_eq_zero_of_ae (Filter.Eventually.of_forall hcon))
  rw [mul_ne_zero_iff, map_ne_zero] at hc'
  refine ⟨(c', (fun j => c' - τ (Fin.castAdd (m + 1) (Fin.rev j)),
    fun k => τ (Fin.natAdd (m + 1) k) - (c' + s))),
    ⟨⟨(τ (Fin.castAdd (m + 1) 0), fun j => c' - τ (Fin.castAdd (m + 1) (Fin.rev j))),
      ⟨subset_tsupport _ hh0, subset_tsupport _ hc'.1⟩, ?_⟩,
      subset_tsupport _ hc'.1, subset_tsupport _ hc'.2⟩, ?_⟩
  · simp only [Fin.rev_last]; ring
  · funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [absT, Fin.append_left, Fin.rev_rev, sub_sub_cancel]
    · simp only [absT, Fin.append_right, sub_add_cancel]

variable (hhc : HasCompactSupport h) (hGc : HasCompactSupport G)

include hhc hGc in
theorem isCompact_KK : IsCompact (KK h G s) :=
  (((hhc.isCompact.prod hGc.isCompact).image (by fun_prop)).prod
    (hGc.isCompact.prod hGc.isCompact)).image (continuous_absT s)

theorem KK_subset_injective (hGg : tsupport G ⊆ Good m) (hs : 0 ≤ s) :
    KK h G s ⊆ {τ | Function.Injective τ} := by
  rintro _ ⟨q, ⟨-, hL, hR⟩, rfl⟩
  exact (absT_strictMono hs _ (hGg hL) (hGg hR)).injective

include hhc hGc in
theorem tsupport_Kfun_subset (hGg : tsupport G ⊆ Good m) (hs : 0 ≤ s) :
    tsupport (Kfun h G s) ⊆ {τ | Function.Injective τ} :=
  (closure_minimal (support_Kfun_subset h G s) (isCompact_KK h G s hhc hGc).isClosed).trans
    (KK_subset_injective h G s hGg hs)

/-- Cumulative sums as a homeomorphism. -/
def csH (n : ℕ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  ((cumsumL n).equivOfDetNeZero (by rw [det_cumsumL]; norm_num)).toContinuousLinearEquiv.toHomeomorph

theorem csH_apply {n : ℕ} (d : Fin n → ℝ) : csH n d = cumsumL n d := rfl

variable (S : Points (m + 1 + (m + 1)) → ℂ)
  (hS : ContinuousOn S (WilsonFamily.separated (m + 1 + (m + 1))))

include hS in
theorem continuousOn_S_eucPt :
    ContinuousOn (fun p : (Fin (m + 1 + (m + 1)) → ℝ) × Points (m + 1 + (m + 1)) =>
      S (eucPt p.1 p.2)) {p | Function.Injective p.1} :=
  hS.comp continuous_eucPt'.continuousOn fun p hp => eucPt_mem_separated hp p.2

variable (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hF : Continuous F)
  (hFc : HasCompactSupport F) (hGg : tsupport G ⊆ Good m) (hs : 0 ≤ s)

include hhc hGc hS hh hG hF hFc hGg hs in
/-- Integrability of the time-swap integrand. -/
theorem integrable_swap :
    Integrable (fun p : (Fin (m + 1 + (m + 1)) → ℝ) × Points (m + 1 + (m + 1)) =>
      Kfun h G s p.1 * S (eucPt p.1 p.2) * F p.2) (volume.prod volume) := by
  have hK : Continuous (Kfun h G s) := (contDiff_Kfun h G s hh hG hGc).continuous
  have hc : Continuous (fun p : (Fin (m + 1 + (m + 1)) → ℝ) × Points (m + 1 + (m + 1)) =>
      (Kfun h G s p.1 * F p.2) * S (eucPt p.1 p.2)) := by
    refine continuous_mul_of_tsupport ((isOpen_injective _).preimage continuous_fst)
      ((hK.comp continuous_fst).mul (hF.comp continuous_snd)) (continuousOn_S_eucPt S hS) ?_
    refine (tsupport_mul_subset_left).trans ?_
    intro p hp
    have : p.1 ∈ tsupport (Kfun h G s) := by
      have h1 : tsupport (fun p : (Fin (m + 1 + (m + 1)) → ℝ) × Points (m + 1 + (m + 1)) =>
          Kfun h G s p.1) ⊆ Prod.fst ⁻¹' tsupport (Kfun h G s) :=
        closure_minimal (fun q hq => subset_tsupport _ hq)
          ((isClosed_tsupport _).preimage continuous_fst)
      exact h1 hp
    exact tsupport_Kfun_subset h G s hhc hGc hGg hs this
  have hcs : HasCompactSupport (fun p : (Fin (m + 1 + (m + 1)) → ℝ) × Points (m + 1 + (m + 1)) =>
      (Kfun h G s p.1 * F p.2) * S (eucPt p.1 p.2)) := by
    refine HasCompactSupport.intro ((isCompact_KK h G s hhc hGc).prod hFc.isCompact) ?_
    intro p hp
    simp only [Set.mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · have : Kfun h G s p.1 = 0 := by
        by_contra hne; exact hp (support_Kfun_subset h G s hne)
      simp [this]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  refine (hc.integrable_of_hasCompactSupport hcs).congr ?_
  exact Filter.Eventually.of_forall fun p => by simp only; ring

/-- The density part of the four-variable integrand. -/
def dens4 (q : E m × Points (m + 1 + (m + 1))) : ℂ :=
  h q.1.1 * (starRingEnd ℂ) (G (cumsumL _ q.1.2.1)) * G (cumsumL _ q.1.2.2) * F q.2

include hh hG hF in
theorem continuous_dens4 : Continuous (dens4 h G F) := by
  have hh' : Continuous h := hh.continuous
  have hG' : Continuous G := hG.continuous
  have hcs' : Continuous (cumsumL (m + 1)) := (cumsumL (m + 1)).continuous_of_finiteDimensional
  have hconj : Continuous fun z : ℂ => (starRingEnd ℂ) z := continuous_conj
  unfold dens4
  fun_prop

theorem tsupport_dens4 : tsupport (dens4 h G F) ⊆ {q : E m × Points (m + 1 + (m + 1)) |
    cumsumL _ q.1.2.1 ∈ tsupport G ∧ cumsumL _ q.1.2.2 ∈ tsupport G} := by
  have hcs' : Continuous (cumsumL (m + 1)) := (cumsumL (m + 1)).continuous_of_finiteDimensional
  refine closure_minimal ?_ ?_
  · intro q hq
    simp only [Function.mem_support, dens4, mul_ne_zero_iff, map_ne_zero] at hq
    exact ⟨subset_tsupport _ hq.1.1.2, subset_tsupport _ hq.1.2⟩
  · exact ((isClosed_tsupport G).preimage (hcs'.comp (continuous_fst.comp (continuous_snd.comp
      continuous_fst)))).inter ((isClosed_tsupport G).preimage (hcs'.comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst))))

include hS in
theorem continuousOn_S4 : ContinuousOn
    (fun q : E m × Points (m + 1 + (m + 1)) => S (eucPt (cfg s q.1) q.2))
    {q | Function.Injective (cfg s q.1)} := by
  have h1 : Continuous fun q : E m × Points (m + 1 + (m + 1)) => cfg s q.1 :=
    (continuous_cfg (m := m) s).comp continuous_fst
  have hE : Continuous fun q : E m × Points (m + 1 + (m + 1)) => eucPt (cfg s q.1) q.2 := by
    simp only [eucPt_eq]
    exact continuous_snd.add ((continuous_tv _).comp (h1.sub ((continuous_timesOf _).comp
      continuous_snd)))
  exact hS.comp hE.continuousOn (fun q hq => eucPt_mem_separated hq q.2)

include hS hh hG hF hGg hs in
theorem continuous_four : Continuous fun q : E m × Points (m + 1 + (m + 1)) =>
    dens4 h G F q * S (eucPt (cfg s q.1) q.2) := by
  have h1 : Continuous fun q : E m × Points (m + 1 + (m + 1)) => cfg s q.1 :=
    (continuous_cfg (m := m) s).comp continuous_fst
  refine continuous_mul_of_tsupport ((isOpen_injective _).preimage h1)
    (continuous_dens4 h G F hh hG hF) (continuousOn_S4 s S hS)
    ((tsupport_dens4 h G F).trans fun q hq => ?_)
  show Function.Injective (cfg s q.1)
  rw [cfg_eq_absT]
  exact (absT_strictMono hs _ (hGg hq.1) (hGg hq.2)).injective

include hhc hGc hFc in
theorem hasCompactSupport_four : HasCompactSupport fun q : E m × Points (m + 1 + (m + 1)) =>
    dens4 h G F q * S (eucPt (cfg s q.1) q.2) := by
  have hGcs : HasCompactSupport (G ∘ csH (m + 1)) := hGc.comp_homeomorph (csH (m + 1))
  refine HasCompactSupport.intro ((hhc.isCompact.prod (hGcs.isCompact.prod hGcs.isCompact)).prod
    hFc.isCompact) ?_
  intro q hq
  simp only [Set.mem_prod, not_and_or] at hq
  have : dens4 h G F q = 0 := by
    simp only [dens4]
    rcases hq with ((hq | hq | hq) | hq)
    · simp [image_eq_zero_of_notMem_tsupport hq]
    · have : (G ∘ csH (m + 1)) q.1.2.1 = 0 := image_eq_zero_of_notMem_tsupport hq
      simp only [Function.comp_apply, csH_apply] at this; simp [this]
    · have : (G ∘ csH (m + 1)) q.1.2.2 = 0 := image_eq_zero_of_notMem_tsupport hq
      simp only [Function.comp_apply, csH_apply] at this; simp [this]
    · simp [image_eq_zero_of_notMem_tsupport hq]
  simp [this]

include hhc hGc hS hh hG hF hFc hGg hs in
/-- Integrability of the four-variable integrand. -/
theorem integrable_four :
    Integrable (fun q : E m × Points (m + 1 + (m + 1)) =>
      h q.1.1 * (starRingEnd ℂ) (G (cumsumL _ q.1.2.1)) * G (cumsumL _ q.1.2.2) *
        (S (eucPt (cfg s q.1) q.2) * F q.2)) (volume.prod volume) := by
  refine ((continuous_four h G F s S hS hh hG hF hGg hs).integrable_of_hasCompactSupport
    (hasCompactSupport_four h G F s hhc hGc S hFc)).congr ?_
  rw [Measure.volume_eq_prod]
  exact Filter.Eventually.of_forall fun q => by simp only [dens4]; ring

include hhc hGc hS hh hG hF hFc hGg hs in
/-- **Generic identity.** For any `S` continuous on separated configurations,
`∫_E h(c) ḡ(cs a) g(cs b) ∫_y S(eucPt(cfg) y) F(y) = ∫_x t_s(x) S(x)`. -/
theorem integral_generic :
    ∫ p : E m, h p.1 * (starRingEnd ℂ) (G (cumsumL _ p.2.1)) * G (cumsumL _ p.2.2) *
      (∫ y, S (eucPt (cfg s p) y) * F y) = ∫ x, tsFun h G F s x * S x := by
  have h4 := integrable_four h G F s hhc hGc S hS hh hG hF hFc hGg hs
  have hint : Integrable (fun p : E m => h p.1 * (starRingEnd ℂ) (G (cumsumL _ p.2.1)) *
      G (cumsumL _ p.2.2) * (∫ y, S (eucPt (cfg s p) y) * F y)) := by
    have := h4.integral_prod_left
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only
    rw [integral_const_mul]
  rw [integral_cfg h G (fun τ => ∫ y, S (eucPt τ y) * F y) s hint]
  have e : ∀ τ, Kfun h G s τ * ∫ y, S (eucPt τ y) * F y =
      ∫ y, Kfun h G s τ * S (eucPt τ y) * F y := fun τ => by
    rw [← integral_const_mul]; congr 1; funext y; ring
  simp_rw [e]
  rw [integral_time_swap _ _ _ (integrable_swap h G F s hhc hGc S hS hh hG hF hFc hGg hs)]
  rfl

end Generic

end R4C




/-! ## P4. Hilbert side: the separation-smoothed vector and its heat form -/

namespace R4H

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR3 ScratchR4 ScratchR4E R4C

theorem continuous_smul_of_tsupport {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : X → ℂ} {g : X → E} {U : Set X}
    (hU : IsOpen U) (hf : Continuous f) (hg : ContinuousOn g U) (hsupp : tsupport f ⊆ U) :
    Continuous fun x => f x • g x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact hf.continuousAt.smul (hg.continuousAt (hU.mem_nhds hx))
  · have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsupp h)
    have h1 : (fun x => f x • g x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h0] with y hy
      simp [hy]
    exact (continuousAt_const.congr h1.symm)

/-- Positive increments from good cumulative sums. -/
theorem pos_of_cs_good {m : ℕ} {a : Fin (m + 1) → ℝ} (h : cumsumL _ a ∈ Good m) :
    ∀ j, 0 < a j := by
  have hsucc : ∀ i : Fin m, cumsumL _ a i.succ = cumsumL _ a i.castSucc + a i.succ := by
    intro i
    have e : a i.succ = ∑ k, if k = i.succ then a k else 0 := by simp
    rw [cumsumL_apply, cumsumL_apply, e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = i.succ
    · subst hk; simp [not_le.2 (Fin.castSucc_lt_succ (i := i))]
    · have : k ≤ i.succ ↔ k ≤ i.castSucc := by
        rw [Fin.le_castSucc_iff]; exact ⟨fun h1 => lt_of_le_of_ne h1 hk, le_of_lt⟩
      simp [this, hk]
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · have := h.2
    rw [cumsumL_apply] at this
    simpa [Fin.le_zero_iff] using this
  · have h1 := h.1 (Fin.castSucc_lt_succ (i := i))
    rw [hsucc] at h1
    linarith

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)

/-- The sharp vector indexed by `Fin (m + 1)`. -/
def vA (A : WightmanTheory H T.labels) (u : List (T.labels.carrier × TestFunction)) (m : ℕ)
    (a : Fin (m + 1) → ℝ) : H.carrier :=
  osSharp A u (List.ofFn a)

include S hl in
theorem continuousOn_vA : ContinuousOn (vA A u m) {a | ∀ j, 0 < a j} := by
  intro a0 ha0
  refine ContinuousAt.continuousWithinAt ?_
  have e : vA A u m = osA A u ∘ fun a : Fin (m + 1) → ℝ => fun j : Fin u.length => a (Fin.cast hl j) := by
    funext a
    simp only [vA, osA, Function.comp_apply]
    congr 1
    rw [List.ofFn_congr hl]
    simp
  rw [e]
  have hc : Continuous fun a : Fin (m + 1) → ℝ => fun j : Fin u.length => a (Fin.cast hl j) :=
    continuous_pi fun j => continuous_apply _
  exact (tendsto_osA S u _ fun j => ha0 _).comp (hc.tendsto a0)

variable (G : (Fin (m + 1) → ℝ) → ℂ)

theorem tsupport_Gcs_subset (hGg : tsupport G ⊆ Good m) :
    tsupport (fun a : Fin (m + 1) → ℝ => G (cumsumL _ a)) ⊆ {a | ∀ j, 0 < a j} := by
  have hcs : Continuous (cumsumL (m + 1)) := (cumsumL (m + 1)).continuous_of_finiteDimensional
  have hZ : tsupport (fun a : Fin (m + 1) → ℝ => G (cumsumL _ a)) ⊆
      (cumsumL (m + 1)) ⁻¹' tsupport G :=
    closure_minimal (fun a ha => subset_tsupport G ha) ((isClosed_tsupport G).preimage hcs)
  exact hZ.trans fun a ha => pos_of_cs_good (hGg ha)

theorem isOpen_pos : IsOpen {a : Fin (m + 1) → ℝ | ∀ j, 0 < a j} := by
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)

theorem hasCompactSupport_Gcs (hGc : HasCompactSupport G) :
    HasCompactSupport (fun a : Fin (m + 1) → ℝ => G (cumsumL _ a)) :=
  hGc.comp_homeomorph (csH (m + 1))

include S hl in
theorem integrable_Psi (hG : Continuous G) (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) :
    Integrable fun a : Fin (m + 1) → ℝ => G (cumsumL _ a) • vA A u m a := by
  have hcs : Continuous (cumsumL (m + 1)) := (cumsumL (m + 1)).continuous_of_finiteDimensional
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact continuous_smul_of_tsupport isOpen_pos (hG.comp hcs) (continuousOn_vA S u hl)
      (tsupport_Gcs_subset G hGg)
  · exact (hasCompactSupport_Gcs G hGc).smul_right

/-- The separation-smoothed sharp vector `Ψ_G = ∫ G(cs a) • osSharp(u, a) da`. -/
def Psi (A : WightmanTheory H T.labels) (u : List (T.labels.carrier × TestFunction)) (m : ℕ)
    (G : (Fin (m + 1) → ℝ) → ℂ) : H.carrier :=
  ∫ a : Fin (m + 1) → ℝ, G (cumsumL _ a) • vA A u m a

/-- The Gram kernel of the heat form. -/
def Yk (A : WightmanTheory H T.labels) (u : List (T.labels.carrier × TestFunction)) (m : ℕ)
    (G : (Fin (m + 1) → ℝ) → ℂ) (s : ℝ) (q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) : ℂ :=
  (starRingEnd ℂ) (G (cumsumL _ q.1)) * G (cumsumL _ q.2) *
    inner ℂ (vA A u m q.1) (heatOp A s (vA A u m q.2))

include S hl in
theorem integrable_Yk (hG : Continuous G) (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m)
    {s : ℝ} (hs : 0 < s) : Integrable (Yk A u m G s) := by
  have hcs : Continuous (cumsumL (m + 1)) := (cumsumL (m + 1)).continuous_of_finiteDimensional
  set U : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
    {a | ∀ j, 0 < a j} ×ˢ {a | ∀ j, 0 < a j}
  have hU : IsOpen U := isOpen_pos.prod isOpen_pos
  have hv := continuousOn_vA S u hl
  have hheat : Continuous (heatOp A s) := (heatCLM A hs).continuous
  have hin : ContinuousOn (fun q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
      inner ℂ (vA A u m q.1) (heatOp A s (vA A u m q.2))) U := by
    refine ContinuousOn.inner (hv.comp continuous_fst.continuousOn fun q hq => hq.1)
      (hheat.comp_continuousOn (hv.comp continuous_snd.continuousOn fun q hq => hq.2))
  have hconj : Continuous fun z : ℂ => (starRingEnd ℂ) z := continuous_conj
  have hf : Continuous fun q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
      (starRingEnd ℂ) (G (cumsumL _ q.1)) * G (cumsumL _ q.2) :=
    (hconj.comp (hG.comp (hcs.comp continuous_fst))).mul (hG.comp (hcs.comp continuous_snd))
  have hsupp : tsupport (fun q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
      (starRingEnd ℂ) (G (cumsumL _ q.1)) * G (cumsumL _ q.2)) ⊆ U := by
    have hZ : tsupport (fun q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
        (starRingEnd ℂ) (G (cumsumL _ q.1)) * G (cumsumL _ q.2)) ⊆
        {q | q.1 ∈ tsupport (fun a : Fin (m + 1) → ℝ => G (cumsumL _ a)) ∧
          q.2 ∈ tsupport (fun a : Fin (m + 1) → ℝ => G (cumsumL _ a))} := by
      refine closure_minimal (fun q hq => ?_) (((isClosed_tsupport _).preimage continuous_fst).inter
        ((isClosed_tsupport _).preimage continuous_snd))
      simp only [Function.mem_support, mul_ne_zero_iff, map_ne_zero] at hq
      exact ⟨subset_tsupport _ hq.1, subset_tsupport _ hq.2⟩
    exact hZ.trans fun q hq => ⟨tsupport_Gcs_subset G hGg hq.1, tsupport_Gcs_subset G hGg hq.2⟩
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact continuous_mul_of_tsupport hU hf hin hsupp
  · refine HasCompactSupport.intro ((hasCompactSupport_Gcs G hGc).isCompact.prod
      (hasCompactSupport_Gcs G hGc).isCompact) fun q hq => ?_
    simp only [Set.mem_prod, not_and_or] at hq
    rcases hq with hq | hq
    · simp [Yk, image_eq_zero_of_notMem_tsupport hq]
    · simp [Yk, image_eq_zero_of_notMem_tsupport hq]

include S hl in
/-- **Heat form of `Ψ_G` as a Gram integral.** -/
theorem inner_Psi_heat (hG : Continuous G) (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m)
    {s : ℝ} (hs : 0 < s) :
    inner ℂ (Psi A u m G) (heatOp A s (Psi A u m G)) = ∫ q, Yk A u m G s q := by
  have hI := integrable_Psi S u hl G hG hGc hGg
  have hY := integrable_Yk S u hl G hG hGc hGg hs
  have h1 : heatOp A s (Psi A u m G) =
      ∫ b : Fin (m + 1) → ℝ, G (cumsumL _ b) • heatOp A s (vA A u m b) := by
    rw [Psi, ← heatCLM_apply hs, ← (heatCLM A hs).integral_comp_comm hI]
    simp only [map_smul, heatCLM_apply]
  have hI2 : Integrable fun b : Fin (m + 1) → ℝ => G (cumsumL _ b) • heatOp A s (vA A u m b) := by
    have := (heatCLM A hs).integrable_comp hI
    simpa [Function.comp_def, map_smul, heatCLM_apply] using this
  rw [h1, ← integral_inner hI2]
  have h2 : ∀ b : Fin (m + 1) → ℝ, inner ℂ (Psi A u m G) (G (cumsumL _ b) • heatOp A s (vA A u m b)) =
      ∫ a : Fin (m + 1) → ℝ, Yk A u m G s (a, b) := by
    intro b
    rw [inner_smul_right, ← inner_conj_symm, Psi, ← integral_inner hI, ← integral_conj,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [Yk, inner_smul_right, map_mul, inner_conj_symm]
    ring
  simp_rw [h2]
  rw [Measure.volume_eq_prod] at hY ⊢
  exact (integral_prod_symm _ hY).symm

end R4H




namespace R4H

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR3 ScratchR4 ScratchR4E R4C

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)

theorem hN (hl : u.length = m + 1) : (jWord u u (A := A)).length = m + 1 + (m + 1) := by
  rw [length_jWord, hl]

/-- Tags transported to `Fin (m + 1 + (m + 1))`. -/
def tgc (A : WightmanTheory H T.labels) (tg : Fin (jWord u u (A := A)).length → T.Tag) : Fin (m + 1 + (m + 1)) → T.Tag :=
  fun j => tg (Fin.cast (hN u hl).symm j)

/-- The joint tensor test transported to `Points (m + 1 + (m + 1))`. -/
def Fc (A : WightmanTheory H T.labels) : Points (m + 1 + (m + 1)) → ℂ :=
  tensorTest (fun j => wTests (jWord u u (A := A)) (Fin.cast (hN u hl).symm j))

/-- The Euclidean kernel `Q_χ(τ) = ∫ S_χ(eucPt τ z) F(z) dz`. -/
def Qχ (A : WightmanTheory H T.labels) (χ : T.Character)
    (tg : Fin (jWord u u (A := A)).length → T.Tag) (τ : Fin (m + 1 + (m + 1)) → ℝ) : ℂ :=
  ∫ z, T.correlation (some χ) (tgc u hl A tg) (eucPt τ z) * Fc u hl A z

include S in
/-- **Gram entry = translated Euclidean kernel at the change-of-variables configuration.** -/
theorem inner_vA_heat_eq_Q (hTL : Reconstruction.TableLaws T)
    (tg : Fin (jWord u u (A := A)).length → T.Tag)
    (htg : wLabels (jWord u u (A := A)) = fun k => T.toLabel (tg k).1 (tg k).2)
    {a b : Fin (m + 1) → ℝ} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) {s c : ℝ} (hs : 0 < s)
    (hc : 0 < c) :
    inner ℂ (vA A u m a) (heatOp A s (vA A u m b)) = Qχ u hl A χ tg (cfg s (c, (a, b))) := by
  have hla : (List.ofFn a).length = u.length := by simp [hl]
  have hlb : (List.ofFn b).length = u.length := by simp [hl]
  have hpa : ∀ x ∈ List.ofFn a, 0 < x := fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; exact ha j
  have hpb : ∀ x ∈ List.ofFn b, 0 < x := fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; exact hb j
  rw [vA, vA, inner_osSharp_heat_correlation S u u (List.ofFn a) (List.ofFn b) hla hlb hpa hpb hs
    tg htg, ← corr_translate S hTL u (List.ofFn a) (List.ofFn b) hla hlb hpa hpb hs hc tg htg,
    integral_corr_cast (hN u hl)]
  unfold Qχ Fc tgc
  congr 1
  funext z
  congr 2
  congr 1
  funext j
  have e : osTimes (jWord u u (A := A)).length u.length (List.ofFn a) (List.ofFn b) s
      (Fin.cast (hN u hl).symm j) =
      osTimes (m + 1 + (m + 1)) (m + 1) (List.ofFn a) (List.ofFn b) s j := by
    simp only [osTimes]
    rw [gapOff_cast (hN u hl).symm, hl]
  rw [e, osTimes_eq_cfg]

variable (G : (Fin (m + 1) → ℝ) → ℂ) (h : ℝ → ℂ)

include S hl in
/-- **Per phase: the Gram integral is the `E`-integral of the Euclidean kernel.** -/
theorem integral_Yk_eq_E (hTL : Reconstruction.TableLaws T)
    (tg : Fin (jWord u u (A := A)).length → T.Tag)
    (htg : wLabels (jWord u u (A := A)) = fun k => T.toLabel (tg k).1 (tg k).2)
    (hGg : tsupport G ⊆ Good m) (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1)
    {s : ℝ} (hs : 0 < s) :
    ∫ q, Yk A u m G s q = ∫ p : E m, h p.1 * (starRingEnd ℂ) (G (cumsumL _ p.2.1)) *
      G (cumsumL _ p.2.2) * Qχ u hl A χ tg (cfg s p) := by
  have e : ∀ p : E m, h p.1 * (starRingEnd ℂ) (G (cumsumL _ p.2.1)) * G (cumsumL _ p.2.2) *
      Qχ u hl A χ tg (cfg s p) = h p.1 * Yk A u m G s p.2 := by
    rintro ⟨c, a, b⟩
    simp only [Yk]
    by_cases hc : h c = 0
    · simp [hc]
    by_cases hGa : G (cumsumL _ a) = 0
    · simp [hGa]
    by_cases hGb : G (cumsumL _ b) = 0
    · simp [hGb]
    have hc0 : 0 < c := hhpos (subset_tsupport _ hc)
    have ha : ∀ j, 0 < a j := pos_of_cs_good (hGg (subset_tsupport _ hGa))
    have hb : ∀ j, 0 < b j := pos_of_cs_good (hGg (subset_tsupport _ hGb))
    rw [inner_vA_heat_eq_Q S u hl hTL tg htg ha hb hs hc0]
    ring
  simp_rw [e]
  have hp := integral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)))) h (Yk A u m G s)
  rw [← Measure.volume_eq_prod] at hp
  rw [hp, h1, one_mul]

end R4H



namespace R4H

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR3 ScratchR4 ScratchR4E R4C

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)
  (G : (Fin (m + 1) → ℝ) → ℂ) (h : ℝ → ℂ)

include S hl in
/-- **Heat form of `Ψ_G` = pairing of the separated test `t_s` with the phase correlation.** -/
theorem heat_eq_ts (hR : T.Reconstructed) (hTL : Reconstruction.TableLaws T)
    (tg : Fin (jWord u u (A := A)).length → T.Tag)
    (htg : wLabels (jWord u u (A := A)) = fun k => T.toLabel (tg k).1 (tg k).2)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h) (hhpos : tsupport h ⊆ Ioi 0)
    (h1 : ∫ c, h c = 1) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (hFc : HasCompactSupport (Fc u hl A)) {s : ℝ} (hs : 0 < s) :
    inner ℂ (Psi A u m G) (heatOp A s (Psi A u m G)) =
      ∫ x, tsFun h G (Fc u hl A) s x * T.correlation (some χ) (tgc u hl A tg) x := by
  rw [inner_Psi_heat S u hl G hG.continuous hGc hGg hs,
    integral_Yk_eq_E S u hl G h hTL tg htg hGg hhpos h1 hs]
  exact integral_generic h G (Fc u hl A) s hhc hGc _ (hR.smooth _ _).continuousOn hh hG
    (continuous_tensorTest _) hFc hGg hs.le

end R4H



namespace R4V

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR3 ScratchR4 ScratchR4E R4C R4H

/-! ## P5a. Hilbert side of the vacuum overlap -/

section Hilb

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)

include S in
/-- `⟨Ω, e^{-sH} φ⟩ = ⟨Ω, φ⟩`. -/
theorem inner_vac_heat {s : ℝ} (hs : 0 < s) (φ : H.carrier) :
    inner ℂ A.fields.vacuum.1 (heatOp A s φ) = inner ℂ A.fields.vacuum.1 φ := by
  rw [heatOp, ← integral_inner (integrable_heatIntegrand hs φ)]
  have e : ∀ w, inner ℂ A.fields.vacuum.1 (heatIntegrand A s φ w) =
      (cauchyK s w : ℂ) * inner ℂ A.fields.vacuum.1 φ := by
    intro w
    rw [heatIntegrand, inner_smul_right]
    congr 1
    conv_lhs => rw [← translate_vacuum A S.axioms.w2 (timeVec (2 * π * w))]
    exact inner_translate A _ _ _
  simp_rw [e]
  rw [integral_mul_const, integral_complex_ofReal, integral_cauchyK hs, ofReal_one, one_mul]

theorem osTimes_vac (b : Fin (m + 1) → ℝ) (s : ℝ) (j : Fin (m + 1)) :
    osTimes (m + 1) 0 [] (List.ofFn b) s j = s + cumsumL _ b j := by
  simp only [osTimes, im_gapOff_imagL, osCuts, List.map_append, List.sum_append]
  simp only [leftCuts, List.map_nil, List.sum_nil, zero_add, List.map_cons, List.sum_cons]
  simp only [Prod.mk.eta, List.map_id']
  rw [sum_cutsFrom j (m + 1) b 0]
  simp only [rightInd, zero_add, Nat.zero_le, if_true, mul_one, cumsumL_apply, Fin.le_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem hN1 (hl : u.length = m + 1) : (jWord [] u (A := A)).length = m + 1 := by
  rw [length_jWord, hl]; simp

def tgc1 (A : WightmanTheory H T.labels) (tg : Fin (jWord [] u (A := A)).length → T.Tag) :
    Fin (m + 1) → T.Tag :=
  fun j => tg (Fin.cast (hN1 u hl).symm j)

def Fc1 (A : WightmanTheory H T.labels) : Points (m + 1) → ℂ :=
  tensorTest (fun j => wTests (jWord [] u (A := A)) (Fin.cast (hN1 u hl).symm j))

def Q1 (A : WightmanTheory H T.labels) (χ : T.Character)
    (tg : Fin (jWord [] u (A := A)).length → T.Tag) (σ : Fin (m + 1) → ℝ) : ℂ :=
  ∫ z, T.correlation (some χ) (tgc1 u hl A tg) (eucPt σ z) * Fc1 u hl A z

include S in
theorem inner_vac_vA (tg : Fin (jWord [] u (A := A)).length → T.Tag)
    (htg : wLabels (jWord [] u (A := A)) = fun k => T.toLabel (tg k).1 (tg k).2)
    {b : Fin (m + 1) → ℝ} (hb : ∀ j, 0 < b j) :
    inner ℂ A.fields.vacuum.1 (vA A u m b) = Q1 u hl A χ tg (fun j => 1 + cumsumL _ b j) := by
  have hlb : (List.ofFn b).length = u.length := by simp [hl]
  have hpb : ∀ x ∈ List.ofFn b, 0 < x := fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; exact hb j
  rw [← inner_vac_heat S one_pos, vA, ← osSharp_nil (A := A),
    inner_osSharp_heat_correlation S [] u [] (List.ofFn b) rfl hlb (by simp) hpb one_pos tg htg,
    integral_corr_cast (hN1 u hl)]
  unfold Q1 Fc1 tgc1
  congr 1
  funext z
  congr 2
  congr 1
  funext j
  have e : osTimes (jWord [] u (A := A)).length ([] : List (T.labels.carrier × TestFunction)).length
      [] (List.ofFn b) 1 (Fin.cast (hN1 u hl).symm j) =
      osTimes (m + 1) 0 [] (List.ofFn b) 1 j := by
    simp only [osTimes, List.length_nil]
    rw [gapOff_cast (hN1 u hl).symm]
  rw [e, osTimes_vac]

variable (G : (Fin (m + 1) → ℝ) → ℂ)

include S hl in
theorem inner_vac_Psi (hG : Continuous G) (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m)
    (tg : Fin (jWord [] u (A := A)).length → T.Tag)
    (htg : wLabels (jWord [] u (A := A)) = fun k => T.toLabel (tg k).1 (tg k).2) :
    inner ℂ A.fields.vacuum.1 (Psi A u m G) =
      ∫ b, G (cumsumL _ b) * Q1 u hl A χ tg (fun j => 1 + cumsumL _ b j) := by
  rw [Psi, ← integral_inner (integrable_Psi S u hl G hG hGc hGg)]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  simp only [inner_smul_right]
  by_cases hb : G (cumsumL _ b) = 0
  · simp [hb]
  rw [inner_vac_vA S u hl tg htg (pos_of_cs_good (hGg (subset_tsupport _ hb)))]

end Hilb

end R4V



namespace R4V

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR3 ScratchR4 ScratchR4E R4C R4H

/-! ## P5b. The one-sided separated test `t_m` -/

section Test

variable {m : ℕ}

/-- Time marginal on `Points n`. -/
def margN {n : ℕ} (F : Points n → ℂ) (x : Points n) : ℂ := ∫ r, F (x - tv r)

/-- `G` shifted by the unit time. -/
def K1 (G : (Fin (m + 1) → ℝ) → ℂ) (σ : Fin (m + 1) → ℝ) : ℂ := G (fun j => σ j - 1)

/-- The one-sided separated test, as a function. -/
def tmFun (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1) → ℂ) (x : Points (m + 1)) : ℂ :=
  K1 G (timesOf x) * margN F x

variable (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1) → ℂ)

theorem integral_cs_shift (Q : (Fin (m + 1) → ℝ) → ℂ) :
    ∫ b, G (cumsumL _ b) * Q (fun j => 1 + cumsumL _ b j) = ∫ σ, K1 G σ * Q σ := by
  have h1 := (mp_csE (m + 1)).integral_comp' (fun σ => G σ * Q (fun j => 1 + σ j))
  simp only [csE_apply] at h1
  rw [h1]
  have h2 := integral_add_left_eq_self (μ := (volume : Measure (Fin (m + 1) → ℝ)))
    (fun σ => K1 G σ * Q σ) (fun _ => (1 : ℝ))
  rw [← h2]
  congr 1
  funext σ
  simp only [K1, Pi.add_apply, add_sub_cancel_left]
  rfl

theorem continuous_K1 (hG : Continuous G) : Continuous (K1 G) :=
  hG.comp (continuous_pi fun j => (continuous_apply j).sub continuous_const)

theorem tsupport_K1_subset : tsupport (K1 G) ⊆ (fun σ : Fin (m + 1) → ℝ => fun j => σ j - 1) ⁻¹' tsupport G :=
  closure_minimal (fun σ hσ => subset_tsupport _ hσ)
    ((isClosed_tsupport _).preimage (continuous_pi fun j => (continuous_apply j).sub continuous_const))

theorem hasCompactSupport_K1 (hGc : HasCompactSupport G) : HasCompactSupport (K1 G) := by
  refine HasCompactSupport.intro ((hGc.isCompact.image
    (continuous_pi fun j => (continuous_apply j).add continuous_const :
      Continuous fun σ : Fin (m + 1) → ℝ => fun j => σ j + 1))) ?_
  intro σ hσ
  by_contra hne
  exact hσ ⟨fun j => σ j - 1, subset_tsupport _ hne, by funext j; simp⟩

theorem injective_of_tsupport_K1 (hGg : tsupport G ⊆ Good m) {σ : Fin (m + 1) → ℝ}
    (hσ : σ ∈ tsupport (K1 G)) : Function.Injective σ := by
  have h := (hGg (tsupport_K1_subset G hσ)).1
  refine StrictMono.injective fun i j hij => ?_
  have := h hij
  simp only at this
  linarith

theorem integrable_swap1 (Sx : Points (m + 1) → ℂ)
    (hS : ContinuousOn Sx (WilsonFamily.separated (m + 1))) (hG : Continuous G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) (hF : Continuous F)
    (hFc : HasCompactSupport F) :
    Integrable (fun p : (Fin (m + 1) → ℝ) × Points (m + 1) =>
      K1 G p.1 * Sx (eucPt p.1 p.2) * F p.2) (volume.prod volume) := by
  have hK := continuous_K1 G hG
  have hSE : ContinuousOn (fun p : (Fin (m + 1) → ℝ) × Points (m + 1) => Sx (eucPt p.1 p.2))
      {p | Function.Injective p.1} :=
    hS.comp continuous_eucPt'.continuousOn fun p hp => eucPt_mem_separated hp p.2
  have hc : Continuous (fun p : (Fin (m + 1) → ℝ) × Points (m + 1) =>
      (K1 G p.1 * F p.2) * Sx (eucPt p.1 p.2)) := by
    refine continuous_mul_of_tsupport ((isOpen_injective _).preimage continuous_fst)
      ((hK.comp continuous_fst).mul (hF.comp continuous_snd)) hSE ?_
    refine (tsupport_mul_subset_left).trans ?_
    intro p hp
    have h1 : tsupport (fun p : (Fin (m + 1) → ℝ) × Points (m + 1) => K1 G p.1) ⊆
        Prod.fst ⁻¹' tsupport (K1 G) :=
      closure_minimal (fun q hq => subset_tsupport _ hq)
        ((isClosed_tsupport _).preimage continuous_fst)
    exact injective_of_tsupport_K1 G hGg (h1 hp)
  have hcs : HasCompactSupport (fun p : (Fin (m + 1) → ℝ) × Points (m + 1) =>
      (K1 G p.1 * F p.2) * Sx (eucPt p.1 p.2)) := by
    refine HasCompactSupport.intro ((hasCompactSupport_K1 G hGc).isCompact.prod hFc.isCompact) ?_
    intro p hp
    simp only [Set.mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · simp [image_eq_zero_of_notMem_tsupport hp]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  refine (hc.integrable_of_hasCompactSupport hcs).congr ?_
  exact Filter.Eventually.of_forall fun p => by simp only; ring

/-- **Generic one-sided identity.** -/
theorem integral_vac_generic (Sx : Points (m + 1) → ℂ)
    (hS : ContinuousOn Sx (WilsonFamily.separated (m + 1))) (hG : Continuous G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) (hF : Continuous F)
    (hFc : HasCompactSupport F) :
    ∫ b, G (cumsumL _ b) * (∫ z, Sx (eucPt (fun j => 1 + cumsumL _ b j) z) * F z) =
      ∫ x, tmFun G F x * Sx x := by
  rw [integral_cs_shift G (fun σ => ∫ z, Sx (eucPt σ z) * F z)]
  have e : ∀ σ, K1 G σ * ∫ z, Sx (eucPt σ z) * F z = ∫ z, K1 G σ * Sx (eucPt σ z) * F z :=
    fun σ => by rw [← integral_const_mul]; congr 1; funext z; ring
  simp_rw [e]
  rw [integral_time_swap _ _ _ (integrable_swap1 G F Sx hS hG hGc hGg hF hFc)]
  rfl

theorem contDiff_margN {n : ℕ} (F : Points n → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) : ContDiff ℝ (⊤ : ℕ∞) (margN F) := by
  unfold margN
  refine contDiff_integral_param _ ?_ ?_
  · exact hF.comp (contDiff_fst.sub ((contDiff_tv _).comp contDiff_snd))
  · intro x0
    refine ⟨Metric.ball x0 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos,
      (fun q : Points n × Points n => timesOf q.1 - timesOf q.2) ''
        (Metric.closedBall x0 1 ×ˢ tsupport F),
      ((isCompact_closedBall x0 1).prod hFc.isCompact).image
        (((continuous_timesOf _).comp continuous_fst).sub ((continuous_timesOf _).comp continuous_snd)),
      ?_⟩
    intro x hx r hr
    by_contra hne
    refine hr ⟨(x, x - tv r), ⟨Metric.ball_subset_closedBall hx, subset_tsupport _ hne⟩, ?_⟩
    simp only [timesOf_sub]; abel

theorem contDiff_tmFun (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) : ContDiff ℝ (⊤ : ℕ∞) (tmFun G F) := by
  have hK : ContDiff ℝ (⊤ : ℕ∞) (K1 G) :=
    hG.comp (contDiff_pi.2 fun j => (contDiff_apply ℝ ℝ j).sub contDiff_const)
  exact (hK.comp (contDiff_timesOf _)).mul (contDiff_margN F hF hFc)

theorem support_tmFun_subset : Function.support (tmFun G F) ⊆
    (fun q : (Fin (m + 1) → ℝ) × Points (m + 1) => eucPt q.1 q.2) '' (tsupport (K1 G) ×ˢ tsupport F) := by
  intro x hx
  simp only [Function.mem_support, tmFun, margN, mul_ne_zero_iff] at hx
  obtain ⟨hK, hM⟩ := hx
  obtain ⟨r, hr⟩ : ∃ r, F (x - tv r) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hM (integral_eq_zero_of_ae (Filter.Eventually.of_forall hcon))
  exact ⟨(timesOf x, x - tv r), ⟨subset_tsupport _ hK, subset_tsupport _ hr⟩, eucPt_timesOf_sub x r⟩

theorem isCompact_tmK (hGc : HasCompactSupport G) (hFc : HasCompactSupport F) :
    IsCompact ((fun q : (Fin (m + 1) → ℝ) × Points (m + 1) => eucPt q.1 q.2) ''
      (tsupport (K1 G) ×ˢ tsupport F)) :=
  ((hasCompactSupport_K1 G hGc).isCompact.prod hFc.isCompact).image continuous_eucPt'

theorem hasCompactSupport_tmFun (hGc : HasCompactSupport G) (hFc : HasCompactSupport F) :
    HasCompactSupport (tmFun G F) :=
  HasCompactSupport.intro (isCompact_tmK G F hGc hFc) fun x hx => by
    by_contra hne; exact hx (support_tmFun_subset G F hne)

theorem tsupport_tmFun_subset (hGc : HasCompactSupport G) (hFc : HasCompactSupport F)
    (hGg : tsupport G ⊆ Good m) :
    tsupport (tmFun G F) ⊆ (WilsonFamily.separated (m + 1) : Set (Points (m + 1))) := by
  refine (closure_minimal (support_tmFun_subset G F) (isCompact_tmK G F hGc hFc).isClosed).trans ?_
  rintro _ ⟨q, ⟨hK, -⟩, rfl⟩
  exact eucPt_mem_separated (injective_of_tsupport_K1 G hGg hK) _

/-- **The one-sided separated test** `t_m`. -/
def tmTest (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) : SeparatedTest (m + 1) where
  toFun := tmFun G F
  contDiff' := contDiff_tmFun G F hG hF hFc
  hasCompactSupport' := hasCompactSupport_tmFun G F hGc hFc
  tsupport_subset' := tsupport_tmFun_subset G F hGc hFc hGg

end Test

section VacTs

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)
  (G : (Fin (m + 1) → ℝ) → ℂ)

include S hl in
/-- **P5. Vacuum overlap = pairing of `t_m` with the phase correlation.** -/
theorem vac_eq_tm (hR : T.Reconstructed) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (tg : Fin (jWord [] u (A := A)).length → T.Tag)
    (htg : wLabels (jWord [] u (A := A)) = fun k => T.toLabel (tg k).1 (tg k).2)
    (hFc : HasCompactSupport (Fc1 u hl A)) :
    inner ℂ A.fields.vacuum.1 (Psi A u m G) =
      ∫ x, tmFun G (Fc1 u hl A) x * T.correlation (some χ) (tgc1 u hl A tg) x := by
  rw [inner_vac_Psi S u hl G hG.continuous hGc hGg tg htg]
  exact integral_vac_generic G (Fc1 u hl A) _ (hR.smooth _ _).continuousOn hG.continuous hGc hGg
    (continuous_tensorTest _) hFc

end VacTs

end R4V



/-! Scratch (NOT part of the package). Pre-2.8 round 2: R1 (pointwise positivity) core and
R5 (variance identity). -/

set_option autoImplicit false

noncomputable section

namespace ScratchR1

open Complex MeasureTheory Filter Topology Set YangMills
open scoped ContDiff

/-! ## 1. Cauchy–Schwarz survives limits of Gram entries -/

theorem cs_of_gram_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} {l : Filter ι} [l.NeBot] (x y : ι → E) {Kxy Kxx Kyy : ℂ}
    (hxy : Tendsto (fun e => inner ℂ (x e) (y e)) l (𝓝 Kxy))
    (hxx : Tendsto (fun e => inner ℂ (x e) (x e)) l (𝓝 Kxx))
    (hyy : Tendsto (fun e => inner ℂ (y e) (y e)) l (𝓝 Kyy)) :
    ‖Kxy‖ ^ 2 ≤ Kxx.re * Kyy.re ∧ 0 ≤ Kxx.re ∧ Kxx.im = 0 := by
  have hre : ∀ v : E, (inner ℂ v v : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := fun v => by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h1 : Tendsto (fun e => ‖inner ℂ (x e) (y e)‖ ^ 2) l (𝓝 (‖Kxy‖ ^ 2)) :=
    (hxy.norm).pow 2
  have h2 : Tendsto (fun e => (inner ℂ (x e) (x e)).re * (inner ℂ (y e) (y e)).re) l
      (𝓝 (Kxx.re * Kyy.re)) :=
    ((Complex.continuous_re.tendsto _).comp hxx).mul ((Complex.continuous_re.tendsto _).comp hyy)
  refine ⟨le_of_tendsto_of_tendsto' h1 h2 fun e => ?_, ?_, ?_⟩
  · rw [hre, hre, Complex.ofReal_re, Complex.ofReal_re, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  · refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hxx)
      (Eventually.of_forall fun e => ?_)
    simp only [Function.comp_apply, hre, Complex.ofReal_re]; positivity
  · have := (Complex.continuous_im.tendsto _).comp hxx
    refine tendsto_nhds_unique this ?_
    simp only [Function.comp_def, hre, Complex.ofReal_im]
    exact tendsto_const_nhds

/-! ## 2. Concentration (approximate identity on configuration space) -/

theorem finrank_points (N : ℕ) : Module.finrank ℝ (Points N) = N * 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin N → Spacetime)).finrank_eq, Module.finrank_pi_fintype]
  simp [Axis]

/-- For `Φ` bounded continuous and `G` integrable,
`∫ Φ(ε y + C) G(y) dy → Φ(C) ∫ G` as `ε → 0`. -/
theorem tendsto_integral_concentrate {N : ℕ} {Φ : Points N → ℂ} (hΦ : Continuous Φ) {B : ℝ}
    (hB : ∀ x, ‖Φ x‖ ≤ B) {G : Points N → ℂ} (hG : Integrable G) (C : Points N) :
    Tendsto (fun ε : ℝ => ∫ y : Points N, Φ (ε • y + C) * G y) (𝓝 0)
      (𝓝 (Φ C * ∫ y, G y)) := by
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => B * ‖G y‖) ?_ ?_
    (hG.norm.const_mul B) ?_
  · refine Eventually.of_forall fun ε => ?_
    exact ((hΦ.comp ((continuous_const_smul ε).add continuous_const)).aestronglyMeasurable).mul
      hG.aestronglyMeasurable
  · refine Eventually.of_forall fun ε => Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  · refine Eventually.of_forall fun y => ?_
    have hc : Continuous fun ε : ℝ => ε • y + C := (continuous_id.smul continuous_const).add
      continuous_const
    have := (hΦ.comp hc).tendsto 0
    simp only [Function.comp_def, zero_smul, zero_add] at this
    exact this.mul_const _

/-- Change of variables `y = ε y' + C` for `ε > 0`. -/
theorem integral_rescale {N : ℕ} {ε : ℝ} (hε : 0 < ε) (C : Points N) (f : Points N → ℂ) :
    ∫ y : Points N, f y = ε ^ (N * 4) • ∫ y : Points N, f (ε • y + C) := by
  have h1 : ∫ y : Points N, f (ε • y + C) = (ε ^ (N * 4))⁻¹ • ∫ y : Points N, f (y + C) := by
    have := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Points N)))
      (fun z => f (z + C)) ε (hR := hε.le)
    rwa [finrank_points] at this
  have h2 : ∫ y : Points N, f (y + C) = ∫ y : Points N, f y :=
    integral_add_right_eq_self (μ := (volume : Measure (Points N))) f C
  rw [h1, h2, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), one_smul]


/-! ## 3. Concentrated tests -/

/-- Scalar multiplication as a continuous linear equivalence (identity at `0`). -/
def smulE (r : ℝ) : Spacetime ≃L[ℝ] Spacetime :=
  if hr : r = 0 then ContinuousLinearEquiv.refl ℝ Spacetime else
    (LinearEquiv.smulOfNeZero ℝ Spacetime r hr).toContinuousLinearEquiv

theorem smulE_apply {r : ℝ} (hr : r ≠ 0) (x : Spacetime) : smulE r x = r • x := by
  simp [smulE, hr]

/-- The concentrated test `ε⁻⁴ k(ε⁻¹ (x - c))`. -/
def conc (ε : ℝ) (c : Spacetime) (k : TestFunction) : TestFunction :=
  (((ε⁻¹) ^ 4 : ℝ) : ℂ) • SchwartzMap.compSubConstCLM ℂ c
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (smulE ε⁻¹) k)

theorem conc_apply {ε : ℝ} (hε : ε ≠ 0) (c : Spacetime) (k : TestFunction) (x : Spacetime) :
    conc ε c k x = (((ε⁻¹) ^ 4 : ℝ) : ℂ) * k (ε⁻¹ • (x - c)) := by
  have h1 : (SchwartzMap.compSubConstCLM ℂ c
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (smulE ε⁻¹) k)) x = k (smulE ε⁻¹ (x - c)) := rfl
  simp only [conc, smul_apply, h1, smulE_apply (inv_ne_zero hε), smul_eq_mul]

theorem conjugateTest_conc (ε : ℝ) (c : Spacetime) (k : TestFunction) :
    conjugateTest (conc ε c k) = conc ε c (conjugateTest k) := by
  ext y
  have h1 : ∀ k' : TestFunction, (SchwartzMap.compSubConstCLM ℂ c
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (smulE ε⁻¹) k')) y = k' (smulE ε⁻¹ (y - c)) :=
    fun _ => rfl
  simp [conc, conjugateTest, h1]

theorem tensorTest_conc {N : ℕ} {ε : ℝ} (hε : ε ≠ 0) (b : Fin N → TestFunction) (C : Points N)
    (y : Points N) :
    Hierarchy.tensorTest (fun j => conc ε (C.ofLp j) (b j)) y =
      ((((ε⁻¹) ^ 4 : ℝ) : ℂ) ^ N) * Hierarchy.tensorTest b (ε⁻¹ • (y - C)) := by
  simp only [Hierarchy.tensorTest, conc_apply hε, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1

/-- **Concentration of a smeared kernel.** -/
theorem tendsto_integral_conc {N : ℕ} {W : Points N → ℂ} (hW : Continuous W) {B : ℝ}
    (hB : ∀ x, ‖W x‖ ≤ B) (b : Fin N → TestFunction)
    (hT : Integrable (Hierarchy.tensorTest b)) (C : Points N) :
    Tendsto (fun ε : ℝ => ∫ y, W y * Hierarchy.tensorTest (fun j => conc ε (C.ofLp j) (b j)) y)
      (𝓝[>] 0) (𝓝 (W C * ∫ y, Hierarchy.tensorTest b y)) := by
  refine ((tendsto_integral_concentrate hW hB hT C).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := (Set.mem_Ioi.1 hε).ne'
  conv_rhs => rw [integral_rescale hε C]
  simp_rw [tensorTest_conc hε0, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hε0, one_smul]
  rw [← integral_smul]
  congr 1
  ext y
  rw [Complex.real_smul]
  push_cast
  rw [← pow_mul, show 4 * N = N * 4 by ring, inv_pow]
  have : (ε : ℂ) ^ (N * 4) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hε0)
  field_simp


/-! ## 4. Concentrated words and the pointwise Gram limit -/

section Words

open MassGapBridge.Euclid MassGapBridge.Tube YangMills.Hierarchy

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- A word whose letters carry a centre. -/
abbrev CWord (L : FieldLabels) := List (L.carrier × Spacetime × TestFunction)

/-- Concentration of a centred word at scale `ε`. -/
def conW {L : FieldLabels} (ε : ℝ) (w : CWord L) : List (L.carrier × TestFunction) :=
  w.map fun t => (t.1, conc ε t.2.1 t.2.2)

theorem length_conW {L : FieldLabels} (ε : ℝ) (w : CWord L) : (conW ε w).length = w.length := by
  simp [conW]

/-- Adjoint reversed centred word. -/
def adjC (A : WightmanTheory H T.labels) (w : CWord T.labels) : CWord T.labels :=
  (w.map fun t => (A.adjointLabel t.1, t.2.1, conjugateTest t.2.2)).reverse

theorem jWord_conW (ε : ℝ) (w w' : CWord T.labels) :
    jWord (conW ε w) (conW ε w') (A := A) = conW ε (adjC A w ++ w') := by
  simp [jWord, leftWord, adjWord, conW, adjC, List.map_reverse, conjugateTest_conc]

def cLab {L : FieldLabels} (J : CWord L) : Fin J.length → L.carrier := fun p => (J.get p).1
def cCen {L : FieldLabels} (J : CWord L) : Fin J.length → Spacetime := fun p => (J.get p).2.1
def cBase {L : FieldLabels} (J : CWord L) : Fin J.length → TestFunction := fun p => (J.get p).2.2
def cPts {L : FieldLabels} (J : CWord L) : Points J.length := WithLp.toLp 2 (cCen J)

theorem wLabels_conW (ε : ℝ) (J : CWord T.labels) :
    wLabels (conW ε J) = fun p => cLab J (Fin.cast (length_conW ε J) p) := by
  funext p
  simp [wLabels, cLab, conW]

theorem wTests_conW (ε : ℝ) (J : CWord T.labels) :
    wTests (conW ε J) = fun p => conc ε (cCen J (Fin.cast (length_conW ε J) p))
      (cBase J (Fin.cast (length_conW ε J) p)) := by
  funext p
  simp [wTests, cCen, cBase, conW]

theorem integral_cast {n n' : ℕ} (h : n = n') (l : List (ℕ × ℂ))
    (v : Fin n' → T.labels.carrier) (k : Fin n' → TestFunction) :
    ∫ y : Points n, S.wave n (gapOff l) (spatialPoints y) (fun p => v (Fin.cast h p)) *
        tensorTest (fun p => k (Fin.cast h p)) y =
      ∫ y : Points n', S.wave n' (gapOff l) (spatialPoints y) v * tensorTest k y := by
  subst h; rfl

theorem inner_heat_conW (ε : ℝ) (w w' : CWord T.labels) (as as' : List ℝ)
    (hlen : as.length = w.length) (hlen' : as'.length = w'.length) (has : ∀ a ∈ as, 0 < a)
    (has' : ∀ a ∈ as', 0 < a) {s : ℝ} (hs : 0 < s) :
    inner ℂ (osSharp A (conW ε w) as) (heatOp A s (osSharp A (conW ε w') as')) =
      ∫ y : Points (adjC A w ++ w').length,
        S.wave _ (gapOff (imagL (osCuts w.length as as' s))) (spatialPoints y)
          (cLab (adjC A w ++ w')) *
          tensorTest (fun p => conc ε (cCen (adjC A w ++ w') p) (cBase (adjC A w ++ w') p)) y := by
  rw [inner_osSharp_heat S (conW ε w) (conW ε w') as as'
    (by rw [length_conW]; exact hlen) (by rw [length_conW]; exact hlen') has has' hs]
  rw [length_conW, jWord_conW, wLabels_conW, wTests_conW]
  exact integral_cast S (length_conW ε (adjC A w ++ w')) (imagL (osCuts w.length as as' s))
    (cLab (adjC A w ++ w')) (fun q => conc ε (cCen (adjC A w ++ w') q) (cBase (adjC A w ++ w') q))

/-- **R1, Gram limit.** Concentrating the spatial tests of both words at their centres, the
heat matrix element tends to the public `wave` at the centre configuration times `∫ tensor`. -/
theorem tendsto_heat_conW (w w' : CWord T.labels) (as as' : List ℝ)
    (hlen : as.length = w.length) (hlen' : as'.length = w'.length) (has : ∀ a ∈ as, 0 < a)
    (has' : ∀ a ∈ as', 0 < a) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ε : ℝ =>
        inner ℂ (osSharp A (conW ε w) as) (heatOp A s (osSharp A (conW ε w') as')))
      (𝓝[>] 0)
      (𝓝 (S.wave _ (gapOff (imagL (osCuts w.length as as' s)))
          (spatialPoints (cPts (adjC A w ++ w'))) (cLab (adjC A w ++ w')) *
        ∫ y, tensorTest (cBase (adjC A w ++ w')) y)) := by
  set J := adjC A w ++ w' with hJ
  haveI : ContinuousSMul ℝ (Points J.length) := IsBoundedSMul.continuousSMul
  have hn : J.length = w.length + w'.length := by simp [hJ, adjC]
  obtain ⟨δ, hδ⟩ := osCuts_separated (n := J.length) hlen hlen' has has' hs hn
  set o := gapOff (n := J.length) (imagL (osCuts w.length as as' s))
  have hWeq : (fun y : Points J.length => S.wave _ o (spatialPoints y) (cLab J)) =
      fun y => (fun x : Points J.length => S.wave _ (cfg x 0 o) (spatialPoints x) (cLab J))
        (scaleL J.length 0 y) := by
    funext y; simp only [cfg_scaleL_zero, spatialPoints_scaleL]
  have hW : Continuous fun y : Points J.length => S.wave _ o (spatialPoints y) (cLab J) := by
    rw [hWeq]
    exact (continuous_wave_sep S (cLab J) hδ).comp
      (LinearMap.continuous_of_finiteDimensional _)
  obtain ⟨B, hB⟩ := exists_wave_sep_bound S (cLab J) hδ
  have hB' : ∀ y : Points J.length, ‖S.wave _ o (spatialPoints y) (cLab J)‖ ≤ B := fun y => by
    have := hB (scaleL J.length 0 y)
    rwa [cfg_scaleL_zero, spatialPoints_scaleL] at this
  have hT : Integrable (tensorTest (cBase J)) := by
    obtain ⟨f, hf, -⟩ := S.tensor J.length (cLab J) (cBase J)
    have : tensorTest (cBase J) = f := funext fun x => (hf x).symm
    rw [this]; exact f.integrable
  have hlim := tendsto_integral_conc hW hB' (cBase J) hT (cPts J)
  refine hlim.congr' (Eventually.of_forall fun ε => ?_)
  show _ = inner ℂ (osSharp A (conW ε w) as) (heatOp A s (osSharp A (conW ε w') as'))
  rw [inner_heat_conW S ε w w' as as' hlen hlen' has has' hs]
  rfl

end Words

section CS

open MassGapBridge.Euclid MassGapBridge.Tube YangMills.Hierarchy

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

include S in
theorem inner_heat_half (x y : H.carrier) {s : ℝ} (hs : 0 < s) :
    inner ℂ (heatOp A (s / 2) x) (heatOp A (s / 2) y) = inner ℂ x (heatOp A s y) := by
  have hs2 : 0 < s / 2 := by positivity
  have hsym : inner ℂ (heatOp A (s / 2) x) (heatOp A (s / 2) y) =
      inner ℂ x (heatOp A (s / 2) (heatOp A (s / 2) y)) := by
    have := heatCLM_isSymmetric S.axioms.w0 hs2 x (heatOp A (s / 2) y)
    simpa [heatCLM_apply] using this
  rw [hsym]
  have hc := congrArg (fun L : H.carrier →L[ℂ] H.carrier => L y) (heatCLM_comp S.axioms.w0 hs2 hs2)
  simp only [ContinuousLinearMap.comp_apply, heatCLM_apply] at hc
  rw [hc, show s / 2 + s / 2 = s by ring]

/-- The pointwise OS kernel value: `wave` at the centre configuration, times `∫ tensor`. -/
def Kval (A : WightmanTheory H T.labels) (S : Reconstruction.PhaseSource T χ H A)
    (w w' : CWord T.labels) (as as' : List ℝ) (s : ℝ) : ℂ :=
  S.wave _ (gapOff (imagL (osCuts w.length as as' s))) (spatialPoints (cPts (adjC A w ++ w')))
      (cLab (adjC A w ++ w')) *
    ∫ y, tensorTest (cBase (adjC A w ++ w')) y

/-- **R1: pointwise positivity of the OS kernel (Cauchy–Schwarz form), per phase.** -/
theorem pointwise_cs (wa wb : CWord T.labels) (asa asb : List ℝ)
    (hla : asa.length = wa.length) (hlb : asb.length = wb.length)
    (ha : ∀ a ∈ asa, 0 < a) (hb : ∀ a ∈ asb, 0 < a) {s : ℝ} (hs : 0 < s) :
    ‖Kval A S wa wb asa asb s‖ ^ 2 ≤
        (Kval A S wa wa asa asa s).re * (Kval A S wb wb asb asb s).re ∧
      0 ≤ (Kval A S wa wa asa asa s).re ∧ (Kval A S wa wa asa asa s).im = 0 := by
  set x : ℝ → H.carrier := fun ε => heatOp A (s / 2) (osSharp A (conW ε wa) asa)
  set y : ℝ → H.carrier := fun ε => heatOp A (s / 2) (osSharp A (conW ε wb) asb)
  have hxy : ∀ (u v : CWord T.labels) (au av : List ℝ), ∀ ε : ℝ,
      inner ℂ (heatOp A (s / 2) (osSharp A (conW ε u) au))
        (heatOp A (s / 2) (osSharp A (conW ε v) av)) =
      inner ℂ (osSharp A (conW ε u) au) (heatOp A s (osSharp A (conW ε v) av)) :=
    fun u v au av ε => inner_heat_half S _ _ hs
  refine cs_of_gram_limit (l := 𝓝[>] (0 : ℝ)) x y ?_ ?_ ?_
  · simp only [x, y, hxy]; exact tendsto_heat_conW S wa wb asa asb hla hlb ha hb hs
  · simp only [x, hxy]; exact tendsto_heat_conW S wa wa asa asa hla hla ha ha hs
  · simp only [y, hxy]; exact tendsto_heat_conW S wb wb asb asb hlb hlb hb hb hs

end CS

/-! ## 5. Normalisation: a test of integral one, and the correlation form -/

section Normal

open MassGapBridge.Euclid MassGapBridge.Tube YangMills.Hierarchy

/-- The bump used as base test. -/
def bump0 : ContDiffBump (0 : Spacetime) := ⟨1, 2, one_pos, one_lt_two⟩

def unitFun (x : Spacetime) : ℂ := ((bump0.normed volume x : ℝ) : ℂ)

theorem unitFun_hasCompactSupport : HasCompactSupport unitFun :=
  bump0.hasCompactSupport_normed.comp_left Complex.ofReal_zero

theorem unitFun_contDiff : ContDiff ℝ ∞ unitFun :=
  Complex.ofRealCLM.contDiff.comp (bump0.contDiff_normed (n := ⊤))

/-- A real test function of integral `1`. -/
def unitTest : TestFunction := unitFun_hasCompactSupport.toSchwartzMap unitFun_contDiff

theorem unitTest_apply (x : Spacetime) : unitTest x = ((bump0.normed volume x : ℝ) : ℂ) := rfl

theorem integral_unitTest : ∫ x, unitTest x = 1 := by
  simp only [unitTest_apply]
  rw [integral_complex_ofReal, bump0.integral_normed]
  simp

theorem conjugateTest_unitTest : conjugateTest unitTest = unitTest := by
  ext x
  simp [conjugateTest, unitTest_apply]

theorem integral_tensorTest_one {N : ℕ} (k : Fin N → TestFunction) (hk : ∀ p, ∫ x, k p x = 1) :
    ∫ y : Points N, tensorTest k y = 1 := by
  have h1 := (MassGapBridge.Euclid.mp_points N).integral_comp'
    (fun x : Fin N → Spacetime => ∏ p, k p (x p))
  have h2 := integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (μ := fun _ : Fin N => (volume : Measure Spacetime)) fun p => (k p : Spacetime → ℂ)
  rw [← volume_pi] at h2
  have h3 : ∫ y : Points N, tensorTest k y = ∫ y : Points N, ∏ p, k p (y.ofLp p) := rfl
  rw [h3]
  refine (h1.trans h2).trans ?_
  simp [hk]

/-- A centred word with base test `unitTest` at every letter. -/
def unitW {L : FieldLabels} (w : List (L.carrier × Spacetime)) : CWord L :=
  w.map fun t => (t.1, t.2, unitTest)

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

theorem integral_tensor_unit (w w' : List (T.labels.carrier × Spacetime)) :
    ∫ y, tensorTest (cBase (adjC A (unitW w) ++ unitW w')) y = 1 := by
  refine integral_tensorTest_one _ fun p => ?_
  have : cBase (adjC A (unitW w) ++ unitW w') p = unitTest := by
    simp only [cBase, adjC, unitW, List.get_eq_getElem, List.getElem_append, List.getElem_reverse,
      List.getElem_map, List.length_reverse, List.length_map]
    split_ifs <;> simp [conjugateTest_unitTest]
  rw [this, integral_unitTest]

/-- **R1, pointwise form.** For words of base test `unitTest`, the public `wave` at the
centre configurations satisfies Cauchy–Schwarz, with nonnegative diagonal. -/
theorem pointwise_cs_wave (wa wb : List (T.labels.carrier × Spacetime)) (asa asb : List ℝ)
    (hla : asa.length = wa.length) (hlb : asb.length = wb.length)
    (ha : ∀ a ∈ asa, 0 < a) (hb : ∀ a ∈ asb, 0 < a) {s : ℝ} (hs : 0 < s) :
    let W := fun (u v : List (T.labels.carrier × Spacetime)) (au av : List ℝ) =>
      S.wave _ (gapOff (imagL (osCuts (unitW u).length au av s)))
        (spatialPoints (cPts (adjC A (unitW u) ++ unitW v))) (cLab (adjC A (unitW u) ++ unitW v))
    ‖W wa wb asa asb‖ ^ 2 ≤ (W wa wa asa asa).re * (W wb wb asb asb).re ∧
      0 ≤ (W wa wa asa asa).re ∧ (W wa wa asa asa).im = 0 := by
  intro W
  have hla' : asa.length = (unitW wa).length := by simpa [unitW] using hla
  have hlb' : asb.length = (unitW wb).length := by simpa [unitW] using hlb
  have h := pointwise_cs S (unitW wa) (unitW wb) asa asb hla' hlb' ha hb hs
  simp only [Kval, integral_tensor_unit, mul_one] at h
  exact h

end Normal

/-! ## 6. R5: the variance identity on the phase space -/

section Variance

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- `∫ ‖m‖² = ‖∫ m‖² + ∫ ‖m - ∫ m‖²` for `m ∈ L²` of a probability space. -/
theorem integral_normSq_eq (m : X → ℂ) (hm : Integrable m μ)
    (hm2 : Integrable (fun i => ‖m i‖ ^ 2) μ) :
    ∫ i, ‖m i‖ ^ 2 ∂μ = ‖∫ i, m i ∂μ‖ ^ 2 + ∫ i, ‖m i - ∫ j, m j ∂μ‖ ^ 2 ∂μ := by
  set c := ∫ j, m j ∂μ
  have hexp : ∀ i, ‖m i - c‖ ^ 2 = ‖m i‖ ^ 2 - 2 * (m i * (starRingEnd ℂ) c).re + ‖c‖ ^ 2 :=
    fun i => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_sub]
      simp [Complex.mul_re, mul_comm]
      ring
  have hre : Integrable (fun i => (m i * (starRingEnd ℂ) c).re) μ :=
    Complex.reCLM.integrable_comp (hm.mul_const _)
  have hint : ∫ i, (m i * (starRingEnd ℂ) c).re ∂μ = ‖c‖ ^ 2 := by
    have h1 : ∫ i, (m i * (starRingEnd ℂ) c).re ∂μ = (∫ i, m i * (starRingEnd ℂ) c ∂μ).re :=
      integral_re (hm.mul_const _)
    rw [h1, integral_mul_const, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    simp only [Complex.ofReal_re]
    rfl
  have hsplit : ∫ i, (‖m i‖ ^ 2 - 2 * (m i * (starRingEnd ℂ) c).re + ‖c‖ ^ 2) ∂μ =
      ∫ i, ‖m i‖ ^ 2 ∂μ - 2 * ∫ i, (m i * (starRingEnd ℂ) c).re ∂μ + ‖c‖ ^ 2 := by
    have hA : Integrable (fun i => ‖m i‖ ^ 2 - 2 * (m i * (starRingEnd ℂ) c).re) μ :=
      hm2.sub (hre.const_mul 2)
    rw [integral_add hA (integrable_const _), integral_sub hm2 (hre.const_mul 2),
      integral_const_mul, integral_const]
    simp
  simp_rw [hexp]
  rw [hsplit, hint]
  ring

/-- **R5: truncation = phase average of the centred heat + a nonnegative variance,
independent of `s`.** `heat_i(ψ_i^c) = heat_i(ψ_i) - ‖m_i‖²` per phase (`inner_osCent_heat`)
gives, after averaging, `∫ heat(ψ) - ‖∫ m‖² = ∫ heat(ψ^c) + Var`. -/
theorem trunc_eq_cent_add_var (q qc : X → ℝ) (m : X → ℂ) (hm : Integrable m μ)
    (hm2 : Integrable (fun i => ‖m i‖ ^ 2) μ) (hq : Integrable q μ)
    (hcent : ∀ i, qc i = q i - ‖m i‖ ^ 2) :
    ∫ i, q i ∂μ - ‖∫ i, m i ∂μ‖ ^ 2 =
      ∫ i, qc i ∂μ + ∫ i, ‖m i - ∫ j, m j ∂μ‖ ^ 2 ∂μ := by
  simp_rw [hcent]
  rw [integral_sub hq hm2, integral_normSq_eq μ m hm hm2]
  ring

end Variance
end ScratchR1



namespace R4P

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C

/-! ## P6. Pointwise Cauchy–Schwarz in `T.correlation` form at translated configurations -/

section PCS

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- The centred joint word of R1. -/
def Jw (A : WightmanTheory H T.labels) (wa wb : List (T.labels.carrier × Spacetime)) :
    ScratchR1.CWord T.labels :=
  ScratchR1.adjC A (ScratchR1.unitW wa) ++ ScratchR1.unitW wb

theorem length_Jw (wa wb : List (T.labels.carrier × Spacetime)) :
    (Jw A wa wb).length = wa.length + wb.length := by
  simp [Jw, ScratchR1.adjC, ScratchR1.unitW]

/-- The unit letter at the origin. -/
def ut (T : Hierarchy C) : T.labels.carrier × Spacetime := (unitL T, 0)

def uTg (T : Hierarchy C) : T.Tag := ⟨4, T.unitAtFour⟩

include S in
theorem Jw_unit (wa wb : List (T.labels.carrier × Spacetime)) :
    Jw A (wa ++ [ut T]) (wb ++ [ut T]) =
      (unitL T, (0 : Spacetime), ScratchR1.unitTest) ::
        (Jw A wa wb ++ [(unitL T, (0 : Spacetime), ScratchR1.unitTest)]) := by
  have h1 := adjointLabel_unit S
  simp [Jw, ScratchR1.adjC, ScratchR1.unitW, ut, h1, ScratchR1.conjugateTest_unitTest]

include S in
/-- `wave` at OS imaginary offsets is the phase correlation at the OS times. -/
theorem wave_osCuts_corr {N m m' : ℕ} {au av : List ℝ} (hla : au.length = m)
    (hlb : av.length = m') (hpa : ∀ a ∈ au, 0 < a) (hpb : ∀ a ∈ av, 0 < a) {s : ℝ} (hs : 0 < s)
    (hN : N = m + m') (y : Points N) (lab : Fin N → T.labels.carrier) (tg : Fin N → T.Tag)
    (htg : lab = fun k => T.toLabel (tg k).1 (tg k).2) :
    S.wave N (gapOff (imagL (osCuts m au av s))) (spatialPoints y) lab =
      T.correlation (some χ) tg (eucPt (osTimes N m au av s) y) := by
  obtain ⟨δ, hδ⟩ := osCuts_separated (n := N) hla hlb hpa hpb hs hN
  rw [gapOff_imagL_eq, htg, wave_imag_eq_correlation S tg hδ.strictMono_im y]
  rfl

theorem corr_cast_pt {N N' : ℕ} (h : N' = N) (s : Option T.Character) (tg' : Fin N' → T.Tag)
    (τ' : Fin N' → ℝ) (y' : Points N') :
    T.correlation s tg' (eucPt τ' y') =
      T.correlation s (fun j => tg' (Fin.cast h.symm j))
        (eucPt (fun j => τ' (Fin.cast h.symm j)) (WithLp.toLp 2 fun j => y'.ofLp (Fin.cast h.symm j))) := by
  subst h
  rfl

include S in
/-- **Unit-extended `wave` = correlation at the translated configuration.** -/
theorem wave_unit_eq (hTL : Reconstruction.TableLaws T) {l : ℕ}
    (wa wb : List (T.labels.carrier × Spacetime)) (hwa : wa.length = l) (hwb : wb.length = l)
    (asa asb : List ℝ) (hla : asa.length = l) (hlb : asb.length = l)
    (hpa : ∀ a ∈ asa, 0 < a) (hpb : ∀ a ∈ asb, 0 < a) {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (tg : Fin (Jw A wa wb).length → T.Tag)
    (htg : ScratchR1.cLab (Jw A wa wb) = fun k => T.toLabel (tg k).1 (tg k).2) :
    S.wave _ (gapOff (imagL (osCuts (ScratchR1.unitW (wa ++ [ut T])).length (asa ++ [c])
        (asb ++ [c]) s))) (spatialPoints (ScratchR1.cPts (Jw A (wa ++ [ut T]) (wb ++ [ut T]))))
        (ScratchR1.cLab (Jw A (wa ++ [ut T]) (wb ++ [ut T]))) =
      T.correlation (some χ) tg
        (eucPt (fun p => c + osTimes (Jw A wa wb).length l asa asb s p) (ScratchR1.cPts (Jw A wa wb))) := by
  set J' := Jw A (wa ++ [ut T]) (wb ++ [ut T]) with hJ'def
  have hJ' : J' = (unitL T, (0 : Spacetime), ScratchR1.unitTest) ::
      ((Jw A wa wb) ++ [(unitL T, (0 : Spacetime), ScratchR1.unitTest)]) := Jw_unit S wa wb
  have hlen : J'.length = (Jw A wa wb).length + 2 := by rw [hJ']; simp
  have hJl : (Jw A wa wb).length = l + l := by rw [length_Jw, hwa, hwb]
  have hWl : (ScratchR1.unitW (wa ++ [ut T])).length = l + 1 := by
    simp [ScratchR1.unitW, hwa]
  have ha' : (asa ++ [c]).length = l + 1 := by simp [hla]
  have hb' : (asb ++ [c]).length = l + 1 := by simp [hlb]
  have hpa' : ∀ x ∈ asa ++ [c], 0 < x := by
    intro x hx; rcases List.mem_append.1 hx with h | h
    · exact hpa x h
    · simp at h; rw [h]; exact hc
  have hpb' : ∀ x ∈ asb ++ [c], 0 < x := by
    intro x hx; rcases List.mem_append.1 hx with h | h
    · exact hpb x h
    · simp at h; rw [h]; exact hc
  set tg2 : Fin ((Jw A wa wb).length + 2) → T.Tag := Fin.cons (uTg T) (Fin.snoc tg (uTg T)) with htg2
  have htg' : ScratchR1.cLab J' = fun k => tagL (tg2 (Fin.cast hlen k)) := by
    funext k
    obtain ⟨i, hi⟩ := k
    simp only [ScratchR1.cLab, List.get_eq_getElem, Fin.cast_mk]
    rw [List.getElem_of_eq hJ', getElem_cons_snoc, htg2, consSnoc_apply]
    split_ifs with h0 h1
    · rfl
    · rfl
    · have hb : i < (Jw A wa wb).length + 2 := lt_of_lt_of_eq hi hlen
      have := congrFun htg ⟨i - 1, by omega⟩
      simpa [ScratchR1.cLab, tagL] using this
  rw [hWl, wave_osCuts_corr S ha' hb' hpa' hpb' hs (by rw [hlen, hJl]; ring) _ _ _ htg',
    corr_cast_pt hlen]
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  -- times of the extended configuration
  have hτ : ∀ p : Fin (Jw A wa wb).length,
      osTimes J'.length (l + 1) (asa ++ [c]) (asb ++ [c]) s (Fin.cast hlen.symm p.castSucc.succ) =
        c + osTimes (Jw A wa wb).length l asa asb s p := by
    intro p
    simp only [osTimes]
    rw [gapOff_cast hlen.symm]
    have hp : (p.castSucc.succ : Fin ((Jw A wa wb).length + 2)) = ⟨p.1 + 1, by omega⟩ := Fin.ext (by simp)
    rw [hp, gapOff_osCuts_unit hJl asa asb hla hlb s c c p.1 _ p.2]
    simp
  have hmono : StrictMono fun j : Fin ((Jw A wa wb).length + 2) =>
      osTimes J'.length (l + 1) (asa ++ [c]) (asb ++ [c]) s (Fin.cast hlen.symm j) := by
    obtain ⟨δ, hδ⟩ := osCuts_separated (n := (Jw A wa wb).length + 2) ha' hb' hpa' hpb' hs (by omega)
    intro i j hij
    have := hδ.strictMono_im hij
    simp only [osTimes]
    rw [gapOff_cast hlen.symm, gapOff_cast hlen.symm]
    exact this
  have hpts : innerP (WithLp.toLp 2 fun j => (ScratchR1.cPts J').ofLp (Fin.cast hlen.symm j)) =
      ScratchR1.cPts (Jw A wa wb) := by
    ext p : 1
    show (J'.get (Fin.cast hlen.symm p.castSucc.succ)).2.1 = ((Jw A wa wb).get p).2.1
    simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_succ, Fin.val_castSucc]
    rw [List.getElem_of_eq hJ', getElem_cons_snoc]
    simp [dif_neg (ne_of_lt p.isLt)]
  have htags : (fun p : Fin (Jw A wa wb).length => tg2 p.castSucc.succ) = tg := by
    funext p; simp [htg2]
  have htimes : (fun p : Fin (Jw A wa wb).length =>
      osTimes J'.length (l + 1) (asa ++ [c]) (asb ++ [c]) s (Fin.cast hlen.symm p.castSucc.succ)) =
      fun p => c + osTimes (Jw A wa wb).length l asa asb s p := funext hτ
  have hinj : Function.Injective (eucPt (fun j => osTimes J'.length (l + 1) (asa ++ [c]) (asb ++ [c]) s
      (Fin.cast hlen.symm j)) (WithLp.toLp 2 fun j => (ScratchR1.cPts J').ofLp (Fin.cast hlen.symm j))).ofLp := by
    intro i j hij
    have := congrArg time hij
    rw [time_eucPt, time_eucPt] at this
    exact hmono.injective this
  rw [corr_unit_remove hTL (some χ) tg2 rfl (by rw [htg2, consSnoc_last']; rfl) _ hinj,
    innerP_eucPt, htags, htimes, hpts]

include S in
/-- **P6. Pointwise Cauchy–Schwarz at translated OS configurations**, per phase. -/
theorem pcs_trans (hTL : Reconstruction.TableLaws T) {l : ℕ}
    (wa wb : List (T.labels.carrier × Spacetime)) (hwa : wa.length = l) (hwb : wb.length = l)
    (asa asb : List ℝ) (hla : asa.length = l) (hlb : asb.length = l)
    (hpa : ∀ a ∈ asa, 0 < a) (hpb : ∀ a ∈ asb, 0 < a) {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (tab : Fin (Jw A wa wb).length → T.Tag)
    (htab : ScratchR1.cLab (Jw A wa wb) = fun k => T.toLabel (tab k).1 (tab k).2)
    (taa : Fin (Jw A wa wa).length → T.Tag)
    (htaa : ScratchR1.cLab (Jw A wa wa) = fun k => T.toLabel (taa k).1 (taa k).2)
    (tbb : Fin (Jw A wb wb).length → T.Tag)
    (htbb : ScratchR1.cLab (Jw A wb wb) = fun k => T.toLabel (tbb k).1 (tbb k).2) :
    ‖T.correlation (some χ) tab (eucPt (fun p => c + osTimes (Jw A wa wb).length l asa asb s p)
        (ScratchR1.cPts (Jw A wa wb)))‖ ^ 2 ≤
      (T.correlation (some χ) taa (eucPt (fun p => c + osTimes (Jw A wa wa).length l asa asa s p)
        (ScratchR1.cPts (Jw A wa wa)))).re *
      (T.correlation (some χ) tbb (eucPt (fun p => c + osTimes (Jw A wb wb).length l asb asb s p)
        (ScratchR1.cPts (Jw A wb wb)))).re ∧
    0 ≤ (T.correlation (some χ) taa (eucPt (fun p => c + osTimes (Jw A wa wa).length l asa asa s p)
        (ScratchR1.cPts (Jw A wa wa)))).re := by
  have hla' : (asa ++ [c]).length = (wa ++ [ut T]).length := by simp [hla, hwa]
  have hlb' : (asb ++ [c]).length = (wb ++ [ut T]).length := by simp [hlb, hwb]
  have hpa' : ∀ x ∈ asa ++ [c], 0 < x := by
    intro x hx; rcases List.mem_append.1 hx with h | h
    · exact hpa x h
    · simp at h; rw [h]; exact hc
  have hpb' : ∀ x ∈ asb ++ [c], 0 < x := by
    intro x hx; rcases List.mem_append.1 hx with h | h
    · exact hpb x h
    · simp at h; rw [h]; exact hc
  obtain ⟨h1, h2, -⟩ := ScratchR1.pointwise_cs_wave S (wa ++ [ut T]) (wb ++ [ut T]) (asa ++ [c])
    (asb ++ [c]) hla' hlb' hpa' hpb' hs
  rw [← wave_unit_eq S hTL wa wb hwa hwb asa asb hla hlb hpa hpb hs hc tab htab,
    ← wave_unit_eq S hTL wa wa hwa hwa asa asa hla hla hpa hpa hs hc taa htaa,
    ← wave_unit_eq S hTL wb wb hwb hwb asb asb hlb hlb hpb hpb hs hc tbb htbb]
  exact ⟨h1, h2⟩

include S in
/-- **P6'. Pointwise Cauchy–Schwarz against the vacuum** (one-sided, slice `s = 1`). -/
theorem pcs_vac {l : ℕ} (wb : List (T.labels.carrier × Spacetime)) (hwb : wb.length = l)
    (asb : List ℝ) (hlb : asb.length = l) (hpb : ∀ a ∈ asb, 0 < a)
    (t0b : Fin (Jw A [] wb).length → T.Tag)
    (ht0b : ScratchR1.cLab (Jw A [] wb) = fun k => T.toLabel (t0b k).1 (t0b k).2)
    (t00 : Fin (Jw A [] []).length → T.Tag)
    (ht00 : ScratchR1.cLab (Jw A [] []) = fun k => T.toLabel (t00 k).1 (t00 k).2)
    (tbb : Fin (Jw A wb wb).length → T.Tag)
    (htbb : ScratchR1.cLab (Jw A wb wb) = fun k => T.toLabel (tbb k).1 (tbb k).2) :
    ‖T.correlation (some χ) t0b (eucPt (osTimes (Jw A [] wb).length 0 [] asb 1)
        (ScratchR1.cPts (Jw A [] wb)))‖ ^ 2 ≤
      (T.correlation (some χ) t00 (eucPt (osTimes (Jw A [] []).length 0 [] [] 1)
        (ScratchR1.cPts (Jw A [] [])))).re *
      (T.correlation (some χ) tbb (eucPt (osTimes (Jw A wb wb).length l asb asb 1)
        (ScratchR1.cPts (Jw A wb wb)))).re ∧
    0 ≤ (T.correlation (some χ) t00 (eucPt (osTimes (Jw A [] []).length 0 [] [] 1)
        (ScratchR1.cPts (Jw A [] [])))).re := by
  obtain ⟨h1, h2, -⟩ := ScratchR1.pointwise_cs_wave S ([] : List (T.labels.carrier × Spacetime)) wb
    [] asb rfl (by rw [hlb, hwb]) (by simp) hpb one_pos
  have hW0 : (ScratchR1.unitW ([] : List (T.labels.carrier × Spacetime))).length = 0 := rfl
  have hWb : (ScratchR1.unitW wb).length = l := by simp [ScratchR1.unitW, hwb]
  simp only [hWb] at h1 h2
  rw [← wave_osCuts_corr S (m := 0) (m' := l) rfl hlb (by simp) hpb one_pos
      (by rw [length_Jw, hwb]; simp) _ _ t0b ht0b,
    ← wave_osCuts_corr S (m := 0) (m' := 0) rfl rfl (by simp) (by simp) one_pos
      (by rw [length_Jw]; rfl) _ _ t00 ht00,
    ← wave_osCuts_corr S (m := l) (m' := l) hlb hlb hpb hpb one_pos
      (by rw [length_Jw, hwb]) _ _ tbb htbb]
  exact ⟨h1, h2⟩

end PCS

end R4P



namespace R4F

open MeasureTheory Filter Topology

/-! ## P7a. Abstract Fubini between phases and configurations, CS majorant on the support -/

section Abstract

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
  [IsFiniteMeasure μ] [SFinite ν]

theorem norm_le_half_add' {a D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (h : a ^ 2 ≤ D * E) (ha : 0 ≤ a) :
    a ≤ (D + E) / 2 := by
  by_contra hc
  push_neg at hc
  nlinarith [sq_nonneg (D - E)]

theorem integrable_prod_cs' (S : X → Y → ℂ) (F : Y → ℂ)
    (hΦ : AEStronglyMeasurable (fun p : X × Y => F p.2 * S p.1 p.2) (μ.prod ν))
    (hsec : ∀ y, AEStronglyMeasurable (fun i => F y * S i y) μ)
    (hF : Integrable F ν) (D E : X → Y → ℝ) (hD0 : ∀ i y, 0 ≤ D i y) (hE0 : ∀ i y, 0 ≤ E i y)
    (hcs : ∀ i y, F y ≠ 0 → ‖S i y‖ ^ 2 ≤ D i y * E i y)
    (hDi : ∀ y, Integrable (fun i => D i y) μ) (hEi : ∀ y, Integrable (fun i => E i y) μ)
    {M : ℝ} (hb : ∀ y, F y ≠ 0 → ∫ i, D i y ∂μ + ∫ i, E i y ∂μ ≤ M) :
    Integrable (fun p : X × Y => F p.2 * S p.1 p.2) (μ.prod ν) := by
  have hpt : ∀ i y, ‖F y * S i y‖ ≤ ‖F y‖ * ((D i y + E i y) / 2) := fun i y => by
    rw [norm_mul]
    by_cases hy : F y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_left
        (norm_le_half_add' (hD0 i y) (hE0 i y) (hcs i y hy) (norm_nonneg _)) (norm_nonneg _)
  have hdom : ∀ y, Integrable (fun i => ‖F y‖ * ((D i y + E i y) / 2)) μ := fun y =>
    (((hDi y).add (hEi y)).div_const 2).const_mul _
  have hint : ∀ y, Integrable (fun i => F y * S i y) μ := fun y =>
    (hdom y).mono' (hsec y) (Eventually.of_forall fun i => hpt i y)
  rw [integrable_prod_iff' hΦ]
  refine ⟨Eventually.of_forall fun y => hint y, ?_⟩
  have hmeas : AEStronglyMeasurable (fun y => ∫ i, ‖F y * S i y‖ ∂μ) ν :=
    hΦ.norm.prod_swap.integral_prod_right'
  refine (hF.norm.const_mul (M / 2)).mono' hmeas (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  by_cases hy : F y = 0
  · simp [hy]
  calc ∫ i, ‖F y * S i y‖ ∂μ ≤ ∫ i, ‖F y‖ * ((D i y + E i y) / 2) ∂μ :=
        integral_mono (hint y).norm (hdom y) fun i => hpt i y
    _ = ‖F y‖ * ((∫ i, D i y ∂μ + ∫ i, E i y ∂μ) / 2) := by
        rw [integral_const_mul, integral_div, integral_add (hDi y) (hEi y)]
    _ ≤ ‖F y‖ * (M / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        linarith [hb y hy]
    _ = M / 2 * ‖F y‖ := by ring

theorem integral_swap_cs' (S : X → Y → ℂ) (F : Y → ℂ)
    (hΦ : AEStronglyMeasurable (fun p : X × Y => F p.2 * S p.1 p.2) (μ.prod ν))
    (hsec : ∀ y, AEStronglyMeasurable (fun i => F y * S i y) μ)
    (hF : Integrable F ν) (D E : X → Y → ℝ) (hD0 : ∀ i y, 0 ≤ D i y) (hE0 : ∀ i y, 0 ≤ E i y)
    (hcs : ∀ i y, F y ≠ 0 → ‖S i y‖ ^ 2 ≤ D i y * E i y)
    (hDi : ∀ y, Integrable (fun i => D i y) μ) (hEi : ∀ y, Integrable (fun i => E i y) μ)
    {M : ℝ} (hb : ∀ y, F y ≠ 0 → ∫ i, D i y ∂μ + ∫ i, E i y ∂μ ≤ M) :
    ∫ i, ∫ y, F y * S i y ∂ν ∂μ = ∫ y, F y * ∫ i, S i y ∂μ ∂ν := by
  have h := integrable_prod_cs' μ ν S F hΦ hsec hF D E hD0 hE0 hcs hDi hEi hb
  rw [integral_integral_swap (f := fun i y => F y * S i y) h]
  congr 1
  funext y
  exact integral_const_mul _ _

/-- **Joint measurability (Carathéodory).** -/
theorem measurable_caratheodory [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [SecondCountableTopology Y] [OpensMeasurableSpace Y] [TopologicalSpace X]
    [OpensMeasurableSpace X] (Φ : X → Y → ℂ) (hy : ∀ i, Continuous (Φ i))
    (hi : ∀ y, Continuous fun i => Φ i y) :
    Measurable (fun p : X × Y => Φ p.1 p.2) := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun y i => Φ i y)
    (fun i => hy i) (fun y => (hi y).measurable)
  exact h.comp measurable_swap

end Abstract

end R4F



namespace R4F

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P

/-! ## P7b. Common labels and tags; transport of R1 configurations -/

section Setup

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (hR : T.Reconstructed)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)

def tagOf : T.labels.carrier → T.Tag := Function.surjInv hR.covers

theorem toLabel_tagOf (x : T.labels.carrier) : T.toLabel (tagOf hR x).1 (tagOf hR x).2 = x :=
  Function.surjInv_eq hR.covers x

def labU : Fin (m + 1) → T.labels.carrier := fun j => (u[(j : ℕ)]'(by rw [hl]; exact j.isLt)).1

def jlab : Fin (m + 1 + (m + 1)) → T.labels.carrier :=
  Fin.append (fun j => T.theory.adjointLabel (labU u hl (Fin.rev j))) (labU u hl)

def tgJ : Fin (m + 1 + (m + 1)) → T.Tag := fun j => tagOf hR (jlab u hl j)

theorem htgJ : (fun j => T.toLabel (tgJ hR u hl j).1 (tgJ hR u hl j).2) = jlab u hl := by
  funext j; exact toLabel_tagOf hR _

theorem jlab_left (i : ℕ) (h : i < m + 1) :
    jlab u hl ⟨i, by omega⟩ = T.theory.adjointLabel ((u[m - i]'(by omega)).1) := by
  have e : (⟨i, by omega⟩ : Fin (m + 1 + (m + 1))) = Fin.castAdd (m + 1) ⟨i, h⟩ := rfl
  rw [e, jlab, Fin.append_left]
  simp [labU, Fin.rev]

theorem jlab_right (i : ℕ) (h1 : m + 1 ≤ i) (h2 : i < m + 1 + (m + 1)) :
    jlab u hl ⟨i, h2⟩ = (u[i - (m + 1)]'(by omega)).1 := by
  have e : (⟨i, h2⟩ : Fin (m + 1 + (m + 1))) = Fin.natAdd (m + 1) ⟨i - (m + 1), by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [e, jlab, Fin.append_right]
  rfl

variable {H : HilbertSpace}

theorem wLabels_jWord_eq (A : WightmanTheory H T.labels)
    (hA : A.adjointLabel = T.theory.adjointLabel) (k : Fin (jWord u u (A := A)).length) :
    wLabels (jWord u u (A := A)) k = jlab u hl (Fin.cast (R4H.hN u hl) k) := by
  obtain ⟨i, hi⟩ := k
  have hi' : i < m + 1 + (m + 1) := by rw [← R4H.hN u hl]; exact hi
  simp only [wLabels, List.get_eq_getElem, Fin.cast_mk]
  by_cases h : i < m + 1
  · rw [jlab_left u hl i h]
    simp only [jWord, leftWord, adjWord, List.getElem_append, List.getElem_reverse,
      List.getElem_map, List.length_reverse, List.length_map, hA]
    rw [dif_pos (by rw [hl]; exact h)]
    simp only [hl, Nat.add_sub_cancel]
  · rw [jlab_right u hl i (by omega) hi']
    simp only [jWord, leftWord, adjWord, List.getElem_append, List.length_reverse, List.length_map]
    rw [dif_neg (by rw [hl]; exact h)]
    congr 2
    omega

/-- The R1 centred word with the labels of `u` and centres `pa`. -/
def Wc (pa : Fin (m + 1) → Spacetime) : List (T.labels.carrier × Spacetime) :=
  List.ofFn fun j => (labU u hl j, pa j)

theorem length_Wc (pa : Fin (m + 1) → Spacetime) : (Wc u hl pa).length = m + 1 := by
  simp [Wc]

theorem length_Jw_Wc (A : WightmanTheory H T.labels) (pa pb : Fin (m + 1) → Spacetime) :
    (Jw A (Wc u hl pa) (Wc u hl pb)).length = m + 1 + (m + 1) := by
  rw [length_Jw, length_Wc, length_Wc]

theorem Jw_Wc_left (A : WightmanTheory H T.labels) (pa pb : Fin (m + 1) → Spacetime) (i : ℕ)
    (h : i < m + 1) (hi : i < (Jw A (Wc u hl pa) (Wc u hl pb)).length) :
    (Jw A (Wc u hl pa) (Wc u hl pb))[i] =
      (A.adjointLabel (labU u hl (Fin.rev ⟨i, h⟩)), pa (Fin.rev ⟨i, h⟩),
        conjugateTest ScratchR1.unitTest) := by
  simp only [Jw, ScratchR1.adjC, ScratchR1.unitW, Wc, List.getElem_append, List.getElem_reverse,
    List.getElem_map, List.length_reverse, List.length_map, List.length_ofFn, List.getElem_ofFn]
  rw [dif_pos h]
  congr 3 <;> simp [Fin.rev] <;> omega

theorem Jw_Wc_right (A : WightmanTheory H T.labels) (pa pb : Fin (m + 1) → Spacetime) (i : ℕ)
    (h : m + 1 ≤ i) (hi : i < (Jw A (Wc u hl pa) (Wc u hl pb)).length) :
    (Jw A (Wc u hl pa) (Wc u hl pb))[i] =
      (labU u hl ⟨i - (m + 1), by rw [length_Jw_Wc] at hi; omega⟩,
        pb ⟨i - (m + 1), by rw [length_Jw_Wc] at hi; omega⟩, ScratchR1.unitTest) := by
  simp only [Jw, ScratchR1.adjC, ScratchR1.unitW, Wc, List.getElem_append, List.getElem_reverse,
    List.getElem_map, List.length_reverse, List.length_map, List.length_ofFn, List.getElem_ofFn]
  rw [dif_neg (by omega)]

theorem cLab_Jw_Wc (A : WightmanTheory H T.labels) (hA : A.adjointLabel = T.theory.adjointLabel)
    (pa pb : Fin (m + 1) → Spacetime) :
    ScratchR1.cLab (Jw A (Wc u hl pa) (Wc u hl pb)) = fun k =>
      T.toLabel (tgJ hR u hl (Fin.cast (length_Jw_Wc u hl A pa pb) k)).1
        (tgJ hR u hl (Fin.cast (length_Jw_Wc u hl A pa pb) k)).2 := by
  funext k
  change _ = T.toLabel (tagOf hR _).1 (tagOf hR _).2
  rw [toLabel_tagOf]
  obtain ⟨i, hi⟩ := k
  have hi' : i < m + 1 + (m + 1) := by rw [← length_Jw_Wc u hl A pa pb]; exact hi
  simp only [ScratchR1.cLab, List.get_eq_getElem, Fin.cast_mk]
  by_cases h : i < m + 1
  · rw [Jw_Wc_left u hl A pa pb i h hi, jlab_left u hl i h, hA]
    simp [labU, Fin.rev]
  · rw [Jw_Wc_right u hl A pa pb i (by omega) hi, jlab_right u hl i (by omega) hi']
    rfl

theorem corr_Jw_transport (A : WightmanTheory H T.labels) (σ : Option T.Character)
    (pa pb : Fin (m + 1) → Spacetime) (a b : Fin (m + 1) → ℝ) (s c : ℝ) :
    T.correlation σ (fun k => tgJ hR u hl (Fin.cast (length_Jw_Wc u hl A pa pb) k))
        (eucPt (fun p => c + osTimes (Jw A (Wc u hl pa) (Wc u hl pb)).length (m + 1)
          (List.ofFn a) (List.ofFn b) s p) (ScratchR1.cPts (Jw A (Wc u hl pa) (Wc u hl pb)))) =
      T.correlation σ (tgJ hR u hl)
        (eucPt (cfg s (c, (a, b))) (WithLp.toLp 2 (Fin.append (pa ∘ Fin.rev) pb))) := by
  have h := length_Jw_Wc u hl A pa pb
  rw [corr_cast_pt h]
  have htg : (fun j => tgJ hR u hl (Fin.cast h (Fin.cast h.symm j))) = tgJ hR u hl := by
    funext j; simp
  have ht : (fun j => c + osTimes (Jw A (Wc u hl pa) (Wc u hl pb)).length (m + 1)
      (List.ofFn a) (List.ofFn b) s (Fin.cast h.symm j)) = cfg s (c, (a, b)) := by
    funext j
    rw [← osTimes_eq_cfg]
    congr 1
    simp only [osTimes]
    rw [gapOff_cast h.symm]
  have hp : (WithLp.toLp 2 fun j => (ScratchR1.cPts (Jw A (Wc u hl pa) (Wc u hl pb))).ofLp
      (Fin.cast h.symm j)) = WithLp.toLp 2 (Fin.append (pa ∘ Fin.rev) pb) := by
    congr 1
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · show ((Jw A (Wc u hl pa) (Wc u hl pb)).get (Fin.cast h.symm (Fin.castAdd (m + 1) i))).2.1 = _
      simp only [List.get_eq_getElem, Fin.val_cast, Fin.coe_castAdd]
      rw [Jw_Wc_left u hl A pa pb i i.isLt, Fin.append_left]
      rfl
    · show ((Jw A (Wc u hl pa) (Wc u hl pb)).get (Fin.cast h.symm (Fin.natAdd (m + 1) i))).2.1 = _
      simp only [List.get_eq_getElem, Fin.val_cast, Fin.coe_natAdd]
      rw [Jw_Wc_right u hl A pa pb _ (by omega), Fin.append_right]
      congr 1
      ext; simp
  rw [htg, ht, hp]

/-- Left/right blocks of a configuration and the two reflected diagonals. -/
def zL (z : Points (m + 1 + (m + 1))) : Fin (m + 1) → Spacetime := fun j => z.ofLp (Fin.castAdd (m + 1) j)
def zR (z : Points (m + 1 + (m + 1))) : Fin (m + 1) → Spacetime := fun j => z.ofLp (Fin.natAdd (m + 1) j)
def zA (z : Points (m + 1 + (m + 1))) : Points (m + 1 + (m + 1)) :=
  WithLp.toLp 2 (Fin.append (zL z) (zL z ∘ Fin.rev))
def zB (z : Points (m + 1 + (m + 1))) : Points (m + 1 + (m + 1)) :=
  WithLp.toLp 2 (Fin.append (zR z ∘ Fin.rev) (zR z))

theorem z_eq (z : Points (m + 1 + (m + 1))) :
    WithLp.toLp 2 (Fin.append ((zL z ∘ Fin.rev) ∘ Fin.rev) (zR z)) = z := by
  ext j : 1
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · show Fin.append ((zL z ∘ Fin.rev) ∘ Fin.rev) (zR z) (Fin.castAdd (m + 1) i) = _
    rw [Fin.append_left]; simp [zL]
  · show Fin.append ((zL z ∘ Fin.rev) ∘ Fin.rev) (zR z) (Fin.natAdd (m + 1) i) = _
    rw [Fin.append_right]; rfl

theorem zA_eq (z : Points (m + 1 + (m + 1))) :
    WithLp.toLp 2 (Fin.append ((zL z ∘ Fin.rev) ∘ Fin.rev) (zL z ∘ Fin.rev)) = zA z := by
  simp [zA, Function.comp_def]

/-- **CS in the parametrized variables**, per phase. -/
theorem cs_q (P : Reconstruction.Phases T) (hTL : Reconstruction.TableLaws T) (i : T.Character)
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {a b : Fin (m + 1) → ℝ} (ha : ∀ j, 0 < a j)
    (hb : ∀ j, 0 < b j) (z : Points (m + 1 + (m + 1))) :
    ‖T.correlation (some i) (tgJ hR u hl) (eucPt (cfg s (c, (a, b))) z)‖ ^ 2 ≤
      (T.correlation (some i) (tgJ hR u hl) (eucPt (cfg s (c, (a, a))) (zA z))).re *
      (T.correlation (some i) (tgJ hR u hl) (eucPt (cfg s (c, (b, b))) (zB z))).re ∧
    0 ≤ (T.correlation (some i) (tgJ hR u hl) (eucPt (cfg s (c, (a, a))) (zA z))).re ∧
    0 ≤ (T.correlation (some i) (tgJ hR u hl) (eucPt (cfg s (c, (b, b))) (zB z))).re := by
  set A := (P.phaseTheory i).2
  have hA : A.adjointLabel = T.theory.adjointLabel := (P.source i).commonAdjoint
  have hpa : ∀ x ∈ List.ofFn a, 0 < x := fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; exact ha j
  have hpb : ∀ x ∈ List.ofFn b, 0 < x := fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; exact hb j
  set pa := zL z ∘ Fin.rev
  set pb := zR z
  have h1 := pcs_trans (P.source i) hTL (Wc u hl pa) (Wc u hl pb) (length_Wc u hl pa)
    (length_Wc u hl pb) (List.ofFn a) (List.ofFn b) (by simp) (by simp) hpa hpb hs hc
    _ (cLab_Jw_Wc hR u hl A hA pa pb) _ (cLab_Jw_Wc hR u hl A hA pa pa)
    _ (cLab_Jw_Wc hR u hl A hA pb pb)
  have h2 := pcs_trans (P.source i) hTL (Wc u hl pb) (Wc u hl pa) (length_Wc u hl pb)
    (length_Wc u hl pa) (List.ofFn b) (List.ofFn a) (by simp) (by simp) hpb hpa hs hc
    _ (cLab_Jw_Wc hR u hl A hA pb pa) _ (cLab_Jw_Wc hR u hl A hA pb pb)
    _ (cLab_Jw_Wc hR u hl A hA pa pa)
  rw [corr_Jw_transport, corr_Jw_transport, corr_Jw_transport] at h1 h2
  rw [z_eq] at h1
  rw [zA_eq] at h1
  have hzB : WithLp.toLp 2 (Fin.append (pb ∘ Fin.rev) pb) = zB z := rfl
  rw [hzB] at h1 h2
  exact ⟨h1.1, h1.2, h2.2⟩

end Setup

end R4F


namespace R4F

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P

/-! ## P7c. Concrete two-sided Fubini between phases -/

section Concrete

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (hR : T.Reconstructed)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)

theorem Fc_indep {H H' : HilbertSpace} (A : WightmanTheory H T.labels)
    (A' : WightmanTheory H' T.labels) : Fc u hl A = Fc u hl A' := by
  unfold Fc
  congr 1
  funext j
  obtain ⟨i, hi⟩ := j
  simp only [wTests, List.get_eq_getElem, Fin.cast_mk, jWord, leftWord, adjWord,
    List.getElem_append, List.getElem_reverse, List.getElem_map, List.length_reverse,
    List.length_map]
  split_ifs <;> rfl

/-- The phase-independent joint test. -/
def Fj : Points (m + 1 + (m + 1)) → ℂ := Fc u hl T.theory

/-- Tags of the joint word of a phase. -/
def tgP {H : HilbertSpace} (A : WightmanTheory H T.labels) :
    Fin (jWord u u (A := A)).length → T.Tag :=
  fun k => tgJ hR u hl (Fin.cast (R4H.hN u hl) k)

theorem htgP {H : HilbertSpace} (A : WightmanTheory H T.labels)
    (hA : A.adjointLabel = T.theory.adjointLabel) :
    wLabels (jWord u u (A := A)) = fun k => T.toLabel (tgP hR u hl A k).1 (tgP hR u hl A k).2 := by
  funext k
  rw [wLabels_jWord_eq u hl A hA k]
  exact (toLabel_tagOf hR _).symm

theorem tgc_tgP {H : HilbertSpace} (A : WightmanTheory H T.labels) :
    tgc u hl A (tgP hR u hl A) = tgJ hR u hl := by
  funext j; simp [tgc, tgP]

variable (P : Reconstruction.Phases T) (hTL : Reconstruction.TableLaws T)
  (G : (Fin (m + 1) → ℝ) → ℂ) (h : ℝ → ℂ)

include hR hTL in
/-- **Per phase, the heat form as an integral in the parametrized variables.** -/
theorem heat_q (i : T.Character) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) (hFc : HasCompactSupport (Fj u hl))
    {s : ℝ} (hs : 0 < s) :
    inner ℂ (Psi (P.phaseTheory i).2 u m G) (heatOp (P.phaseTheory i).2 s (Psi (P.phaseTheory i).2 u m G)) =
      ∫ q : E m × Points (m + 1 + (m + 1)),
        dens4 h G (Fj u hl) q * T.correlation (some i) (tgJ hR u hl) (eucPt (cfg s q.1) q.2) := by
  set A := (P.phaseTheory i).2
  have hA : A.adjointLabel = T.theory.adjointLabel := (P.source i).commonAdjoint
  rw [inner_Psi_heat (P.source i) u hl G hG.continuous hGc hGg hs,
    integral_Yk_eq_E (P.source i) u hl G h hTL (tgP hR u hl A) (htgP hR u hl A hA) hGg hhpos h1 hs]
  unfold Qχ
  rw [tgc_tgP, Fc_indep u hl A T.theory]
  have h4 := integrable_four h G (Fj u hl) s hhc hGc (T.correlation (some i) (tgJ hR u hl))
    (hR.smooth _ _).continuousOn hh hG (continuous_tensorTest _) hFc hGg hs.le
  calc _ = ∫ p : E m, ∫ z : Points (m + 1 + (m + 1)), h p.1 * (starRingEnd ℂ) (G (cumsumL _ p.2.1)) *
          G (cumsumL _ p.2.2) * (T.correlation (some i) (tgJ hR u hl) (eucPt (cfg s p) z) *
            Fj u hl z) := by
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [Fj]
        rw [← integral_const_mul]
    _ = ∫ (q : E m × Points (m + 1 + (m + 1))), h q.1.1 *
          (starRingEnd ℂ) (G (cumsumL _ q.1.2.1)) * G (cumsumL _ q.1.2.2) *
            (T.correlation (some i) (tgJ hR u hl) (eucPt (cfg s q.1) q.2) * Fj u hl q.2)
              ∂(volume.prod volume) :=
        (integral_prod _ h4).symm
    _ = _ := by
        rw [← Measure.volume_eq_prod]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        simp only [dens4]
        ring

end Concrete

end R4F


namespace R4F

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P

section Main

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (hR : T.Reconstructed)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)
  (P : Reconstruction.Phases T) (hTL : Reconstruction.TableLaws T)
  (G : (Fin (m + 1) → ℝ) → ℂ) (h : ℝ → ℂ)

theorem integrable_phase_of_continuous [CompactSpace T.Character] [IsFiniteMeasure T.phaseMeasure]
    {f : T.Character → ℂ} (hf : Continuous f) : Integrable f T.phaseMeasure := by
  have := hf.continuousOn.integrableOn_compact (μ := T.phaseMeasure) isCompact_univ
  simpa using this

theorem continuous_reindex (σ : Fin (m + 1 + (m + 1)) → Fin (m + 1 + (m + 1))) :
    Continuous fun z : Points (m + 1 + (m + 1)) => (WithLp.toLp 2 fun j => z.ofLp (σ j) :
      Points (m + 1 + (m + 1))) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (continuous_apply (σ j)).comp (PiLp.continuous_ofLp 2 _))

theorem zA_eq_reindex : (zA (m := m)) = fun z => WithLp.toLp 2 fun j =>
    z.ofLp (Fin.append (Fin.castAdd (m + 1)) (Fin.castAdd (m + 1) ∘ Fin.rev) j) := by
  funext z
  simp only [zA]
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, Fin.append_left]; rfl
  · rw [Fin.append_right, Fin.append_right]; rfl

theorem zB_eq_reindex : (zB (m := m)) = fun z => WithLp.toLp 2 fun j =>
    z.ofLp (Fin.append (Fin.natAdd (m + 1) ∘ Fin.rev) (Fin.natAdd (m + 1)) j) := by
  funext z
  simp only [zB]
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, Fin.append_left]; rfl
  · rw [Fin.append_right, Fin.append_right]; rfl

theorem continuous_zA : Continuous (zA (m := m)) := by
  rw [zA_eq_reindex]; exact continuous_reindex _

theorem continuous_zB : Continuous (zB (m := m)) := by
  rw [zB_eq_reindex]; exact continuous_reindex _

/-- Diagonal configurations attached to a parametrized point. -/
def dA (s : ℝ) (q : E m × Points (m + 1 + (m + 1))) : Points (m + 1 + (m + 1)) :=
  eucPt (cfg s (q.1.1, (q.1.2.1, q.1.2.1))) (zA q.2)
def dB (s : ℝ) (q : E m × Points (m + 1 + (m + 1))) : Points (m + 1 + (m + 1)) :=
  eucPt (cfg s (q.1.1, (q.1.2.2, q.1.2.2))) (zB q.2)

theorem continuous_dA (s : ℝ) : Continuous (dA (m := m) s) := by
  have h1 : Continuous fun q : E m × Points (m + 1 + (m + 1)) =>
      cfg s (q.1.1, (q.1.2.1, q.1.2.1)) := (continuous_cfg (m := m) s).comp (by fun_prop)
  unfold dA
  simp only [eucPt_eq]
  exact (continuous_zA.comp continuous_snd).add ((continuous_tv _).comp
    (h1.sub ((continuous_timesOf _).comp (continuous_zA.comp continuous_snd))))

theorem continuous_dB (s : ℝ) : Continuous (dB (m := m) s) := by
  have h1 : Continuous fun q : E m × Points (m + 1 + (m + 1)) =>
      cfg s (q.1.1, (q.1.2.2, q.1.2.2)) := (continuous_cfg (m := m) s).comp (by fun_prop)
  unfold dB
  simp only [eucPt_eq]
  exact (continuous_zB.comp continuous_snd).add ((continuous_tv _).comp
    (h1.sub ((continuous_timesOf _).comp (continuous_zB.comp continuous_snd))))

theorem inj_cfg {s : ℝ} (hs : 0 ≤ s) (p : E m) (ha : cumsumL _ p.2.1 ∈ Good m)
    (hb : cumsumL _ p.2.2 ∈ Good m) : Function.Injective (cfg s p) := by
  rw [cfg_eq_absT]; exact (absT_strictMono hs _ ha hb).injective

theorem sep_of_good {s : ℝ} (hs : 0 ≤ s) (q : E m × Points (m + 1 + (m + 1)))
    (ha : cumsumL _ q.1.2.1 ∈ Good m) (hb : cumsumL _ q.1.2.2 ∈ Good m) :
    eucPt (cfg s q.1) q.2 ∈ WilsonFamily.separated _ ∧ dA s q ∈ WilsonFamily.separated _ ∧
      dB s q ∈ WilsonFamily.separated _ :=
  ⟨eucPt_mem_separated (inj_cfg hs q.1 ha hb) _,
    eucPt_mem_separated (inj_cfg hs (q.1.1, (q.1.2.1, q.1.2.1)) ha ha) _,
    eucPt_mem_separated (inj_cfg hs (q.1.1, (q.1.2.2, q.1.2.2)) hb hb) _⟩

include hR hTL in
/-- **P7. Fubini between phases for the heat form.** -/
theorem integral_heat_phases (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) (hFc : HasCompactSupport (Fj u hl))
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun i => inner ℂ (Psi (P.phaseTheory i).2 u m G)
      (heatOp (P.phaseTheory i).2 s (Psi (P.phaseTheory i).2 u m G))) T.phaseMeasure ∧
    ∫ i, inner ℂ (Psi (P.phaseTheory i).2 u m G)
      (heatOp (P.phaseTheory i).2 s (Psi (P.phaseTheory i).2 u m G)) ∂T.phaseMeasure =
      ∫ x, tsFun h G (Fj u hl) s x * T.correlation none (tgJ hR u hl) x := by
  haveI := hR.normalized
  haveI := T.characterCompact
  haveI := T.characterBorel
  set F := dens4 h G (Fj u hl) with hFdef
  set S : T.Character → E m × Points (m + 1 + (m + 1)) → ℂ :=
    fun i q => T.correlation (some i) (tgJ hR u hl) (eucPt (cfg s q.1) q.2) with hSdef
  have hq : (fun i => inner ℂ (Psi (P.phaseTheory i).2 u m G)
      (heatOp (P.phaseTheory i).2 s (Psi (P.phaseTheory i).2 u m G))) =
      fun i => ∫ q, F q * S i q := by
    funext i; exact heat_q hR u hl P hTL G h i hh hhc hhpos h1 hG hGc hGg hFc hs
  rw [hq]
  have hF : Continuous (Fj u hl) := continuous_tensorTest _
  -- where the density is nonzero, everything is good
  have hgood : ∀ q, F q ≠ 0 → 0 < q.1.1 ∧ cumsumL _ q.1.2.1 ∈ Good m ∧ cumsumL _ q.1.2.2 ∈ Good m := by
    intro q hq0
    simp only [hFdef, dens4, ne_eq, mul_eq_zero, map_eq_zero, not_or] at hq0
    exact ⟨hhpos (subset_tsupport _ hq0.1.1.1), hGg (subset_tsupport _ hq0.1.1.2),
      hGg (subset_tsupport _ hq0.1.2)⟩
  set D : T.Character → E m × Points (m + 1 + (m + 1)) → ℝ := fun i q =>
    if F q = 0 then 0 else (T.correlation (some i) (tgJ hR u hl) (dA s q)).re with hDdef
  set Ed : T.Character → E m × Points (m + 1 + (m + 1)) → ℝ := fun i q =>
    if F q = 0 then 0 else (T.correlation (some i) (tgJ hR u hl) (dB s q)).re with hEdef
  have hcsq : ∀ i q, F q ≠ 0 → ‖S i q‖ ^ 2 ≤ D i q * Ed i q ∧ 0 ≤ D i q ∧ 0 ≤ Ed i q := by
    intro i q hq0
    obtain ⟨hc, ha, hb⟩ := hgood q hq0
    have := cs_q hR u hl P hTL i hs hc (pos_of_cs_good ha) (pos_of_cs_good hb) q.2
    simp only [hDdef, hEdef, if_neg hq0, hSdef]
    exact this
  have hD0 : ∀ i q, 0 ≤ D i q := fun i q => by
    by_cases hq0 : F q = 0
    · simp [hDdef, hq0]
    · exact (hcsq i q hq0).2.1
  have hE0 : ∀ i q, 0 ≤ Ed i q := fun i q => by
    by_cases hq0 : F q = 0
    · simp [hEdef, hq0]
    · exact (hcsq i q hq0).2.2
  -- continuity in the phase
  have hcontS : ∀ q, F q ≠ 0 → Continuous fun i => S i q := fun q hq0 => by
    obtain ⟨-, ha, hb⟩ := hgood q hq0
    exact hR.characterContinuity _ _ (sep_of_good hs.le q ha hb).1
  have hsec : ∀ q, Continuous fun i => F q * S i q := fun q => by
    by_cases hq0 : F q = 0
    · simp only [hq0, zero_mul]; exact continuous_const
    · exact continuous_const.mul (hcontS q hq0)
  have hDi : ∀ q, Integrable (fun i => D i q) T.phaseMeasure := fun q => by
    by_cases hq0 : F q = 0
    · simp only [hDdef, hq0, if_true]; exact integrable_const _
    · obtain ⟨-, ha, hb⟩ := hgood q hq0
      simp only [hDdef, if_neg hq0]
      exact (integrable_phase_of_continuous (hR.characterContinuity _ _
        (sep_of_good hs.le q ha hb).2.1)).re
  have hEi : ∀ q, Integrable (fun i => Ed i q) T.phaseMeasure := fun q => by
    by_cases hq0 : F q = 0
    · simp only [hEdef, hq0, if_true]; exact integrable_const _
    · obtain ⟨-, ha, hb⟩ := hgood q hq0
      simp only [hEdef, if_neg hq0]
      exact (integrable_phase_of_continuous (hR.characterContinuity _ _
        (sep_of_good hs.le q ha hb).2.2)).re
  -- the bound from the mixture on the diagonals
  have hFcs : HasCompactSupport F := by
    have := hasCompactSupport_four h G (Fj u hl) s hhc hGc (fun _ => (1 : ℂ)) hFc
    simpa [hFdef] using this
  have hK := hFcs.isCompact
  have hKg : ∀ q ∈ tsupport F, cumsumL _ q.1.2.1 ∈ Good m ∧ cumsumL _ q.1.2.2 ∈ Good m :=
    fun q hq => ⟨hGg (tsupport_dens4 h G (Fj u hl) hq).1, hGg (tsupport_dens4 h G (Fj u hl) hq).2⟩
  have hfA : ContinuousOn (fun q => (T.correlation none (tgJ hR u hl) (dA s q)).re) (tsupport F) :=
    Complex.continuous_re.comp_continuousOn ((hR.smooth none _).continuousOn.comp
      (continuous_dA s).continuousOn fun q hq =>
        (sep_of_good hs.le q (hKg q hq).1 (hKg q hq).2).2.1)
  have hfB : ContinuousOn (fun q => (T.correlation none (tgJ hR u hl) (dB s q)).re) (tsupport F) :=
    Complex.continuous_re.comp_continuousOn ((hR.smooth none _).continuousOn.comp
      (continuous_dB s).continuousOn fun q hq =>
        (sep_of_good hs.le q (hKg q hq).1 (hKg q hq).2).2.2)
  obtain ⟨MA, hMA⟩ := hK.exists_bound_of_continuousOn hfA
  obtain ⟨MB, hMB⟩ := hK.exists_bound_of_continuousOn hfB
  have hmixA : ∀ q, F q ≠ 0 → ∫ i, D i q ∂T.phaseMeasure =
      (T.correlation none (tgJ hR u hl) (dA s q)).re := fun q hq0 => by
    obtain ⟨-, ha, hb⟩ := hgood q hq0
    simp only [hDdef, if_neg hq0]
    have hre := integral_re (integrable_phase_of_continuous (hR.characterContinuity (tgJ hR u hl) _
      (sep_of_good hs.le q ha hb).2.1))
    simp only [RCLike.re_to_complex] at hre
    rw [hre, hR.mixture _ _ (sep_of_good hs.le q ha hb).2.1]
  have hmixB : ∀ q, F q ≠ 0 → ∫ i, Ed i q ∂T.phaseMeasure =
      (T.correlation none (tgJ hR u hl) (dB s q)).re := fun q hq0 => by
    obtain ⟨-, ha, hb⟩ := hgood q hq0
    simp only [hEdef, if_neg hq0]
    have hre := integral_re (integrable_phase_of_continuous (hR.characterContinuity (tgJ hR u hl) _
      (sep_of_good hs.le q ha hb).2.2))
    simp only [RCLike.re_to_complex] at hre
    rw [hre, hR.mixture _ _ (sep_of_good hs.le q ha hb).2.2]
  have hb : ∀ q, F q ≠ 0 → ∫ i, D i q ∂T.phaseMeasure + ∫ i, Ed i q ∂T.phaseMeasure ≤ MA + MB := by
    intro q hq0
    have hqK : q ∈ tsupport F := subset_tsupport _ hq0
    rw [hmixA q hq0, hmixB q hq0]
    have h1 := (Real.le_norm_self _).trans (hMA q hqK)
    have h2 := (Real.le_norm_self _).trans (hMB q hqK)
    linarith
  -- joint measurability (Carathéodory)
  have hmeas : Measurable fun p : T.Character × (E m × Points (m + 1 + (m + 1))) => F p.2 * S p.1 p.2 :=
    measurable_caratheodory (fun i q => F q * S i q)
      (fun i => continuous_four h G (Fj u hl) s (T.correlation (some i) (tgJ hR u hl))
        (hR.smooth _ _).continuousOn hh hG hF hGg hs.le) hsec
  have hFi : Integrable F (volume : Measure (E m × Points (m + 1 + (m + 1)))) :=
    (continuous_dens4 h G (Fj u hl) hh hG hF).integrable_of_hasCompactSupport (μ := volume) hFcs
  have hint := integrable_prod_cs' T.phaseMeasure volume S F hmeas.aestronglyMeasurable
    (fun q => (hsec q).aestronglyMeasurable) hFi D Ed hD0 hE0 (fun i q hq0 => (hcsq i q hq0).1)
    hDi hEi hb
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_swap_cs' T.phaseMeasure volume S F hmeas.aestronglyMeasurable
    (fun q => (hsec q).aestronglyMeasurable) hFi D Ed hD0 hE0 (fun i q hq0 => (hcsq i q hq0).1)
    hDi hEi hb]
  -- the mixture inside, then the generic identity for `S_none`
  have hmixS : ∀ q, F q * ∫ i, S i q ∂T.phaseMeasure =
      F q * T.correlation none (tgJ hR u hl) (eucPt (cfg s q.1) q.2) := fun q => by
    by_cases hq0 : F q = 0
    · simp [hq0]
    · obtain ⟨-, ha, hb⟩ := hgood q hq0
      rw [hR.mixture _ _ (sep_of_good hs.le q ha hb).1]
  simp_rw [hmixS]
  rw [← integral_generic h G (Fj u hl) s hhc hGc _ (hR.smooth none _).continuousOn hh hG hF hFc
    hGg hs.le]
  have h4 := integrable_four h G (Fj u hl) s hhc hGc (T.correlation none (tgJ hR u hl))
    (hR.smooth _ _).continuousOn hh hG hF hFc hGg hs.le
  calc _ = ∫ (q : E m × Points (m + 1 + (m + 1))), h q.1.1 *
          (starRingEnd ℂ) (G (cumsumL _ q.1.2.1)) * G (cumsumL _ q.1.2.2) *
            (T.correlation none (tgJ hR u hl) (eucPt (cfg s q.1) q.2) * Fj u hl q.2)
              ∂(volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        simp only [hFdef, dens4]
        ring
    _ = _ := by
        rw [integral_prod _ h4]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only
        rw [← integral_const_mul]

end Main

end R4F



namespace R4F

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V

/-! ## P7e. One-sided (vacuum) Fubini between phases -/

section Vac

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (hR : T.Reconstructed)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)

def tg1 : Fin (m + 1) → T.Tag := fun j => tagOf hR (labU u hl j)

theorem Fc1_indep {H H' : HilbertSpace} (A : WightmanTheory H T.labels)
    (A' : WightmanTheory H' T.labels) : Fc1 u hl A = Fc1 u hl A' := by
  unfold Fc1
  congr 1

def F1 : Points (m + 1) → ℂ := Fc1 u hl T.theory

variable {H : HilbertSpace}

def tgV (A : WightmanTheory H T.labels) : Fin (jWord [] u (A := A)).length → T.Tag :=
  fun k => tg1 hR u hl (Fin.cast (hN1 u hl) k)

theorem htgV (A : WightmanTheory H T.labels) :
    wLabels (jWord [] u (A := A)) = fun k => T.toLabel (tgV hR u hl A k).1 (tgV hR u hl A k).2 := by
  funext k
  change _ = T.toLabel (tagOf hR _).1 (tagOf hR _).2
  rw [toLabel_tagOf]
  obtain ⟨i, hi⟩ := k
  simp [wLabels, jWord, leftWord, adjWord, labU]

theorem tgc1_tgV (A : WightmanTheory H T.labels) : tgc1 u hl A (tgV hR u hl A) = tg1 hR u hl := by
  funext j; simp [tgc1, tgV]

theorem length_Jw0 (A : WightmanTheory H T.labels) (pb : Fin (m + 1) → Spacetime) :
    (Jw A [] (Wc u hl pb)).length = m + 1 := by
  rw [length_Jw, length_Wc]; simp

theorem Jw0_get (A : WightmanTheory H T.labels) (pb : Fin (m + 1) → Spacetime) (i : ℕ)
    (hi : i < (Jw A [] (Wc u hl pb)).length) :
    (Jw A [] (Wc u hl pb))[i] = (labU u hl ⟨i, by rw [length_Jw0] at hi; exact hi⟩,
      pb ⟨i, by rw [length_Jw0] at hi; exact hi⟩, ScratchR1.unitTest) := by
  simp only [Jw, ScratchR1.adjC, ScratchR1.unitW, Wc, List.map_nil, List.reverse_nil,
    List.nil_append, List.getElem_map, List.getElem_ofFn]

theorem cLab_Jw0 (A : WightmanTheory H T.labels) (pb : Fin (m + 1) → Spacetime) :
    ScratchR1.cLab (Jw A [] (Wc u hl pb)) = fun k =>
      T.toLabel (tg1 hR u hl (Fin.cast (length_Jw0 u hl A pb) k)).1
        (tg1 hR u hl (Fin.cast (length_Jw0 u hl A pb) k)).2 := by
  funext k
  change _ = T.toLabel (tagOf hR _).1 (tagOf hR _).2
  rw [toLabel_tagOf]
  obtain ⟨i, hi⟩ := k
  simp only [ScratchR1.cLab, List.get_eq_getElem, Fin.cast_mk]
  rw [Jw0_get u hl A pb i hi]

/-- Time configuration of the vacuum overlap. -/
def cfg1 (b : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ := fun j => 1 + cumsumL _ b j

theorem corr_Jw0_transport (A : WightmanTheory H T.labels) (σ : Option T.Character)
    (pb : Fin (m + 1) → Spacetime) (b : Fin (m + 1) → ℝ) :
    T.correlation σ (fun k => tg1 hR u hl (Fin.cast (length_Jw0 u hl A pb) k))
        (eucPt (osTimes (Jw A [] (Wc u hl pb)).length 0 [] (List.ofFn b) 1)
          (ScratchR1.cPts (Jw A [] (Wc u hl pb)))) =
      T.correlation σ (tg1 hR u hl) (eucPt (cfg1 b) (WithLp.toLp 2 pb)) := by
  have h := length_Jw0 u hl A pb
  rw [corr_cast_pt h]
  have htg : (fun j => tg1 hR u hl (Fin.cast h (Fin.cast h.symm j))) = tg1 hR u hl := by
    funext j; simp
  have ht : (fun j => osTimes (Jw A [] (Wc u hl pb)).length 0 [] (List.ofFn b) 1
      (Fin.cast h.symm j)) = cfg1 b := by
    funext j
    rw [cfg1, ← osTimes_vac]
    simp only [osTimes]
    rw [gapOff_cast h.symm]
  have hp : (WithLp.toLp 2 fun j => (ScratchR1.cPts (Jw A [] (Wc u hl pb))).ofLp
      (Fin.cast h.symm j)) = WithLp.toLp 2 pb := by
    congr 1
    funext j
    show ((Jw A [] (Wc u hl pb)).get (Fin.cast h.symm j)).2.1 = _
    simp only [List.get_eq_getElem, Fin.val_cast]
    rw [Jw0_get u hl A pb j (by rw [length_Jw0]; exact j.isLt)]
  rw [htg, ht, hp]

/-- The empty configuration value. -/
def c00 (σ : Option T.Character) : ℂ :=
  T.correlation σ (fun k : Fin 0 => k.elim0) (WithLp.toLp 2 fun k : Fin 0 => k.elim0)

theorem corr_00 (A : WightmanTheory H T.labels) (σ : Option T.Character)
    (t00 : Fin (Jw A ([] : List (T.labels.carrier × Spacetime)) []).length → T.Tag) (τ) (y) :
    T.correlation σ t00 (eucPt τ y) = c00 σ := by
  have h : (Jw A ([] : List (T.labels.carrier × Spacetime)) []).length = 0 := by
    rw [length_Jw]; rfl
  rw [corr_cast_pt h, c00]
  congr 1
  · funext k; exact k.elim0
  · ext k : 1; exact k.elim0

def zV (z : Points (m + 1)) : Points (m + 1 + (m + 1)) :=
  WithLp.toLp 2 (Fin.append (z.ofLp ∘ Fin.rev) z.ofLp)

/-- **One-sided CS in the parametrized variables**, per phase. -/
theorem cs1_q (P : Reconstruction.Phases T) (i : T.Character) {b : Fin (m + 1) → ℝ}
    (hb : ∀ j, 0 < b j) (z : Points (m + 1)) :
    ‖T.correlation (some i) (tg1 hR u hl) (eucPt (cfg1 b) z)‖ ^ 2 ≤
      (c00 (some i)).re *
        (T.correlation (some i) (tgJ hR u hl) (eucPt (cfg 1 (0, (b, b))) (zV z))).re ∧
    0 ≤ (c00 (T := T) (some i)).re ∧
    0 ≤ (T.correlation (some i) (tgJ hR u hl) (eucPt (cfg 1 (0, (b, b))) (zV z))).re := by
  set A := (P.phaseTheory i).2
  have hA : A.adjointLabel = T.theory.adjointLabel := (P.source i).commonAdjoint
  have hpb : ∀ x ∈ List.ofFn b, 0 < x := fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx; exact hb j
  set pb := z.ofLp
  have hJ00 : ScratchR1.cLab (Jw A ([] : List (T.labels.carrier × Spacetime)) []) =
      fun k => T.toLabel ((fun k : Fin (Jw A ([] : List (T.labels.carrier × Spacetime)) []).length =>
        (⟨4, T.unitAtFour⟩ : T.Tag)) k).1 ((fun _ => (⟨4, T.unitAtFour⟩ : T.Tag)) k).2 := by
    funext k
    exact absurd k.isLt (by simp [length_Jw])
  obtain ⟨h1, h2⟩ := pcs_vac (P.source i) (Wc u hl pb) (length_Wc u hl pb) (List.ofFn b) (by simp)
    hpb _ (cLab_Jw0 hR u hl A pb) _ hJ00 _ (cLab_Jw_Wc hR u hl A hA pb pb)
  -- diagonal nonnegativity
  obtain ⟨-, h3, -⟩ := ScratchR1.pointwise_cs_wave (P.source i) (Wc u hl pb)
    ([] : List (T.labels.carrier × Spacetime)) (List.ofFn b) [] (by simp [length_Wc]) rfl hpb
    (by simp) one_pos
  have hWb : (ScratchR1.unitW (Wc u hl pb)).length = m + 1 := by
    simp [ScratchR1.unitW, length_Wc]
  simp only [hWb] at h3
  change 0 ≤ ((P.source i).wave (Jw A (Wc u hl pb) (Wc u hl pb)).length
    (gapOff (imagL (osCuts (m + 1) (List.ofFn b) (List.ofFn b) 1)))
    (spatialPoints (ScratchR1.cPts (Jw A (Wc u hl pb) (Wc u hl pb))))
    (ScratchR1.cLab (Jw A (Wc u hl pb) (Wc u hl pb)))).re at h3
  rw [wave_osCuts_corr (P.source i) (m := m + 1) (m' := m + 1) (by simp) (by simp) hpb hpb one_pos
      (by rw [length_Jw_Wc]) _ _ _ (cLab_Jw_Wc hR u hl A hA pb pb)] at h3
  have e0 : ∀ y : Fin ((Jw A (Wc u hl pb) (Wc u hl pb)).length) → ℝ, y = fun p => 0 + y p := by
    intro y; funext p; simp
  rw [corr_Jw0_transport, corr_00] at h1
  rw [corr_00] at h2
  rw [e0 (osTimes _ _ _ _ 1), corr_Jw_transport] at h1 h3
  have hz : WithLp.toLp 2 pb = z := rfl
  have hzV : WithLp.toLp 2 (Fin.append (pb ∘ Fin.rev) pb) = zV z := rfl
  rw [hz] at h1
  rw [hzV] at h1 h3
  exact ⟨h1, h2, h3⟩

end Vac

end R4F


namespace R4F

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V

section VacMain

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (hR : T.Reconstructed)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)
  (P : Reconstruction.Phases T) (G : (Fin (m + 1) → ℝ) → ℂ)

def dens1 (q : (Fin (m + 1) → ℝ) × Points (m + 1)) : ℂ := G (cumsumL _ q.1) * F1 u hl q.2

theorem continuous_cfg1 : Continuous (cfg1 (m := m)) :=
  continuous_pi fun j => continuous_const.add
    ((continuous_apply j).comp (cumsumL (m + 1)).continuous_of_finiteDimensional)

theorem inj_cfg1 {b : Fin (m + 1) → ℝ} (hb : cumsumL _ b ∈ Good m) : Function.Injective (cfg1 b) :=
  StrictMono.injective fun i j hij => by
    simp only [cfg1]; linarith [hb.1 hij]

theorem continuous_reindex' {n n' : ℕ} (σ : Fin n' → Fin n) :
    Continuous fun z : Points n => (WithLp.toLp 2 fun j => z.ofLp (σ j) : Points n') :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (continuous_apply (σ j)).comp (PiLp.continuous_ofLp 2 _))

theorem zV_eq : (zV (m := m)) = fun z => WithLp.toLp 2 fun j =>
    z.ofLp (Fin.append (Fin.rev : Fin (m + 1) → Fin (m + 1)) id j) := by
  funext z
  simp only [zV]
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, Fin.append_left]; rfl
  · rw [Fin.append_right, Fin.append_right]; rfl

theorem continuous_zV : Continuous (zV (m := m)) := by
  rw [zV_eq]; exact continuous_reindex' _

def dV (q : (Fin (m + 1) → ℝ) × Points (m + 1)) : Points (m + 1 + (m + 1)) :=
  eucPt (cfg 1 (0, (q.1, q.1))) (zV q.2)

theorem continuous_dV : Continuous (dV (m := m)) := by
  have h1 : Continuous fun q : (Fin (m + 1) → ℝ) × Points (m + 1) => cfg 1 (0, (q.1, q.1)) :=
    (continuous_cfg (m := m) 1).comp (by fun_prop)
  unfold dV
  simp only [eucPt_eq]
  exact (continuous_zV.comp continuous_snd).add ((continuous_tv _).comp
    (h1.sub ((continuous_timesOf _).comp (continuous_zV.comp continuous_snd))))

theorem continuous_eucPt1 : Continuous fun q : (Fin (m + 1) → ℝ) × Points (m + 1) =>
    eucPt (cfg1 q.1) q.2 := by
  have h1 : Continuous fun q : (Fin (m + 1) → ℝ) × Points (m + 1) => cfg1 q.1 :=
    continuous_cfg1.comp continuous_fst
  simp only [eucPt_eq]
  exact continuous_snd.add ((continuous_tv _).comp (h1.sub ((continuous_timesOf _).comp continuous_snd)))

theorem tsupport_dens1 : tsupport (dens1 u hl G) ⊆ {q | cumsumL _ q.1 ∈ tsupport G} :=
  closure_minimal (fun q hq => by
      simp only [Function.mem_support, dens1, mul_ne_zero_iff] at hq
      exact subset_tsupport _ hq.1)
    ((isClosed_tsupport _).preimage
      ((cumsumL (m + 1)).continuous_of_finiteDimensional.comp continuous_fst))

theorem hasCompactSupport_dens1 (hGc : HasCompactSupport G) (hFc : HasCompactSupport (F1 u hl)) :
    HasCompactSupport (dens1 u hl G) := by
  have hGcs : HasCompactSupport (G ∘ csH (m + 1)) := hGc.comp_homeomorph (csH (m + 1))
  refine HasCompactSupport.intro (hGcs.isCompact.prod hFc.isCompact) ?_
  intro q hq
  simp only [Set.mem_prod, not_and_or] at hq
  rcases hq with hq | hq
  · have h0 := image_eq_zero_of_notMem_tsupport hq
    simp only [Function.comp_apply, csH_apply] at h0
    simp [dens1, h0]
  · simp [dens1, image_eq_zero_of_notMem_tsupport hq]

theorem continuous_one (Sx : Points (m + 1) → ℂ)
    (hS : ContinuousOn Sx (WilsonFamily.separated (m + 1))) (hG : Continuous G)
    (hGg : tsupport G ⊆ Good m) :
    Continuous fun q => dens1 u hl G q * Sx (eucPt (cfg1 q.1) q.2) := by
  have h1 : Continuous fun q : (Fin (m + 1) → ℝ) × Points (m + 1) => cfg1 q.1 :=
    continuous_cfg1.comp continuous_fst
  have hd : Continuous (dens1 u hl G) :=
    (hG.comp ((cumsumL (m + 1)).continuous_of_finiteDimensional.comp continuous_fst)).mul
      ((continuous_tensorTest _).comp continuous_snd)
  refine continuous_mul_of_tsupport ((isOpen_injective _).preimage h1) hd
    (hS.comp continuous_eucPt1.continuousOn fun q hq => eucPt_mem_separated hq q.2)
    ((tsupport_dens1 u hl G).trans fun q hq => inj_cfg1 (hGg hq))

include hR in
/-- Per phase, the vacuum overlap as an integral in the parametrized variables. -/
theorem vac_q (i : T.Character) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (hFc : HasCompactSupport (F1 u hl)) :
    inner ℂ (P.phaseTheory i).2.fields.vacuum.1 (Psi (P.phaseTheory i).2 u m G) =
      ∫ q, dens1 u hl G q * T.correlation (some i) (tg1 hR u hl) (eucPt (cfg1 q.1) q.2) := by
  set A := (P.phaseTheory i).2
  rw [inner_vac_Psi (P.source i) u hl G hG.continuous hGc hGg (tgV hR u hl A) (htgV hR u hl A)]
  unfold Q1
  rw [tgc1_tgV, Fc1_indep u hl A T.theory]
  have hI : Integrable (fun q : (Fin (m + 1) → ℝ) × Points (m + 1) =>
      G (cumsumL _ q.1) * (T.correlation (some i) (tg1 hR u hl) (eucPt (cfg1 q.1) q.2) * F1 u hl q.2))
      (volume.prod volume) := by
    have h2 := (continuous_one u hl G _ (hR.smooth (some i) (tg1 hR u hl)).continuousOn hG.continuous
      hGg).integrable_of_hasCompactSupport (μ := volume)
      ((hasCompactSupport_dens1 u hl G hGc hFc).mul_right)
    rw [Measure.volume_eq_prod] at h2
    exact h2.congr (Eventually.of_forall fun q => by simp only [dens1]; ring)
  calc _ = ∫ b, ∫ z, G (cumsumL _ b) *
          (T.correlation (some i) (tg1 hR u hl) (eucPt (cfg1 b) z) * F1 u hl z) := by
        refine integral_congr_ae (Eventually.of_forall fun b => ?_)
        simp only [F1]
        rw [← integral_const_mul]
        rfl
    _ = ∫ (q : (Fin (m + 1) → ℝ) × Points (m + 1)), G (cumsumL _ q.1) *
          (T.correlation (some i) (tg1 hR u hl) (eucPt (cfg1 q.1) q.2) * F1 u hl q.2)
            ∂(volume.prod volume) := (integral_prod _ hI).symm
    _ = _ := by
        rw [← Measure.volume_eq_prod]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        simp only [dens1]; ring

end VacMain

end R4F


namespace R4F

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V

section VacFubini

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (hR : T.Reconstructed)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)
  (P : Reconstruction.Phases T) (G : (Fin (m + 1) → ℝ) → ℂ)

theorem sep00 : (WithLp.toLp 2 fun k : Fin 0 => k.elim0 : Points 0) ∈ WilsonFamily.separated 0 :=
  fun a => a.elim0

include hR in
/-- **P7'. Fubini between phases for the vacuum overlap.** -/
theorem integral_vac_phases (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (hFc : HasCompactSupport (F1 u hl)) :
    Integrable (fun i => inner ℂ (P.phaseTheory i).2.fields.vacuum.1
      (Psi (P.phaseTheory i).2 u m G)) T.phaseMeasure ∧
    ∫ i, inner ℂ (P.phaseTheory i).2.fields.vacuum.1 (Psi (P.phaseTheory i).2 u m G) ∂T.phaseMeasure =
      ∫ x, tmFun G (F1 u hl) x * T.correlation none (tg1 hR u hl) x := by
  haveI := hR.normalized
  haveI := T.characterCompact
  haveI := T.characterBorel
  set F := dens1 u hl G with hFdef
  set S : T.Character → (Fin (m + 1) → ℝ) × Points (m + 1) → ℂ :=
    fun i q => T.correlation (some i) (tg1 hR u hl) (eucPt (cfg1 q.1) q.2) with hSdef
  have hq : (fun i => inner ℂ (P.phaseTheory i).2.fields.vacuum.1 (Psi (P.phaseTheory i).2 u m G)) =
      fun i => ∫ q, F q * S i q := by
    funext i; exact vac_q hR u hl P G i hG hGc hGg hFc
  rw [hq]
  have hgood : ∀ q : (Fin (m + 1) → ℝ) × Points (m + 1), F q ≠ 0 → cumsumL _ q.1 ∈ Good m := by
    intro q hq0
    simp only [hFdef, dens1, ne_eq, mul_eq_zero, not_or] at hq0
    exact hGg (subset_tsupport _ hq0.1)
  have hsepS : ∀ q : (Fin (m + 1) → ℝ) × Points (m + 1), cumsumL _ q.1 ∈ Good m → eucPt (cfg1 q.1) q.2 ∈ WilsonFamily.separated _ :=
    fun q hb => eucPt_mem_separated (inj_cfg1 hb) _
  have hsepV : ∀ q : (Fin (m + 1) → ℝ) × Points (m + 1), cumsumL _ q.1 ∈ Good m → dV q ∈ WilsonFamily.separated _ :=
    fun q hb => eucPt_mem_separated (inj_cfg zero_le_one (0, (q.1, q.1)) hb hb) _
  set D : T.Character → (Fin (m + 1) → ℝ) × Points (m + 1) → ℝ := fun i q =>
    if F q = 0 then 0 else (c00 (T := T) (some i)).re with hDdef
  set Ed : T.Character → (Fin (m + 1) → ℝ) × Points (m + 1) → ℝ := fun i q =>
    if F q = 0 then 0 else (T.correlation (some i) (tgJ hR u hl) (dV q)).re with hEdef
  have hcsq : ∀ (i : T.Character) (q : (Fin (m + 1) → ℝ) × Points (m + 1)), F q ≠ 0 → ‖S i q‖ ^ 2 ≤ D i q * Ed i q ∧ 0 ≤ D i q ∧ 0 ≤ Ed i q := by
    intro i q hq0
    have := cs1_q hR u hl P i (pos_of_cs_good (hgood q hq0)) q.2
    simp only [hDdef, hEdef, if_neg hq0, hSdef, dV]
    exact this
  have hD0 : ∀ (i : T.Character) (q : (Fin (m + 1) → ℝ) × Points (m + 1)), 0 ≤ D i q := fun i q => by
    by_cases hq0 : F q = 0
    · simp [hDdef, hq0]
    · exact (hcsq i q hq0).2.1
  have hE0 : ∀ (i : T.Character) (q : (Fin (m + 1) → ℝ) × Points (m + 1)), 0 ≤ Ed i q := fun i q => by
    by_cases hq0 : F q = 0
    · simp [hEdef, hq0]
    · exact (hcsq i q hq0).2.2
  have hc00 : Continuous fun i : T.Character => c00 (T := T) (some i) :=
    hR.characterContinuity _ _ sep00
  have hsec : ∀ q : (Fin (m + 1) → ℝ) × Points (m + 1), Continuous fun i => F q * S i q := fun q => by
    by_cases hq0 : F q = 0
    · simp only [hq0, zero_mul]; exact continuous_const
    · exact continuous_const.mul (hR.characterContinuity _ _ (hsepS q (hgood q hq0)))
  have hDi : ∀ q : (Fin (m + 1) → ℝ) × Points (m + 1), Integrable (fun i => D i q) T.phaseMeasure := fun q => by
    by_cases hq0 : F q = 0
    · simp only [hDdef, hq0, if_true]; exact integrable_const _
    · simp only [hDdef, if_neg hq0]
      exact (integrable_phase_of_continuous hc00).re
  have hEi : ∀ q : (Fin (m + 1) → ℝ) × Points (m + 1), Integrable (fun i => Ed i q) T.phaseMeasure := fun q => by
    by_cases hq0 : F q = 0
    · simp only [hEdef, hq0, if_true]; exact integrable_const _
    · simp only [hEdef, if_neg hq0]
      exact (integrable_phase_of_continuous (hR.characterContinuity _ _
        (hsepV q (hgood q hq0)))).re
  have hFcs : HasCompactSupport F := hasCompactSupport_dens1 u hl G hGc hFc
  have hK := hFcs.isCompact
  have hKg : ∀ q ∈ tsupport F, cumsumL _ q.1 ∈ Good m := fun q hq => hGg (tsupport_dens1 u hl G hq)
  have hfB : ContinuousOn (fun q => (T.correlation none (tgJ hR u hl) (dV q)).re) (tsupport F) :=
    Complex.continuous_re.comp_continuousOn ((hR.smooth none _).continuousOn.comp
      continuous_dV.continuousOn fun q hq => hsepV q (hKg q hq))
  obtain ⟨MB, hMB⟩ := hK.exists_bound_of_continuousOn hfB
  have hmixA : ∀ q : (Fin (m + 1) → ℝ) × Points (m + 1), F q ≠ 0 → ∫ i, D i q ∂T.phaseMeasure = (c00 (T := T) none).re := fun q hq0 => by
    simp only [hDdef, if_neg hq0]
    have hre := integral_re (integrable_phase_of_continuous hc00)
    simp only [RCLike.re_to_complex] at hre
    rw [hre]; unfold c00; rw [hR.mixture _ _ sep00]
  have hmixB : ∀ q : (Fin (m + 1) → ℝ) × Points (m + 1), F q ≠ 0 → ∫ i, Ed i q ∂T.phaseMeasure =
      (T.correlation none (tgJ hR u hl) (dV q)).re := fun q hq0 => by
    simp only [hEdef, if_neg hq0]
    have hre := integral_re (integrable_phase_of_continuous (hR.characterContinuity (tgJ hR u hl) _
      (hsepV q (hgood q hq0))))
    simp only [RCLike.re_to_complex] at hre
    rw [hre, hR.mixture _ _ (hsepV q (hgood q hq0))]
  have hb : ∀ q : (Fin (m + 1) → ℝ) × Points (m + 1), F q ≠ 0 →
      ∫ i, D i q ∂T.phaseMeasure + ∫ i, Ed i q ∂T.phaseMeasure ≤ ‖(c00 (T := T) none).re‖ + MB := by
    intro q hq0
    rw [hmixA q hq0, hmixB q hq0]
    have h2 := (Real.le_norm_self _).trans (hMB q (subset_tsupport _ hq0))
    linarith [Real.le_norm_self (c00 (T := T) none).re]
  have hmeas : Measurable fun p : T.Character × ((Fin (m + 1) → ℝ) × Points (m + 1)) =>
      F p.2 * S p.1 p.2 :=
    measurable_caratheodory (fun i q => F q * S i q)
      (fun i => continuous_one u hl G _ (hR.smooth _ _).continuousOn hG.continuous hGg) hsec
  have hd : Continuous F :=
    (hG.continuous.comp ((cumsumL (m + 1)).continuous_of_finiteDimensional.comp continuous_fst)).mul
      ((continuous_tensorTest _).comp continuous_snd)
  have hFi : Integrable F (volume : Measure ((Fin (m + 1) → ℝ) × Points (m + 1))) :=
    hd.integrable_of_hasCompactSupport (μ := volume) hFcs
  have hint := integrable_prod_cs' T.phaseMeasure volume S F hmeas.aestronglyMeasurable
    (fun q => (hsec q).aestronglyMeasurable) hFi D Ed hD0 hE0 (fun i q hq0 => (hcsq i q hq0).1)
    hDi hEi hb
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_swap_cs' T.phaseMeasure volume S F hmeas.aestronglyMeasurable
    (fun q => (hsec q).aestronglyMeasurable) hFi D Ed hD0 hE0 (fun i q hq0 => (hcsq i q hq0).1)
    hDi hEi hb]
  have hmixS : ∀ q : (Fin (m + 1) → ℝ) × Points (m + 1), F q * ∫ i, S i q ∂T.phaseMeasure =
      F q * T.correlation none (tg1 hR u hl) (eucPt (cfg1 q.1) q.2) := fun q => by
    by_cases hq0 : F q = 0
    · simp [hq0]
    · rw [hR.mixture _ _ (hsepS q (hgood q hq0))]
  simp_rw [hmixS]
  rw [← integral_vac_generic G (F1 u hl) _ (hR.smooth none _).continuousOn hG.continuous hGc hGg
    (continuous_tensorTest _) hFc]
  have hI : Integrable (fun q : (Fin (m + 1) → ℝ) × Points (m + 1) =>
      G (cumsumL _ q.1) * (T.correlation none (tg1 hR u hl) (eucPt (cfg1 q.1) q.2) * F1 u hl q.2))
      (volume.prod volume) := by
    have h2 := (continuous_one u hl G _ (hR.smooth none (tg1 hR u hl)).continuousOn hG.continuous
      hGg).integrable_of_hasCompactSupport (μ := volume) (hFcs.mul_right)
    rw [Measure.volume_eq_prod] at h2
    exact h2.congr (Eventually.of_forall fun q => by simp only [hFdef, dens1]; ring)
  calc _ = ∫ (q : (Fin (m + 1) → ℝ) × Points (m + 1)), G (cumsumL _ q.1) *
          (T.correlation none (tg1 hR u hl) (eucPt (cfg1 q.1) q.2) * F1 u hl q.2)
            ∂(volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        simp only [hFdef, dens1]; ring
    _ = _ := by
        rw [integral_prod _ hI]
        refine integral_congr_ae (Eventually.of_forall fun b => ?_)
        simp only
        rw [← integral_const_mul]
        rfl

end VacFubini

end R4F



namespace R4G

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V R4F

/-! ## P8a. Centred heat, variance, integrated rate -/

section Cent

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}

/-- `heat(x − ⟨Ω,x⟩Ω) = heat(x) − |⟨Ω,x⟩|²`, for any vector. -/
theorem heat_centerL (S : Reconstruction.PhaseSource T χ H A) (x : H.carrier) {s : ℝ}
    (hs : 0 < s) :
    heat A (centerL A.fields.vacuum.1 x) s =
      heat A x s - ‖inner ℂ A.fields.vacuum.1 x‖ ^ 2 := by
  have key : inner ℂ (centerL A.fields.vacuum.1 x) (heatOp A s (centerL A.fields.vacuum.1 x)) =
      inner ℂ x (heatOp A s x) - (starRingEnd ℂ) (inner ℂ A.fields.vacuum.1 x) *
        inner ℂ A.fields.vacuum.1 x := by
    have hΩ1 : inner ℂ A.fields.vacuum.1 A.fields.vacuum.1 = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, S.axioms.w1.domain.normalizedVacuum]; simp
    have hEΩ1 := heatOp_vacuum S hs
    have hsym : ∀ v w : H.carrier, inner ℂ (heatOp A s v) w = inner ℂ v (heatOp A s w) := by
      intro v w
      have := heatCLM_isSymmetric S.axioms.w0 hs v w
      simpa [heatCLM_apply] using this
    rw [centerL_apply]
    generalize A.fields.vacuum.1 = Ω at hΩ1 hEΩ1 hsym ⊢
    have hlin : heatOp A s (x - inner ℂ Ω x • Ω) = heatOp A s x - inner ℂ Ω x • Ω := by
      rw [← heatCLM_apply hs, map_sub, map_smul, heatCLM_apply, heatCLM_apply, hEΩ1]
    have hΩx : inner ℂ Ω (heatOp A s x) = inner ℂ Ω x := by rw [← hsym, hEΩ1]
    have hxΩ : inner ℂ x Ω = (starRingEnd ℂ) (inner ℂ Ω x) := (inner_conj_symm x Ω).symm
    rw [hlin]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hΩ1, hΩx, hxΩ]
    ring
  rw [inner_heatOp S.axioms.w0 hs, inner_heatOp S.axioms.w0 hs, Complex.conj_mul'] at key
  exact_mod_cast key

end Cent

/-- The phase making `c · M` real nonnegative. -/
def phaseC (M : ℂ) : ℂ := if M = 0 then 1 else (starRingEnd ℂ) M / (‖M‖ : ℂ)

theorem norm_phaseC (M : ℂ) : ‖phaseC M‖ = 1 := by
  unfold phaseC
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.2 h)]

theorem phaseC_mul (M : ℂ) : phaseC M * M = (‖M‖ : ℂ) := by
  unfold phaseC
  split_ifs with h
  · simp [h]
  · have hn : (‖M‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]
    ring

theorem re_sub_normSq_le (J M : ℂ) :
    J.re - ‖M‖ ^ 2 ≤ ‖J - (phaseC M * M) * (phaseC M * M)‖ := by
  rw [phaseC_mul]
  refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
  simp [sq, Complex.mul_re]

section Rate

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (hR : T.Reconstructed)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)
  (P : Reconstruction.Phases T) (hTL : Reconstruction.TableLaws T)
  (G : (Fin (m + 1) → ℝ) → ℂ) (h : ℝ → ℂ)

/-- The centred vector in phase `i`. -/
def PsiC (i : T.Character) : (P.phaseTheory i).1.carrier :=
  centerL (P.phaseTheory i).2.fields.vacuum.1 (Psi (P.phaseTheory i).2 u m G)

/-- Unselected heat form `J_s = ∫ t_s · S_none`. -/
def Jh (s : ℝ) : ℂ := ∫ x, tsFun h G (Fj u hl) s x * T.correlation none (tgJ hR u hl) x

/-- Unselected vacuum overlap `M = ∫ t_m · S_none`. -/
def Mv : ℂ := ∫ x, tmFun G (F1 u hl) x * T.correlation none (tg1 hR u hl) x

include hR hTL in
/-- **P8. Integrated centred heat ≤ unselected truncation.** -/
theorem integral_heat_cent_le (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) (hFc : HasCompactSupport (Fj u hl))
    (hF1c : HasCompactSupport (F1 u hl)) {s : ℝ} (hs : 0 < s) :
    Integrable (fun i => heat (P.phaseTheory i).2 (PsiC u P G i) s) T.phaseMeasure ∧
    ∫ i, heat (P.phaseTheory i).2 (PsiC u P G i) s ∂T.phaseMeasure ≤
      (Jh hR u hl G h s).re - ‖Mv hR u hl G‖ ^ 2 := by
  haveI := hR.normalized
  obtain ⟨hqi, hqe⟩ := integral_heat_phases hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hs
  obtain ⟨hmi, hme⟩ := integral_vac_phases hR u hl P G hG hGc hGg hF1c
  set q : T.Character → ℝ := fun i => heat (P.phaseTheory i).2 (Psi (P.phaseTheory i).2 u m G) s
    with hqdef
  set mm : T.Character → ℂ := fun i =>
    inner ℂ (P.phaseTheory i).2.fields.vacuum.1 (Psi (P.phaseTheory i).2 u m G) with hmdef
  set qc : T.Character → ℝ := fun i => heat (P.phaseTheory i).2 (PsiC u P G i) s with hqcdef
  have hinner : ∀ i, inner ℂ (Psi (P.phaseTheory i).2 u m G)
      (heatOp (P.phaseTheory i).2 s (Psi (P.phaseTheory i).2 u m G)) = (q i : ℂ) :=
    fun i => inner_heatOp (P.source i).axioms.w0 hs _
  have hq : Integrable q T.phaseMeasure :=
    hqi.re.congr (Eventually.of_forall fun i => by simp only [hinner, RCLike.re_to_complex, Complex.ofReal_re, hqdef])
  have hcent : ∀ i, qc i = q i - ‖mm i‖ ^ 2 := fun i => heat_centerL (P.source i) _ hs
  have hle : ∀ i, ‖mm i‖ ^ 2 ≤ q i := fun i => by
    have := heat_nonneg' (P.phaseTheory i).2 (PsiC u P G i) s
    have h2 := hcent i
    simp only [hqcdef] at h2
    linarith
  have hm2 : Integrable (fun i => ‖mm i‖ ^ 2) T.phaseMeasure :=
    hq.mono' (hmi.aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle i)
  have hqc : Integrable qc T.phaseMeasure :=
    (hq.sub hm2).congr (Eventually.of_forall fun i => (hcent i).symm)
  refine ⟨hqc, ?_⟩
  have hR5 := ScratchR1.trunc_eq_cent_add_var T.phaseMeasure q qc mm hmi hm2 hq hcent
  have hvar : 0 ≤ ∫ i, ‖mm i - ∫ j, mm j ∂T.phaseMeasure‖ ^ 2 ∂T.phaseMeasure :=
    integral_nonneg fun i => by positivity
  have hJ : ∫ i, q i ∂T.phaseMeasure = (Jh hR u hl G h s).re := by
    have hre := integral_re hqi
    simp only [RCLike.re_to_complex] at hre
    rw [Jh, ← hqe, ← hre]
    exact integral_congr_ae (Eventually.of_forall fun i => by simp only [hinner, Complex.ofReal_re])
  have hM : ∫ i, mm i ∂T.phaseMeasure = Mv hR u hl G := hme
  rw [hJ, hM] at hR5
  rw [hM] at hvar
  linarith

include hR hTL in
/-- **P8'. Unselected truncated decay ⇒ a.e. low-null centred vectors.** -/
theorem ae_low_PsiC (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) (hFc : HasCompactSupport (Fj u hl))
    (hF1c : HasCompactSupport (F1 u hl)) {A Δ : ℝ}
    (hdec : ∀ s : ℝ, 0 < s → ‖Jh hR u hl G h s - (phaseC (Mv hR u hl G) * Mv hR u hl G) *
      (phaseC (Mv hR u hl G) * Mv hR u hl G)‖ ≤ A * Real.exp (-(Δ * s))) :
    ∀ Δ'' < Δ, ∀ᵐ i ∂T.phaseMeasure,
      ((P.phaseTheory i).2.energyMomentum.diagonal (PsiC u P G i)) {p | time p < Δ''} = 0 := by
  haveI := hR.normalized
  haveI := T.characterBorel
  intro Δ'' hlt
  refine ScratchR3.ae_low_null_of_integrated_rate' T.phaseMeasure P.phaseTheory (PsiC u P G)
    (fun i => (P.source i).axioms.w0)
    (fun s hs => (integral_heat_cent_le hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hF1c hs).1)
    hlt (A := A) (Eventually.frequently ?_)
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact (integral_heat_cent_le hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hF1c hs).2.trans
    ((re_sub_normSq_le _ _).trans (hdec s hs))

end Rate

end R4G



namespace R4D

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V R4F

/-! ## P9a. Tests: compact support and smoothness -/

theorem hasCompactSupport_tensorTest {n : ℕ} (k : Fin n → TestFunction)
    (hk : ∀ j, HasCompactSupport (k j : Spacetime → ℂ)) : HasCompactSupport (tensorTest k) := by
  set K : Set (Points n) := (WithLp.toLp 2) '' (Set.pi univ fun j => tsupport (k j : Spacetime → ℂ))
  have hK : IsCompact K :=
    (isCompact_univ_pi fun j => hk j).image (PiLp.continuous_toLp 2 _)
  refine HasCompactSupport.intro hK fun x hx => ?_
  by_contra h0
  apply hx
  refine ⟨x.ofLp, fun j _ => subset_tsupport _ ?_, rfl⟩
  intro hj
  apply h0
  simp only [tensorTest]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hj

theorem contDiff_tensorTest {n : ℕ} (k : Fin n → TestFunction) :
    ContDiff ℝ (⊤ : ℕ∞) (tensorTest k) := by
  unfold tensorTest
  refine contDiff_prod fun j _ => ((k j).smooth ⊤).comp ?_
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Spacetime) j).contDiff

theorem hasCompactSupport_conjugateTest (f : TestFunction) (hf : HasCompactSupport (f : Spacetime → ℂ)) :
    HasCompactSupport (conjugateTest f : Spacetime → ℂ) := by
  have : (conjugateTest f : Spacetime → ℂ) = (starRingEnd ℂ) ∘ f := by
    funext z; exact conjugateTest_apply f z
  rw [this]
  exact hf.comp_left (map_zero _)

variable {Labels : FieldLabels}

theorem cc_bumpWord (n : ℕ) (t : ℕ → ℝ) (u : List (Labels.carrier × TestFunction))
    (hu : ∀ p ∈ u, HasCompactSupport (p.2 : Spacetime → ℂ)) :
    ∀ p ∈ bumpWord n t u, HasCompactSupport (p.2 : Spacetime → ℂ) := by
  induction u generalizing t with
  | nil => simp [bumpWord]
  | cons a u ih =>
    intro p hp
    simp only [bumpWord, List.mem_cons] at hp
    rcases hp with rfl | hp
    · have e : (bumpT n (t 0) a.2 : Spacetime → ℂ) =
          (fun y => ((σb n (time y - t 0) : ℝ) : ℂ)) * (a.2 : Spacetime → ℂ) := by
        funext y; exact bumpT_apply n (t 0) a.2 y
      show HasCompactSupport (bumpT n (t 0) a.2 : Spacetime → ℂ)
      rw [e]
      exact (hu a (List.mem_cons_self ..)).mul_left
    · exact ih _ (fun q hq => hu q (List.mem_cons_of_mem _ hq)) p hp

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem cc_wTests_jWord {H : HilbertSpace} (A : WightmanTheory H T.labels)
    (v u : List (T.labels.carrier × TestFunction))
    (hv : ∀ p ∈ v, HasCompactSupport (p.2 : Spacetime → ℂ))
    (hu : ∀ p ∈ u, HasCompactSupport (p.2 : Spacetime → ℂ))
    (j : Fin (jWord v u (A := A)).length) :
    HasCompactSupport (wTests (jWord v u (A := A)) j : Spacetime → ℂ) := by
  have hmem : (jWord v u (A := A)).get j ∈ jWord v u (A := A) := List.get_mem _ _
  simp only [wTests]
  generalize (jWord v u (A := A)).get j = x at hmem ⊢
  simp only [jWord, leftWord, adjWord, List.mem_append, List.mem_reverse, List.mem_map] at hmem
  rcases hmem with ⟨a, ha, he⟩ | hmem
  · rw [← he]; exact hasCompactSupport_conjugateTest _ (hv a ha)
  · exact hu _ hmem

section Fs

variable (hR : T.Reconstructed) (u : List (T.labels.carrier × TestFunction)) {m : ℕ}
  (hl : u.length = m + 1)

theorem hasCompactSupport_Fj (hu : ∀ p ∈ u, HasCompactSupport (p.2 : Spacetime → ℂ)) :
    HasCompactSupport (Fj u hl (T := T)) :=
  hasCompactSupport_tensorTest _ fun j => cc_wTests_jWord _ u u hu hu _

theorem hasCompactSupport_F1 (hu : ∀ p ∈ u, HasCompactSupport (p.2 : Spacetime → ℂ)) :
    HasCompactSupport (F1 u hl (T := T)) :=
  hasCompactSupport_tensorTest _ fun j => cc_wTests_jWord _ [] u (by simp) hu _

theorem contDiff_Fj : ContDiff ℝ (⊤ : ℕ∞) (Fj u hl (T := T)) := contDiff_tensorTest _

theorem contDiff_F1 : ContDiff ℝ (⊤ : ℕ∞) (F1 u hl (T := T)) := contDiff_tensorTest _

end Fs

/-- Converse of `pos_of_cs_good`. -/
theorem cs_good_of_pos {m : ℕ} {a : Fin (m + 1) → ℝ} (h : ∀ j, 0 < a j) : cumsumL _ a ∈ Good m := by
  have hsucc : ∀ i : Fin m, cumsumL _ a i.succ = cumsumL _ a i.castSucc + a i.succ := by
    intro i
    have e : a i.succ = ∑ k, if k = i.succ then a k else 0 := by simp
    rw [cumsumL_apply, cumsumL_apply, e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = i.succ
    · subst hk; simp [not_le.2 (Fin.castSucc_lt_succ (i := i))]
    · have : k ≤ i.succ ↔ k ≤ i.castSucc := by
        rw [Fin.le_castSucc_iff]; exact ⟨fun h1 => lt_of_le_of_ne h1 hk, le_of_lt⟩
      simp [this, hk]
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, ?_⟩
  · rw [hsucc]; linarith [h i.succ]
  · rw [cumsumL_apply]; simpa [Fin.le_zero_iff] using h 0

end R4D



namespace R4D

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V R4F R4G

/-! ## P9b. Smoothings concentrating at a separation vector -/

section Bumps

variable {m : ℕ}

/-- Bumps of radius `δ/(k+1)` at the origin. -/
def bk (δ : ℝ) (hδ : 0 < δ) (k : ℕ) : ContDiffBump (0 : Fin (m + 1) → ℝ) where
  rIn := δ / (2 * (k + 1))
  rOut := δ / (k + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hk : (0 : ℝ) < k + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hk]
    nlinarith

/-- The smoothing `G_k(σ) = φ_k(cs⁻¹σ − a₀)`. -/
def Gk (a0 : Fin (m + 1) → ℝ) (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (σ : Fin (m + 1) → ℝ) : ℂ :=
  ((bk (m := m) δ hδ k).normed volume ((csH (m + 1)).symm σ - a0) : ℂ)

variable (a0 : Fin (m + 1) → ℝ) (δ : ℝ) (hδ : 0 < δ) (k : ℕ)

theorem Gk_cs (a : Fin (m + 1) → ℝ) :
    Gk a0 δ hδ k (cumsumL _ a) = ((bk (m := m) δ hδ k).normed volume (a - a0) : ℂ) := by
  unfold Gk
  rw [← csH_apply, Homeomorph.symm_apply_apply]

theorem contDiff_Gk : ContDiff ℝ (⊤ : ℕ∞) (Gk a0 δ hδ k) := by
  have e : ⇑(csH (m + 1)).symm =
      ⇑((cumsumL (m + 1)).equivOfDetNeZero (by rw [det_cumsumL]; norm_num)).toContinuousLinearEquiv.symm :=
    rfl
  unfold Gk
  rw [e]
  exact Complex.ofRealCLM.contDiff.comp ((bk (m := m) δ hδ k).contDiff_normed.comp
    ((ContinuousLinearEquiv.contDiff _).sub contDiff_const))

theorem hasCompactSupport_Gk : HasCompactSupport (Gk a0 δ hδ k) := by
  have h1 : HasCompactSupport fun a : Fin (m + 1) → ℝ => ((bk (m := m) δ hδ k).normed volume (a - a0) : ℂ) :=
    (((bk (m := m) δ hδ k).hasCompactSupport_normed (μ := volume)).comp_homeomorph
      (Homeomorph.subRight a0)).comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  exact h1.comp_homeomorph (csH (m + 1)).symm

theorem tsupport_Gk_subset (hball : Metric.closedBall a0 δ ⊆ {a | ∀ j, 0 < a j}) :
    tsupport (Gk a0 δ hδ k) ⊆ Good m := by
  have hcl : IsClosed ((csH (m + 1)).symm ⁻¹' Metric.closedBall a0 δ) :=
    Metric.isClosed_closedBall.preimage (csH (m + 1)).symm.continuous
  have hsub : tsupport (Gk a0 δ hδ k) ⊆ (csH (m + 1)).symm ⁻¹' Metric.closedBall a0 δ := by
    refine closure_minimal (fun σ hσ => ?_) hcl
    simp only [Function.mem_support, Gk, ne_eq, Complex.ofReal_eq_zero] at hσ
    have hb : (csH (m + 1)).symm σ - a0 ∈ Metric.ball (0 : Fin (m + 1) → ℝ) (bk (m := m) δ hδ k).rOut := by
      rw [← (bk (m := m) δ hδ k).support_normed_eq (μ := volume)]; exact hσ
    rw [mem_ball_zero_iff, ← dist_eq_norm] at hb
    simp only [mem_preimage, Metric.mem_closedBall]
    refine hb.le.trans ?_
    show δ / (k + 1) ≤ δ
    exact div_le_self hδ.le (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  intro σ hσ
  have hp := hball (hsub hσ)
  have := cs_good_of_pos hp
  rwa [← csH_apply, Homeomorph.apply_symm_apply] at this

theorem integral_bk_shift : ∫ a, (bk (m := m) δ hδ k).normed volume (a - a0) = 1 := by
  rw [integral_sub_right_eq_self (fun a => (bk (m := m) δ hδ k).normed volume a) a0]
  exact (bk (m := m) δ hδ k).integral_normed

end Bumps

section Approx

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)

include S hl in
/-- **`Ψ_{G_k} → osSharp(u, a₀)`** in each phase. -/
theorem tendsto_Psi_Gk (a0 : Fin (m + 1) → ℝ) (ha0 : ∀ j, 0 < a0 j) (δ : ℝ) (hδ : 0 < δ)
    (hball : Metric.closedBall a0 δ ⊆ {a | ∀ j, 0 < a j}) :
    Tendsto (fun k => Psi A u m (Gk a0 δ hδ k)) atTop (𝓝 (vA A u m a0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hc : ContinuousAt (vA A u m) a0 :=
    (continuousOn_vA S u hl).continuousAt (isOpen_pos.mem_nhds ha0)
  obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_gt (δ / η)
  refine ⟨K, fun k hk => ?_⟩
  have hrad : δ / (k + 1) < η := by
    have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hη] at hK
    nlinarith
  set φ := (bk (m := m) δ hδ k).normed volume with hφ
  have hφi : Integrable fun a : Fin (m + 1) → ℝ => φ (a - a0) :=
    ((bk (m := m) δ hδ k).integrable_normed (μ := volume)).comp_sub_right a0
  have hI1 : Integrable fun a : Fin (m + 1) → ℝ => (φ (a - a0) : ℂ) • vA A u m a := by
    have := integrable_Psi S u hl (Gk a0 δ hδ k) (contDiff_Gk a0 δ hδ k).continuous
      (hasCompactSupport_Gk a0 δ hδ k) (tsupport_Gk_subset a0 δ hδ k hball)
    simpa only [Gk_cs] using this
  have hI2 : Integrable fun a : Fin (m + 1) → ℝ => (φ (a - a0) : ℂ) • vA A u m a0 :=
    hφi.ofReal.smul_const _
  have hPsi : Psi A u m (Gk a0 δ hδ k) = ∫ a, (φ (a - a0) : ℂ) • vA A u m a := by
    unfold Psi; simp only [Gk_cs, hφ]
  have hv0 : vA A u m a0 = ∫ a, (φ (a - a0) : ℂ) • vA A u m a0 := by
    rw [integral_smul_const, integral_complex_ofReal, hφ, integral_bk_shift, Complex.ofReal_one,
      one_smul]
  rw [dist_eq_norm, hPsi, hv0, ← integral_sub hI1 hI2]
  have hb : ∀ a, ‖(φ (a - a0) : ℂ) • vA A u m a - (φ (a - a0) : ℂ) • vA A u m a0‖ ≤
      φ (a - a0) * (ε / 2) := by
    intro a
    rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ((bk (m := m) δ hδ k).nonneg_normed _)]
    by_cases h0 : φ (a - a0) = 0
    · have h0' : (bk (m := m) δ hδ k).normed volume (a - a0) = 0 := h0
      simp [h0, h0']
    · refine mul_le_mul_of_nonneg_left ?_ ((bk (m := m) δ hδ k).nonneg_normed _)
      have hs : a - a0 ∈ Metric.ball (0 : Fin (m + 1) → ℝ) (bk (m := m) δ hδ k).rOut := by
        rw [← (bk (m := m) δ hδ k).support_normed_eq (μ := volume)]; exact h0
      rw [mem_ball_zero_iff, ← dist_eq_norm] at hs
      have := hηc (lt_trans hs hrad)
      rw [dist_eq_norm] at this
      exact this.le
  calc _ ≤ ∫ a, φ (a - a0) * (ε / 2) :=
        norm_integral_le_of_norm_le (hφi.mul_const _) (Eventually.of_forall hb)
    _ = ε / 2 := by rw [integral_mul_const, hφ, integral_bk_shift, one_mul]
    _ < ε := half_lt_self hε

end Approx

/-- Low-null vectors are closed under limits. -/
theorem low_null_of_tendsto {H : HilbertSpace} {Labels : FieldLabels} (A : WightmanTheory H Labels)
    (Δ : ℝ) {ψ : ℕ → H.carrier} {ψ0 : H.carrier} (hψ : Tendsto ψ atTop (𝓝 ψ0))
    (h : ∀ k, A.energyMomentum.diagonal (ψ k) {p | time p < Δ} = 0) :
    A.energyMomentum.diagonal ψ0 {p | time p < Δ} = 0 := by
  rw [ScratchR3.diag_low_eq_zero_iff]
  set Pr := A.energyMomentum.projection {p : Spacetime | time p < Δ}
  exact (isClosed_eq Pr.continuous continuous_const).mem_of_tendsto hψ
    (Eventually.of_forall fun k => (ScratchR3.diag_low_eq_zero_iff A Δ (ψ k)).1 (h k))

end R4D




/-! Scratch (NOT part of the package). Pre-2.8: R2, L¹-continuity of the OS vectors in the
tests, phase by phase. Part 1: the tensor product is L¹-continuous. -/

set_option autoImplicit false

noncomputable section

namespace ScratchR2

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy

theorem integrable_test (h : TestFunction) : Integrable (fun x => h x) := h.integrable

theorem integrable_tensorTest {N : ℕ} (k : Fin N → TestFunction) :
    Integrable (tensorTest k) := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin N => (volume : Measure Spacetime))
    (f := fun p => (k p : Spacetime → ℂ)) fun p => (k p).integrable
  rw [← volume_pi] at h
  exact ((MassGapBridge.Euclid.mp_points N).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).2 h

/-- Mixed tensor: `f` on the first `j` slots, `f'` on the others. -/
def mixT {N : ℕ} (f f' : Fin N → TestFunction) (j : ℕ) (y : Points N) : ℂ :=
  ∏ q : Fin N, (if (q : ℕ) < j then f q else f' q) (y.ofLp q)

/-- The telescoping difference at slot `j`. -/
def dT {N : ℕ} (f f' : Fin N → TestFunction) (j : Fin N) (q : Fin N) : TestFunction :=
  if (q : ℕ) < j then f q else if q = j then f q - f' q else f' q

theorem mixT_succ_sub {N : ℕ} (f f' : Fin N → TestFunction) (j : Fin N) (y : Points N) :
    mixT f f' (j + 1) y - mixT f f' j y = tensorTest (dT f f' j) y := by
  simp only [mixT, tensorTest, dT]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : ∀ q ∈ Finset.univ.erase j,
      (if (q : ℕ) < (j : ℕ) + 1 then f q else f' q) (y.ofLp q) =
        (if (q : ℕ) < j then f q else f' q) (y.ofLp q) := by
    intro q hq
    have hne : q ≠ j := Finset.ne_of_mem_erase hq
    have hne' : (q : ℕ) ≠ j := fun h => hne (Fin.ext h)
    by_cases h : (q : ℕ) < j
    · simp [h, show (q : ℕ) < j + 1 by omega]
    · simp [h, show ¬ (q : ℕ) < j + 1 by omega]
  have hrest' : ∀ q ∈ Finset.univ.erase j,
      (if (q : ℕ) < j then f q else if q = j then f q - f' q else f' q) (y.ofLp q) =
        (if (q : ℕ) < j then f q else f' q) (y.ofLp q) := by
    intro q hq
    have hne : q ≠ j := Finset.ne_of_mem_erase hq
    by_cases h : (q : ℕ) < j
    · simp [h]
    · simp [h, hne]
  rw [Finset.prod_congr rfl hrest, Finset.prod_congr rfl hrest']
  simp only [lt_irrefl, if_false, lt_add_one, if_true, SchwartzMap.sub_apply]
  ring

theorem mixT_zero {N : ℕ} (f f' : Fin N → TestFunction) (y : Points N) :
    mixT f f' 0 y = tensorTest f' y := by
  simp [mixT, tensorTest]

theorem mixT_N {N : ℕ} (f f' : Fin N → TestFunction) (y : Points N) :
    mixT f f' N y = tensorTest f y := by
  simp [mixT, tensorTest]

theorem tensor_sub_eq_sum {N : ℕ} (f f' : Fin N → TestFunction) (y : Points N) :
    tensorTest f y - tensorTest f' y = ∑ j : Fin N, tensorTest (dT f f' j) y := by
  rw [← mixT_N f f' y, ← mixT_zero f f' y, ← Finset.sum_range_sub (fun j => mixT f f' j y),
    ← Fin.sum_univ_eq_sum_range (fun j => mixT f f' (j + 1) y - mixT f f' j y)]
  exact Finset.sum_congr rfl fun j _ => mixT_succ_sub f f' j y

theorem integral_norm_tensorTest {N : ℕ} (k : Fin N → TestFunction) :
    ∫ y, ‖tensorTest k y‖ = ∏ q, ∫ x, ‖k q x‖ := by
  have h : (fun y : Points N => ‖tensorTest k y‖) = fun y => ∏ q, ‖k q (y.ofLp q)‖ := by
    funext y; simp [tensorTest]
  rw [h]
  exact MassGapBridge.Euclid.integral_points_prod (fun q x => ‖k q x‖)

theorem integral_norm_tensor_sub_le {N : ℕ} (f f' : Fin N → TestFunction) :
    ∫ y, ‖tensorTest f y - tensorTest f' y‖ ≤ ∑ j : Fin N, ∏ q, ∫ x, ‖dT f f' j q x‖ := by
  have hint : ∀ j, Integrable fun y => ‖tensorTest (dT f f' j) y‖ :=
    fun j => (integrable_tensorTest _).norm
  calc ∫ y, ‖tensorTest f y - tensorTest f' y‖
      ≤ ∫ y, ∑ j : Fin N, ‖tensorTest (dT f f' j) y‖ := by
        refine integral_mono ((integrable_tensorTest f).sub (integrable_tensorTest f')).norm
          (integrable_finset_sum _ fun j _ => hint j) fun y => ?_
        rw [tensor_sub_eq_sum]
        exact norm_sum_le _ _
    _ = ∑ j : Fin N, ∏ q, ∫ x, ‖dT f f' j q x‖ := by
        rw [integral_finset_sum _ fun j _ => hint j]
        exact Finset.sum_congr rfl fun j _ => integral_norm_tensorTest _

/-- **The tensor product is L¹-continuous.** -/
theorem tendsto_tensor_L1 {N : ℕ} (fn : ℕ → Fin N → TestFunction) (f : Fin N → TestFunction)
    (h : ∀ q, Tendsto (fun n => ∫ x, ‖fn n q x - f q x‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, ‖tensorTest (fn n) y - tensorTest f y‖) atTop (𝓝 0) := by
  have hnorm : ∀ q, Tendsto (fun n => ∫ x, ‖fn n q x‖) atTop (𝓝 (∫ x, ‖f q x‖)) := by
    intro q
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (h q)
    rw [← integral_sub (fn n q).integrable.norm (f q).integrable.norm, Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans (integral_mono
      ((fn n q).integrable.norm.sub (f q).integrable.norm).abs
      ((fn n q).integrable.sub (f q).integrable).norm fun x => ?_)
    have := abs_norm_sub_norm_le (fn n q x) (f q x)
    simpa [SchwartzMap.sub_apply] using this
  have hterm : ∀ j q, Tendsto (fun n => ∫ x, ‖dT (fn n) f j q x‖) atTop
      (𝓝 (if (q : ℕ) < j then ∫ x, ‖f q x‖ else if q = j then 0 else ∫ x, ‖f q x‖)) := by
    intro j q
    by_cases h1 : (q : ℕ) < j
    · simp only [dT, h1, if_true]; exact hnorm q
    · by_cases h2 : q = j
      · subst h2
        simp only [dT, h1, if_false, if_true, SchwartzMap.sub_apply]
        exact h q
      · simp only [dT, h1, h2, if_false]; exact tendsto_const_nhds
  have hsum : Tendsto (fun n => ∑ j : Fin N, ∏ q, ∫ x, ‖dT (fn n) f j q x‖) atTop (𝓝 0) := by
    have : (0 : ℝ) = ∑ j : Fin N, ∏ q : Fin N,
        (if (q : ℕ) < j then ∫ x, ‖f q x‖ else if q = j then 0 else ∫ x, ‖f q x‖) := by
      symm
      refine Finset.sum_eq_zero fun j _ => Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp
    rw [this]
    exact tendsto_finset_sum _ fun j _ => tendsto_finset_prod _ fun q _ => hterm j q
  exact squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun n => integral_norm_tensor_sub_le (fn n) f) hsum


/-! ## Part 2: L¹-continuity of the time-smeared OS vectors (per phase) -/

section OS

open MassGapBridge.Euclid MassGapBridge.Tube

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- Skeleton word: label, limit test, approximating sequence. -/
abbrev SWord (L : FieldLabels) := List (L.carrier × TestFunction × (ℕ → TestFunction))

def pickW {L : FieldLabels} (π : TestFunction × (ℕ → TestFunction) → TestFunction) (w : SWord L) :
    List (L.carrier × TestFunction) := w.map fun t => (t.1, π t.2)

theorem length_pickW {L : FieldLabels} (π : TestFunction × (ℕ → TestFunction) → TestFunction)
    (w : SWord L) : (pickW π w).length = w.length := by simp [pickW]

def conjP (p : TestFunction × (ℕ → TestFunction)) : TestFunction × (ℕ → TestFunction) :=
  (conjugateTest p.1, fun n => conjugateTest (p.2 n))

def adjS (A : WightmanTheory H T.labels) (w : SWord T.labels) : SWord T.labels :=
  (w.map fun t => (A.adjointLabel t.1, conjP t.2)).reverse

/-- The admissible pickers commute with conjugation. -/
def Picker (π : TestFunction × (ℕ → TestFunction) → TestFunction) : Prop :=
  ∀ p, conjugateTest (π p) = π (conjP p)

theorem picker_fst : Picker Prod.fst := fun _ => rfl
theorem picker_seq (n : ℕ) : Picker (fun p => p.2 n) := fun _ => rfl

theorem jWord_pickW {π ρ : TestFunction × (ℕ → TestFunction) → TestFunction} (hπ : Picker π)
    (w : SWord T.labels) :
    jWord (pickW π w) (pickW ρ w) (A := A) = pickW π (adjS A w) ++ pickW ρ w := by
  simp only [jWord, leftWord, adjWord, pickW, adjS, List.map_reverse, List.map_map]
  congr 2
  exact List.map_congr_left fun t _ => by simp [Function.comp, hπ t.2]

def labK (K : SWord T.labels) : Fin K.length → T.labels.carrier := fun p => (K.get p).1

def testK (π ρ : TestFunction × (ℕ → TestFunction) → TestFunction) (m : ℕ) (K : SWord T.labels) :
    Fin K.length → TestFunction :=
  fun p => if (p : ℕ) < m then π (K.get p).2 else ρ (K.get p).2

theorem length_jK (π ρ : TestFunction × (ℕ → TestFunction) → TestFunction) (w : SWord T.labels) :
    (jWord (pickW π w) (pickW ρ w) (A := A)).length = (adjS A w ++ w).length := by
  simp [jWord, leftWord, adjWord, pickW, adjS]

/-- **Gram entry on the common skeleton.** -/
theorem inner_pickW {π ρ : TestFunction × (ℕ → TestFunction) → TestFunction} (hπ : Picker π)
    (w : SWord T.labels) (as : List ℝ) (hlen : as.length = w.length) (has : ∀ a ∈ as, 0 < a) :
    inner ℂ (osVec A (pickW π w) as) (osVec A (pickW ρ w) as) =
      tubeInt S (labK (adjS A w ++ w)) (testK π ρ w.length (adjS A w ++ w))
        (gapOff (imagL (osCuts0 w.length as as))) := by
  have hl : as.length = (pickW π w).length := by rw [length_pickW]; exact hlen
  have hl' : as.length = (pickW ρ w).length := by rw [length_pickW]; exact hlen
  rw [inner_osVec_wave S (pickW π w) (pickW ρ w) as as hl hl' has has]
  simp_rw [wTest_eq_tensor S]
  change tubeInt S _ _ _ = _
  rw [tubeInt_cast S (length_jK (A := A) π ρ w) (labK (adjS A w ++ w)), length_pickW]
  have hA : (adjS A w).length = w.length := by simp [adjS]
  congr 1
  · funext j
    simp only [Function.comp, labK, wLabels, List.get_eq_getElem, Fin.val_cast]
    simp only [jWord, leftWord, adjWord, pickW, adjS, List.getElem_append, List.getElem_map,
      List.length_map, List.length_reverse, List.getElem_reverse]
    split_ifs <;> rfl
  · funext j
    simp only [Function.comp, testK, wTests, List.get_eq_getElem, Fin.val_cast]
    simp only [jWord, leftWord, adjWord, pickW, adjS, List.getElem_append, List.getElem_map,
      List.length_map, List.length_reverse, List.getElem_reverse]
    split_ifs <;> simp_all [hπ _, conjP]
  · funext j
    exact (gapOff_cast _ _ j).symm

end OS

section Conv

open MassGapBridge.Euclid MassGapBridge.Tube

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- Picker by a boolean: approximant (`true`) or limit (`false`). -/
def pk (b : Bool) (n : ℕ) : TestFunction × (ℕ → TestFunction) → TestFunction :=
  if b then fun p => p.2 n else Prod.fst

theorem picker_pk (b : Bool) (n : ℕ) : Picker (pk b n) := by
  cases b
  · exact picker_fst
  · exact picker_seq n

theorem pk_false (n : ℕ) : pk false n = Prod.fst := rfl

theorem conv_adjS (w : SWord T.labels)
    (hconv : ∀ t ∈ w, Tendsto (fun n => ∫ x, ‖t.2.2 n x - t.2.1 x‖) atTop (𝓝 0)) :
    ∀ t ∈ adjS A w ++ w, Tendsto (fun n => ∫ x, ‖t.2.2 n x - t.2.1 x‖) atTop (𝓝 0) := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · simp only [adjS, List.mem_reverse, List.mem_map] at h
    obtain ⟨t0, ht0, rfl⟩ := h
    have : ∀ n, ∫ x, ‖(conjP t0.2).2 n x - (conjP t0.2).1 x‖ = ∫ x, ‖t0.2.2 n x - t0.2.1 x‖ := by
      intro n
      congr 1; funext x
      simp only [conjP, conjugateTest, SchwartzMap.postcompCLM_apply]
      rw [show ∀ a b : ℂ, (Complex.conjCLE : ℂ →L[ℝ] ℂ) a - (Complex.conjCLE : ℂ →L[ℝ] ℂ) b =
        (starRingEnd ℂ) (a - b) from fun a b => by simp [map_sub], Complex.norm_conj]
    simpa [this] using hconv t0 ht0
  · exact hconv t h

theorem slot_conv (K : SWord T.labels)
    (hK : ∀ t ∈ K, Tendsto (fun n => ∫ x, ‖t.2.2 n x - t.2.1 x‖) atTop (𝓝 0))
    (m : ℕ) (bπ bρ : Bool) (q : Fin K.length) :
    Tendsto (fun n => ∫ x, ‖testK (pk bπ n) (pk bρ n) m K q x -
      testK Prod.fst Prod.fst m K q x‖) atTop (𝓝 0) := by
  have hmem := hK (K.get q) (List.get_mem K q)
  simp only [List.get_eq_getElem] at hmem
  simp only [testK, List.get_eq_getElem]
  split_ifs <;> cases bπ <;> cases bρ <;> simp [pk, hmem]

theorem tubeInt_sub_le {N : ℕ} (v : Fin N → T.labels.carrier) {o : Fin N → ℂ} {δ : ℝ}
    (hδ : Separated o δ) {B : ℝ}
    (hB : ∀ x : Points N, ‖S.wave N (cfg x 0 o) (spatialPoints x) v‖ ≤ B)
    (k k' : Fin N → TestFunction) :
    ‖tubeInt S v k o - tubeInt S v k' o‖ ≤ B * ∫ y, ‖tensorTest k y - tensorTest k' y‖ := by
  have hW := continuous_wave_sep S v hδ
  have hi : ∀ k : Fin N → TestFunction,
      Integrable fun x : Points N => S.wave N (cfg x 0 o) (spatialPoints x) v * tensorTest k x :=
    fun k => (ScratchR2.integrable_tensorTest k).bdd_mul hW.aestronglyMeasurable
      (Eventually.of_forall hB)
  unfold tubeInt
  rw [← integral_sub (hi k) (hi k'), ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _)
    (((ScratchR2.integrable_tensorTest k).sub (ScratchR2.integrable_tensorTest k')).norm.const_mul B)
    (Eventually.of_forall fun x => ?_))
  dsimp only
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

include S in
/-- **R2, key lemma: L¹-continuity of the time-smeared OS vectors in the tests**, in each
phase (bound from the phase's own `sliceGrowth`). -/
theorem tendsto_osVec_seq (w : SWord T.labels) (as : List ℝ) (hlen : as.length = w.length)
    (has : ∀ a ∈ as, 0 < a)
    (hconv : ∀ t ∈ w, Tendsto (fun n => ∫ x, ‖t.2.2 n x - t.2.1 x‖) atTop (𝓝 0)) :
    Tendsto (fun n => osVec A (pickW (fun p => p.2 n) w) as) atTop
      (𝓝 (osVec A (pickW Prod.fst w) as)) := by
  set K := adjS A w ++ w with hKdef
  have hn : K.length = w.length + w.length := by simp [hKdef, adjS]
  obtain ⟨δ, hδ⟩ := osCuts0_separated (n := K.length) hlen hlen has has hn
  obtain ⟨B, hB⟩ := exists_wave_sep_bound S (labK K) hδ
  have hK := conv_adjS (A := A) w hconv
  -- Gram entries against the limit entry
  have hG : ∀ bπ bρ : Bool, Tendsto (fun n =>
      ‖inner ℂ (osVec A (pickW (pk bπ n) w) as) (osVec A (pickW (pk bρ n) w) as) -
        inner ℂ (osVec A (pickW Prod.fst w) as) (osVec A (pickW Prod.fst w) as)‖) atTop (𝓝 0) := by
    intro bπ bρ
    have hT := ScratchR2.tendsto_tensor_L1 (fun n => testK (pk bπ n) (pk bρ n) w.length K)
      (testK Prod.fst Prod.fst w.length K) (slot_conv K hK w.length bπ bρ)
    have hT' := hT.const_mul B
    rw [mul_zero] at hT'
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hT'
    rw [inner_pickW S (picker_pk bπ n) w as hlen has, inner_pickW S picker_fst w as hlen has]
    exact tubeInt_sub_le S (labK K) hδ hB _ _
  set x := osVec A (pickW Prod.fst w) as
  set xn := fun n => osVec A (pickW (fun p => p.2 n) w) as
  have hpk : ∀ n, pk true n = fun p : TestFunction × (ℕ → TestFunction) => p.2 n := fun _ => rfl
  have hsq : Tendsto (fun n => ‖xn n - x‖ ^ 2) atTop (𝓝 0) := by
    have h3 := ((hG true true).add (hG false true)).add (hG true false)
    simp only [add_zero, hpk, pk_false] at h3
    refine squeeze_zero (fun _ => by positivity) (fun n => ?_) h3
    have hexp : inner ℂ (xn n - x) (xn n - x) =
        (inner ℂ (xn n) (xn n) - inner ℂ x x) - (inner ℂ x (xn n) - inner ℂ x x) -
          (inner ℂ (xn n) x - inner ℂ x x) := by
      simp only [inner_sub_left, inner_sub_right]; ring
    have hn2 : ‖xn n - x‖ ^ 2 ≤ ‖inner ℂ (xn n - x) (xn n - x)‖ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    refine hn2.trans ?_
    rw [hexp]
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_sub_le _ _).trans le_rfl) le_rfl
  have := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Function.comp_def, Real.sqrt_zero] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine this.congr fun n => ?_
  exact Real.sqrt_sq (norm_nonneg _)

end Conv

/-! ## Part 3: compactly supported tests are enough (totality, per phase) -/

section Cc

open MassGapBridge.Euclid MassGapBridge.Tube
open scoped ContDiff

/-- L¹-approximation of a test by a compactly supported test. -/
theorem exists_cc_approx (h : TestFunction) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : TestFunction, HasCompactSupport (φ : Spacetime → ℂ) ∧ ∫ x, ‖φ x - h x‖ ≤ ε := by
  obtain ⟨g, hg1, hg2, hg3⟩ := MeasureTheory.MemLp.exist_eLpNorm_sub_le (μ := volume)
    ENNReal.one_ne_top le_rfl (h.memLp 1 volume) hε
  refine ⟨hg1.toSchwartzMap hg2, hg1, ?_⟩
  have hfun : (fun x => ‖(hg1.toSchwartzMap hg2) x - h x‖) = fun x => ‖((h : Spacetime → ℂ) - g) x‖ := by
    funext x; rw [← norm_neg]; simp
  have hmeas : AEStronglyMeasurable ((h : Spacetime → ℂ) - g) volume :=
    (h.integrable.sub (hg1.toSchwartzMap hg2).integrable).aestronglyMeasurable
  rw [hfun, integral_norm_eq_lintegral_enorm hmeas, ← eLpNorm_one_eq_lintegral_enorm]
  exact ENNReal.toReal_le_of_le_ofReal hε.le hg3

theorem exists_cc_seq (h : TestFunction) :
    ∃ φ : ℕ → TestFunction, (∀ n, HasCompactSupport (φ n : Spacetime → ℂ)) ∧
      Tendsto (fun n => ∫ x, ‖φ n x - h x‖) atTop (𝓝 0) := by
  choose φ hφ1 hφ2 using fun n : ℕ => exists_cc_approx h (Nat.one_div_pos_of_nat (n := n))
  refine ⟨φ, hφ1, squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) hφ2 ?_⟩
  exact tendsto_one_div_add_atTop_nhds_zero_nat

def ccSeq (h : TestFunction) : ℕ → TestFunction := (exists_cc_seq h).choose

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- Time-smeared OS vectors with compactly supported tests. -/
def ccSet (A : WightmanTheory H T.labels) : Set H.carrier :=
  {x | ∃ (u : List (T.labels.carrier × TestFunction)) (as : List ℝ),
    as.length = u.length ∧ (∀ a ∈ as, 0 < a) ∧
      (∀ p ∈ u, HasCompactSupport (p.2 : Spacetime → ℂ)) ∧ x = osVec A u as}

include S in
theorem osVec_mem_closure_ccSet (u : List (T.labels.carrier × TestFunction)) (as : List ℝ)
    (hlen : as.length = u.length) (has : ∀ a ∈ as, 0 < a) :
    osVec A u as ∈ closure (ccSet A) := by
  set w : SWord T.labels := u.map fun p => (p.1, p.2, ccSeq p.2)
  have hw : pickW Prod.fst w = u := by
    simp only [w, pickW, List.map_map]
    conv_rhs => rw [← List.map_id u]
    rfl
  have hlw : as.length = w.length := by simp [w, hlen]
  have hconv : ∀ t ∈ w, Tendsto (fun n => ∫ x, ‖t.2.2 n x - t.2.1 x‖) atTop (𝓝 0) := by
    intro t ht
    simp only [w, List.mem_map] at ht
    obtain ⟨p, -, rfl⟩ := ht
    exact (exists_cc_seq p.2).choose_spec.2
  have hlim := tendsto_osVec_seq S w as hlw has hconv
  rw [hw] at hlim
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  refine ⟨pickW (fun p => p.2 n) w, as, by rw [length_pickW]; exact hlw, has, ?_, rfl⟩
  intro p hp
  simp only [pickW, w, List.map_map, List.mem_map, Function.comp] at hp
  obtain ⟨q, -, rfl⟩ := hp
  exact (exists_cc_seq q.2).choose_spec.1 n

include S in
/-- **R2: totality of the time-smeared OS vectors with compactly supported tests**, in each
phase. -/
theorem topologicalClosure_span_ccSet :
    (Submodule.span ℂ (ccSet A)).topologicalClosure = ⊤ := by
  have hle : Submodule.span ℂ (osSet A) ≤ (Submodule.span ℂ (ccSet A)).topologicalClosure := by
    rw [Submodule.span_le]
    rintro _ ⟨u, as, hl, hp, rfl⟩
    have h1 := osVec_mem_closure_ccSet S u as hl hp
    have h2 : closure (ccSet A) ⊆ ((Submodule.span ℂ (ccSet A)).topologicalClosure : Set H.carrier) := by
      rw [Submodule.topologicalClosure_coe]
      exact closure_mono Submodule.subset_span
    exact h2 h1
  have h := Submodule.topologicalClosure_minimal _ hle
    (Submodule.isClosed_topologicalClosure _)
  rw [topologicalClosure_span_osSet S] at h
  exact eq_top_iff.2 h

end Cc
end ScratchR2



namespace R4D

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V R4F R4G

/-! ## P9c. From the smoothed family to the sharp countable family -/

section Sharp

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (hR : T.Reconstructed)
  (P : Reconstruction.Phases T) (hTL : Reconstruction.TableLaws T)

/-- The decay hypothesis for one `C_c` word of length `m + 1`, all smoothings `G`. -/
def DecayW (w : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : w.length = m + 1)
    (h : ℝ → ℂ) (Δ : ℝ) : Prop :=
  ∀ G : (Fin (m + 1) → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) G → HasCompactSupport G →
    tsupport G ⊆ Good m → ∃ A : ℝ, ∀ s : ℝ, 0 < s →
      ‖Jh hR w hl G h s - (phaseC (Mv hR w hl G) * Mv hR w hl G) *
        (phaseC (Mv hR w hl G) * Mv hR w hl G)‖ ≤ A * Real.exp (-(Δ * s))

include hTL in
/-- **P9. a.e. low-null of the centred sharp vector at a separation vector.** -/
theorem ae_low_vA (w : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : w.length = m + 1)
    (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (a0 : Fin (m + 1) → ℝ) (ha0 : ∀ j, 0 < a0 j) (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1) {Δ : ℝ}
    (hdec : DecayW hR w hl h Δ) :
    ∀ Δ'' < Δ, ∀ᵐ i ∂T.phaseMeasure,
      ((P.phaseTheory i).2.energyMomentum.diagonal
        (centerL (P.phaseTheory i).2.fields.vacuum.1 (vA (P.phaseTheory i).2 w m a0)))
          {p | time p < Δ''} = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_pos a0 (show a0 ∈ {a | ∀ j, 0 < a j} from ha0)
  have hδ : 0 < ε / 2 := half_pos hε
  have hball' : Metric.closedBall a0 (ε / 2) ⊆ {a | ∀ j, 0 < a j} :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  intro Δ'' hlt
  have hk : ∀ k : ℕ, ∀ᵐ i ∂T.phaseMeasure,
      ((P.phaseTheory i).2.energyMomentum.diagonal (PsiC w P (Gk a0 (ε / 2) hδ k) i))
        {p | time p < Δ''} = 0 := by
    intro k
    obtain ⟨A, hA⟩ := hdec (Gk a0 (ε / 2) hδ k) (contDiff_Gk a0 _ hδ k)
      (hasCompactSupport_Gk a0 _ hδ k) (tsupport_Gk_subset a0 _ hδ k hball')
    exact ae_low_PsiC hR w hl P hTL (Gk a0 (ε / 2) hδ k) h hh hhc hhpos h1 (contDiff_Gk a0 _ hδ k)
      (hasCompactSupport_Gk a0 _ hδ k) (tsupport_Gk_subset a0 _ hδ k hball')
      (hasCompactSupport_Fj w hl hw) (hasCompactSupport_F1 w hl hw) hA Δ'' hlt
  filter_upwards [ae_all_iff.2 hk] with i hi
  refine low_null_of_tendsto _ Δ'' ?_ hi
  exact ((centerL (P.phaseTheory i).2.fields.vacuum.1).continuous.tendsto _).comp
    (tendsto_Psi_Gk (P.source i) w hl a0 ha0 (ε / 2) hδ hball')

/-- The decay hypothesis for all `C_c` words. -/
def DecayAll (h : ℝ → ℂ) (Δ : ℝ) : Prop :=
  ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1),
    (∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ)) → DecayW hR w hl h Δ

include hTL in
/-- **P9'. a.e. low-null of the centred time-smeared vectors of `C_c` words.** -/
theorem ae_low_osVecCent_cc (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1) {Δ : ℝ}
    (hdec : DecayAll hR h Δ) (u : List (T.labels.carrier × TestFunction))
    (hu : ∀ p ∈ u, HasCompactSupport (p.2 : Spacetime → ℂ)) (as : List ℝ)
    (hlen : as.length = u.length) (has : ∀ a ∈ as, 0 < a) :
    ∀ Δ'' < Δ, ∀ᵐ i ∂T.phaseMeasure, ((P.phaseTheory i).2.energyMomentum.diagonal
      (osVecCent (P.phaseTheory i).2 u as)) {p | time p < Δ''} = 0 := by
  haveI := hR.normalized
  intro Δ'' hlt
  refine ScratchR3.ae_low_osVecCent_of_fam P T.phaseMeasure u Δ'' (fun n q rs hrs hpos => ?_)
    as hlen has
  set w := bumpWord n (extShift fun j => (q j : ℝ)) u with hwdef
  have hwl : w.length = u.length := length_bumpWord _ _ _
  have hwc := cc_bumpWord n (extShift fun j => (q j : ℝ)) u hu
  rcases hu0 : u.length with _ | m
  · -- empty word: the centred vector is zero
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (hwl.trans hu0)
    have hrs0 : rs = [] := List.eq_nil_of_length_eq_zero (hrs.trans hu0)
    refine Eventually.of_forall fun i => ?_
    rw [hw0, hrs0, List.map_nil, osSharp_nil]
    have h0 : centerL (P.phaseTheory i).2.fields.vacuum.1 (P.phaseTheory i).2.fields.vacuum.1 = 0 := by
      rw [centerL_apply, inner_self_eq_norm_sq_to_K,
        (P.source i).axioms.w1.domain.normalizedVacuum]
      simp
    rw [h0, ScratchR3.diag_low_eq_zero_iff, map_zero]
  · have hl : w.length = m + 1 := hwl.trans hu0
    set a0 : Fin (m + 1) → ℝ := fun j => ((rs[(j : ℕ)]'(by rw [hrs, hu0]; exact j.isLt) : ℚ) : ℝ)
      with ha0def
    have ha0 : ∀ j, 0 < a0 j := fun j => by
      simp only [ha0def]; exact_mod_cast hpos _ (List.getElem_mem _)
    have hof : List.ofFn a0 = rs.map ((↑) : ℚ → ℝ) :=
      List.ext_getElem (by simp [hrs, hu0]) (fun k h1 h2 => by simp only [List.getElem_ofFn, List.getElem_map, ha0def])
    have := ae_low_vA hR P hTL w hl hwc a0 ha0 h hh hhc hhpos h1 (hdec w m hl hwc) Δ'' hlt
    filter_upwards [this] with i hi
    simpa only [vA, hof, hwdef] using hi

end Sharp

end R4D



namespace R4Final

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V R4F
  R4G R4D YangMills.Wilson

/-! ## P10. Assembly -/

section Selected

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- `hasGapsAt_selected_of_ae_low`, needing the hypothesis only for `C_c` words (R2). -/
theorem hasGapsAt_selected_of_ae_low_cc (P : Reconstruction.Phases T)
    [T.phaseMeasure.IsOpenPosMeasure] [IsFiniteMeasure T.phaseMeasure] {Δ : ℝ} (hΔ : 0 < Δ)
    (hlow : ∀ (u : List (T.labels.carrier × TestFunction)),
      (∀ p ∈ u, HasCompactSupport (p.2 : Spacetime → ℂ)) → ∀ (as : List ℝ),
      as.length = u.length → (∀ a ∈ as, 0 < a) → ∀ Δ'' < Δ, ∀ᵐ i ∂T.phaseMeasure,
        ((P.phaseTheory i).2.energyMomentum.diagonal
          (osVecCent (P.phaseTheory i).2 u as)) {p | time p < Δ''} = 0) :
    HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ := by
  haveI := T.characterCompact
  haveI := T.characterBorel
  refine gaps_of_sigma_eq P.selectedTheory ?_
  refine MassGapBridge.RegionGlue.hasGapsAt_of_decay (P.source T.selected).axioms hΔ
    {x | ∃ (u : List (T.labels.carrier × TestFunction)) (as : List ℝ),
      as.length = u.length ∧ (∀ a ∈ as, 0 < a) ∧ (∀ p ∈ u, HasCompactSupport (p.2 : Spacetime → ℂ)) ∧
        x = osVecCent (P.phaseTheory T.selected).2 u as} ?_ ?_
  · intro φ hφ
    have hcl : φ ∈ closure (Submodule.span ℂ (ScratchR2.ccSet (P.phaseTheory T.selected).2) :
        Set (P.phaseTheory T.selected).1.carrier) := by
      rw [← Submodule.topologicalClosure_coe,
        ScratchR2.topologicalClosure_span_ccSet (P.source T.selected)]
      trivial
    have hφ' : centerL (P.phaseTheory T.selected).2.fields.vacuum.1 φ = φ := by
      rw [centerL_apply, hφ, zero_smul, sub_zero]
    rw [← hφ']
    refine map_mem_closure (centerL _).continuous hcl ?_
    intro x hx
    have hm : (centerL (P.phaseTheory T.selected).2.fields.vacuum.1) x ∈
        Submodule.map ((centerL (P.phaseTheory T.selected).2.fields.vacuum.1 :
          _ →L[ℂ] _) : _ →ₗ[ℂ] _)
          (Submodule.span ℂ (ScratchR2.ccSet (P.phaseTheory T.selected).2)) :=
      ⟨x, hx, rfl⟩
    rw [Submodule.map_span] at hm
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨y, ⟨u, as, hl, hp, hc, rfl⟩, rfl⟩
    exact ⟨u, as, hl, hp, hc, by simp [centerL_apply, osVecCent]⟩
  · rintro _ ⟨u, as, hl, hp, hc, rfl⟩
    exact ⟨_, fun t ht => ScratchR3.heat_le_all_of_ae_low T.phaseMeasure P.phaseTheory
      (fun i => osVecCent (P.phaseTheory i).2 u as) (fun i => (P.source i).axioms.w0)
      (fun s hs => continuous_heat_osVecCent P u as hp hs) (hlow u hc as hl hp) T.selected ht⟩

end Selected

section Lattice

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

/-- Lattice tokens representing the tags of the joint (reflected) word. -/
def tokJ (hR : T.Reconstructed) (w : List (T.labels.carrier × TestFunction)) {m : ℕ}
    (hl : w.length = m + 1) : Fin (m + 1 + (m + 1)) → C.Token :=
  Function.surjInv hR.represents ∘ tgJ hR w hl

/-- Lattice tokens representing the tags of the one-sided word. -/
def tok1 (hR : T.Reconstructed) (w : List (T.labels.carrier × TestFunction)) {m : ℕ}
    (hl : w.length = m + 1) : Fin (m + 1) → C.Token :=
  Function.surjInv hR.represents ∘ tg1 hR w hl

theorem project_tokJ (hR : T.Reconstructed) (w : List (T.labels.carrier × TestFunction)) {m : ℕ}
    (hl : w.length = m + 1) : T.project ∘ tokJ hR w hl = tgJ hR w hl :=
  funext fun _ => Function.surjInv_eq hR.represents _

theorem project_tok1 (hR : T.Reconstructed) (w : List (T.labels.carrier × TestFunction)) {m : ℕ}
    (hl : w.length = m + 1) : T.project ∘ tok1 hR w hl = tg1 hR w hl :=
  funext fun _ => Function.surjInv_eq hR.represents _

/-- **The lattice OS truncated moment**: joint test `t_s` (reflection-positive heat form at
Euclidean separation `s`) against the one-sided test `c · t_m` on both sides. -/
def osTrunc (hR : T.Reconstructed) (w : List (T.labels.carrier × TestFunction)) {m : ℕ}
    (hl : w.length = m + 1) (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (c : ℂ) (s : ℝ) (hs : 0 ≤ s) (N p : ℕ) : ℂ :=
  latticeTrunc (C := C) N p (tokJ hR w hl)
    (tsTest h G (Fj w hl (T := T)) s hh hhc hG hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw) hs)
    (tok1 hR w hl) (c • tmTest G (F1 w hl (T := T)) hG hGc hGg (contDiff_F1 w hl) (hasCompactSupport_F1 w hl hw))
    (tok1 hR w hl) (c • tmTest G (F1 w hl (T := T)) hG hGc hGg (contDiff_F1 w hl) (hasCompactSupport_F1 w hl hw))

/-- **Seed-level hypothesis (hb), OS-reflection families.** The lattice truncated moments of the
OS families decay at rate `Δ`, eventually in the volume and then in the mesh, with `A`
independent of the mesh, of the volume and of `s` (it may depend on the family). -/
def LatticeOSDecay (L : ContinuumLimit lattice values volumes T) (Δ : ℝ) : Prop :=
  ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
    (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h),
    tsupport h ⊆ Ioi 0 → ∫ c, h c = 1 →
    ∀ (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m) (c : ℂ), ‖c‖ = 1 →
    ∃ A : ℝ, ∀ (s : ℝ) (hs : 0 < s), ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      ‖osTrunc L.reconstruction w hl hw h G hh hhc hG hGc hGg c s hs.le N (volumes k)‖ ≤
        A * Real.exp (-(Δ * s))

theorem integral_smul_test {n : ℕ} (c : ℂ) (t : SeparatedTest n) (U : Points n → ℂ) :
    ∫ x, (c • t) x * U x = c * ∫ x, t x * U x := by
  rw [← integral_const_mul]
  congr 1; funext x
  rw [show (c • t) x = c * t x from rfl]; ring

theorem contTrunc_os (hR : T.Reconstructed) (w : List (T.labels.carrier × TestFunction)) {m : ℕ}
    (hl : w.length = m + 1) (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (c : ℂ) (s : ℝ) (hs : 0 ≤ s) :
    contTrunc (fun v => T.correlation none (T.project ∘ v)) (tokJ hR w hl)
      (tsTest h G (Fj w hl (T := T)) s hh hhc hG hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw) hs)
      (tok1 hR w hl) (c • tmTest G (F1 w hl (T := T)) hG hGc hGg (contDiff_F1 w hl) (hasCompactSupport_F1 w hl hw))
      (tok1 hR w hl) (c • tmTest G (F1 w hl (T := T)) hG hGc hGg (contDiff_F1 w hl) (hasCompactSupport_F1 w hl hw)) =
    Jh hR w hl G h s - (c * Mv hR w hl G) * (c * Mv hR w hl G) := by
  unfold contTrunc
  beta_reduce
  rw [integral_smul_test, project_tokJ, project_tok1]
  rfl

end Lattice

/-- A fixed smoothing profile in `s`: real bump on `[1, 3]`, integral `1`. -/
def hb0 : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

def h0 (t : ℝ) : ℂ := (hb0.normed volume t : ℂ)

theorem h0_props : ContDiff ℝ (⊤ : ℕ∞) h0 ∧ HasCompactSupport h0 ∧ tsupport h0 ⊆ Ioi 0 ∧
    ∫ c, h0 c = 1 := by
  refine ⟨Complex.ofRealCLM.contDiff.comp hb0.contDiff_normed,
    hb0.hasCompactSupport_normed.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero, ?_, ?_⟩
  · intro x hx
    have h2 := tsupport_comp_subset (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
      (hb0.normed volume) hx
    rw [hb0.tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq] at h2
    have : hb0.rOut = 1 := rfl
    rw [this] at h2
    simp only [mem_Ioi]
    linarith [neg_abs_le (x - 2)]
  · unfold h0
    rw [integral_complex_ofReal, hb0.integral_normed, Complex.ofReal_one]

/-- **The pre-2.8 bridge.** A public continuum limit whose lattice OS truncated moments decay
uniformly (hypothesis `hb`, OS-reflection families) has an energy gap and a mass gap at `Δ` in
the selected phase. -/
theorem bridge {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
    {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}
    (L : ContinuumLimit lattice values volumes T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hb : LatticeOSDecay L Δ) :
    HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ := by
  set hR := L.reconstruction with hRdef
  have hTL := L.fieldSpace
  obtain ⟨P⟩ := L.vacuumSectors
  haveI := hR.normalized
  haveI := hR.fullSupport
  obtain ⟨hh, hhc, hhpos, h1⟩ := h0_props
  have hdec : DecayAll hR h0 Δ := by
    intro w m hl hw G hG hGc hGg
    obtain ⟨A, hA⟩ := hb w m hl hw h0 hh hhc hhpos h1 G hG hGc hGg (phaseC (Mv hR w hl G))
      (norm_phaseC _)
    refine ⟨A, fun s hs => ?_⟩
    rw [← contTrunc_os hR w hl hw h0 G hh hhc hG hGc hGg _ s hs.le]
    exact norm_trunc_le_of_lattice L.smeared _ _ _ _ _ _ (hA s hs)
  exact hasGapsAt_selected_of_ae_low_cc P hΔ fun u hu as hl hp =>
    ae_low_osVecCent_cc hR P hTL h0 hh hhc hhpos h1 hdec u hu as hl hp

end R4Final



namespace R4G

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V R4F

section Rate2

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (hR : T.Reconstructed)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)
  (P : Reconstruction.Phases T) (hTL : Reconstruction.TableLaws T)
  (G : (Fin (m + 1) → ℝ) → ℂ) (h : ℝ → ℂ)

include hR hTL in
/-- R5 exact form: centred heat + variance = unselected truncation. -/
theorem integral_heat_cent_add_var (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) (hFc : HasCompactSupport (Fj u hl))
    (hF1c : HasCompactSupport (F1 u hl)) {s : ℝ} (hs : 0 < s) :
    ∫ i, heat (P.phaseTheory i).2 (PsiC u P G i) s ∂T.phaseMeasure +
      ∫ i, ‖inner ℂ (P.phaseTheory i).2.fields.vacuum.1 (Psi (P.phaseTheory i).2 u m G) -
        Mv hR u hl G‖ ^ 2 ∂T.phaseMeasure =
      (Jh hR u hl G h s).re - ‖Mv hR u hl G‖ ^ 2 := by
  haveI := hR.normalized
  obtain ⟨hqi, hqe⟩ := integral_heat_phases hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hs
  obtain ⟨hmi, hme⟩ := integral_vac_phases hR u hl P G hG hGc hGg hF1c
  set q : T.Character → ℝ := fun i => heat (P.phaseTheory i).2 (Psi (P.phaseTheory i).2 u m G) s
    with hqdef
  set mm : T.Character → ℂ := fun i =>
    inner ℂ (P.phaseTheory i).2.fields.vacuum.1 (Psi (P.phaseTheory i).2 u m G) with hmdef
  set qc : T.Character → ℝ := fun i => heat (P.phaseTheory i).2 (PsiC u P G i) s with hqcdef
  have hinner : ∀ i, inner ℂ (Psi (P.phaseTheory i).2 u m G)
      (heatOp (P.phaseTheory i).2 s (Psi (P.phaseTheory i).2 u m G)) = (q i : ℂ) :=
    fun i => inner_heatOp (P.source i).axioms.w0 hs _
  have hq : Integrable q T.phaseMeasure :=
    hqi.re.congr (Eventually.of_forall fun i => by simp only [hinner, RCLike.re_to_complex, Complex.ofReal_re, hqdef])
  have hcent : ∀ i, qc i = q i - ‖mm i‖ ^ 2 := fun i => heat_centerL (P.source i) _ hs
  have hle : ∀ i, ‖mm i‖ ^ 2 ≤ q i := fun i => by
    have := heat_nonneg' (P.phaseTheory i).2 (PsiC u P G i) s
    have h2 := hcent i
    simp only [hqcdef] at h2
    linarith
  have hm2 : Integrable (fun i => ‖mm i‖ ^ 2) T.phaseMeasure :=
    hq.mono' (hmi.aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle i)
  have hqc : Integrable qc T.phaseMeasure :=
    (hq.sub hm2).congr (Eventually.of_forall fun i => (hcent i).symm)
  have hR5 := ScratchR1.trunc_eq_cent_add_var T.phaseMeasure q qc mm hmi hm2 hq hcent
  have hvar : 0 ≤ ∫ i, ‖mm i - ∫ j, mm j ∂T.phaseMeasure‖ ^ 2 ∂T.phaseMeasure :=
    integral_nonneg fun i => by positivity
  have hJ : ∫ i, q i ∂T.phaseMeasure = (Jh hR u hl G h s).re := by
    have hre := integral_re hqi
    simp only [RCLike.re_to_complex] at hre
    rw [Jh, ← hqe, ← hre]
    exact integral_congr_ae (Eventually.of_forall fun i => by simp only [hinner, Complex.ofReal_re])
  have hM : ∫ i, mm i ∂T.phaseMeasure = Mv hR u hl G := hme
  rw [hJ, hM] at hR5
  exact hR5.symm

end Rate2

end R4G

namespace R4Final

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V R4F
  R4G R4D YangMills.Wilson

/-- **Audit of hb.** `hb` forces the vacuum overlaps of every OS family to have zero variance
across phases: `∫ |⟨Ω_i, Ψ_i⟩ − M̄|² = 0`. -/
theorem hb_overlap_var_zero {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
    {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}
    (L : ContinuumLimit lattice values volumes T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hb : LatticeOSDecay L Δ) (P : Reconstruction.Phases T)
    (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
    (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) :
    ∫ i, ‖inner ℂ (P.phaseTheory i).2.fields.vacuum.1 (Psi (P.phaseTheory i).2 w m G) -
      Mv L.reconstruction w hl G‖ ^ 2 ∂T.phaseMeasure = 0 := by
  set hR := L.reconstruction with hRdef
  obtain ⟨hh, hhc, hhpos, h1⟩ := h0_props
  obtain ⟨A, hA⟩ := hb w m hl hw h0 hh hhc hhpos h1 G hG hGc hGg (phaseC (Mv hR w hl G))
    (norm_phaseC _)
  set V := ∫ i, ‖inner ℂ (P.phaseTheory i).2.fields.vacuum.1 (Psi (P.phaseTheory i).2 w m G) -
      Mv hR w hl G‖ ^ 2 ∂T.phaseMeasure with hV
  have hV0 : 0 ≤ V := integral_nonneg fun i => by positivity
  have hle : ∀ s : ℝ, 0 < s → V ≤ A * Real.exp (-(Δ * s)) := by
    intro s hs
    have e := integral_heat_cent_add_var hR w hl P L.fieldSpace G h0 hh hhc hhpos h1 hG hGc hGg
      (hasCompactSupport_Fj w hl hw) (hasCompactSupport_F1 w hl hw) hs
    have hq0 : 0 ≤ ∫ i, heat (P.phaseTheory i).2 (PsiC w P G i) s ∂T.phaseMeasure :=
      integral_nonneg fun i => heat_nonneg' _ _ _
    have ht := norm_trunc_le_of_lattice L.smeared _ _ _ _ _ _ (hA s hs)
    rw [contTrunc_os hR w hl hw h0 G hh hhc hG hGc hGg _ s hs.le] at ht
    have := re_sub_normSq_le (Jh hR w hl G h0 s) (Mv hR w hl G)
    linarith
  have hlim : Tendsto (fun s : ℝ => A * Real.exp (-(Δ * s))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ => Δ * s) atTop atTop := tendsto_id.const_mul_atTop hΔ
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul A
  have : V ≤ 0 := ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun s hs => hle s hs)
  linarith

end R4Final



namespace R4Min

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real

/-! ## P12a. Heat of a vector orthogonal to the vacuum (uses `W0.uniqueVacuum`) -/

section HeatLim

variable {H : HilbertSpace} {Labels : FieldLabels} {A : WightmanTheory H Labels}

theorem low_zero_null (hT : A.W0) (ψ : H.carrier) :
    A.energyMomentum.diagonal ψ {p | time p < 0} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_time_nonneg hT ψ] with p hp
  simpa using hp

theorem heat_antitone' (hT : A.W0) (ψ : H.carrier) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    heat A ψ t ≤ heat A ψ s := by
  have := heat_add_le_of_low_null hT ψ (low_zero_null hT ψ) hs (sub_nonneg.2 hst)
  rw [add_sub_cancel, zero_mul, neg_zero, Real.exp_zero, one_mul] at this
  exact this

theorem eq_zero_of_cone_time (p : Spacetime) (hc : p ∈ forwardCone) (ht : time p ≤ 0) : p = 0 := by
  have hs : ‖spatial p‖ ≤ 0 := hc.trans ht
  have hs0 : spatial p = 0 := norm_le_zero_iff.1 hs
  have ht0 : time p = 0 := le_antisymm ht ((norm_nonneg _).trans hc)
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact ht0
  · have := congrArg (fun q : Space => q j) hs0
    simpa [spatial] using this

theorem ae_time_pos_of_orth (hA : A.Axioms) (ψ : H.carrier)
    (hψ : inner ℂ A.fields.vacuum.1 ψ = 0) :
    ∀ᵐ p ∂(A.energyMomentum.diagonal ψ), 0 < time p := by
  have hC := (Spectral.projection_eq_zero_iff _ measurableSet_forwardCone.compl).1
    hA.w0.positiveEnergy ψ
  have hcone : ∀ᵐ p ∂(A.energyMomentum.diagonal ψ), p ∈ forwardCone :=
    measure_eq_zero_iff_ae_notMem.1 hC |>.mono fun p hp => by simpa using hp
  have h0 : ∀ᵐ p ∂(A.energyMomentum.diagonal ψ), p ≠ 0 := by
    have := diagonal_zero_of_orth hA hψ
    exact measure_eq_zero_iff_ae_notMem.1 this |>.mono fun p hp => by simpa using hp
  filter_upwards [hcone, h0] with p hc hne
  by_contra hle
  exact hne (eq_zero_of_cone_time p hc (not_lt.1 hle))

/-- **`heat(ψ, t) → 0` as `t → ∞` for `ψ ⊥ Ω`.** -/
theorem tendsto_heat_atTop_of_orth (hA : A.Axioms) (ψ : H.carrier)
    (hψ : inner ℂ A.fields.vacuum.1 ψ = 0) :
    Tendsto (heat A ψ) atTop (𝓝 0) := by
  have hT := hA.w0
  haveI := A.energyMomentum.finite ψ
  have h := tendsto_integral_filter_of_dominated_convergence (μ := A.energyMomentum.diagonal ψ)
    (l := atTop) (F := fun t p => Real.exp (-(t * time p))) (f := fun _ => (0 : ℝ))
    (fun _ => 1) (Eventually.of_forall fun t => (Real.continuous_exp.comp
      (continuous_const.mul continuous_time).neg).aestronglyMeasurable) ?_
    (integrable_const 1) ?_
  · have e : heat A ψ = fun t => ∫ p, Real.exp (-(t * time p)) ∂(A.energyMomentum.diagonal ψ) := rfl
    rw [e]; simpa using h
  · filter_upwards [eventually_ge_atTop 0] with t ht
    filter_upwards [ae_time_nonneg hT ψ] with p hp
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith
  · filter_upwards [ae_time_pos_of_orth hA ψ hψ] with p hp
    have h1 : Tendsto (fun t : ℝ => t * time p) atTop atTop := tendsto_id.atTop_mul_const hp
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1

end HeatLim

end R4Min



namespace R4Min

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V R4F
  R4G R4D R4Final YangMills.Wilson

/-! ## P12b. The difference form of the heat functional -/

section Diff

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (hR : T.Reconstructed)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)
  (P : Reconstruction.Phases T) (hTL : Reconstruction.TableLaws T)
  (G : (Fin (m + 1) → ℝ) → ℂ) (h : ℝ → ℂ)

/-- Phase-integrated centred heat `D(s) = ∫ heat_i(Ψᶜ_i, s)`. -/
def Dsum (s : ℝ) : ℝ := ∫ i, heat (P.phaseTheory i).2 (PsiC u P G i) s ∂T.phaseMeasure

/-- The `s`-independent overlap term `∫ |⟨Ω_i, Ψ_i⟩|²`. -/
def Osum : ℝ := ∫ i, ‖inner ℂ (P.phaseTheory i).2.fields.vacuum.1 (Psi (P.phaseTheory i).2 u m G)‖ ^ 2
  ∂T.phaseMeasure

include hR hTL in
/-- `Re J(s) = D(s) + ∫ |M_i|²`. -/
theorem J_re_eq (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) (hFc : HasCompactSupport (Fj u hl))
    (hF1c : HasCompactSupport (F1 u hl)) {s : ℝ} (hs : 0 < s) :
    (Jh hR u hl G h s).re = Dsum u P G s + Osum u P G := by
  haveI := hR.normalized
  obtain ⟨hqi, hqe⟩ := integral_heat_phases hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hs
  obtain ⟨hmi, -⟩ := integral_vac_phases hR u hl P G hG hGc hGg hF1c
  set q : T.Character → ℝ := fun i => heat (P.phaseTheory i).2 (Psi (P.phaseTheory i).2 u m G) s
    with hqdef
  set mm : T.Character → ℂ := fun i =>
    inner ℂ (P.phaseTheory i).2.fields.vacuum.1 (Psi (P.phaseTheory i).2 u m G) with hmdef
  have hinner : ∀ i, inner ℂ (Psi (P.phaseTheory i).2 u m G)
      (heatOp (P.phaseTheory i).2 s (Psi (P.phaseTheory i).2 u m G)) = (q i : ℂ) :=
    fun i => inner_heatOp (P.source i).axioms.w0 hs _
  have hq : Integrable q T.phaseMeasure :=
    hqi.re.congr (Eventually.of_forall fun i => by simp only [hinner, RCLike.re_to_complex, Complex.ofReal_re, hqdef])
  have hcent : ∀ i, heat (P.phaseTheory i).2 (PsiC u P G i) s = q i - ‖mm i‖ ^ 2 :=
    fun i => heat_centerL (P.source i) _ hs
  have hle : ∀ i, ‖mm i‖ ^ 2 ≤ q i := fun i => by
    have := heat_nonneg' (P.phaseTheory i).2 (PsiC u P G i) s
    linarith [hcent i]
  have hm2 : Integrable (fun i => ‖mm i‖ ^ 2) T.phaseMeasure :=
    hq.mono' (hmi.aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle i)
  have hqc : Integrable (fun i => heat (P.phaseTheory i).2 (PsiC u P G i) s) T.phaseMeasure :=
    (hq.sub hm2).congr (Eventually.of_forall fun i => (hcent i).symm)
  have hJ : ∫ i, q i ∂T.phaseMeasure = (Jh hR u hl G h s).re := by
    have hre := integral_re hqi
    simp only [RCLike.re_to_complex] at hre
    rw [Jh, ← hqe, ← hre]
    exact integral_congr_ae (Eventually.of_forall fun i => by simp only [hinner, Complex.ofReal_re])
  rw [← hJ, Dsum, Osum, ← integral_add hqc hm2]
  refine integral_congr_ae (Eventually.of_forall fun i => ?_)
  simp only [hcent, hmdef]; ring

include hR hTL in
/-- **`D(s) → 0` as `s → ∞`** (dominated convergence across phases; unique vacuum per phase). -/
theorem tendsto_Dsum (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) (hFc : HasCompactSupport (Fj u hl))
    (hF1c : HasCompactSupport (F1 u hl)) :
    Tendsto (Dsum u P G) atTop (𝓝 0) := by
  haveI := hR.normalized
  have hint : ∀ s : ℝ, 0 < s →
      Integrable (fun i => heat (P.phaseTheory i).2 (PsiC u P G i) s) T.phaseMeasure :=
    fun s hs => (integral_heat_cent_le hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hF1c hs).1
  have horth : ∀ i, inner ℂ (P.phaseTheory i).2.fields.vacuum.1 (PsiC u P G i) = 0 := by
    intro i
    have hΩ1 : inner ℂ (P.phaseTheory i).2.fields.vacuum.1 (P.phaseTheory i).2.fields.vacuum.1 =
        (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, (P.source i).axioms.w1.domain.normalizedVacuum]; simp
    simp only [PsiC, centerL_apply, inner_sub_right, inner_smul_right, hΩ1, mul_one, sub_self]
  have h0 := tendsto_integral_filter_of_dominated_convergence (μ := T.phaseMeasure) (l := atTop)
    (F := fun s i => heat (P.phaseTheory i).2 (PsiC u P G i) s) (f := fun _ => (0 : ℝ))
    (fun i => heat (P.phaseTheory i).2 (PsiC u P G i) 1)
    ((eventually_gt_atTop 0).mono fun s hs => (hint s hs).aestronglyMeasurable) ?_
    (hint 1 one_pos) ?_
  · have e : Dsum u P G = fun s => ∫ i, heat (P.phaseTheory i).2 (PsiC u P G i) s ∂T.phaseMeasure :=
      rfl
    rw [e]; simpa using h0
  · filter_upwards [eventually_ge_atTop 1] with s hs
    refine Eventually.of_forall fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (heat_nonneg' _ _ _)]
    exact heat_antitone' (P.source i).axioms.w0 _ zero_le_one hs
  · exact Eventually.of_forall fun i =>
      tendsto_heat_atTop_of_orth (P.source i).axioms _ (horth i)

include hR hTL in
/-- **Sufficiency.** The difference bound gives the integrated rate, hence a.e. low-null. -/
theorem ae_low_of_diff (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) (hFc : HasCompactSupport (Fj u hl))
    (hF1c : HasCompactSupport (F1 u hl)) {A Δ : ℝ}
    (hdiff : ∀ s t : ℝ, 1 ≤ s → s ≤ t →
      (Jh hR u hl G h s).re - (Jh hR u hl G h t).re ≤ A * Real.exp (-(Δ * s))) :
    ∀ Δ'' < Δ, ∀ᵐ i ∂T.phaseMeasure,
      ((P.phaseTheory i).2.energyMomentum.diagonal (PsiC u P G i)) {p | time p < Δ''} = 0 := by
  haveI := hR.normalized
  haveI := T.characterBorel
  have hrate : ∀ s : ℝ, 1 ≤ s → Dsum u P G s ≤ A * Real.exp (-(Δ * s)) := by
    intro s hs
    have hlim := tendsto_Dsum hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hF1c
    have hev : ∀ᶠ t in atTop, Dsum u P G s ≤ A * Real.exp (-(Δ * s)) + Dsum u P G t := by
      filter_upwards [eventually_ge_atTop s] with t ht
      have e1 := J_re_eq hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hF1c
        (lt_of_lt_of_le one_pos hs)
      have e2 := J_re_eq hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hF1c
        (lt_of_lt_of_le one_pos (hs.trans ht))
      have := hdiff s t hs ht
      linarith
    have := ge_of_tendsto (tendsto_const_nhds.add hlim) hev
    simpa using this
  intro Δ'' hlt
  refine ScratchR3.ae_low_null_of_integrated_rate' T.phaseMeasure P.phaseTheory (PsiC u P G)
    (fun i => (P.source i).axioms.w0)
    (fun s hs => (integral_heat_cent_le hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hF1c hs).1)
    hlt (A := A) (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop 1] with s hs
  exact hrate s hs

include hR hTL in
/-- **Necessity.** a.e. low-null at `Δ` gives the difference bound, with `A = e^Δ D(1)`. -/
theorem diff_of_ae_low (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) (hFc : HasCompactSupport (Fj u hl))
    (hF1c : HasCompactSupport (F1 u hl)) {Δ : ℝ}
    (hlow : ∀ᵐ i ∂T.phaseMeasure,
      ((P.phaseTheory i).2.energyMomentum.diagonal (PsiC u P G i)) {p | time p < Δ} = 0) :
    ∀ s t : ℝ, 1 ≤ s → s ≤ t → (Jh hR u hl G h s).re - (Jh hR u hl G h t).re ≤
      (Real.exp Δ * Dsum u P G 1) * Real.exp (-(Δ * s)) := by
  haveI := hR.normalized
  intro s t hs ht
  have hint : ∀ s : ℝ, 0 < s →
      Integrable (fun i => heat (P.phaseTheory i).2 (PsiC u P G i) s) T.phaseMeasure :=
    fun s hs => (integral_heat_cent_le hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hF1c hs).1
  have e1 := J_re_eq hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hF1c (lt_of_lt_of_le one_pos hs)
  have e2 := J_re_eq hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hF1c
    (lt_of_lt_of_le one_pos (hs.trans ht))
  have hDt : 0 ≤ Dsum u P G t := integral_nonneg fun i => heat_nonneg' _ _ _
  have hDs : Dsum u P G s ≤ Real.exp (-(Δ * (s - 1))) * Dsum u P G 1 := by
    rw [Dsum, Dsum, ← integral_const_mul]
    refine integral_mono_ae (hint s (lt_of_lt_of_le one_pos hs)) ((hint 1 one_pos).const_mul _) ?_
    filter_upwards [hlow] with i hi
    have := heat_add_le_of_low_null (P.source i).axioms.w0 _ hi zero_le_one (sub_nonneg.2 hs)
    rwa [add_sub_cancel] at this
  have hexp : Real.exp (-(Δ * (s - 1))) = Real.exp Δ * Real.exp (-(Δ * s)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp] at hDs
  nlinarith

end Diff

end R4Min



namespace R4Min

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V R4F
  R4G R4D R4Final YangMills.Wilson

/-! ## P12c. Generic sharp transfer, minimal hypotheses, bridges -/

section Sharp

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (hR : T.Reconstructed)
  (P : Reconstruction.Phases T)

/-- a.e. low-null of the centred smoothed vectors of a word, for all smoothings. -/
def LowW (w : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : w.length = m + 1)
    (Δ : ℝ) : Prop :=
  ∀ G : (Fin (m + 1) → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) G → HasCompactSupport G →
    tsupport G ⊆ Good m → ∀ Δ'' < Δ, ∀ᵐ i ∂T.phaseMeasure,
      ((P.phaseTheory i).2.energyMomentum.diagonal (PsiC w P G i)) {p | time p < Δ''} = 0

theorem ae_low_vA_of (w : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : w.length = m + 1)
    (a0 : Fin (m + 1) → ℝ) (ha0 : ∀ j, 0 < a0 j) {Δ : ℝ} (hlow : LowW P w hl Δ) :
    ∀ Δ'' < Δ, ∀ᵐ i ∂T.phaseMeasure,
      ((P.phaseTheory i).2.energyMomentum.diagonal
        (centerL (P.phaseTheory i).2.fields.vacuum.1 (vA (P.phaseTheory i).2 w m a0)))
          {p | time p < Δ''} = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_pos a0 (show a0 ∈ {a | ∀ j, 0 < a j} from ha0)
  have hδ : 0 < ε / 2 := half_pos hε
  have hball' : Metric.closedBall a0 (ε / 2) ⊆ {a | ∀ j, 0 < a j} :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  intro Δ'' hlt
  have hk : ∀ k : ℕ, ∀ᵐ i ∂T.phaseMeasure,
      ((P.phaseTheory i).2.energyMomentum.diagonal (PsiC w P (Gk a0 (ε / 2) hδ k) i))
        {p | time p < Δ''} = 0 := fun k =>
    hlow _ (contDiff_Gk a0 _ hδ k) (hasCompactSupport_Gk a0 _ hδ k)
      (tsupport_Gk_subset a0 _ hδ k hball') Δ'' hlt
  filter_upwards [ae_all_iff.2 hk] with i hi
  refine low_null_of_tendsto _ Δ'' ?_ hi
  exact ((centerL (P.phaseTheory i).2.fields.vacuum.1).continuous.tendsto _).comp
    (tendsto_Psi_Gk (P.source i) w hl a0 ha0 (ε / 2) hδ hball')

include hR in
theorem ae_low_osVecCent_cc_of {Δ : ℝ}
    (hlow : ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1),
      (∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ)) → LowW P w hl Δ)
    (u : List (T.labels.carrier × TestFunction))
    (hu : ∀ p ∈ u, HasCompactSupport (p.2 : Spacetime → ℂ)) (as : List ℝ)
    (hlen : as.length = u.length) (has : ∀ a ∈ as, 0 < a) :
    ∀ Δ'' < Δ, ∀ᵐ i ∂T.phaseMeasure, ((P.phaseTheory i).2.energyMomentum.diagonal
      (osVecCent (P.phaseTheory i).2 u as)) {p | time p < Δ''} = 0 := by
  haveI := hR.normalized
  intro Δ'' hlt
  refine ScratchR3.ae_low_osVecCent_of_fam P T.phaseMeasure u Δ'' (fun n q rs hrs hpos => ?_)
    as hlen has
  set w := bumpWord n (extShift fun j => (q j : ℝ)) u with hwdef
  have hwl : w.length = u.length := length_bumpWord _ _ _
  have hwc := cc_bumpWord n (extShift fun j => (q j : ℝ)) u hu
  rcases hu0 : u.length with _ | m
  · have hw0 : w = [] := List.eq_nil_of_length_eq_zero (hwl.trans hu0)
    have hrs0 : rs = [] := List.eq_nil_of_length_eq_zero (hrs.trans hu0)
    refine Eventually.of_forall fun i => ?_
    rw [hw0, hrs0, List.map_nil, osSharp_nil]
    have h0 : centerL (P.phaseTheory i).2.fields.vacuum.1 (P.phaseTheory i).2.fields.vacuum.1 = 0 := by
      rw [centerL_apply, inner_self_eq_norm_sq_to_K,
        (P.source i).axioms.w1.domain.normalizedVacuum]
      simp
    rw [h0, ScratchR3.diag_low_eq_zero_iff, map_zero]
  · have hl : w.length = m + 1 := hwl.trans hu0
    set a0 : Fin (m + 1) → ℝ := fun j => ((rs[(j : ℕ)]'(by rw [hrs, hu0]; exact j.isLt) : ℚ) : ℝ)
      with ha0def
    have ha0 : ∀ j, 0 < a0 j := fun j => by
      simp only [ha0def]; exact_mod_cast hpos _ (List.getElem_mem _)
    have hof : List.ofFn a0 = rs.map ((↑) : ℚ → ℝ) :=
      List.ext_getElem (by simp [hrs, hu0]) (fun k h1 h2 => by
        simp only [List.getElem_ofFn, List.getElem_map, ha0def])
    have := ae_low_vA_of P w hl a0 ha0 (hlow w m hl hwc) Δ'' hlt
    filter_upwards [this] with i hi
    simpa only [vA, hof, hwdef] using hi

end Sharp

section Bridges

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- **hb_min (continuum form).** For one smoothing profile `h`, every `C_c` OS family has its
unselected reflected heat functional `J(s) = ∫ t_s · S_none` Cauchy at rate `Δ` for `s ≥ 1`.
No vacuum overlap, no truncation, no phase constant appears. -/
def ContOSDecayMin (hR : T.Reconstructed) (Δ : ℝ) : Prop :=
  ∃ h : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧ tsupport h ⊆ Ioi 0 ∧
    ∫ c, h c = 1 ∧
    ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1),
      (∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ)) →
      ∀ G : (Fin (m + 1) → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) G → HasCompactSupport G →
        tsupport G ⊆ Good m → ∃ A : ℝ, ∀ s t : ℝ, 1 ≤ s → s ≤ t →
          (Jh hR w hl G h s).re - (Jh hR w hl G h t).re ≤ A * Real.exp (-(Δ * s))

/-- **Bridge from hb_min.** Needs only the reconstructed hierarchy, its table laws and a phase
decomposition: no lattice, no phase-independence of overlaps. -/
theorem bridge_min (hR : T.Reconstructed) (hTL : Reconstruction.TableLaws T)
    (P : Reconstruction.Phases T) {Δ : ℝ} (hΔ : 0 < Δ) (hmin : ContOSDecayMin hR Δ) :
    HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ := by
  haveI := hR.normalized
  haveI := hR.fullSupport
  obtain ⟨h, hh, hhc, hhpos, h1, hdec⟩ := hmin
  refine hasGapsAt_selected_of_ae_low_cc P hΔ fun u hu as hl hp =>
    ae_low_osVecCent_cc_of hR P (fun w m hl hw G hG hGc hGg => ?_) u hu as hl hp
  obtain ⟨A, hA⟩ := hdec w m hl hw G hG hGc hGg
  exact ae_low_of_diff hR w hl P hTL G h hh hhc hhpos h1 hG hGc hGg
    (hasCompactSupport_Fj w hl hw) (hasCompactSupport_F1 w hl hw) hA

/-- **hb_min is sharp**: for each OS family, a.e.-phase low-null at `Δ` implies the hb_min bound. -/
theorem min_necessary (hR : T.Reconstructed) (hTL : Reconstruction.TableLaws T)
    (P : Reconstruction.Phases T) (w : List (T.labels.carrier × TestFunction)) {m : ℕ}
    (hl : w.length = m + 1) (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1) (G : (Fin (m + 1) → ℝ) → ℂ)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) {Δ : ℝ}
    (hlow : ∀ᵐ i ∂T.phaseMeasure,
      ((P.phaseTheory i).2.energyMomentum.diagonal (PsiC w P G i)) {p | time p < Δ} = 0) :
    ∃ A : ℝ, ∀ s t : ℝ, 1 ≤ s → s ≤ t →
      (Jh hR w hl G h s).re - (Jh hR w hl G h t).re ≤ A * Real.exp (-(Δ * s)) :=
  ⟨_, diff_of_ae_low hR w hl P hTL G h hh hhc hhpos h1 hG hGc hGg
    (hasCompactSupport_Fj w hl hw) (hasCompactSupport_F1 w hl hw) hlow⟩

end Bridges

section Lattice

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

/-- Lattice difference of the smeared reflected heat moments at separations `s ≤ t`. -/
def latDiff (hR : T.Reconstructed) (w : List (T.labels.carrier × TestFunction)) {m : ℕ}
    (hl : w.length = m + 1) (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (N p : ℕ) : ℂ :=
  C.smear N p (tokJ hR w hl)
      (tsTest h G (Fj w hl (T := T)) s hh hhc hG hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw) hs) -
    C.smear N p (tokJ hR w hl)
      (tsTest h G (Fj w hl (T := T)) t hh hhc hG hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw) ht)

/-- **hb_lat (eventual).** -/
def LatOSDiff (L : ContinuumLimit lattice values volumes T) (Δ : ℝ) : Prop :=
  ∃ (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h),
    tsupport h ⊆ Ioi 0 ∧ ∫ c, h c = 1 ∧
    ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
      (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
      (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m), ∃ A : ℝ, ∀ (s t : ℝ) (hs : 1 ≤ s) (hst : s ≤ t),
        ∀ᶠ k in atTop, ∀ᶠ N in atTop,
          ‖latDiff L.reconstruction w hl hw h G hh hhc hG hGc hGg s t (zero_le_one.trans hs)
            (zero_le_one.trans (hs.trans hst)) N (volumes k)‖ ≤ A * Real.exp (-(Δ * s))

/-- **hb_lat (uniform).** Thresholds in volume and mesh independent of `s, t`, for all pairs of
OS tests that fit in the box (`suitable`): a statement about each fine enough lattice separately. -/
def LatOSDiffUnif (L : ContinuumLimit lattice values volumes T) (Δ : ℝ) : Prop :=
  ∃ (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h),
    tsupport h ⊆ Ioi 0 ∧ ∫ c, h c = 1 ∧
    ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
      (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
      (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m), ∃ (A : ℝ) (K N0 : ℕ), ∀ k ≥ K, ∀ N ≥ N0,
        ∀ (s t : ℝ) (hs : 1 ≤ s) (hst : s ≤ t),
          C.suitable (volumes k) (tsTest h G (Fj w hl (T := T)) s hh hhc hG hGc hGg (contDiff_Fj w hl)
            (hasCompactSupport_Fj w hl hw) (zero_le_one.trans hs)) →
          C.suitable (volumes k) (tsTest h G (Fj w hl (T := T)) t hh hhc hG hGc hGg (contDiff_Fj w hl)
            (hasCompactSupport_Fj w hl hw) (zero_le_one.trans (hs.trans hst))) →
          ‖latDiff L.reconstruction w hl hw h G hh hhc hG hGc hGg s t (zero_le_one.trans hs)
            (zero_le_one.trans (hs.trans hst)) N (volumes k)‖ ≤ A * Real.exp (-(Δ * s))

theorem unif_imp_lat (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    (hu : LatOSDiffUnif L Δ) : LatOSDiff L Δ := by
  obtain ⟨h, hh, hhc, hhpos, h1, hd⟩ := hu
  refine ⟨h, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  obtain ⟨A, K, N0, hA⟩ := hd w m hl hw G hG hGc hGg
  refine ⟨A, fun s t hs hst => ?_⟩
  filter_upwards [eventually_ge_atTop K,
    (L.smeared _ (tokJ L.reconstruction w hl) (tsTest h G (Fj w hl (T := T)) s hh hhc hG hGc hGg
      (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw) (zero_le_one.trans hs))).1,
    (L.smeared _ (tokJ L.reconstruction w hl) (tsTest h G (Fj w hl (T := T)) t hh hhc hG hGc hGg
      (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw) (zero_le_one.trans (hs.trans hst)))).1]
    with k hk hks hkt
  exact (eventually_ge_atTop N0).mono fun N hN => hA k hk N hN s t hs hst hks hkt

theorem integral_tsTest_eq_Jh (hR : T.Reconstructed) (w : List (T.labels.carrier × TestFunction))
    {m : ℕ} (hl : w.length = m + 1) (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (s : ℝ) (hs : 0 ≤ s) :
    ∫ x, (tsTest h G (Fj w hl (T := T)) s hh hhc hG hGc hGg (contDiff_Fj w hl)
      (hasCompactSupport_Fj w hl hw) hs) x * T.correlation none (T.project ∘ tokJ hR w hl) x =
      Jh hR w hl G h s := by
  rw [project_tokJ]; rfl

theorem lat_imp_min (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    (hlat : LatOSDiff L Δ) : ContOSDecayMin L.reconstruction Δ := by
  obtain ⟨h, hh, hhc, hhpos, h1, hd⟩ := hlat
  refine ⟨h, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  obtain ⟨A, hA⟩ := hd w m hl hw G hG hGc hGg
  refine ⟨A, fun s t hs hst => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := zero_le_one.trans hs
  have ht0 : (0 : ℝ) ≤ t := zero_le_one.trans (hs.trans hst)
  obtain ⟨r1, h11, h12⟩ := exists_doubleLimit L.smeared (tokJ L.reconstruction w hl)
    (tsTest h G (Fj w hl (T := T)) s hh hhc hG hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw) hs0)
  obtain ⟨r2, h21, h22⟩ := exists_doubleLimit L.smeared (tokJ L.reconstruction w hl)
    (tsTest h G (Fj w hl (T := T)) t hh hhc hG hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw) ht0)
  have hn := norm_le_of_doubleLimit (row := fun k => r1 k - r2 k)
    (by filter_upwards [h11, h21] with k hk1 hk2; exact hk1.sub hk2) (h12.sub h22) (hA s t hs hst)
  rw [integral_tsTest_eq_Jh L.reconstruction w hl hw h G hh hhc hG hGc hGg s hs0,
    integral_tsTest_eq_Jh L.reconstruction w hl hw h G hh hhc hG hGc hGg t ht0] at hn
  rw [← Complex.sub_re]
  exact (Complex.re_le_norm _).trans hn

/-- The original hb implies hb_min. -/
theorem hb_imp_min (L : ContinuumLimit lattice values volumes T) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hb : LatticeOSDecay L Δ) : ContOSDecayMin L.reconstruction Δ := by
  obtain ⟨hh, hhc, hhpos, h1⟩ := h0_props
  refine ⟨h0, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  set hR := L.reconstruction
  obtain ⟨A, hA⟩ := hb w m hl hw h0 hh hhc hhpos h1 G hG hGc hGg (phaseC (Mv hR w hl G))
    (norm_phaseC _)
  set X := (phaseC (Mv hR w hl G) * Mv hR w hl G) * (phaseC (Mv hR w hl G) * Mv hR w hl G)
  have hbd : ∀ s : ℝ, 0 < s → ‖Jh hR w hl G h0 s - X‖ ≤ A * Real.exp (-(Δ * s)) := fun s hs => by
    have ht := norm_trunc_le_of_lattice L.smeared _ _ _ _ _ _ (hA s hs)
    rwa [contTrunc_os hR w hl hw h0 G hh hhc hG hGc hGg _ s hs.le] at ht
  refine ⟨2 * A, fun s t hs hst => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have h1' := hbd s hs0
  have h2' := hbd t (lt_of_lt_of_le hs0 hst)
  have hA0 : 0 ≤ A := by
    have := (norm_nonneg _).trans h1'
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hexp : Real.exp (-(Δ * t)) ≤ Real.exp (-(Δ * s)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have e : (Jh hR w hl G h0 s).re - (Jh hR w hl G h0 t).re =
      (Jh hR w hl G h0 s - X).re - (Jh hR w hl G h0 t - X).re := by simp
  have r1 := Complex.re_le_norm (Jh hR w hl G h0 s - X)
  have r2 := Complex.abs_re_le_norm (Jh hR w hl G h0 t - X)
  rw [e]
  nlinarith [abs_le.1 r2, mul_le_mul_of_nonneg_left hexp hA0]

/-- **Bridge from the eventual lattice difference hypothesis.** -/
theorem bridge_lat (L : ContinuumLimit lattice values volumes T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hlat : LatOSDiff L Δ) : HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ := by
  obtain ⟨P⟩ := L.vacuumSectors
  exact bridge_min L.reconstruction L.fieldSpace P hΔ (lat_imp_min L hlat)

/-- **Bridge from the uniform (finite-lattice) difference hypothesis.** -/
theorem bridge_lat_unif (L : ContinuumLimit lattice values volumes T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hu : LatOSDiffUnif L Δ) : HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ :=
  bridge_lat L hΔ (unif_imp_lat L hu)

end Lattice

end R4Min





/-!
# HB-08 (lattice part): E2 (M1.7), E3 (O-VOL), E6 (operator identity)

Only wrappers and assembly over approved, compiled modules (`Corridor/`, `RectangularWilson`,
`TransferKernel`, `GaugeProjection`, `InsertionPublic`, `InsertionMulti`, `PublicReplica`).
No approved module is modified. No seed (E1) and no thermal estimate (E4) is assumed anywhere
except where the seed appears **explicitly as a hypothesis** of E3.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.HB08

open MeasureTheory Filter
open YangMills YangMills.Wilson
open YangMillsMassGap YangMillsMassGap.PublicBridge
open MassGapBridge.TransferKernel MassGapBridge.Gauge MassGapBridge.Public

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

/-! ## E2 — M1.7 for every rectangular box used by E8 -/

/-- Contract free energy of any rectangular box = the corridor free energy `Fw`. -/
theorem freeEnergy_eq_Fw (C : WilsonFamily g) (β : ℝ) (s : Axis → ℕ+) :
    freeEnergy g C.haar β s = SeedPublic.Fw g β (s 0) (s 1) (s 2) (s 3) := by
  have hs : sides s = ![(s 0 : ℕ), (s 1 : ℕ), (s 2 : ℕ), (s 3 : ℕ)] := by
    funext i; fin_cases i <;> rfl
  unfold freeEnergy SeedPublic.Fw R5.FwG
  rw [partition_eq_Zq, hs]

/-- **Operator-level M1.7 on a rectangular transverse box `S = (b, c, d)`** (time = transfer
direction): the concrete Wilson transfer operator `T_S` on `L²` of the slice is positive and
compact, and in **every** Hilbert basis `Σᵢ ⟪bᵢ, T^t bᵢ⟫ = Z(t, b, c, d)` for all `t ≥ 2`.
The other three directions follow by `Zq_perm` (axis permutation). -/
theorem E2_operator (β : ℝ) (hβ : 0 ≤ β) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] :
    (R5.transferOpG (toUGroup g) (S := S) hβ).IsPositive ∧
      IsCompactOperator (R5.transferOpG (toUGroup g) (S := S) hβ) ∧
      ∀ {ι : Type} (e : HilbertBasis ι ℂ (R5.SliceHilbertG (toUGroup g) S)) (t : ℕ),
        2 ≤ t → HasSum (fun i => inner ℂ (e i)
            (((R5.transferOpG (toUGroup g) (S := S) hβ) ^ t) (e i)))
          ((R5.ZqG (toUGroup g) β (Fin.cons t S : Fin 4 → ℕ) : ℝ) : ℂ) := by
  refine ⟨R5.transferOp_isPositive hβ, R5.transferOp_isCompactOperator hβ, ?_⟩
  intro ι e t ht
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  have hs := R5.hasSum_trace_transferOp_pow (G := toUGroup g) (S := S) hβ e m
  have hZ : R5.ZqG (toUGroup g) β (Fin.cons (m + 2) S : Fin 4 → ℕ) =
      ∫ a, R5.kpowG (toUGroup g) β (m + 1) (a, a) ∂(R5.sHaarG (toUGroup g) (S := S)) := by
    rw [← R5.partition_rtorus_eq_Zq]
    exact R5.partition_eq_trace (n := m + 1) hβ
  rw [hZ]
  exact hs

/-- **E2 (M1.7) closed for the boxes of E8.** At the actual coupling `β = C.beta N p`:
1. the Wilson free energy has the ordered transfer (spectral) representation in **all four
   directions** for every box with sides `≥ 2`, `t ≥ 2` (`OrdSpectralRep`, the exact hypothesis
   consumed by Lemma R′ / E8 in the corridor);
2. the contract free energy of every rectangular box is that `Fw`;
3. the contract seed defect is each of the four directional E8 seed defects. -/
theorem E2_M17 (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p) :
    RPrime.OrdSpectralRep (SeedPublic.Fw g (C.beta N p)) ∧
      (∀ s : Axis → ℕ+, freeEnergy g C.haar (C.beta N p) s =
        SeedPublic.Fw g (C.beta N p) (s 0) (s 1) (s 2) (s 3)) ∧
      ∀ L : ℕ+,
        concreteRectangularDefect C N p L = E8.seed0 (SeedPublic.Fw g (C.beta N p)) L ∧
        concreteRectangularDefect C N p L = E8.seed1 (SeedPublic.Fw g (C.beta N p)) L ∧
        concreteRectangularDefect C N p L = E8.seed2 (SeedPublic.Fw g (C.beta N p)) L ∧
        concreteRectangularDefect C N p L = E8.seed3 (SeedPublic.Fw g (C.beta N p)) L :=
  ⟨R5.ordSpectralRep_wilson (G := toUGroup g) hβ, fun s => freeEnergy_eq_Fw C _ s,
    fun L => ⟨rectDefect_eq_seed0 g C N p L, rectDefect_eq_seed1 g C N p L,
      rectDefect_eq_seed2 g C N p L, rectDefect_eq_seed3 g C N p L⟩⟩

/-! ## E3 — O-VOL: from the seed boxes to the (non-dyadic) family torus -/

/-- **E3, one lattice.** From the seed on the boxes `(b₀, 2b₀, 2b₀, 2b₀)` (all four directions)
at coupling `β`, for **every** spatial side `n ≥ 2 b₀` (no dyadic condition), the concrete
transfer operator `T` of the slice `(ℤ/n)³` has an eigenbasis in which every non-top ratio
satisfies `(μⱼ/μ_{j0})^{b₀} ≤ 78 δ`, and `K = ‖T‖⁻¹ T` contracts `Ω⊥` by `(78δ)^{1/b₀}`.
The geometry change seed boxes → `n³ × t` is Lemma R′ (`R5.lema_R_prime_wilson`, compiled):
no spectral contraction is transported from one geometry to another by assumption. -/
theorem E3_OVOL_lattice {β : ℝ} (hβ : 0 ≤ β) {b₀ n : ℕ} [NeZero n] (hb₀ : 2 ≤ b₀)
    (hn : 2 * b₀ ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.008)
    (hseed : SeedPublic.SeedAt g β b₀ δ) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (SliceSpace g n)) (μ : ι → ℝ) (j0 : ι),
      (∀ i, wilsonTransfer g n hβ (e i) = (μ i : ℂ) • e i) ∧ (∀ i, 0 ≤ μ i ∧ μ i ≤ μ j0) ∧
      μ j0 = ‖wilsonTransfer g n hβ‖ ∧ 0 < μ j0 ∧
      (∀ j, j ≠ j0 → (μ j / μ j0) ^ b₀ ≤ 78 * δ) ∧
      ∀ v, inner ℂ (e j0) v = 0 →
        ‖normalizedTransfer g n hβ v‖ ≤ (78 * δ) ^ ((b₀ : ℝ)⁻¹) * ‖v‖ := by
  obtain ⟨h0, h1, h2, h3⟩ := hseed
  obtain ⟨ι, e, μ, j0, hb, hμ0, hmax, htop, hpos, hkey⟩ := wilson_eigenbasis (g := g) n hβ
  obtain ⟨hrat, -, -⟩ := wilson_eigen_seed hβ hb₀ hn hδ0 hδ h0 h1 h2 h3 μ j0 hμ0 hmax hpos
    (fun t ht => (hkey t ht).2)
  have h78 : 0 ≤ 78 * δ := by linarith
  have hb0pos : (0 : ℝ) < b₀ := by exact_mod_cast (show 0 < b₀ by omega)
  have hrat' : ∀ j, j ≠ j0 → μ j / μ j0 ≤ (78 * δ) ^ ((b₀ : ℝ)⁻¹) := by
    intro j hj
    have hq0 : 0 ≤ μ j / μ j0 := div_nonneg (hμ0 j) hpos.le
    have := Real.rpow_le_rpow (pow_nonneg hq0 b₀) (hrat j hj) (inv_nonneg.2 hb0pos.le)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hq0, mul_inv_cancel₀ hb0pos.ne',
      Real.rpow_one] at this
  refine ⟨ι, e, μ, j0, hb, fun i => ⟨hμ0 i, hmax i⟩, htop, hpos, hrat, fun v hv => ?_⟩
  have hK : normalizedTransfer g n hβ = normalize (wilsonTransfer g n hβ) (μ j0) := by
    rw [normalizedTransfer, htop]
  rw [hK]
  exact norm_normalize_le e (R5.transferOp_isSymmetric hβ) hb hμ0 hpos
    (Real.rpow_nonneg h78 _) hrat' hv

/-- **E3 for the family** (seed `E1` explicit as hypothesis): along the contract quantifiers,
the operator of the public torus of side `P_p · D_N` satisfies the full operator package and the
gauge package. -/
theorem E3_OVOL_family (hT : WilsonTrajectory B C) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : RectangularSeedAt C ℓ) :
    ∀ᶠ p in atTop, 2 * ℓ ≤ (C.period p).val → ∀ᶠ N in atTop,
      KernelPackage hT ℓ N p ∧ GaugePackage hT N p :=
  transferKernel_phys_of_seed hT hℓ h

/-! ## E6 — the E8 operator is the physical transfer operator of the public family -/

/-- Trace identity of the cubic slice operator in every Hilbert basis. -/
theorem trace_wilson (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) {ι : Type}
    (e : HilbertBasis ι ℂ (SliceSpace g n)) (t : ℕ) (ht : 2 ≤ t) :
    HasSum (fun i => inner ℂ (e i) ((wilsonTransfer g n hβ ^ t) (e i)))
      ((R5.ZqG (toUGroup g) β ![t, n, n, n] : ℝ) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  have hs := R5.hasSum_trace_transferOp_pow (G := toUGroup g) (S := ![n, n, n]) hβ e m
  have hZ : R5.ZqG (toUGroup g) β ![m + 2, n, n, n] =
      ∫ a, R5.kpowG (toUGroup g) β (m + 1) (a, a) ∂(R5.sHaarG (toUGroup g) (S := ![n, n, n])) := by
    rw [R5.vec_cons_eq, ← R5.partition_rtorus_eq_Zq]
    exact R5.partition_eq_trace (n := m + 1) hβ
  rw [hZ]
  exact hs

theorem two_le_side (hT : WilsonTrajectory B C) (N p : ℕ) : 2 ≤ SeedPublic.side C N p := by
  have h4 : 4 ≤ (C.period p).val :=
    Nat.le_of_dvd (C.period p).pos (hT.periodFour p)
  have hD : 1 ≤ (C.denominator N).val := (C.denominator N).pos
  unfold SeedPublic.side
  nlinarith

/-- **E6 (operator identity), seed-free, at every `(N, p)`.** With `n = P_p · D_N` (the public
cube side), `β = C.beta N p`, `T = transferAt hT N p`:
1. `T` is **by definition** the corridor/E8 operator `R5.transferOpG (toUGroup g)` of the slice
   `(ℤ/n)³` at the family coupling, and `K = ‖T‖⁻¹ T` (normalization);
2. `T` is positive and compact on `L²(⊗ Haar)` of the slice (Hilbert space);
3. in **every** Hilbert basis `Tr Tⁿ = Zpub`, the normalizer of the public law `wilsonLaw`
   (same action, same `β`, same Haar);
4. gauge projection: `T = P_G T P_G`, `T = 0` on `phys⊥`, eigenvectors with nonzero eigenvalue
   and the fixed vectors of `K` are gauge invariant (`GaugePackage`);
5. vacuum sector: a unit Perron–Frobenius vector `Ω`, `T Ω = ‖T‖ Ω`, a.e. strictly positive,
   gauge invariant, with a strict finite-volume gap `λ₁ < ‖T‖` on `Ω⊥` (no seed);
6. family correlations: for every token word whose stencils fit in a time window of length
   `m + 2 ≤ n − r` (`1 ≤ r`), `Zpub · finiteMoment = Tr(T^{r+1} A_F)` for a bounded slab
   observable `F` (any Hilbert basis). -/
theorem E6_operator_identity (hT : WilsonTrajectory B C) (hreg : WilsonRegularity C)
    (D : WilsonData B C) (N p : ℕ) :
    transferAt hT N p = R5.transferOpG (toUGroup g)
        (S := ![SeedPublic.side C N p, SeedPublic.side C N p, SeedPublic.side C N p])
        (SeedPublic.beta_pos hT N p).le ∧
    kernelAt hT N p = ((‖transferAt hT N p‖⁻¹ : ℝ) : ℂ) • transferAt hT N p ∧
    (transferAt hT N p).IsPositive ∧ IsCompactOperator (transferAt hT N p) ∧
    (∀ {ι : Type} (e : HilbertBasis ι ℂ (SliceSpace g (SeedPublic.side C N p))),
      HasSum (fun i => inner ℂ (e i) ((transferAt hT N p ^ SeedPublic.side C N p) (e i)))
        ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℝ) : ℂ)) ∧
    GaugePackage hT N p ∧
    (∃ Ω : SliceSpace g (SeedPublic.side C N p), ‖Ω‖ = 1 ∧
      transferAt hT N p Ω = (‖transferAt hT N p‖ : ℂ) • Ω ∧
      (∀ᵐ V ∂(R5.sHaarG (toUGroup g)
          (S := ![SeedPublic.side C N p, SeedPublic.side C N p, SeedPublic.side C N p])),
        0 < (Ω V).re ∧ (Ω V).im = 0) ∧
      Ω ∈ phys (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p, SeedPublic.side C N p] ∧
      ∃ lam1 : ℝ, 0 ≤ lam1 ∧ lam1 < ‖transferAt hT N p‖ ∧
        ∀ f, inner ℂ Ω f = 0 → RCLike.re (inner ℂ (transferAt hT N p f) f) ≤ lam1 * ‖f‖ ^ 2) ∧
    (∃ st : C.Token → Finset (Axis → ℤ),
      (∀ (v : C.Token) (N p : ℕ) (x : Site (C.period p * C.denominator N)),
        PublicLocal g _ ((st v).image fun z =>
          (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x)) ∧
      ∀ {r m : ℕ} (_ : 1 ≤ r) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
        (_ : C.period p * C.denominator N = lw r m) {n : ℕ} (labels : Fin n → C.Token)
        (x : Fin n → Site (C.period p * C.denominator N))
        (a : ZMod (C.period p * C.denominator N).val)
        (_ : ∀ i, ∀ z ∈ st (labels i),
          (((z timeAxis : ℤ) : ZMod (C.period p * C.denominator N).val) +
            x i timeAxis - a).val ≤ m + 1)
        {ι : Type} (b : HilbertBasis ι ℂ (R5.SliceHilbertG (toUGroup g)
          ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val])),
        ∃ (K : ℝ) (F : Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] m → ℂ)
          (hF : Measurable F) (hFK : ∀ y, ‖F y‖ ≤ K),
          (∀ V, ‖∏ i, C.insertion N p (labels i) (x i) V‖ ≤ K) ∧
          HasSum (fun i => inner ℂ (b i)
              (((R5.transferOpG (toUGroup g)
                (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
                  (C.period p * C.denominator N).val]) hβ) ^ (r + 1))
                (Slab.slabOpC hβ hF hFK (b i))))
            ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
              C.finiteMoment N p labels x)) := by
  have hβ := (SeedPublic.beta_pos hT N p).le
  refine ⟨rfl, kernelAt_eq hT N p, R5.transferOp_isPositive hβ,
    R5.transferOp_isCompactOperator hβ, ?_, gaugePackage hT N p, ?_,
    exists_slab_finiteMoment_translate g D hreg⟩
  · intro ι e
    have hZ : Zpub g (C.period p * C.denominator N) C (C.beta N p) =
        R5.ZqG (toUGroup g) (C.beta N p) ![SeedPublic.side C N p, SeedPublic.side C N p,
          SeedPublic.side C N p, SeedPublic.side C N p] := by
      have e1 : Zpub g (C.period p * C.denominator N) C (C.beta N p) =
          partition g C.haar (C.beta N p) (cube (cubeSide C N p)) := rfl
      rw [e1, partition_cubeSide]
    rw [hZ]
    exact trace_wilson _ hβ e _ (two_le_side hT N p)
  · obtain ⟨-, Ω, h1, hΩ, hpos, lam1, hl0, hl1, hgap⟩ :=
      R5.transferOp_spectral_gap (G := toUGroup g)
        (S := ![SeedPublic.side C N p, SeedPublic.side C N p, SeedPublic.side C N p]) hβ
    have hne : (‖transferAt hT N p‖ : ℂ) ≠ 0 := by
      have := (R5.transferOp_spectral_gap (G := toUGroup g)
        (S := ![SeedPublic.side C N p, SeedPublic.side C N p, SeedPublic.side C N p]) hβ).1
      exact_mod_cast this.ne'
    refine ⟨Ω, h1, hΩ, hpos, ?_, lam1, hl0, hl1, hgap⟩
    exact (gaugePackage hT N p).2.2.2.2.2.2.2.1 Ω _ hΩ hne

end MassGapBridge.HB08




/-!
# HB-08 (E5): reflection-compatible tokens and sufficiency for `bridge_lat_unif`

`tokJ` (PONTE_hbmin) chooses the lattice token of every slot of the joint word independently
by `surjInv`. Here the **right** block keeps those tokens and the **left** block is obtained
from them by the lattice OS reflection `lattice.starToken` (in reversed order), i.e. the joint
lattice word is exactly `Θ(word) ⋆ word`:

* `tokR_left`/`tokR_right`: the reflection structure, by construction;
* `tokR_reflection`: eventually in `N`, the insertion of a left token at a time-mirrored site is
  the conjugate of the matching right insertion on time-mirrored links (`WilsonData.reflection`);
* `label_tokR`: through `L.adjoints.respects`, every slot of the new word carries the physical
  label `jlab` of the OS joint word, although its tag may differ from `tgJ` (`starToken`
  preserves the grade, `surjInv` need not);
* `corr_none_congr`: at time-ordered configurations, the unselected correlation depends only
  on the labels (phase `euclidean` law + `mixture`, pointwise, no Fubini);
* `integral_tokR_eq_Jh`: the smeared continuum correlation of the new word is `Jh`;
* `bridge_lat_unif_refl`: the reflection-paired lattice hypothesis `LatOSDiffUnifR` implies the
  gaps, by the same route as `bridge_lat_unif`.

No approved module is modified; no hypothesis beyond the fields of `ContinuumLimit` is added.
-/

set_option autoImplicit false

noncomputable section

namespace HB08

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V R4F
  R4G R4D R4Final R4Min YangMills.Wilson

/-! ## 1. Labels determine the unselected correlation at time-ordered points -/

section Labels

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem separated_of_strictMono {n : ℕ} {x : Points n} (hx : StrictMono fun k => time (x k)) :
    x ∈ WilsonFamily.separated n := by
  intro i j hij
  exact hx.injective (congrArg time hij)

/-- **Label determinacy.** If two tag families have the same physical labels, their unselected
correlations agree at every configuration with strictly increasing times. -/
theorem corr_none_congr (hR : T.Reconstructed) (P : Reconstruction.Phases T) {n : ℕ}
    (a b : Fin n → T.Tag)
    (hab : ∀ k, T.toLabel (a k).1 (a k).2 = T.toLabel (b k).1 (b k).2) (x : Points n)
    (hx : StrictMono fun k => time (x k)) :
    T.correlation none a x = T.correlation none b x := by
  have hsep := separated_of_strictMono hx
  rw [← hR.mixture a x hsep, ← hR.mixture b x hsep]
  congr 1
  funext i
  rw [← (P.source i).euclidean n a x hx, ← (P.source i).euclidean n b x hx]
  congr 1
  funext k
  exact hab k

/-- Points of `tsK` (which contains the support of `t_s`) have strictly increasing times. -/
theorem strictMono_of_mem_tsK {m : ℕ} (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ)
    (F : Points (m + 1 + (m + 1)) → ℂ) {s : ℝ} (hs : 0 ≤ s) (hGg : tsupport G ⊆ Good m)
    {x : Points (m + 1 + (m + 1))} (hx : x ∈ tsK h G F s) : StrictMono fun k => time (x k) := by
  obtain ⟨q, ⟨-, hL, hR, -⟩, rfl⟩ := hx
  have e : (fun k => time ((eucPt (absT s q.1 q.2.1 q.2.2.1) q.2.2.2) k)) =
      absT s q.1 q.2.1 q.2.2.1 := funext fun k => time_eucPt _ _ k
  rw [e]
  exact absT_strictMono hs _ (hGg hL) (hGg hR)

end Labels

/-! ## 2. Reflection-compatible tokens -/

section Tokens

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g} {T : Hierarchy C}

/-- **Reflection-compatible lattice tokens of the joint word.** Right block: the tokens of
`tokJ`; left block: their lattice OS reflections, in reversed order. -/
def tokR (hR : T.Reconstructed) (D : WilsonData B C) (w : List (T.labels.carrier × TestFunction))
    {m : ℕ} (hl : w.length = m + 1) : Fin (m + 1 + (m + 1)) → C.Token :=
  Fin.append (fun i => D.starToken (tokJ hR w hl (Fin.natAdd (m + 1) (Fin.rev i))))
    (fun j => tokJ hR w hl (Fin.natAdd (m + 1) j))

variable (hR : T.Reconstructed) (D : WilsonData B C) (w : List (T.labels.carrier × TestFunction))
  {m : ℕ} (hl : w.length = m + 1)

theorem tokR_right (j : Fin (m + 1)) :
    tokR hR D w hl (Fin.natAdd (m + 1) j) = tokJ hR w hl (Fin.natAdd (m + 1) j) := by
  rw [tokR, Fin.append_right]

/-- **The joint lattice word is `Θ(right word) ⋆ right word`.** -/
theorem tokR_left (i : Fin (m + 1)) :
    tokR hR D w hl (Fin.castAdd (m + 1) i) =
      D.starToken (tokR hR D w hl (Fin.natAdd (m + 1) (Fin.rev i))) := by
  rw [tokR_right, tokR, Fin.append_left]

/-- **Lattice reflection law of the paired tokens**, eventually in the mesh, uniformly in the
volume, sites and configurations (from `WilsonData.reflection`, finitely many tokens). -/
theorem tokR_reflection :
    ∀ᶠ N : ℕ in atTop, ∀ (i : Fin (m + 1)) (p : ℕ) (x : Site (C.period p * C.denominator N))
      (U : Configuration g (C.period p * C.denominator N)),
      C.insertion N p (tokR hR D w hl (Fin.castAdd (m + 1) i)) (timeMirror x) U =
        star (C.insertion N p (tokR hR D w hl (Fin.natAdd (m + 1) (Fin.rev i))) x
          (timeMirrorLinks U)) := by
  have h := Filter.eventually_all.2 fun i : Fin (m + 1) =>
    D.reflection (tokR hR D w hl (Fin.natAdd (m + 1) (Fin.rev i)))
  filter_upwards [h] with N hN i p x U
  rw [tokR_left]
  exact hN i p x U

/-- **Labels of the paired tokens**: through `AdjointOn.respects`, slot `k` carries the label
`jlab k` of the OS joint word. -/
theorem label_tokR (hadj : D.AdjointOn T) (k : Fin (m + 1 + (m + 1))) :
    WilsonData.physicalLabel T (tokR hR D w hl k) = jlab w hl k := by
  have hright : ∀ j : Fin (m + 1),
      WilsonData.physicalLabel T (tokJ hR w hl (Fin.natAdd (m + 1) j)) = labU w hl j := by
    intro j
    have e1 : T.project (tokJ hR w hl (Fin.natAdd (m + 1) j)) =
        tgJ hR w hl (Fin.natAdd (m + 1) j) := congrFun (project_tokJ hR w hl) _
    have e2 : T.toLabel (tgJ hR w hl (Fin.natAdd (m + 1) j)).1
        (tgJ hR w hl (Fin.natAdd (m + 1) j)).2 = jlab w hl (Fin.natAdd (m + 1) j) :=
      congrFun (htgJ hR w hl) (Fin.natAdd (m + 1) j)
    unfold WilsonData.physicalLabel
    rw [e1, e2, jlab, Fin.append_right]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [tokR_left, hadj.respects, tokR_right, hright, jlab, Fin.append_left]
  · rw [tokR_right, hright, jlab, Fin.append_right]

/-- **Correlation identity**: at time-ordered configurations the unselected correlation of the
paired word equals that of the OS joint word `tgJ`. -/
theorem corr_tokR (hadj : D.AdjointOn T) (P : Reconstruction.Phases T)
    (x : Points (m + 1 + (m + 1))) (hx : StrictMono fun k => time (x k)) :
    T.correlation none (T.project ∘ tokR hR D w hl) x = T.correlation none (tgJ hR w hl) x := by
  refine corr_none_congr hR P _ _ (fun k => ?_) x hx
  have e1 := label_tokR hR D w hl hadj k
  have e2 : T.toLabel (tgJ hR w hl k).1 (tgJ hR w hl k).2 = jlab w hl k :=
    congrFun (htgJ hR w hl) k
  unfold WilsonData.physicalLabel at e1
  rw [e2]
  exact e1

/-- **The smeared continuum correlation of the paired word is `Jh`.** -/
theorem integral_tokR_eq_Jh (hadj : D.AdjointOn T) (P : Reconstruction.Phases T)
    (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (s : ℝ) (hs : 0 ≤ s) :
    ∫ x, (tsTest h G (Fj w hl (T := T)) s hh hhc hG hGc hGg (contDiff_Fj w hl)
      (hasCompactSupport_Fj w hl hw) hs) x * T.correlation none (T.project ∘ tokR hR D w hl) x =
      Jh hR w hl G h s := by
  show _ = ∫ x, tsFun h G (Fj w hl) s x * T.correlation none (tgJ hR w hl) x
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show tsFun h G (Fj w hl) s x * _ = tsFun h G (Fj w hl) s x * _
  by_cases hx : tsFun h G (Fj w hl) s x = 0
  · rw [hx, zero_mul, zero_mul]
  · have hmem := support_tsFun_subset h G (Fj w hl (T := T)) s hx
    rw [corr_tokR hR D w hl hadj P x (strictMono_of_mem_tsK h G _ hs hGg hmem)]

end Tokens

/-! ## 3. The reflection-paired lattice hypothesis and the bridge -/

section Bridge

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

/-- Lattice difference of the smeared reflected heat moments, **with the reflection-paired
tokens** `tokR` (left block = lattice OS reflection of the right block). -/
def latDiffR (L : ContinuumLimit lattice values volumes T)
    (w : List (T.labels.carrier × TestFunction)) {m : ℕ}
    (hl : w.length = m + 1) (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (N p : ℕ) : ℂ :=
  C.smear N p (tokR L.reconstruction lattice w hl)
      (tsTest h G (Fj w hl (T := T)) s hh hhc hG hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw) hs) -
    C.smear N p (tokR L.reconstruction lattice w hl)
      (tsTest h G (Fj w hl (T := T)) t hh hhc hG hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw) ht)

/-- **hb_lat (uniform), reflection-paired form.** Same quantifiers as `LatOSDiffUnif`, for the
lattice words `Θ(word) ⋆ word` built from `L.adjoints`-compatible tokens. -/
def LatOSDiffUnifR (L : ContinuumLimit lattice values volumes T) (Δ : ℝ) : Prop :=
  ∃ (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h),
    tsupport h ⊆ Ioi 0 ∧ ∫ c, h c = 1 ∧
    ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
      (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
      (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m), ∃ (A : ℝ) (K N0 : ℕ), ∀ k ≥ K, ∀ N ≥ N0,
        ∀ (s t : ℝ) (hs : 1 ≤ s) (hst : s ≤ t),
          C.suitable (volumes k) (tsTest h G (Fj w hl (T := T)) s hh hhc hG hGc hGg (contDiff_Fj w hl)
            (hasCompactSupport_Fj w hl hw) (zero_le_one.trans hs)) →
          C.suitable (volumes k) (tsTest h G (Fj w hl (T := T)) t hh hhc hG hGc hGg (contDiff_Fj w hl)
            (hasCompactSupport_Fj w hl hw) (zero_le_one.trans (hs.trans hst))) →
          ‖latDiffR L w hl hw h G hh hhc hG hGc hGg s t (zero_le_one.trans hs)
            (zero_le_one.trans (hs.trans hst)) N (volumes k)‖ ≤ A * Real.exp (-(Δ * s))

/-- **E5 sufficiency.** The reflection-paired uniform lattice hypothesis implies `hb_min`. -/
theorem unifR_imp_min (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    (hu : LatOSDiffUnifR L Δ) : ContOSDecayMin L.reconstruction Δ := by
  obtain ⟨P⟩ := L.vacuumSectors
  obtain ⟨h, hh, hhc, hhpos, h1, hd⟩ := hu
  refine ⟨h, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  obtain ⟨A, K, N0, hA⟩ := hd w m hl hw G hG hGc hGg
  refine ⟨A, fun s t hs hst => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := zero_le_one.trans hs
  have ht0 : (0 : ℝ) ≤ t := zero_le_one.trans (hs.trans hst)
  have hbd : ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      ‖latDiffR L w hl hw h G hh hhc hG hGc hGg s t hs0 ht0 N (volumes k)‖ ≤
        A * Real.exp (-(Δ * s)) := by
    filter_upwards [eventually_ge_atTop K,
      (L.smeared _ (tokR L.reconstruction lattice w hl) (tsTest h G (Fj w hl (T := T)) s hh hhc hG
        hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw) hs0)).1,
      (L.smeared _ (tokR L.reconstruction lattice w hl) (tsTest h G (Fj w hl (T := T)) t hh hhc hG
        hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw) ht0)).1] with k hk hks hkt
    exact (eventually_ge_atTop N0).mono fun N hN => hA k hk N hN s t hs hst hks hkt
  obtain ⟨r1, h11, h12⟩ := exists_doubleLimit L.smeared (tokR L.reconstruction lattice w hl)
    (tsTest h G (Fj w hl (T := T)) s hh hhc hG hGc hGg (contDiff_Fj w hl)
      (hasCompactSupport_Fj w hl hw) hs0)
  obtain ⟨r2, h21, h22⟩ := exists_doubleLimit L.smeared (tokR L.reconstruction lattice w hl)
    (tsTest h G (Fj w hl (T := T)) t hh hhc hG hGc hGg (contDiff_Fj w hl)
      (hasCompactSupport_Fj w hl hw) ht0)
  have hn := norm_le_of_doubleLimit (row := fun k => r1 k - r2 k)
    (by filter_upwards [h11, h21] with k hk1 hk2; exact hk1.sub hk2) (h12.sub h22) hbd
  rw [integral_tokR_eq_Jh L.reconstruction lattice w hl L.adjoints P hw h G hh hhc hG hGc hGg s hs0,
    integral_tokR_eq_Jh L.reconstruction lattice w hl L.adjoints P hw h G hh hhc hG hGc hGg t ht0]
    at hn
  rw [← Complex.sub_re]
  exact (Complex.re_le_norm _).trans hn

/-- **Bridge from the reflection-paired uniform lattice hypothesis** (E5): applies exactly as
`bridge_lat_unif`, with tokens compatible with `L.adjoints`. -/
theorem bridge_lat_unif_refl (L : ContinuumLimit lattice values volumes T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hu : LatOSDiffUnifR L Δ) : HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ := by
  obtain ⟨P⟩ := L.vacuumSectors
  exact bridge_min L.reconstruction L.fieldSpace P hΔ (unifR_imp_min L hu)

end Bridge

end HB08




/-! ######## HB-08.7 (E4) ######## -/

/-!
# HB-08.7 — E4 (part 1): the smoothed insertion operator and the 16-term identity

Steps 1–2 of HB-08.7. Only new lemmas over approved, compiled modules; nothing is modified.

* `slabOp_smul`, `slabOpC_add`, `slabOpC_smul`, `slabOpC_sum`: the complex slab operator is
  linear in the observable (the approved modules only had `slabOp_add` for real observables).
* `smoothObs`: `F_c = Σ_{j ∈ s} c_j F_j`, a finite linear combination of slab observables;
  `slabOpC_smoothObs`: `A_{F_c} = Σ_j c_j A_{F_j}` (**the smoothed insertion operator, by
  linearity**).
* `Hq_eq_moments_smooth`: the 16-term identity for `Â_{F_c}`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5

namespace MassGapBridge.Slab

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SConfig" => YangMillsMassGap.R5.SConfigG G
local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G

variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-! ## 1. Linearity of the slab operator in the observable -/

omit [∀ k, NeZero (S k)] in
theorem abs_smul_le_of {m : ℕ} {F : SlabObs G S m → ℝ} {C : ℝ} (c : ℝ)
    (hC : ∀ x, |F x| ≤ C) : ∀ x, |(c • F) x| ≤ |c| * C := fun x => by
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

/-- `A_{c F} = c A_F` (real `c`). -/
theorem slabOp_smul {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ x, |F x| ≤ C) (c : ℝ) :
    slabOp hβ (hF.const_smul c) (abs_smul_le_of c hC) = (c : ℂ) • slabOp hβ hF hC := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  have hk := slabKer_smul (G := G) (S := S) β c F
  filter_upwards [coeFn_kOp (measurable_slabKer β (hF.const_smul c)) (abs_slabKer_le hβ
      (abs_smul_le_of c hC)) f,
    Lp.coeFn_smul (c : ℂ) (slabOp hβ hF hC f),
    coeFn_kOp (measurable_slabKer β hF) (abs_slabKer_le hβ hC) f] with V e es e1
  show (slabOp hβ (hF.const_smul c) (abs_smul_le_of c hC) f) V =
    ((c : ℂ) • (slabOp hβ hF hC f)) V
  rw [es, Pi.smul_apply]
  unfold slabOp
  rw [e, e1]
  unfold applyK
  rw [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
  show ((slabKerG G β (c • F) (V, V') : ℝ) : ℂ) * f V' =
    (c : ℂ) * (((slabKerG G β F (V, V') : ℝ) : ℂ) * f V')
  rw [hk]; push_cast; ring

/-- Function-level congruence for the real slab operator. -/
theorem slabOp_congrF {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F F' : SlabObs G S m → ℝ} (h : F = F')
    (hF : Measurable F) (hF' : Measurable F') {C C' : ℝ} (hC : ∀ x, |F x| ≤ C)
    (hC' : ∀ x, |F' x| ≤ C') : slabOp hβ hF hC = slabOp hβ hF' hC' := by
  subst h
  exact slabOp_congr hβ hF hC hC'

omit [∀ k, NeZero (S k)] in
theorem norm_add_le_of {m : ℕ} {F₁ F₂ : SlabObs G S m → ℂ} {C₁ C₂ : ℝ}
    (hC₁ : ∀ x, ‖F₁ x‖ ≤ C₁) (hC₂ : ∀ x, ‖F₂ x‖ ≤ C₂) : ∀ x, ‖(F₁ + F₂) x‖ ≤ C₁ + C₂ :=
  fun x => (norm_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))

omit [∀ k, NeZero (S k)] in
theorem norm_smul_le_of {m : ℕ} {F : SlabObs G S m → ℂ} {C : ℝ} (c : ℂ)
    (hC : ∀ x, ‖F x‖ ≤ C) : ∀ x, ‖(c • F) x‖ ≤ ‖c‖ * C := fun x => by
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

/-- `A_{F₁ + F₂} = A_{F₁} + A_{F₂}` (complex observables). -/
theorem slabOpC_add {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F₁ F₂ : SlabObs G S m → ℂ}
    (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) {C₁ C₂ : ℝ} (hC₁ : ∀ x, ‖F₁ x‖ ≤ C₁)
    (hC₂ : ∀ x, ‖F₂ x‖ ≤ C₂) :
    slabOpC hβ (hF₁.add hF₂) (norm_add_le_of hC₁ hC₂) =
      slabOpC hβ hF₁ hC₁ + slabOpC hβ hF₂ hC₂ := by
  unfold slabOpC
  have hre : slabOp hβ (Complex.measurable_re.comp (hF₁.add hF₂))
      (abs_re_le_of (norm_add_le_of hC₁ hC₂)) =
      slabOp hβ (Complex.measurable_re.comp hF₁) (abs_re_le_of hC₁) +
        slabOp hβ (Complex.measurable_re.comp hF₂) (abs_re_le_of hC₂) := by
    rw [← slabOp_add]
    exact slabOp_congrF hβ (funext fun x => by simp) _ _ _ _
  have him : slabOp hβ (Complex.measurable_im.comp (hF₁.add hF₂))
      (abs_im_le_of (norm_add_le_of hC₁ hC₂)) =
      slabOp hβ (Complex.measurable_im.comp hF₁) (abs_im_le_of hC₁) +
        slabOp hβ (Complex.measurable_im.comp hF₂) (abs_im_le_of hC₂) := by
    rw [← slabOp_add]
    exact slabOp_congrF hβ (funext fun x => by simp) _ _ _ _
  rw [hre, him, smul_add]
  abel

/-- `A_{c F} = c A_F` (complex `c`). -/
theorem slabOpC_smul {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) (c : ℂ) :
    slabOpC hβ (hF.const_smul c) (norm_smul_le_of c hC) = c • slabOpC hβ hF hC := by
  set Ar := slabOp hβ (Complex.measurable_re.comp hF) (abs_re_le_of hC)
  set Ai := slabOp hβ (Complex.measurable_im.comp hF) (abs_im_le_of hC)
  have hr := Complex.measurable_re.comp hF
  have hi := Complex.measurable_im.comp hF
  -- real and imaginary parts of `c F`
  have hreF : (Complex.re ∘ (c • F)) = c.re • (Complex.re ∘ F) + (-c.im) • (Complex.im ∘ F) := by
    funext x; simp [Complex.mul_re]; ring
  have himF : (Complex.im ∘ (c • F)) = c.re • (Complex.im ∘ F) + c.im • (Complex.re ∘ F) := by
    funext x; simp [Complex.mul_im]
  have hre : slabOp hβ (Complex.measurable_re.comp (hF.const_smul c))
      (abs_re_le_of (norm_smul_le_of c hC)) = (c.re : ℂ) • Ar + ((-c.im : ℝ) : ℂ) • Ai := by
    rw [← slabOp_smul hβ hr (abs_re_le_of hC), ← slabOp_smul hβ hi (abs_im_le_of hC),
      ← slabOp_add]
    exact slabOp_congrF hβ hreF _ _ _ _
  have him : slabOp hβ (Complex.measurable_im.comp (hF.const_smul c))
      (abs_im_le_of (norm_smul_le_of c hC)) = (c.re : ℂ) • Ai + (c.im : ℂ) • Ar := by
    rw [← slabOp_smul hβ hi (abs_im_le_of hC), ← slabOp_smul hβ hr (abs_re_le_of hC),
      ← slabOp_add]
    exact slabOp_congrF hβ himF _ _ _ _
  unfold slabOpC
  rw [hre, him]
  conv_rhs => rw [← Complex.re_add_im c]
  simp only [smul_add, add_smul, smul_smul]
  push_cast
  have hI : Complex.I * (c.im : ℂ) = (c.im : ℂ) * Complex.I := mul_comm _ _
  rw [hI]
  match_scalars <;> first | linear_combination (-(c.im : ℂ)) * Complex.I_mul_I | ring

/-! ## 2. The smoothed observable and the smoothed insertion operator -/

variable {ι : Type*}

/-- **Smoothed observable** `F_c = Σ_{j ∈ s} c_j F_j` (finite linear combination of slab
observables of the same window). For the public word with test `t`, `c_x = a^{4n} t(x)` and
`F_x = ∏ᵢ insertion(vᵢ, xᵢ)` placed in the window. -/
def smoothObs {m : ℕ} (s : Finset ι) (c : ι → ℂ) (F : ι → SlabObs G S m → ℂ) :
    SlabObs G S m → ℂ :=
  fun x => ∑ j ∈ s, c j * F j x

omit [∀ k, NeZero (S k)] in
theorem measurable_smoothObs {m : ℕ} (s : Finset ι) (c : ι → ℂ) {F : ι → SlabObs G S m → ℂ}
    (hF : ∀ j, Measurable (F j)) : Measurable (smoothObs s c F) :=
  Finset.measurable_sum s fun j _ => measurable_const.mul (hF j)

omit [∀ k, NeZero (S k)] in
/-- The sup bound of the smoothed observable: `Σ_j ‖c_j‖ C_j`. On the public lattice this is
`a^{4n} Σ_x |t(x)| sup|∏ insertion|`: a per-lattice number with no control as `N → ∞`. -/
theorem norm_smoothObs_le {m : ℕ} (s : Finset ι) (c : ι → ℂ) {F : ι → SlabObs G S m → ℂ}
    {C : ι → ℝ} (hC : ∀ j, ∀ x, ‖F j x‖ ≤ C j) :
    ∀ x, ‖smoothObs s c F x‖ ≤ ∑ j ∈ s, ‖c j‖ * C j := fun x => by
  unfold smoothObs
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC j x) (norm_nonneg _)

/-- **Step 1 — the smoothed insertion operator, by linearity**:
`A_{Σ c_j F_j} = Σ_j c_j A_{F_j}`. -/
theorem slabOpC_smoothObs {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (s : Finset ι) (c : ι → ℂ)
    {F : ι → SlabObs G S m → ℂ} (hF : ∀ j, Measurable (F j)) {C : ι → ℝ}
    (hC : ∀ j, ∀ x, ‖F j x‖ ≤ C j) :
    slabOpC hβ (measurable_smoothObs s c hF) (norm_smoothObs_le s c hC) =
      ∑ j ∈ s, c j • slabOpC hβ (hF j) (hC j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : ∀ x : SlabObs G S m, ‖(fun _ => (0 : ℂ)) x‖ ≤ 0 := fun _ => by simp
    have e1 : slabOpC hβ (measurable_smoothObs (∅ : Finset ι) c hF) (norm_smoothObs_le ∅ c hC) =
        slabOpC hβ (measurable_const.const_smul (0 : ℂ)) (norm_smul_le_of 0 hz) :=
      slabOpC_congr hβ (funext fun x => by simp [smoothObs]) _ _ _ _
    rw [e1, Finset.sum_empty]
    exact (slabOpC_smul hβ measurable_const hz 0).trans (zero_smul ℂ _)
  | insert j s hj ih =>
    have e1 : slabOpC hβ (measurable_smoothObs (insert j s) c hF)
        (norm_smoothObs_le (insert j s) c hC) =
        slabOpC hβ (((hF j).const_smul (c j)).add (measurable_smoothObs s c hF))
          (norm_add_le_of (norm_smul_le_of (c j) (hC j)) (norm_smoothObs_le s c hC)) :=
      slabOpC_congr hβ (funext fun x => by simp [smoothObs, Finset.sum_insert hj]) _ _ _ _
    rw [e1, slabOpC_add hβ ((hF j).const_smul (c j)) (measurable_smoothObs s c hF)
      (norm_smul_le_of (c j) (hC j)) (norm_smoothObs_le s c hC),
      slabOpC_smul hβ (hF j) (hC j) (c j), ih, Finset.sum_insert hj]

end MassGapBridge.Slab

/-! ## 2'. Step 2 — the 16-term identity for the smoothed operator -/

namespace MassGapBridge.HB087

open YangMills YangMillsMassGap.PublicBridge MassGapBridge.TransferKernel MassGapBridge.Replica

variable {g : GaugeGroup}

/-- **Step 2.** For the normalized Wilson transfer operator of the slice `(ℤ/n)³` there is an
eigenbasis (`λ_{j0} = 1`) such that, for every finite family of window observables `F_j`
(`‖F_j‖ ≤ C_j`) and coefficients `c_j`, the operator `Â = ‖T‖^{-(m+1)} Σ_j c_j A_{F_j}` (the
smoothed insertion operator, `slabOpC_smoothObs`) satisfies the replica identity
`H = Σ_{α,γ} σ_ασ_γ ⟨H^L_{αγ}⟩_M ⟨H^R_{αγ}⟩_M` on the torus of time length `M = 2s+u+v`, with the
16 moments those of observables built from `F_c = Σ c_j F_j`, `conj F_c ∘ Θ` and `1`. -/
theorem Hq_eq_moments_smooth (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g n)) (lam : ι → ℝ) (j0 : ι),
      (∀ i, normalizedTransfer g n hβ (b i) = (lam i : ℂ) • b i) ∧ lam j0 = 1 ∧ Spec lam ∧
      ∀ (m : ℕ) {κ : Type} (s : Finset κ) (c : κ → ℂ)
        (F : κ → Slab.SlabObs (toUGroup g) ![n, n, n] m → ℂ) (hF : ∀ j, Measurable (F j))
        (Cb : κ → ℝ) (hC : ∀ j x, ‖F j x‖ ≤ Cb j) (u v w w' : ℕ), 2 ≤ w →
        2 * (m + 1) + u + v + w + w' = 2 * v →
        ∃ zL zR : Fin 4 → Fin 4 → ℂ,
          (∀ α γ, Slab.IsMoment (toUGroup g) ![n, n, n] β (2 * (m + 1) + u + v)
              (Slab.cL (∑ j ∈ s, ‖c j‖ * Cb j) α * Slab.cL (∑ j ∈ s, ‖c j‖ * Cb j) γ) (zL α γ) ∧
            Slab.IsMoment (toUGroup g) ![n, n, n] β (2 * (m + 1) + u + v)
              (Slab.cR (∑ j ∈ s, ‖c j‖ * Cb j) α * Slab.cR (∑ j ∈ s, ‖c j‖ * Cb j) γ) (zR α γ)) ∧
          ((Hq b ((((‖wilsonTransfer g n hβ‖ ^ (m + 1))⁻¹ : ℝ) : ℂ) •
              ∑ j ∈ s, c j • Slab.slabOpC hβ (hF j) (hC j)) lam (m + 1) u v w w' : ℝ) : ℂ) =
            ∑ α : Fin 4, ∑ γ : Fin 4, ((sg α : ℝ) : ℂ) * ((sg γ : ℝ) : ℂ) * (zL α γ * zR α γ) := by
  obtain ⟨ι, b, lam, j0, hK, h1, hl, hH⟩ := Hq_eq_moments_wilson (g := g) n hβ
  refine ⟨ι, b, lam, j0, hK, h1, hl, fun m κ s c F hF Cb hC u v w w' hw hM => ?_⟩
  rw [← Slab.slabOpC_smoothObs hβ s c hF hC]
  exact hH m _ (Slab.measurable_smoothObs s c hF) _ (Slab.norm_smoothObs_le s c hC) u v w w' hw hM

/-- The current (sup-norm) consequence for the smoothed operator: `H ≤ 16 (Σ_j ‖c_j‖ C_j)⁴`.
On the public lattice `Σ_j ‖c_j‖ C_j = a^{4n} Σ_x |t(x)| sup|∏ insertion|`, which is not
controlled as `N → ∞`: this is what steps 3–4 try to replace. -/
theorem Hq_smooth_le_sup (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g n)) (lam : ι → ℝ) (j0 : ι),
      (∀ i, normalizedTransfer g n hβ (b i) = (lam i : ℂ) • b i) ∧ lam j0 = 1 ∧ Spec lam ∧
      ∀ (m : ℕ) {κ : Type} (s : Finset κ) (c : κ → ℂ)
        (F : κ → Slab.SlabObs (toUGroup g) ![n, n, n] m → ℂ) (hF : ∀ j, Measurable (F j))
        (Cb : κ → ℝ) (hC : ∀ j x, ‖F j x‖ ≤ Cb j) (u v w w' : ℕ), 2 ≤ w →
        2 * (m + 1) + u + v + w + w' = 2 * v →
          Hq b ((((‖wilsonTransfer g n hβ‖ ^ (m + 1))⁻¹ : ℝ) : ℂ) •
              ∑ j ∈ s, c j • Slab.slabOpC hβ (hF j) (hC j)) lam (m + 1) u v w w' ≤
            16 * (∑ j ∈ s, ‖c j‖ * Cb j) ^ 4 := by
  obtain ⟨ι, b, lam, j0, hK, h1, hl, hH⟩ := Hq_le_wilson (g := g) n hβ
  refine ⟨ι, b, lam, j0, hK, h1, hl, fun m κ s c F hF Cb hC u v w w' hw hM => ?_⟩
  rw [← Slab.slabOpC_smoothObs hβ s c hF hC]
  exact hH m _ (Slab.measurable_smoothObs s c hF) _ (Slab.norm_smoothObs_le s c hC) u v w w' hw hM

end MassGapBridge.HB087

/-! ## 3. Step 3 — Hölder: a moment of four factors is bounded by fourth moments -/

namespace MassGapBridge.HB087

open MeasureTheory
open scoped ENNReal

/-- **Four-factor Hölder** (`p = 4` for each factor), for any measure. -/
theorem enorm_integral_prod4_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Fin 4 → α → ℂ) (hf : ∀ i, AEMeasurable (f i) μ) :
    ‖∫ a, ∏ i, f i a ∂μ‖ₑ ≤ ∏ i, (∫⁻ a, ‖f i a‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) := by
  have hpt : ∀ a, ‖∏ i, f i a‖ₑ = ∏ i, (‖f i a‖ₑ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := fun a => by
    have h1 : ‖∏ i, f i a‖ₑ = ∏ i, ‖f i a‖ₑ := by
      simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]
    rw [h1]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  calc ‖∫ a, ∏ i, f i a ∂μ‖ₑ ≤ ∫⁻ a, ‖∏ i, f i a‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ a, ∏ i, (‖f i a‖ₑ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ∂μ := lintegral_congr fun a => hpt a
    _ ≤ ∏ i, (∫⁻ a, ‖f i a‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) :=
        ENNReal.lintegral_prod_norm_pow_le Finset.univ
          (fun i _ => ((hf i).enorm).pow_const _) (by norm_num) (fun _ _ => by norm_num)

/-- **Weighted four-factor Hölder**: with a nonnegative weight `ρ` (the Boltzmann factor),
`‖∫ (∏ fᵢ) ρ‖ ≤ ∏ (∫ ‖fᵢ‖⁴ ρ)^{1/4}`. -/
theorem enorm_integral_prod4_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Fin 4 → α → ℂ) (hf : ∀ i, AEMeasurable (f i) μ) (ρ : α → ℝ) (hρ : Measurable ρ)
    (hρ0 : ∀ a, 0 ≤ ρ a) :
    ‖∫ a, (∏ i, f i a) * (ρ a : ℂ) ∂μ‖ₑ ≤
      ∏ i, (∫⁻ a, ‖f i a‖ₑ ^ (4 : ℝ) * ENNReal.ofReal (ρ a) ∂μ) ^ (1 / 4 : ℝ) := by
  set q : α → ℝ := fun a => ρ a ^ (1 / 4 : ℝ) with hq
  set f' : Fin 4 → α → ℂ := fun i a => f i a * (q a : ℂ) with hf'
  have hq4 : ∀ a, q a ^ 4 = ρ a := fun a => by
    rw [hq]; dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hρ0 a)]
    norm_num
  have hprod : ∀ a, ∏ i, f' i a = (∏ i, f i a) * (ρ a : ℂ) := fun a => by
    rw [hf']; dsimp only
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.ofReal_pow, hq4]
  have hqm : Measurable q := hρ.pow_const _
  have hf'm : ∀ i, AEMeasurable (f' i) μ := fun i =>
    (hf i).mul (Complex.measurable_ofReal.comp hqm).aemeasurable
  have h := enorm_integral_prod4_le μ f' hf'm
  simp_rw [hprod] at h
  refine h.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
  congr 1
  refine lintegral_congr fun a => ?_
  rw [hf']; dsimp only
  have hqa : 0 ≤ q a := Real.rpow_nonneg (hρ0 a) _
  rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hqa,
    ENNReal.ofReal_rpow_of_nonneg hqa (by norm_num)]
  congr 1
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hq4]

end MassGapBridge.HB087

namespace MassGapBridge.Slab

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

local notation "slices" => YangMillsMassGap.R5.slicesG G

/-- **Step 3 on the slab torus.** The unnormalized Wilson moment of a product of four window
observables is bounded by the fourth moments of the factors:
`‖∫ (∏ Fᵢ) e^{−βS}‖ ≤ ∏ (∫ ‖Fᵢ‖⁴ e^{−βS})^{1/4}`. Dividing by `Z = ∏ Z^{1/4}` gives the
normalized form `|⟨∏ Fᵢ⟩| ≤ ∏ ⟨|Fᵢ|⁴⟩^{1/4}`: the sup norm `C` of `H ≤ 16C⁴` is replaced by the
fourth moment `⟨|F|⁴⟩`. -/
theorem enorm_moment_prod4_le (β : ℝ) {m : ℕ} (r : ℕ) (F : Fin 4 → SlabObs G S m → ℂ)
    (hF : ∀ i, Measurable (F i)) :
    ‖∫ U, (∏ i, F i (slabProj r (slices U))) * (boltz β U : ℂ)
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S))‖ₑ ≤
      ∏ i, (∫⁻ U, ‖F i (slabProj r (slices U))‖ₑ ^ (4 : ℝ) * ENNReal.ofReal (boltz β U)
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S))) ^ (1 / 4 : ℝ) := by
  have hm : ∀ i, AEMeasurable (fun U => F i (slabProj r (slices U)))
      (YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) := fun i =>
    ((hF i).comp ((measurable_slabProj r).comp measurable_slices)).aemeasurable
  exact HB087.enorm_integral_prod4_mul_le
    (YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S))
    (fun i U => F i (slabProj r (slices U))) hm (fun U => boltz β U)
    (continuous_boltz β).measurable (fun U => (Real.exp_pos _).le)

end MassGapBridge.Slab

/-! ## 4. Step 4 — which moments `Converges` covers: coincidences, reflections, torus -/

namespace MassGapBridge.HB087

open MeasureTheory Filter Topology
open YangMills YangMills.Wilson
open scoped ComplexConjugate

variable {g : GaugeGroup}

/-- A separated test vanishes at every configuration with two coinciding points. -/
theorem separatedTest_eq_zero {n : ℕ} (T : SeparatedTest n) {x : Points n}
    (hx : ¬ Function.Injective x.ofLp) : T x = 0 := by
  by_contra h
  exact hx (T.tsupport_subset (subset_tsupport _ h))

/-- **Coincidences.** No separated test agrees with a function that is nonzero at a
configuration with two coinciding points. -/
theorem no_separatedTest_of_coincident {n : ℕ} (Φ : Points n → ℂ) {x : Points n}
    (hx : ¬ Function.Injective x.ofLp) (hΦ : Φ x ≠ 0) :
    ¬ ∃ T : SeparatedTest n, ∀ y, T y = Φ y := by
  rintro ⟨T, hT⟩
  exact hΦ ((hT x).symm.trans (separatedTest_eq_zero T hx))

/-- The fourfold diagonal `(y, y, y, y)` of a word configuration. -/
def diag4 {n : ℕ} (y : Points n) : Points (n + n + (n + n)) :=
  WithLp.toLp 2 (Fin.append (Fin.append y.ofLp y.ofLp) (Fin.append y.ofLp y.ofLp))

theorem diag4_ll {n : ℕ} (y : Points n) (i : Fin n) :
    (diag4 y).ofLp (Fin.castAdd (n + n) (Fin.castAdd n i)) = y.ofLp i := by
  unfold diag4; rw [WithLp.ofLp_toLp, Fin.append_left, Fin.append_left]

theorem diag4_lr {n : ℕ} (y : Points n) (i : Fin n) :
    (diag4 y).ofLp (Fin.castAdd (n + n) (Fin.natAdd n i)) = y.ofLp i := by
  unfold diag4; rw [WithLp.ofLp_toLp, Fin.append_left, Fin.append_right]

theorem diag4_rl {n : ℕ} (y : Points n) (i : Fin n) :
    (diag4 y).ofLp (Fin.natAdd (n + n) (Fin.castAdd n i)) = y.ofLp i := by
  unfold diag4; rw [WithLp.ofLp_toLp, Fin.append_right, Fin.append_left]

theorem diag4_rr {n : ℕ} (y : Points n) (i : Fin n) :
    (diag4 y).ofLp (Fin.natAdd (n + n) (Fin.natAdd n i)) = y.ofLp i := by
  unfold diag4; rw [WithLp.ofLp_toLp, Fin.append_right, Fin.append_right]

theorem not_injective_diag4 {n : ℕ} (hn : 0 < n) (y : Points n) :
    ¬ Function.Injective (diag4 y).ofLp := by
  intro h
  have e : (diag4 y).ofLp (Fin.castAdd (n + n) (Fin.castAdd n ⟨0, hn⟩)) =
      (diag4 y).ofLp (Fin.castAdd (n + n) (Fin.natAdd n ⟨0, hn⟩)) := by
    rw [diag4_ll, diag4_lr]
  have := h e
  simp [Fin.ext_iff] at this
  omega

/-- **The fourth moment of a smoothed word is not a separated smear.** For a word of length
`n ≥ 1` and any test `t` with `t y ≠ 0`, the test `t ⊗ t̄ ⊗ t ⊗ t̄` of `⟨|F_t|⁴⟩` is not a
separated test: it is `|t y|⁴ ≠ 0` on the diagonal, where every separated test vanishes. -/
theorem fourth_moment_test_not_separated {n : ℕ} (hn : 0 < n) (t : Points n → ℂ) (y : Points n)
    (hy : t y ≠ 0) :
    ¬ ∃ T : SeparatedTest (n + n + (n + n)), ∀ z : Points (n + n + (n + n)),
      T z = t (WithLp.toLp 2 fun i => z.ofLp (Fin.castAdd (n + n) (Fin.castAdd n i))) *
        conj (t (WithLp.toLp 2 fun i => z.ofLp (Fin.castAdd (n + n) (Fin.natAdd n i)))) *
        t (WithLp.toLp 2 fun i => z.ofLp (Fin.natAdd (n + n) (Fin.castAdd n i))) *
        conj (t (WithLp.toLp 2 fun i => z.ofLp (Fin.natAdd (n + n) (Fin.natAdd n i)))) := by
  refine no_separatedTest_of_coincident _ (not_injective_diag4 hn y) ?_
  have hy' : (WithLp.toLp 2 fun i => (diag4 y).ofLp (Fin.castAdd (n + n) (Fin.castAdd n i)) :
      Points n) = y := by ext i : 1; exact diag4_ll y i
  have hy2 : (WithLp.toLp 2 fun i => (diag4 y).ofLp (Fin.castAdd (n + n) (Fin.natAdd n i)) :
      Points n) = y := by ext i : 1; exact diag4_lr y i
  have hy3 : (WithLp.toLp 2 fun i => (diag4 y).ofLp (Fin.natAdd (n + n) (Fin.castAdd n i)) :
      Points n) = y := by ext i : 1; exact diag4_rl y i
  have hy4 : (WithLp.toLp 2 fun i => (diag4 y).ofLp (Fin.natAdd (n + n) (Fin.natAdd n i)) :
      Points n) = y := by ext i : 1; exact diag4_rr y i
  rw [hy', hy2, hy3, hy4]
  have hc : conj (t y) ≠ 0 := (map_ne_zero _).2 hy
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy hc) hy) hc

/-- **The public smear does not see coincident lattice configurations.** Any two moment
families that agree on injective lattice configurations have the same smear against every
separated test. In particular `C.smear` (hence `Converges`) carries no information on the
moments at coincident sites. -/
theorem smear_blind_to_coincidences (C : WilsonFamily g) (N p : ℕ) {n : ℕ} (t : SeparatedTest n)
    (f f' : (Fin n → Site (C.period p * C.denominator N)) → ℂ)
    (h : ∀ x, Function.Injective x → f x = f' x) :
    ∑ x : Fin n → Site (C.period p * C.denominator N),
        t (WithLp.toLp 2 fun i => C.place N p (x i)) * f x =
      ∑ x : Fin n → Site (C.period p * C.denominator N),
        t (WithLp.toLp 2 fun i => C.place N p (x i)) * f' x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : Function.Injective x
  · rw [h x hx]
  · have hz : t (WithLp.toLp 2 fun i => C.place N p (x i)) = 0 := by
      refine separatedTest_eq_zero t fun hi => hx fun i j hij => hi ?_
      simp only [hij]
    rw [hz, zero_mul, zero_mul]

/-- `C.smear` written with the off-diagonal moments only. -/
theorem smear_eq_offdiag (C : WilsonFamily g) (N p : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (t : SeparatedTest n) :
    C.smear N p v t = (C.mesh N : ℂ) ^ (4 * n) *
      ∑ x : Fin n → Site (C.period p * C.denominator N),
        t (WithLp.toLp 2 fun i => C.place N p (x i)) *
          (by classical exact if Function.Injective x then C.finiteMoment N p v x else 0) := by
  classical
  unfold WilsonFamily.smear
  congr 1
  exact smear_blind_to_coincidences C N p t _ _ fun x hx => by simp [hx]

/-- **Direct route, coincidence check passes.** Two blocks of points whose times are strictly
ordered (disjoint time windows) form a separated configuration if each block is separated. -/
theorem append_injective_of_time_lt {n n' : ℕ} (x : Fin n → Spacetime) (y : Fin n' → Spacetime)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hsep : ∀ i j, x i timeAxis < y j timeAxis) : Function.Injective (Fin.append x y) := by
  intro a b hab
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left j => simp only [Fin.append_left] at hab; rw [hx hab]
    | right j =>
      simp only [Fin.append_left, Fin.append_right] at hab
      exact absurd (congrArg (fun z : Spacetime => z timeAxis) hab) (hsep i j).ne
  | right i =>
    induction b using Fin.addCases with
    | left j =>
      simp only [Fin.append_left, Fin.append_right] at hab
      exact absurd (congrArg (fun z : Spacetime => z timeAxis) hab).symm (hsep j i).ne
    | right j => simp only [Fin.append_right] at hab; rw [hy hab]

/-! ### The public smoothed field and its fourth moment -/

/-- **The public smoothed insertion** `F_t(U) = a^{4n} Σ_x t(x) ∏ᵢ insertion(vᵢ, xᵢ)(U)`
(the `c_x F_x` of `smoothObs` on the public lattice). -/
def smoothedField (C : WilsonFamily g) (N p : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (t : SeparatedTest n) (U : Configuration g (C.period p * C.denominator N)) : ℂ :=
  (C.mesh N : ℂ) ^ (4 * n) * ∑ x : Fin n → Site (C.period p * C.denominator N),
    t (WithLp.toLp 2 fun i => C.place N p (x i)) * ∏ i, C.insertion N p (v i) (x i) U

/-- **Its first moment is the public smear** (linearity of the integral). -/
theorem smear_eq_integral_smoothedField (C : WilsonFamily g) (N p : ℕ) {n : ℕ}
    (v : Fin n → C.Token) (t : SeparatedTest n)
    (hint : ∀ x : Fin n → Site (C.period p * C.denominator N),
      Integrable (fun U => ∏ i, C.insertion N p (v i) (x i) U)
        (wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar)) :
    C.smear N p v t = ∫ U, smoothedField C N p v t U
      ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar := by
  unfold smoothedField WilsonFamily.smear WilsonFamily.finiteMoment
  rw [integral_const_mul, integral_finsetSum _ fun x _ => (hint x).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul]

/-- The fourth moment `⟨|F_t|⁴⟩_{N,p}` produced by step 3. -/
def fourthMoment (C : WilsonFamily g) (N p : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (t : SeparatedTest n) : ℝ :=
  ∫ U, ‖smoothedField C N p v t U‖ ^ 4
    ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar

/-- **What step 4 would need** (UV → IR order, no uniform constant): for every word and test,
the fourth moment of the smoothed field is eventually bounded along the volumes and meshes.
This is the **first declaration of the HB-08.7 chain that cannot be derived** from
`ContinuumLimit`: by `fourth_moment_test_not_separated` and `smear_blind_to_coincidences`, the
moment is not a separated smear, and no field of `ContinuumLimit` or `WilsonData` constrains
lattice moments at coincident sites. -/
def FourthMomentBound (C : WilsonFamily g) (volumes : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → C.Token) (t : SeparatedTest n), ∃ B : ℝ,
    ∀ᶠ k in atTop, ∀ᶠ N in atTop, fourthMoment C N (volumes k) v t ≤ B

end MassGapBridge.HB087

/-! ## 5. Step 5 — UV → IR: the exponential thermal correction is absorbed -/

namespace MassGapBridge.HB087

open MeasureTheory Filter Topology
open YangMills YangMills.Wilson
open YangMillsMassGap YangMillsMassGap.PublicBridge
open MassGapBridge.TransferKernel MassGapBridge.Replica

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

/-- **The thermal factor** `(Z² − 1)/Z²`, `Z = Tr K^n = Z_cube / ‖T‖^n`, of the public lattice
`(N, p)`, written without any eigenbasis. -/
def thermalFactor (hT : WilsonTrajectory B C) (N p : ℕ) : ℝ :=
  ((partition g C.haar (C.beta N p) (cube (cubeSide C N p)) /
      ‖transferAt hT N p‖ ^ SeedPublic.side C N p) ^ 2 - 1) /
    (partition g C.haar (C.beta N p) (cube (cubeSide C N p)) /
      ‖transferAt hT N p‖ ^ SeedPublic.side C N p) ^ 2

/-- The seed's per-volume bound `(1/39) e^{−γ P_p} (2 + (1/39) e^{−γ P_p})`. -/
def thermalBound (C : WilsonFamily g) (ℓ : ℝ) (p : ℕ) : ℝ :=
  (1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val)) *
    (2 + (1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val)))

/-- `SeededThermal` bounds the basis-free thermal factor (uniformly in `N`). -/
theorem thermalFactor_le (hT : WilsonTrajectory B C) {ℓ : ℝ} {N p : ℕ}
    (h : ThermalSeed.SeededThermal hT ℓ N p) : thermalFactor hT N p ≤ thermalBound C ℓ p := by
  obtain ⟨ι, b, μ, j0, -, -, -, -, -, -, hZeq, -, -, hfac, -⟩ := h
  rw [hZeq] at hfac
  exact hfac

/-- The seed bound tends to `0` in the infinite-volume limit. -/
theorem tendsto_thermalBound (C : WilsonFamily g) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (thermalBound C ℓ) atTop (𝓝 0) := by
  have hP : Tendsto (fun p => ((C.period p).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (StrictMono.tendsto_atTop C.periodStrict)
  have he : Tendsto (fun p => Real.exp (-(gapTarget ℓ * (C.period p).val))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hP.const_mul_atTop (gapTarget_pos hℓ))
  have h := ((he.const_mul (1 / 39)).mul ((he.const_mul (1 / 39)).const_add 2))
  simp only [mul_zero, zero_mul, add_zero] at h
  exact h

/-- **The thermal factor vanishes in the ordered limit** (UV inner, IR outer) under the seed:
for every `ε > 0`, eventually in the volume, eventually in the mesh, `θ ≤ ε`. -/
theorem thermalFactor_small (hT : WilsonTrajectory B C) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hseed : RectangularSeedAt C ℓ) {volumes : ℕ → ℕ} (hvol : Tendsto volumes atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop, thermalFactor hT N (volumes k) ≤ ε := by
  have hP : Tendsto (fun p => (C.period p).val) atTop atTop :=
    StrictMono.tendsto_atTop C.periodStrict
  have h2 : ∀ᶠ p in atTop, 2 * ℓ ≤ ((C.period p).val : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hP).eventually_ge_atTop _
  have hb : ∀ᶠ p in atTop, thermalBound C ℓ p ≤ ε :=
    ((tendsto_order.1 (tendsto_thermalBound C hℓ)).2 ε hε).mono fun _ h => h.le
  have hs := ThermalSeed.seededThermal_of_seed hT hℓ hseed
  have hp : ∀ᶠ p in atTop, ∀ᶠ N in atTop, thermalFactor hT N p ≤ ε := by
    filter_upwards [h2, hb, hs] with p hp2 hpb hps
    exact (hps hp2).mono fun N hN => (thermalFactor_le hT hN.2.1).trans hpb
  exact hvol.eventually hp

/-- **Absorption lemma.** If `H` is eventually bounded in the ordered limit (a bound that may
depend on everything fixed outside the limit; no uniform constant) and `θ` vanishes in the
ordered limit, then the thermal term `½ √H √θ` vanishes in the ordered limit. -/
theorem absorb_thermal {H θ : ℕ → ℕ → ℝ}
    (hH : ∃ Bd : ℝ, ∀ᶠ k in atTop, ∀ᶠ N in atTop, H k N ≤ Bd)
    (hθ : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop, θ k N ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop, 1 / 2 * Real.sqrt (H k N) * Real.sqrt (θ k N) ≤ ε := by
  obtain ⟨Bd, hB⟩ := hH
  set R := Real.sqrt (max Bd 0 + 1) with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hδ : 0 < (ε / R) ^ 2 := by positivity
  filter_upwards [hB, hθ _ hδ] with k hk hk'
  filter_upwards [hk, hk'] with N hN hN'
  have h1 : Real.sqrt (H k N) ≤ R :=
    Real.sqrt_le_sqrt (hN.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)))
  have h2 : Real.sqrt (θ k N) ≤ ε / R := by
    calc Real.sqrt (θ k N) ≤ Real.sqrt ((ε / R) ^ 2) := Real.sqrt_le_sqrt hN'
      _ = ε / R := Real.sqrt_sq (by positivity)
  calc 1 / 2 * Real.sqrt (H k N) * Real.sqrt (θ k N) ≤ 1 / 2 * R * (ε / R) := by
        gcongr
    _ = ε / 2 := by field_simp
    _ ≤ ε := by linarith

/-- **Step 5 assembled.** Under the seed, for every `H` eventually bounded in the ordered limit,
the thermal term `½ √H √θ_{N, P_k}` of `corr_le_vacuum_add_thermal` vanishes in the ordered
limit. -/
theorem thermal_term_absorbed (hT : WilsonTrajectory B C) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hseed : RectangularSeedAt C ℓ) {volumes : ℕ → ℕ} (hvol : Tendsto volumes atTop atTop)
    {H : ℕ → ℕ → ℝ} (hH : ∃ Bd : ℝ, ∀ᶠ k in atTop, ∀ᶠ N in atTop, H k N ≤ Bd) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      1 / 2 * Real.sqrt (H k N) * Real.sqrt (thermalFactor hT N (volumes k)) ≤ ε :=
  absorb_thermal (θ := fun k N => thermalFactor hT N (volumes k)) hH
    (fun _ hε' => thermalFactor_small hT hℓ hseed hvol hε') hε

end MassGapBridge.HB087

/-!
# HB-08.7 — step 6: the eventual lattice hypothesis suffices; the thermal remainder is absorbed

* `LatOSSplit`: `‖latDiff‖ ≤ A e^{−Δs} + ε` for every `ε > 0`, eventually in the volume, then
  in the mesh (thresholds may depend on `s, t, ε`);
* `split_imp_lat`, `bridge_lat_split`: it implies `LatOSDiff`, hence the gaps by `bridge_lat`.
  `LatOSDiffUnif` is **not** required (`unif_imp_split`, `lat_imp_split`: it is implied by both);
* `LatOSThermal`: the shape delivered by `corr_le_vacuum_add_thermal` — vacuum term
  `A e^{−Δs}` plus thermal term `½ √H √θ`, with `H` eventually bounded in the ordered limit;
* `bridge_lat_thermal_seed`: with `θ = thermalFactor` and the seed, the thermal term is absorbed
  (`thermal_term_absorbed`) and the gaps follow.

No approved module is modified; the seed appears only as an explicit hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace R4Min

namespace HB087

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V R4F
  R4G R4D R4Final YangMills.Wilson

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

/-- **hb_lat with an absorbable remainder.** Same quantifiers as `LatOSDiff`, with an arbitrary
`ε > 0` added to the bound (thresholds may depend on `s, t, ε`). -/
def LatOSSplit (L : ContinuumLimit lattice values volumes T) (Δ : ℝ) : Prop :=
  ∃ (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h),
    tsupport h ⊆ Ioi 0 ∧ ∫ c, h c = 1 ∧
    ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
      (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
      (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m), ∃ A : ℝ, ∀ (s t : ℝ) (hs : 1 ≤ s) (hst : s ≤ t),
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop,
          ‖latDiff L.reconstruction w hl hw h G hh hhc hG hGc hGg s t (zero_le_one.trans hs)
            (zero_le_one.trans (hs.trans hst)) N (volumes k)‖ ≤ A * Real.exp (-(Δ * s)) + ε

/-- **Step 6.** The absorbable form implies the eventual hypothesis `LatOSDiff` (constant
`A + 1`, choosing `ε = e^{−Δs}` for each `s`). -/
theorem split_imp_lat (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    (hsp : LatOSSplit L Δ) : LatOSDiff L Δ := by
  obtain ⟨h, hh, hhc, hhpos, h1, hd⟩ := hsp
  refine ⟨h, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  obtain ⟨A, hA⟩ := hd w m hl hw G hG hGc hGg
  refine ⟨A + 1, fun s t hs hst => ?_⟩
  filter_upwards [hA s t hs hst _ (Real.exp_pos (-(Δ * s)))] with k hk
  filter_upwards [hk] with N hN
  rw [add_mul, one_mul]
  exact hN

theorem lat_imp_split (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    (hlat : LatOSDiff L Δ) : LatOSSplit L Δ := by
  obtain ⟨h, hh, hhc, hhpos, h1, hd⟩ := hlat
  refine ⟨h, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  obtain ⟨A, hA⟩ := hd w m hl hw G hG hGc hGg
  refine ⟨A, fun s t hs hst ε hε => ?_⟩
  filter_upwards [hA s t hs hst] with k hk
  filter_upwards [hk] with N hN
  linarith

/-- `LatOSDiffUnif` implies the absorbable form: the uniform version is **not** needed. -/
theorem unif_imp_split (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    (hu : LatOSDiffUnif L Δ) : LatOSSplit L Δ :=
  lat_imp_split L (unif_imp_lat L hu)

/-- **Bridge from the absorbable (eventual) hypothesis.** -/
theorem bridge_lat_split (L : ContinuumLimit lattice values volumes T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hsp : LatOSSplit L Δ) : HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ :=
  bridge_lat L hΔ (split_imp_lat L hsp)

/-- **hb_lat in the shape of `corr_le_vacuum_add_thermal`.** For each `s ≤ t`: a vacuum term
`A e^{−Δs}` plus a thermal term `½ √H √θ_{N,P_k}`, where `H` (the replica quantity of step 2)
is only required to be eventually bounded in the ordered limit — no uniform constant. -/
def LatOSThermal (L : ContinuumLimit lattice values volumes T) (Δ : ℝ) (θ : ℕ → ℕ → ℝ) : Prop :=
  ∃ (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h),
    tsupport h ⊆ Ioi 0 ∧ ∫ c, h c = 1 ∧
    ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
      (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
      (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m), ∃ A : ℝ, ∀ (s t : ℝ) (hs : 1 ≤ s) (hst : s ≤ t),
        ∃ H : ℕ → ℕ → ℝ, (∃ Bd : ℝ, ∀ᶠ k in atTop, ∀ᶠ N in atTop, H k N ≤ Bd) ∧
          ∀ᶠ k in atTop, ∀ᶠ N in atTop,
            ‖latDiff L.reconstruction w hl hw h G hh hhc hG hGc hGg s t (zero_le_one.trans hs)
              (zero_le_one.trans (hs.trans hst)) N (volumes k)‖ ≤
              A * Real.exp (-(Δ * s)) + 1 / 2 * Real.sqrt (H k N) * Real.sqrt (θ N (volumes k))

/-- **Step 5 + 6.** If the thermal factor vanishes in the ordered limit, the thermal form
implies the absorbable form. -/
theorem thermal_imp_split (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    {θ : ℕ → ℕ → ℝ}
    (hθ : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop, θ N (volumes k) ≤ ε)
    (hth : LatOSThermal L Δ θ) : LatOSSplit L Δ := by
  obtain ⟨h, hh, hhc, hhpos, h1, hd⟩ := hth
  refine ⟨h, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  obtain ⟨A, hA⟩ := hd w m hl hw G hG hGc hGg
  refine ⟨A, fun s t hs hst ε hε => ?_⟩
  obtain ⟨H, hH, hbd⟩ := hA s t hs hst
  have hab := MassGapBridge.HB087.absorb_thermal (θ := fun k N => θ N (volumes k)) hH hθ hε
  filter_upwards [hbd, hab] with k hk hk'
  filter_upwards [hk, hk'] with N hN hN'
  exact hN.trans (by linarith)

/-- **E4 closed modulo the remainder bound: bridge from the thermal form under the seed.** With
the seed (explicit hypothesis, as in `seededThermal_of_seed`) and volumes going to infinity,
the thermal term of `LatOSThermal` with the basis-free factor `thermalFactor` is absorbed, and
the gaps follow from the eventual hypothesis. -/
theorem bridge_lat_thermal_seed (L : ContinuumLimit lattice values volumes T)
    (hT : WilsonTrajectory B C) {ℓ : ℝ} (hℓ : 0 < ℓ) (hseed : RectangularSeedAt C ℓ)
    (hvol : Tendsto volumes atTop atTop) {Δ : ℝ} (hΔ : 0 < Δ)
    (hth : LatOSThermal L Δ (MassGapBridge.HB087.thermalFactor hT)) :
    HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ :=
  bridge_lat_split L hΔ (thermal_imp_split L
    (fun _ hε => MassGapBridge.HB087.thermalFactor_small hT hℓ hseed hvol hε) hth)

end HB087

end R4Min


/-! ######## HB-08.8 (A): integer separations ######## -/

/-!
# HB-08.8 (A): integer separations suffice

The sufficiency half of hb_min (`ae_low_of_diff`) only uses `t → ∞` and a *frequent* rate as
`s → ∞`; both are available along the integers. Hence the difference bound for **integer**
physical separations `1 ≤ s ≤ t` already gives the gaps.

On the lattice side, integer physical separations are exact lattice translations
(`s · D_N ∈ ℕ` for every `N`): the obstruction O1 (off-lattice shifts) disappears from the outer
separations, and every test built from the separation is independent of `N`.

* `ae_low_of_diff_nat`, `ContOSDecayMinNat`, `bridge_min_nat`;
* `LatOSDiffNat`, `latNat_imp_minNat`, `bridge_lat_nat`, `lat_imp_latNat`;
* `LatOSSplitNat`, `splitNat_imp_latNat`, `bridge_lat_splitNat` (absorbable remainder).
-/

set_option autoImplicit false

noncomputable section

namespace R4Min

namespace HB088

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V R4F
  R4G R4D R4Final YangMills.Wilson

section Cont

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (hR : T.Reconstructed)
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)
  (P : Reconstruction.Phases T) (hTL : Reconstruction.TableLaws T)
  (G : (Fin (m + 1) → ℝ) → ℂ) (h : ℝ → ℂ)

include hR hTL in
/-- **Sufficiency along the integers.** -/
theorem ae_low_of_diff_nat (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m) (hFc : HasCompactSupport (Fj u hl))
    (hF1c : HasCompactSupport (F1 u hl)) {A Δ : ℝ}
    (hdiff : ∀ s t : ℕ, 1 ≤ s → s ≤ t →
      (Jh hR u hl G h s).re - (Jh hR u hl G h t).re ≤ A * Real.exp (-(Δ * s))) :
    ∀ Δ'' < Δ, ∀ᵐ i ∂T.phaseMeasure,
      ((P.phaseTheory i).2.energyMomentum.diagonal (PsiC u P G i)) {p | time p < Δ''} = 0 := by
  haveI := hR.normalized
  haveI := T.characterBorel
  have hrate : ∀ s : ℕ, 1 ≤ s → Dsum u P G s ≤ A * Real.exp (-(Δ * s)) := by
    intro s hs
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hlim := (tendsto_Dsum hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hF1c).comp
      tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ t : ℕ in atTop, Dsum u P G s ≤ A * Real.exp (-(Δ * s)) + Dsum u P G t := by
      filter_upwards [eventually_ge_atTop s] with t ht
      have ht' : (s : ℝ) ≤ t := by exact_mod_cast ht
      have e1 := J_re_eq hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hF1c
        (lt_of_lt_of_le one_pos hs')
      have e2 := J_re_eq hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hF1c
        (lt_of_lt_of_le one_pos (hs'.trans ht'))
      have := hdiff s t hs ht
      linarith
    have := ge_of_tendsto (tendsto_const_nhds.add hlim) hev
    simpa using this
  intro Δ'' hlt
  refine ScratchR3.ae_low_null_of_integrated_rate' T.phaseMeasure P.phaseTheory (PsiC u P G)
    (fun i => (P.source i).axioms.w0)
    (fun s hs => (integral_heat_cent_le hR u hl P hTL G h hh hhc hhpos h1 hG hGc hGg hFc hF1c hs).1)
    hlt (A := A) ?_
  refine Filter.frequently_atTop.2 fun a => ⟨(⌈max a 1⌉₊ : ℝ), ?_, ?_⟩
  · exact (le_max_left a 1).trans (Nat.le_ceil _)
  · have h1' : 1 ≤ ⌈max a 1⌉₊ := by
      have : (1 : ℝ) ≤ ⌈max a 1⌉₊ := (le_max_right a 1).trans (Nat.le_ceil _)
      exact_mod_cast this
    exact hrate _ h1'

end Cont

section ContBridge

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- **hb_min along integer separations.** Same as `ContOSDecayMin` with `s, t ∈ ℕ`. -/
def ContOSDecayMinNat (hR : T.Reconstructed) (Δ : ℝ) : Prop :=
  ∃ h : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧ tsupport h ⊆ Ioi 0 ∧
    ∫ c, h c = 1 ∧
    ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1),
      (∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ)) →
      ∀ G : (Fin (m + 1) → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) G → HasCompactSupport G →
        tsupport G ⊆ Good m → ∃ A : ℝ, ∀ s t : ℕ, 1 ≤ s → s ≤ t →
          (Jh hR w hl G h s).re - (Jh hR w hl G h t).re ≤ A * Real.exp (-(Δ * s))

theorem min_imp_minNat (hR : T.Reconstructed) {Δ : ℝ} (hmin : ContOSDecayMin hR Δ) :
    ContOSDecayMinNat hR Δ := by
  obtain ⟨h, hh, hhc, hhpos, h1, hdec⟩ := hmin
  refine ⟨h, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  obtain ⟨A, hA⟩ := hdec w m hl hw G hG hGc hGg
  exact ⟨A, fun s t hs hst => hA s t (by exact_mod_cast hs) (by exact_mod_cast hst)⟩

/-- **Bridge from hb_min along integer separations.** -/
theorem bridge_min_nat (hR : T.Reconstructed) (hTL : Reconstruction.TableLaws T)
    (P : Reconstruction.Phases T) {Δ : ℝ} (hΔ : 0 < Δ) (hmin : ContOSDecayMinNat hR Δ) :
    HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ := by
  haveI := hR.normalized
  haveI := hR.fullSupport
  obtain ⟨h, hh, hhc, hhpos, h1, hdec⟩ := hmin
  refine hasGapsAt_selected_of_ae_low_cc P hΔ fun u hu as hl hp =>
    ae_low_osVecCent_cc_of hR P (fun w m hl hw G hG hGc hGg => ?_) u hu as hl hp
  obtain ⟨A, hA⟩ := hdec w m hl hw G hG hGc hGg
  exact ae_low_of_diff_nat hR w hl P hTL G h hh hhc hhpos h1 hG hGc hGg
    (hasCompactSupport_Fj w hl hw) (hasCompactSupport_F1 w hl hw) hA

end ContBridge

section Lattice

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

/-- **hb_lat along integer physical separations** (eventual). At `s ∈ ℕ` the reflected heat
test is translated by exactly `s · D_N` lattice steps. -/
def LatOSDiffNat (L : ContinuumLimit lattice values volumes T) (Δ : ℝ) : Prop :=
  ∃ (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h),
    tsupport h ⊆ Ioi 0 ∧ ∫ c, h c = 1 ∧
    ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
      (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
      (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m), ∃ A : ℝ, ∀ (s t : ℕ) (hs : 1 ≤ s) (hst : s ≤ t),
        ∀ᶠ k in atTop, ∀ᶠ N in atTop,
          ‖latDiff L.reconstruction w hl hw h G hh hhc hG hGc hGg s t (Nat.cast_nonneg s)
            (Nat.cast_nonneg t) N (volumes k)‖ ≤ A * Real.exp (-(Δ * s))

theorem lat_imp_latNat (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    (hlat : LatOSDiff L Δ) : LatOSDiffNat L Δ := by
  obtain ⟨h, hh, hhc, hhpos, h1, hd⟩ := hlat
  refine ⟨h, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  obtain ⟨A, hA⟩ := hd w m hl hw G hG hGc hGg
  exact ⟨A, fun s t hs hst => hA s t (by exact_mod_cast hs) (by exact_mod_cast hst)⟩

theorem latNat_imp_minNat (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    (hlat : LatOSDiffNat L Δ) : ContOSDecayMinNat L.reconstruction Δ := by
  obtain ⟨h, hh, hhc, hhpos, h1, hd⟩ := hlat
  refine ⟨h, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  obtain ⟨A, hA⟩ := hd w m hl hw G hG hGc hGg
  refine ⟨A, fun s t hs hst => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨r1, h11, h12⟩ := exists_doubleLimit L.smeared (tokJ L.reconstruction w hl)
    (tsTest h G (Fj w hl (T := T)) s hh hhc hG hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw) hs0)
  obtain ⟨r2, h21, h22⟩ := exists_doubleLimit L.smeared (tokJ L.reconstruction w hl)
    (tsTest h G (Fj w hl (T := T)) t hh hhc hG hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw) ht0)
  have hn := norm_le_of_doubleLimit (row := fun k => r1 k - r2 k)
    (by filter_upwards [h11, h21] with k hk1 hk2; exact hk1.sub hk2) (h12.sub h22) (hA s t hs hst)
  rw [integral_tsTest_eq_Jh L.reconstruction w hl hw h G hh hhc hG hGc hGg s hs0,
    integral_tsTest_eq_Jh L.reconstruction w hl hw h G hh hhc hG hGc hGg t ht0] at hn
  rw [← Complex.sub_re]
  exact (Complex.re_le_norm _).trans hn

/-- **Bridge from the integer-separation lattice hypothesis.** -/
theorem bridge_lat_nat (L : ContinuumLimit lattice values volumes T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hlat : LatOSDiffNat L Δ) : HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ := by
  obtain ⟨P⟩ := L.vacuumSectors
  exact bridge_min_nat L.reconstruction L.fieldSpace P hΔ (latNat_imp_minNat L hlat)

/-- Integer separations with an absorbable remainder (thresholds may depend on `s, t, ε`). -/
def LatOSSplitNat (L : ContinuumLimit lattice values volumes T) (Δ : ℝ) : Prop :=
  ∃ (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h),
    tsupport h ⊆ Ioi 0 ∧ ∫ c, h c = 1 ∧
    ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
      (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
      (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m), ∃ A : ℝ, ∀ (s t : ℕ) (hs : 1 ≤ s) (hst : s ≤ t),
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop,
          ‖latDiff L.reconstruction w hl hw h G hh hhc hG hGc hGg s t (Nat.cast_nonneg s)
            (Nat.cast_nonneg t) N (volumes k)‖ ≤ A * Real.exp (-(Δ * s)) + ε

theorem splitNat_imp_latNat (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    (hsp : LatOSSplitNat L Δ) : LatOSDiffNat L Δ := by
  obtain ⟨h, hh, hhc, hhpos, h1, hd⟩ := hsp
  refine ⟨h, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  obtain ⟨A, hA⟩ := hd w m hl hw G hG hGc hGg
  refine ⟨A + 1, fun s t hs hst => ?_⟩
  filter_upwards [hA s t hs hst _ (Real.exp_pos (-(Δ * s)))] with k hk
  filter_upwards [hk] with N hN
  rw [add_mul, one_mul]
  exact hN

theorem bridge_lat_splitNat (L : ContinuumLimit lattice values volumes T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hsp : LatOSSplitNat L Δ) : HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ :=
  bridge_lat_nat L hΔ (splitNat_imp_latNat L hsp)

end Lattice

end HB088

end R4Min


/-! ######## HB-089 ######## -/

/-!
# HB-089 — J without new hypotheses: what is proved, and the two missing classical inputs

Route 2B (Banach–Steinhaus), steps 3–4, at fixed `N, p`:
* `norm_smear_le_sup`: `C.smear N p v` is bounded by the sup norm of the test, with a
  per-lattice constant (continuity on any test space finer than the sup norm);
* `smear_bounded_of_converges`: `Converges` gives, for **every** suitable test, a bound
  uniform in `N` (pointwise boundedness of the family `T_N`).

The missing steps are recorded as explicit propositions (not assumed anywhere):
* `TestSpaceComplete` (route 2B, step 5): completeness of `𝓓_K`, needed to make it a Baire,
  hence barrelled, space for `WithSeminorms.banach_steinhaus`. Mathlib has the topology of
  `ContDiffMapSupportedIn` but no completeness instance for any test-function space.
* `CorrNoneTimeInvariant` (route 3): pointwise Euclidean time-translation invariance of the
  unselected correlation at separated configurations. The public hierarchy only provides the
  integrated, per-phase form `corr_translate` (PONTE_hbmin).
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.HB089

open MeasureTheory Filter Topology
open YangMills YangMills.Wilson

variable {g : GaugeGroup}

/-- **2B, step 3.** Each lattice functional is controlled by the sup of the test. -/
theorem norm_smear_le_sup (C : WilsonFamily g) (N p : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (t : SeparatedTest n) {M : ℝ} (hM : ∀ y, ‖t y‖ ≤ M) :
    ‖C.smear N p v t‖ ≤ M * (‖(C.mesh N : ℂ) ^ (4 * n)‖ *
      ∑ x : Fin n → Site (C.period p * C.denominator N), ‖C.finiteMoment N p v x‖) := by
  unfold WilsonFamily.smear
  rw [norm_mul]
  have h : ‖∑ x : Fin n → Site (C.period p * C.denominator N),
      t (WithLp.toLp 2 fun i => C.place N p (x i)) * C.finiteMoment N p v x‖ ≤
      M * ∑ x : Fin n → Site (C.period p * C.denominator N), ‖C.finiteMoment N p v x‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  calc ‖(C.mesh N : ℂ) ^ (4 * n)‖ * ‖_‖ ≤ ‖(C.mesh N : ℂ) ^ (4 * n)‖ *
        (M * ∑ x : Fin n → Site (C.period p * C.denominator N), ‖C.finiteMoment N p v x‖) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

/-- **2B, step 4.** `Converges` bounds every suitable test uniformly in `N` (at fixed `p`),
with no special choice of tests. -/
theorem smear_bounded_of_converges (C : WilsonFamily g) {volumes : ℕ → ℕ}
    {S : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ} (hC : C.Converges volumes S) {n : ℕ}
    (v : Fin n → C.Token) (t : SeparatedTest n) {p : ℕ} (hp : C.suitable p t) :
    ∃ B : ℝ, ∀ N, ‖C.smear N p v t‖ ≤ B := by
  obtain ⟨-, row, hrow, -⟩ := hC n v t
  obtain ⟨B, hB⟩ := (hrow p hp).norm.bddAbove_range
  exact ⟨B, fun N => hB ⟨N, rfl⟩⟩

/-! ## The two missing classical inputs (stated, never assumed) -/

/-- **Route 2B, step 5 — first missing obligation.** Completeness of the Fréchet space
`𝓓_K` of smooth tests supported in a fixed compact `K` (the `C^∞` topology of Mathlib's
`ContDiffMapSupportedIn`). With it (and metrizability by countably many seminorms), `𝓓_K` is
Baire, hence barrelled, and `WithSeminorms.banach_steinhaus` turns `smear_bounded_of_converges`
into `|smear_N f| ≤ C_p q_k(f)` uniformly in `N`. A classical theorem, not in Mathlib. -/
def TestSpaceComplete : Prop :=
  ∀ (n : ℕ) (K : TopologicalSpace.Compacts (Points n)),
    CompleteSpace (ContDiffMapSupportedIn (Points n) ℂ (⊤ : ℕ∞) K)

/-- **Route 3 — first missing obligation.** Pointwise Euclidean time-translation invariance of
the unselected correlation at separated configurations. With it, Fubini and `∫ h = 1` give
`∫ t_s S_none = ∫ φ_s S_none`, where `φ_s` (no `h`, `c′ = 0`) is reflection-paired about the
lattice plane `0`; its lattice smear is an exact OS form and no discretization is needed.
Mathematically a consequence of the Wightman axioms (analytic continuation of real-time
translation invariance into the ordered tube); the public hierarchy only states the integrated
per-phase form `corr_translate`. -/
def CorrNoneTimeInvariant {C : WilsonFamily g} (T : Hierarchy C) : Prop :=
  ∀ (n : ℕ) (a : Fin n → T.Tag) (x : Points n), x ∈ WilsonFamily.separated n → ∀ c : ℝ,
    T.correlation none a
        (WithLp.toLp 2 fun i => x.ofLp i + EuclideanSpace.single timeAxis c) =
      T.correlation none a x

end MassGapBridge.HB089


/-! ######## HB09Abs.lean ######## -/

/-!
# HB-09 (abstract): reflection-positive difference bounds without operator norms

1. `rp_diff`: for `K` symmetric with an eigenbasis, eigenvalues in `[0, 1]`, top `λ_{j0} = 1`
   and `λᵢ ≤ r` on the rest, the reflection-positive form `J(s) = Re⟪F, Kˢ F⟫` is decreasing and
   `J(s) − J(t) ≤ r^{s−s₀} (J(s₀) − |⟪Ω, F⟫|²) ≤ r^{s−s₀} J(s₀)`. The constant is the form itself
   at `s₀`: no operator norm, no sup of insertions.
2. `periodic_diff`: in eigen-coordinates, the periodic form
   `P(s) = Σ_{i,j} λᵢ^{M−s} λⱼ^s aᵢⱼ` (`aᵢⱼ = |⟪bⱼ, A bᵢ⟫|² ≥ 0`, torus length `M`) satisfies
   `−Th(t) ≤ P(s) − P(t) ≤ r^{s−s₀} P(s₀) + Th(s)`, with `Th(u) = Σ_{i ≠ j0} …` the thermal part
   (rows of excited states of the complementary time interval), `Th ≥ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace HB09

open scoped InnerProductSpace ComplexConjugate

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type*} (b : HilbertBasis ι ℂ E) {K : E →L[ℂ] E} {lam : ι → ℝ}

theorem inner_basis_pow (hs : K.IsSymmetric) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i)
    (i : ι) (F : E) : ∀ s : ℕ, ⟪b i, (K ^ s) F⟫_ℂ = (lam i : ℂ) ^ s * ⟪b i, F⟫_ℂ
  | 0 => by simp
  | s + 1 => by
    have h1 : ⟪K (b i), F⟫_ℂ = ⟪b i, K F⟫_ℂ := hs (b i) F
    rw [pow_succ, ContinuousLinearMap.mul_apply, inner_basis_pow hs hK i (K F) s, ← h1, hK i,
      inner_smul_left, Complex.conj_ofReal, pow_succ]
    ring

/-- `Re⟪F, Kˢ F⟫ = Σᵢ λᵢˢ |⟪bᵢ, F⟫|²`. -/
theorem hasSum_J (hs : K.IsSymmetric) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (F : E) (s : ℕ) :
    HasSum (fun i => lam i ^ s * ‖⟪b i, F⟫_ℂ‖ ^ 2) (⟪F, (K ^ s) F⟫_ℂ).re := by
  have h := b.hasSum_inner_mul_inner F ((K ^ s) F)
  have e : ∀ i, ⟪F, b i⟫_ℂ * ⟪b i, (K ^ s) F⟫_ℂ =
      ((lam i ^ s * ‖⟪b i, F⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [inner_basis_pow b hs hK i F s, ← inner_conj_symm F (b i)]
    have : (starRingEnd ℂ) ⟪b i, F⟫_ℂ * ((lam i : ℂ) ^ s * ⟪b i, F⟫_ℂ) =
        (lam i : ℂ) ^ s * ((starRingEnd ℂ) ⟪b i, F⟫_ℂ * ⟪b i, F⟫_ℂ) := by ring
    rw [this, Complex.conj_mul']
    push_cast
    ring
  simp_rw [e] at h
  have h' := Complex.reCLM.hasSum h
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h'
  exact h'

/-- **Reflection-positive difference bound (zero temperature).** -/
theorem rp_diff (hs : K.IsSymmetric) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i)
    (hl0 : ∀ i, 0 ≤ lam i) (hl1 : ∀ i, lam i ≤ 1) {j0 : ι} (htop : lam j0 = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ i, i ≠ j0 → lam i ≤ r) (F : E) {s0 s t : ℕ}
    (h0 : s0 ≤ s) (hst : s ≤ t) :
    0 ≤ (⟪F, (K ^ s) F⟫_ℂ).re - (⟪F, (K ^ t) F⟫_ℂ).re ∧
    (⟪F, (K ^ s) F⟫_ℂ).re - (⟪F, (K ^ t) F⟫_ℂ).re ≤
      r ^ (s - s0) * ((⟪F, (K ^ s0) F⟫_ℂ).re - ‖⟪b j0, F⟫_ℂ‖ ^ 2) ∧
    0 ≤ (⟪F, (K ^ s0) F⟫_ℂ).re - ‖⟪b j0, F⟫_ℂ‖ ^ 2 := by
  classical
  have hS := hasSum_J b hs hK F s
  have hT := hasSum_J b hs hK F t
  have h0' := hasSum_J b hs hK F s0
  have hD := hS.sub hT
  have hV := h0'.sub (hasSum_ite_eq j0 (‖⟪b j0, F⟫_ℂ‖ ^ 2))
  have hpow : ∀ i, lam i ^ t ≤ lam i ^ s := fun i => pow_le_pow_of_le_one (hl0 i) (hl1 i) hst
  have hc : ∀ i, 0 ≤ ‖⟪b i, F⟫_ℂ‖ ^ 2 := fun i => sq_nonneg _
  refine ⟨hasSum_le (fun i => ?_) hasSum_zero hD, hasSum_le (fun i => ?_) hD (hV.mul_left _),
    hasSum_le (fun i => ?_) hasSum_zero hV⟩
  · have := mul_le_mul_of_nonneg_right (hpow i) (hc i)
    linarith
  · by_cases hi : i = j0
    · rw [hi, htop]; simp
    · simp only [if_neg hi, sub_zero]
      have e : lam i ^ s = lam i ^ s0 * lam i ^ (s - s0) := by
        rw [← pow_add]; congr 1; omega
      have h1 : lam i ^ (s - s0) ≤ r ^ (s - s0) := pow_le_pow_left₀ (hl0 i) (hr i hi) _
      have h2 : lam i ^ s ≤ r ^ (s - s0) * lam i ^ s0 := by
        rw [e, mul_comm]
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (hl0 i) _)
      have h3 := mul_le_mul_of_nonneg_right h2 (hc i)
      have h4 : 0 ≤ lam i ^ t * ‖⟪b i, F⟫_ℂ‖ ^ 2 := mul_nonneg (pow_nonneg (hl0 i) _) (hc i)
      nlinarith
  · by_cases hi : i = j0
    · rw [hi, htop]; simp
    · simp only [if_neg hi, sub_zero]
      exact mul_nonneg (pow_nonneg (hl0 i) _) (hc i)

/-- With `r = e^{−μ}`: `J(s) − J(t) ≤ e^{−μ (s − s₀)} J(s₀)`. -/
theorem rp_diff_exp (hs : K.IsSymmetric) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i)
    (hl0 : ∀ i, 0 ≤ lam i) (hl1 : ∀ i, lam i ≤ 1) {j0 : ι} (htop : lam j0 = 1)
    {μ : ℝ} (hr : ∀ i, i ≠ j0 → lam i ≤ Real.exp (-μ)) (F : E) {s0 s t : ℕ}
    (h0 : s0 ≤ s) (hst : s ≤ t) :
    (⟪F, (K ^ s) F⟫_ℂ).re - (⟪F, (K ^ t) F⟫_ℂ).re ≤
      Real.exp (-(μ * ((s : ℝ) - s0))) * (⟪F, (K ^ s0) F⟫_ℂ).re := by
  obtain ⟨-, h2, h3⟩ := rp_diff b hs hK hl0 hl1 htop (Real.exp_pos _).le hr F h0 hst
  have e : Real.exp (-μ) ^ (s - s0) = Real.exp (-(μ * ((s : ℝ) - s0))) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast [Nat.cast_sub h0]; ring
  rw [e] at h2
  have : 0 ≤ ‖⟪b j0, F⟫_ℂ‖ ^ 2 := sq_nonneg _
  nlinarith [Real.exp_pos (-(μ * ((s : ℝ) - s0)))]

end Abstract

/-! ## 2. Periodic (finite time) form: vacuum row and thermal rows -/

section Periodic

variable {ι : Type*} (lam : ι → ℝ) (a : ι → ι → ℝ) (M : ℕ)

/-- Term of `P(s) = Tr(K^{M−s} A† Kˢ A)` in the eigenbasis: `λᵢ^{M−s} λⱼˢ aᵢⱼ`. -/
def gP (s : ℕ) (p : ι × ι) : ℝ := lam p.1 ^ (M - s) * lam p.2 ^ s * a p.1 p.2

open Classical in
/-- Thermal part: rows `i ≠ j0` (excited states on the complementary interval). -/
def thP (j0 : ι) (s : ℕ) (p : ι × ι) : ℝ := if p.1 = j0 then 0 else gP lam a M s p

variable {lam a M}

theorem gP_nonneg (hl0 : ∀ i, 0 ≤ lam i) (ha : ∀ i j, 0 ≤ a i j) (s : ℕ) (p : ι × ι) :
    0 ≤ gP lam a M s p :=
  mul_nonneg (mul_nonneg (pow_nonneg (hl0 _) _) (pow_nonneg (hl0 _) _)) (ha _ _)

theorem thP_nonneg (hl0 : ∀ i, 0 ≤ lam i) (ha : ∀ i j, 0 ≤ a i j) (j0 : ι) (s : ℕ)
    (p : ι × ι) : 0 ≤ thP lam a M j0 s p := by
  classical
  unfold thP; split_ifs
  · exact le_rfl
  · exact gP_nonneg hl0 ha s p

/-- **Periodic split.** `−Th(t) ≤ P(s) − P(t) ≤ r^{s−s₀} P(s₀) + Th(s)`, `Th ≥ 0`. -/
theorem periodic_diff (hl0 : ∀ i, 0 ≤ lam i) (hl1 : ∀ i, lam i ≤ 1) (ha : ∀ i j, 0 ≤ a i j)
    {j0 : ι} (htop : lam j0 = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ i, i ≠ j0 → lam i ≤ r)
    {s0 s t : ℕ} (h0 : s0 ≤ s) (hst : s ≤ t) (hsum : ∀ u, Summable (gP lam a M u)) :
    (∑' p, gP lam a M s p) - (∑' p, gP lam a M t p) ≤
        r ^ (s - s0) * (∑' p, gP lam a M s0 p) + ∑' p, thP lam a M j0 s p ∧
      -(∑' p, thP lam a M j0 t p) ≤ (∑' p, gP lam a M s p) - (∑' p, gP lam a M t p) ∧
      0 ≤ ∑' p, thP lam a M j0 s p := by
  classical
  have hth : ∀ u, Summable (thP lam a M j0 u) := fun u =>
    Summable.of_nonneg_of_le (thP_nonneg hl0 ha j0 u) (fun p => by
      unfold thP; split_ifs
      · exact gP_nonneg hl0 ha u p
      · exact le_rfl) (hsum u)
  have hD := (hsum s).hasSum.sub (hsum t).hasSum
  have hpow : ∀ i, lam i ^ t ≤ lam i ^ s := fun i => pow_le_pow_of_le_one (hl0 i) (hl1 i) hst
  have key : ∀ i, i ≠ j0 → lam i ^ s ≤ r ^ (s - s0) * lam i ^ s0 := by
    intro i hi
    have e : lam i ^ s = lam i ^ s0 * lam i ^ (s - s0) := by rw [← pow_add]; congr 1; omega
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hl0 i) (hr i hi) _) (pow_nonneg (hl0 i) _)
  refine ⟨hasSum_le (fun p => ?_) hD
      (((hsum s0).hasSum.mul_left (r ^ (s - s0))).add (hth s).hasSum),
    hasSum_le (fun p => ?_) (hth t).hasSum.neg hD, tsum_nonneg (thP_nonneg hl0 ha j0 s)⟩
  · obtain ⟨i, j⟩ := p
    have gt := gP_nonneg (M := M) hl0 ha t (i, j)
    have g0 := gP_nonneg (M := M) hl0 ha s0 (i, j)
    have hr' : 0 ≤ r ^ (s - s0) := pow_nonneg hr0 _
    by_cases hi : i = j0
    · simp only [thP, gP, hi, htop, one_pow, one_mul, if_true, add_zero]
      by_cases hj : j = j0
      · rw [hj, htop]; simp only [one_pow, sub_self, one_mul]
        exact mul_nonneg hr' (ha _ _)
      · have h1 := mul_le_mul_of_nonneg_right (key j hj) (ha j0 j)
        have h2 : 0 ≤ lam j ^ t * a j0 j := mul_nonneg (pow_nonneg (hl0 j) _) (ha _ _)
        nlinarith
    · simp only [thP, if_neg hi]
      nlinarith [mul_nonneg hr' g0]
  · obtain ⟨i, j⟩ := p
    by_cases hi : i = j0
    · simp only [thP, gP, hi, htop, one_pow, one_mul, if_true, neg_zero]
      exact sub_nonneg.2 (mul_le_mul_of_nonneg_right (hpow j) (ha _ _))
    · simp only [thP, if_neg hi]
      linarith [gP_nonneg (M := M) hl0 ha s (i, j), gP_nonneg (M := M) hl0 ha t (i, j)]

end Periodic

end HB09



/-! ######## HB10Th.lean ######## -/

/-!
# HB-10 (E4a): cota térmica abstrata sob H-reg, e E4* ⇐ H-reg + H-th
-/

set_option autoImplicit false

noncomputable section

namespace HB10

open Filter Topology

/-! ## E4a -/

section E4a

open scoped Classical

variable {ι : Type*} {lam : ι → ℝ} {a : ι → ι → ℝ} {M : ℕ}

/-- Peso térmico do intervalo complementar: `Σ_{i≠j0} λᵢ^{M−s}`. -/
def thW (lam : ι → ℝ) (M : ℕ) (j0 : ι) (s : ℕ) (i : ι) : ℝ := if i = j0 then 0 else lam i ^ (M - s)

/-- **E4a.** Sob **H-reg** (linhas regularizadas `Σⱼ λⱼ^{s₀} aᵢⱼ ≤ C`, somáveis), e com o peso
térmico somável, `Th(s) ≤ C · Σ_{i≠j0} λᵢ^{M−s}` para todo `s ≥ s₀`. -/
theorem thermal_le (hl0 : ∀ i, 0 ≤ lam i) (hl1 : ∀ i, lam i ≤ 1) (ha : ∀ i j, 0 ≤ a i j)
    (j0 : ι) {s0 s : ℕ} (hs : s0 ≤ s) {C : ℝ}
    (hrow : ∀ i, Summable fun j => lam j ^ s0 * a i j)
    (hC : ∀ i, ∑' j, lam j ^ s0 * a i j ≤ C)
    (hW : Summable (thW lam M j0 s)) :
    ∑' p, HB09.thP lam a M j0 s p ≤ C * ∑' i, thW lam M j0 s i := by
  let f : ι × ι → ℝ := fun p => thW lam M j0 s p.1 * (lam p.2 ^ s0 * a p.1 p.2)
  have hW0 : ∀ i, 0 ≤ thW lam M j0 s i := fun i => by
    unfold thW; split_ifs
    · exact le_rfl
    · exact pow_nonneg (hl0 i) _
  have hf0 : ∀ p, 0 ≤ f p := fun p =>
    mul_nonneg (hW0 _) (mul_nonneg (pow_nonneg (hl0 _) _) (ha _ _))
  have hC0 : ∀ i, 0 ≤ ∑' j, lam j ^ s0 * a i j := fun i =>
    tsum_nonneg fun j => mul_nonneg (pow_nonneg (hl0 _) _) (ha _ _)
  have hfib : ∀ i, Summable fun j => f (i, j) := fun i => by
    show Summable fun j => thW lam M j0 s i * (lam j ^ s0 * a i j)
    exact (hrow i).mul_left (thW lam M j0 s i)
  have hfs : Summable fun i => ∑' j, f (i, j) := by
    refine Summable.of_nonneg_of_le (fun i => tsum_nonneg fun j => hf0 _) (fun i => ?_)
      (hW.mul_left C)
    show ∑' j, thW lam M j0 s i * (lam j ^ s0 * a i j) ≤ C * thW lam M j0 s i
    rw [tsum_mul_left, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC i) (hW0 i)
  have hfS : Summable f := (summable_prod_of_nonneg hf0).2 ⟨hfib, hfs⟩
  have hle : ∀ p, HB09.thP lam a M j0 s p ≤ f p := by
    rintro ⟨i, j⟩
    simp only [HB09.thP, HB09.gP, f, thW]
    split_ifs with hi
    · simp
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hl0 i) _)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (hl0 j) (hl1 j) hs) (ha i j)
  have hth0 : ∀ p, 0 ≤ HB09.thP lam a M j0 s p := HB09.thP_nonneg hl0 ha j0 s
  calc ∑' p, HB09.thP lam a M j0 s p ≤ ∑' p, f p :=
        Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le hth0 hle hfS) hfS
    _ = ∑' i, ∑' j, f (i, j) := hfS.tsum_prod
    _ ≤ ∑' i, C * thW lam M j0 s i := by
        refine Summable.tsum_le_tsum (fun i => ?_) hfs (hW.mul_left C)
        show ∑' j, thW lam M j0 s i * (lam j ^ s0 * a i j) ≤ C * thW lam M j0 s i
        rw [tsum_mul_left, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hC i) (hW0 i)
    _ = C * ∑' i, thW lam M j0 s i := tsum_mul_left

/-- **E4\* ⇐ H-reg + H-th.** Se o peso térmico tende a zero no limite duplo (H-th) e as linhas
regularizadas são uniformemente limitadas (H-reg), então o resto térmico é eventualmente
`≤ ε` para qualquer `ε > 0` (em particular `≤ e^{−Δ s}`). Forma abstrata: famílias indexadas
por `(k, N)`. -/
theorem thermal_eventually {Th W : ℕ → ℕ → ℝ} {C : ℝ}
    (hTh : ∀ᶠ k in atTop, ∀ᶠ N in atTop, Th k N ≤ C * W k N)
    (hW : ∀ ε > 0, ∀ᶠ k in atTop, ∀ᶠ N in atTop, W k N ≤ ε) (hC : 0 ≤ C)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ᶠ N in atTop, Th k N ≤ ε := by
  have hε' : 0 < ε / (C + 1) := div_pos hε (by linarith)
  filter_upwards [hTh, hW _ hε'] with k h1 h2
  filter_upwards [h1, h2] with N a b
  calc Th k N ≤ C * W k N := a
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left b hC
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith

end E4a

end HB10


/-! ######## HB091RHalf.lean ######## -/

/-!
# HB-091 (A): Lemma R′ one dyadic level below the bracket ⇒ H-th without a threshold

Lemma R′ (`lema_R_prime`) bounds the thermal weight `X t` only for `t ≥ b`, with `b ≤ n < 2b` the
dyadic bracket of the spatial side `n`, so `b` may be close to `n` and the times `t = n − s`
needed by the thermal rows may fall below it. Here:

* `defect_le_D_half`: for `2b ≤ n < 4b`, `d_n(b) = 2F(b,n,n,n) − F(2b,n,n,n) ≤ 8 D(b) + D(2b)/2`
  (monotonicity of the free energy per site, comparing with the `b`-cube and the `4b`-cube).
* `X_tail`: `X t ≤ q^{(t−b)/b₀} X b` for `t ≥ b`, given `rⱼ^{b₀} ≤ q` (same operator, powers only).
* `lema_R_prime_half`: under the hypotheses of Lemma R′ and `n ≥ 4 b₀`, there is `b = 2^k b₀` with
  `2b ≤ n` and `X t ≤ (17/78) (78δ)^{t/b₀}` for **every** `t ≥ b`; in particular for every
  `t ≥ n/2` (`thermal_half`).

All powers are traces of the **same** transfer operator of spatial side `n` (`hspec`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.RPrime

open YangMillsMassGap.E8

variable {F : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- **Slab defect one level below the bracket.** -/
theorem defect_le_D_half (hm : MonoSite F) {b n : ℕ} (hb2 : 2 ≤ b) (h2bn : 2 * b ≤ n)
    (hn : n < 4 * b) (hD : 0 ≤ Ddef F b) (hD2 : 0 ≤ Ddef F (2 * b)) :
    2 * F b n n n - F (2 * b) n n n ≤ 8 * Ddef F b + Ddef F (2 * b) / 2 := by
  have hb : 0 < b := by omega
  have hbn : b ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have h2b2 : 2 ≤ 2 * b := by omega
  have h2b : 0 < 2 * b := by omega
  have h4b2 : 2 ≤ 2 * (2 * b) := by omega
  have h4b : 0 < 2 * (2 * b) := by omega
  have hn4 : n ≤ 2 * (2 * b) := by omega
  have h2b4 : 2 * b ≤ 2 * (2 * b) := by omega
  -- f(b,n,n,n) ≤ f(b,b,b,b)
  have hA : fsite F b n n n ≤ fsite F b b b b :=
    (hm.m1 b b n n n hb2 hb2 hbn hn2 hn2).trans <|
      (hm.m2 b b b n n hb2 hb2 hb2 hbn hn2).trans (hm.m3 b b b b n hb2 hb2 hb2 hb2 hbn)
  -- f(4b,4b,4b,4b) ≤ f(2b,4b,4b,4b) ≤ f(2b,n,n,n)
  have hB : fsite F (2 * (2 * b)) (2 * (2 * b)) (2 * (2 * b)) (2 * (2 * b)) ≤
      fsite F (2 * b) n n n :=
    (hm.m0 (2 * b) (2 * (2 * b)) _ _ _ h2b2 h2b4 h4b2 h4b2 h4b2).trans <|
      (hm.m3 (2 * b) (2 * (2 * b)) (2 * (2 * b)) n (2 * (2 * b)) h2b2 h4b2 h4b2 hn2 hn4).trans <|
        (hm.m2 (2 * b) (2 * (2 * b)) n (2 * (2 * b)) n h2b2 h4b2 hn2 hn4 hn2).trans
          (hm.m1 (2 * b) n (2 * (2 * b)) n n h2b2 hn2 hn4 hn2 hn2)
  set A := fsite F b n n n
  set B := fsite F (2 * b) n n n
  set P := fsite F b b b b
  set Q := fsite F (2 * b) (2 * b) (2 * b) (2 * b)
  set R := fsite F (2 * (2 * b)) (2 * (2 * b)) (2 * (2 * b)) (2 * (2 * b))
  have e1 : F b n n n = A * ((b : ℝ) * n * n * n) := F_eq_fsite F hb hn0 hn0 hn0
  have e2 : F (2 * b) n n n = B * (((2 * b : ℕ) : ℝ) * n * n * n) := F_eq_fsite F h2b hn0 hn0 hn0
  have e3 : F b b b b = P * ((b : ℝ) * b * b * b) := F_eq_fsite F hb hb hb hb
  have e4 : F (2 * b) (2 * b) (2 * b) (2 * b) =
      Q * (((2 * b : ℕ) : ℝ) * (2 * b : ℕ) * (2 * b : ℕ) * (2 * b : ℕ)) :=
    F_eq_fsite F h2b h2b h2b h2b
  have e5 : F (2 * (2 * b)) (2 * (2 * b)) (2 * (2 * b)) (2 * (2 * b)) =
      R * (((2 * (2 * b) : ℕ) : ℝ) * (2 * (2 * b) : ℕ) * (2 * (2 * b) : ℕ) * (2 * (2 * b) : ℕ)) :=
    F_eq_fsite F h4b h4b h4b h4b
  unfold Ddef at hD hD2 ⊢
  rw [e3, e4] at hD
  rw [e4, e5] at hD2
  rw [e1, e2, e3, e4, e5]
  push_cast at hD hD2 ⊢
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnb : (n : ℝ) ≤ 4 * b := by exact_mod_cast (by omega : n ≤ 4 * b)
  have hb4 : (0 : ℝ) < (b : ℝ) ^ 4 := by positivity
  have hPQ : 0 ≤ P - Q := by
    have e : 16 * P * ((b : ℝ) * b * b * b) - Q * (2 * b * (2 * b) * (2 * b) * (2 * b)) =
        16 * (b : ℝ) ^ 4 * (P - Q) := by ring
    by_contra hneg
    push Not at hneg
    have : 16 * (b : ℝ) ^ 4 * (P - Q) < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    nlinarith
  have hQR : 0 ≤ Q - R := by
    have e : 16 * (Q * (2 * b * (2 * b) * (2 * b) * (2 * b))) -
        R * (2 * (2 * b) * (2 * (2 * b)) * (2 * (2 * b)) * (2 * (2 * b))) =
        256 * (b : ℝ) ^ 4 * (Q - R) := by ring
    by_contra hneg
    push Not at hneg
    have : 256 * (b : ℝ) ^ 4 * (Q - R) < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    nlinarith
  have hAB : A - B ≤ (P - Q) + (Q - R) := by linarith
  have hn3 : (n : ℝ) ^ 3 ≤ 64 * (b : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ hnR.le hnb 3
    nlinarith
  have hc : 2 * (b : ℝ) * n ^ 3 ≤ 128 * (b : ℝ) ^ 4 := by nlinarith
  have key : 2 * (b : ℝ) * n ^ 3 * (A - B) ≤ 128 * (b : ℝ) ^ 4 * ((P - Q) + (Q - R)) :=
    (mul_le_mul_of_nonneg_left hAB (by positivity)).trans
      (mul_le_mul_of_nonneg_right hc (by linarith))
  have lhs : 2 * (A * (b * n * n * n)) - B * (2 * b * n * n * n) =
      2 * (b : ℝ) * n ^ 3 * (A - B) := by ring
  have rhs : 8 * (16 * (P * (b * b * b * b)) - Q * (2 * b * (2 * b) * (2 * b) * (2 * b))) +
      (16 * (Q * (2 * b * (2 * b) * (2 * b) * (2 * b))) -
        R * (2 * (2 * b) * (2 * (2 * b)) * (2 * (2 * b)) * (2 * (2 * b)))) / 2 =
      128 * (b : ℝ) ^ 4 * ((P - Q) + (Q - R)) := by ring
  rw [lhs, rhs]
  exact key

/-- **Tail along powers of the same operator.** -/
theorem X_tail {ι : Type*} {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) {b₀ : ℕ} (hb₀ : 0 < b₀) {q : ℝ}
    (_hq : 0 < q) (hi : ∀ j, r j ^ b₀ ≤ q) {b t : ℕ} (hbt : b ≤ t)
    (hsb : Summable fun j => r j ^ b) (hst : Summable fun j => r j ^ t) :
    X r t ≤ (q ^ ((b₀ : ℝ)⁻¹)) ^ (t - b) * X r b := by
  have hrq : ∀ j, r j ≤ q ^ ((b₀ : ℝ)⁻¹) := by
    intro j
    have := Real.rpow_le_rpow (pow_nonneg (hr j) b₀) (hi j) (by positivity : (0 : ℝ) ≤ (b₀ : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (hr j) hb₀.ne'] at this
  have hle : ∀ j, r j ^ t ≤ (q ^ ((b₀ : ℝ)⁻¹)) ^ (t - b) * r j ^ b := by
    intro j
    have e : r j ^ t = r j ^ (t - b) * r j ^ b := by rw [← pow_add, Nat.sub_add_cancel hbt]
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr j) (hrq j) _) (pow_nonneg (hr j) _)
  unfold X
  rw [← tsum_mul_left]
  exact hst.tsum_le_tsum hle (hsb.mul_left _)

/-- **Lemma R′ one dyadic level below the bracket.** -/
theorem lema_R_prime_half (h : Hyp2 F) (hm : MonoSite F) {b₀ n : ℕ} (hb₀ : 2 ≤ b₀)
    (hn : 4 * b₀ ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.008)
    (h0 : seed0 F b₀ ≤ δ) (h1 : seed1 F b₀ ≤ δ) (h2 : seed2 F b₀ ≤ δ) (h3 : seed3 F b₀ ≤ δ)
    {ι : Type*} {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1)
    (hs : ∀ t, 2 ≤ t → Summable (fun j => r j ^ t)) {lam0 : ℝ}
    (hspec : ∀ t, 2 ≤ t → F t n n n = t * Real.log lam0 + Real.log (1 + X r t)) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * (2 ^ k * b₀) ≤ n ∧
      ∀ t, 2 ^ k * b₀ ≤ t → X r t ≤ (17 / 78) * (78 * δ) ^ ((t : ℝ) / b₀) := by
  obtain ⟨hi, -⟩ := lema_R_prime h hm hb₀ (by omega) hδ0 hδ h0 h1 h2 h3 hr hr1 hs hspec
  have hstep := E8_step2 h b₀ hb₀ hδ h0 h1 h2 h3
  have hq0 : 0 < 78 * δ := by positivity
  have hq1 : 78 * δ ≤ 1 := by linarith
  have h2D : Ddef F (2 * b₀) ≤ 0.008 := by nlinarith
  obtain ⟨m, hm1, hm2⟩ := dyadic_bracket (by omega : 0 < 4 * b₀) hn
  set k := m + 1 with hk
  set b := 2 ^ k * b₀ with hb
  have hbm : 2 ^ m * (2 * b₀) = b := by rw [hb, hk, pow_succ]; ring
  have hbm' : 2 ^ (m + 1) * (2 * b₀) = 2 * b := by rw [← hbm, pow_succ]; ring
  have h2bn : 2 * b ≤ n := by
    have e : 2 ^ m * (4 * b₀) = 2 * b := by rw [← hbm]; ring
    omega
  have hn4 : n < 4 * b := by
    have e : 2 ^ k * (4 * b₀) = 4 * b := by rw [hb]; ring
    omega
  have hb2 : 2 ≤ b := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [hb]; nlinarith
  have hbase : 78 * Ddef F (2 * b₀) ≤ (78 * δ) ^ 2 := by
    have := D_nonneg2 h (2 * b₀) (by omega); nlinarith
  have hD2b0 := D_nonneg2 h (2 * b₀) (by omega)
  have hiter : ∀ j : ℕ, 78 * Ddef F (2 ^ j * (2 * b₀)) ≤ (78 * δ) ^ (2 ^ (j + 1)) := by
    intro j
    have hit := E8_iterate2 h (2 * b₀) (by omega) h2D j
    have hpow : (78 * Ddef F (2 * b₀)) ^ (2 ^ j) ≤ ((78 * δ) ^ 2) ^ (2 ^ j) :=
      pow_le_pow_left₀ (by linarith) hbase _
    have e : ((78 * δ) ^ 2) ^ (2 ^ j) = (78 * δ) ^ (2 ^ (j + 1)) := by
      rw [← pow_mul, pow_succ]; ring_nf
    linarith
  set Qk := (78 * δ) ^ (2 ^ k) with hQk
  have hQk0 : 0 ≤ Qk := pow_nonneg hq0.le _
  have hQk1 : Qk ≤ 1 := pow_le_one₀ hq0.le hq1
  have hDb : 78 * Ddef F b ≤ Qk := by rw [← hbm]; exact hiter m
  have hD2b : 78 * Ddef F (2 * b) ≤ Qk := by
    have := hiter (m + 1)
    rw [hbm'] at this
    refine this.trans ?_
    exact pow_le_pow_of_le_one hq0.le hq1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hDb0 := D_nonneg2 h b hb2
  have hD2b0 := D_nonneg2 h (2 * b) (by omega)
  have hd := defect_le_D_half hm hb2 h2bn hn4 hDb0 hD2b0
  have hsb := hs b (by omega)
  have hs2b := hs (2 * b) (by omega)
  have hdeq : 2 * F b n n n - F (2 * b) n n n =
      2 * Real.log (1 + X r b) - Real.log (1 + X r (2 * b)) := by
    rw [hspec b (by omega), hspec (2 * b) (by omega)]; push_cast; ring
  have hd' : 2 * F b n n n - F (2 * b) n n n ≤ (17 / 156) * Qk := by
    have : 8 * Ddef F b + Ddef F (2 * b) / 2 ≤ (17 / 156) * Qk := by linarith
    linarith
  have hd1 : 2 * Real.log (1 + X r b) - Real.log (1 + X r (2 * b)) ≤ 1 := by
    rw [← hdeq]; linarith
  have hXb := excited_le_two_defect (X_nonneg hr (2 * b)) (X_double_le hr hr1 hsb hs2b) rfl hd1
  have hX : X r b ≤ (17 / 78) * Qk := by rw [← hdeq] at hXb; linarith
  refine ⟨k, by omega, h2bn, fun t ht => ?_⟩
  have hb0' : 0 < b₀ := by omega
  have htail := X_tail hr hb0' hq0 hi ht hsb (hs t (hb2.trans ht))
  set c := ((78 * δ) ^ ((b₀ : ℝ)⁻¹)) ^ (t - b) with hc
  have hc0 : 0 ≤ c := pow_nonneg (Real.rpow_nonneg hq0.le _) _
  have hcq : c * Qk = (78 * δ) ^ ((t : ℝ) / b₀) := by
    have e1 : c = (78 * δ) ^ ((b₀ : ℝ)⁻¹ * ((t - b : ℕ) : ℝ)) := by
      rw [hc, Real.rpow_mul hq0.le, Real.rpow_natCast]
    have e2 : Qk = (78 * δ) ^ (((2 ^ k : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
    rw [e1, e2, ← Real.rpow_add hq0]
    congr 1
    have hb0 : (b₀ : ℝ) ≠ 0 := by exact_mod_cast hb0'.ne'
    rw [Nat.cast_sub ht]
    push_cast
    field_simp
    ring
  calc X r t ≤ c * X r b := htail
    _ ≤ c * ((17 / 78) * Qk) := mul_le_mul_of_nonneg_left hX hc0
    _ = (17 / 78) * (c * Qk) := by ring
    _ = _ := by rw [hcq]

/-- **H-th without a threshold.** Every time `t ≥ n/2` (in particular `t = n − s` with `2s ≤ n`)
is controlled, on the same operator: `X t ≤ (17/78) (78δ)^{t/b₀}`. -/
theorem thermal_half (h : Hyp2 F) (hm : MonoSite F) {b₀ n : ℕ} (hb₀ : 2 ≤ b₀)
    (hn : 4 * b₀ ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.008)
    (h0 : seed0 F b₀ ≤ δ) (h1 : seed1 F b₀ ≤ δ) (h2 : seed2 F b₀ ≤ δ) (h3 : seed3 F b₀ ≤ δ)
    {ι : Type*} {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1)
    (hs : ∀ t, 2 ≤ t → Summable (fun j => r j ^ t)) {lam0 : ℝ}
    (hspec : ∀ t, 2 ≤ t → F t n n n = t * Real.log lam0 + Real.log (1 + X r t))
    {t : ℕ} (ht : n ≤ 2 * t) : X r t ≤ (17 / 78) * (78 * δ) ^ ((t : ℝ) / b₀) := by
  obtain ⟨k, -, hkn, hX⟩ := lema_R_prime_half h hm hb₀ hn hδ0 hδ h0 h1 h2 h3 hr hr1 hs hspec
  exact hX t (by omega)

/-- **H-th from the transfer structure alone** (E8 hypotheses and `MonoSite` from
`OrdSpectralRep`), at the complementary time `t = n − s` of the thermal rows, uniformly in
`s ≤ n/2`: `X (n − s) ≤ (17/78) (78δ)^{n/(2b₀)}`. -/
theorem thermal_complement_transfer (hsp : OrdSpectralRep F) {b₀ n : ℕ} (hb₀ : 2 ≤ b₀)
    (hn : 4 * b₀ ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.008)
    (h0 : seed0 F b₀ ≤ δ) (h1 : seed1 F b₀ ≤ δ) (h2 : seed2 F b₀ ≤ δ) (h3 : seed3 F b₀ ≤ δ)
    {ι : Type*} {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1)
    (hs : ∀ t, 2 ≤ t → Summable (fun j => r j ^ t)) {lam0 : ℝ}
    (hspec : ∀ t, 2 ≤ t → F t n n n = t * Real.log lam0 + Real.log (1 + X r t))
    {s : ℕ} (hsn : 2 * s ≤ n) :
    X r (n - s) ≤ (17 / 78) * (78 * δ) ^ ((n : ℝ) / (2 * b₀)) := by
  have hX := thermal_half (hyp_of_ordSpectral hsp) (monoSite_of_spectral hsp.toSpectralRep) hb₀ hn
    hδ0 hδ h0 h1 h2 h3 hr hr1 hs hspec (t := n - s) (by omega)
  refine hX.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hq0 : 0 < 78 * δ := by positivity
  have hq1 : 78 * δ ≤ 1 := by linarith
  apply Real.rpow_le_rpow_of_exponent_ge hq0 hq1
  have hb : (0 : ℝ) < b₀ := by exact_mod_cast (by omega : 0 < b₀)
  rw [div_le_div_iff₀ (by positivity) hb, Nat.cast_sub (by omega)]
  have : (2 * s : ℝ) ≤ n := by exact_mod_cast hsn
  nlinarith

end YangMillsMassGap.RPrime


/-! ######## HB091Glue.lean ######## -/

/-!
# HB-10: J geométrico (contínuo) + E4a (cota térmica abstrata) + J0 (comensurabilidade)

* `Kfun_shift`, `margF_sub_tv`, `tsFun_shift` (**J1**): o teste separado a separação `s` é o
  teste a separação `0` composto com a translação temporal `s` do bloco direito.
* `thermal_le` (**E4a**): `Th(s) ≤ C · Σ_{i≠j0} λᵢ^{M−s}` sob a cota regularizada de linhas
  `Σⱼ λⱼ^{s₀} aᵢⱼ ≤ C` (hipótese **H-reg**, nova e explícita).
* `denominator_dvd` (**J0**): `D_{N₀} ∣ D_N` para `N ≥ N₀` (de `WilsonTrajectory.divides`).
-/

set_option autoImplicit false

noncomputable section

namespace HB10

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V R4F
  R4G R4D R4Final R4Min YangMills.Wilson HB08

/-! ## J1 -/

section J1

variable {m : ℕ}

/-- Deslocamento temporal `s` só no bloco direito. -/
def rshift (m : ℕ) (s : ℝ) : Fin (m + 1 + (m + 1)) → ℝ := Fin.append (fun _ => 0) (fun _ => s)

theorem Kfun_shift (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ) (s : ℝ)
    (τ : Fin (m + 1 + (m + 1)) → ℝ) : Kfun h G s τ = Kfun h G 0 (τ - rshift m s) := by
  simp only [Kfun, rshift, Pi.sub_apply, Fin.append_left, Fin.append_right, sub_zero, add_zero]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  simp only
  congr 2
  funext k; ring

theorem tv_add {n : ℕ} (r r' : Fin n → ℝ) : tv (r + r') = tv r + tv r' := by
  ext j k
  simp [tv, PiLp.single_apply]
  split_ifs <;> simp

theorem margF_sub_tv (F : Points (m + 1 + (m + 1)) → ℂ) (x : Points (m + 1 + (m + 1)))
    (w : Fin (m + 1 + (m + 1)) → ℝ) : margF F (x - tv w) = margF F x := by
  unfold margF
  have e : ∀ r, x - tv w - tv r = x - tv (w + r) := fun r => by rw [tv_add]; abel
  simp_rw [e]
  exact integral_add_left_eq_self (fun r => F (x - tv r)) w

/-- **J1.** `t_s = t_0 ∘ (translação temporal −s no bloco direito)`. -/
theorem tsFun_shift (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ)
    (s : ℝ) (x : Points (m + 1 + (m + 1))) :
    tsFun h G F s x = tsFun h G F 0 (x - tv (rshift m s)) := by
  unfold tsFun
  rw [timesOf_sub, margF_sub_tv, Kfun_shift]

end J1

/-! ## J2: reindexação na rede (família de Wilson genérica, sem hipóteses novas) -/

section J2

variable {g : GaugeGroup} (C : WilsonFamily g)

/-- Configuração de pontos colocada na rede. -/
def plx (N p : ℕ) {n : ℕ} (x : Fin n → Site (C.period p * C.denominator N)) : Points n :=
  WithLp.toLp 2 fun i => C.place N p (x i)

/-- Translação temporal de `r i` sítios do ponto `i`. -/
def shS (N p : ℕ) {n : ℕ} (r : Fin n → ℤ) : Fin n → Site (C.period p * C.denominator N) :=
  fun i => Pi.single timeAxis ((r i : ℤ) : ZMod (C.period p * C.denominator N).val)

theorem int_box {P D : ℕ} (hD : 0 < D) {y : ℤ} (h1 : -((P : ℝ) / 2) < (D : ℝ)⁻¹ * y)
    (h2 : (D : ℝ)⁻¹ * y < P / 2) : y * 2 ∈ Set.Ioc (-((P * D : ℕ) : ℤ)) ((P * D : ℕ) : ℤ) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have e : (y : ℝ) = D * ((D : ℝ)⁻¹ * y) := by field_simp
  have a1 := mul_lt_mul_of_pos_left h1 hD'
  have a2 := mul_lt_mul_of_pos_left h2 hD'
  constructor
  · have : ((-((P * D : ℕ) : ℤ) : ℤ) : ℝ) < ((y * 2 : ℤ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  · have : ((y * 2 : ℤ) : ℝ) ≤ (((P * D : ℕ) : ℤ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this

theorem box_of_ne {p n : ℕ} {t : SeparatedTest n} (ht : C.suitable p t) {x : Points n}
    (hx : t x ≠ 0) (i : Fin n) (a : Axis) :
    -(((C.period p).val : ℝ) / 2) < x i a ∧ x i a < (C.period p).val / 2 :=
  ht (subset_tsupport _ hx) i a

theorem plx_apply (N p : ℕ) {n : ℕ} (x : Fin n → Site (C.period p * C.denominator N)) (i : Fin n)
    (a : Axis) : plx C N p x i a = C.mesh N * ((x i a).valMinAbs : ℝ) := rfl

/-- Caixa física ⇒ representante mínimo. -/
theorem valMinAbs_of_box {N p : ℕ} (z : ZMod (C.period p * C.denominator N).val) (y : ℤ)
    (hz : z = (y : ZMod _)) (h1 : -(((C.period p).val : ℝ) / 2) < C.mesh N * y)
    (h2 : C.mesh N * y < (C.period p).val / 2) : z.valMinAbs = y := by
  haveI : NeZero (C.period p * C.denominator N).val := ⟨(C.period p * C.denominator N).ne_zero⟩
  rw [ZMod.valMinAbs_spec]
  refine ⟨hz, ?_⟩
  have := int_box (P := (C.period p).val) (D := (C.denominator N).val) (C.denominator N).pos
    (y := y) h1 h2
  simpa [PNat.mul_coe] using this

/-- Termo a termo: `t_s(x + r) = t_0(x)` sob adequação dos dois testes. -/
theorem term_shift (N p : ℕ) {n : ℕ} (t0 ts : SeparatedTest n) (r : Fin n → ℤ)
    (hts : ∀ y, ts y = t0 (y - tv (fun i => C.mesh N * r i)))
    (h0 : C.suitable p t0) (hs : C.suitable p ts)
    (x : Fin n → Site (C.period p * C.denominator N)) :
    ts (plx C N p (x + shS C N p r)) = t0 (plx C N p x) := by
  have hm : ∀ i, (x + shS C N p r) i timeAxis = x i timeAxis + ((r i : ℤ) : ZMod _) := by
    intro i; simp [shS]
  have hoff : ∀ i a, a ≠ timeAxis → (x + shS C N p r) i a = x i a := by
    intro i a ha; simp [shS, ha]; exact add_zero (x i a)
  have htv : ∀ (y : Points n) i a, (y - tv (fun i => C.mesh N * r i)) i a =
      y i a - if a = timeAxis then C.mesh N * r i else 0 := by
    intro y i a
    by_cases ha : a = timeAxis
    · subst ha; simp [tv]
    · simp [tv, ha]
  have htv' : ∀ (y : Points n) i a, (y + tv (fun i => C.mesh N * r i)) i a =
      y i a + if a = timeAxis then C.mesh N * r i else 0 := by
    intro y i a
    by_cases ha : a = timeAxis
    · subst ha; simp [tv]
    · simp [tv, ha]
  by_cases H : ∀ i, (x i timeAxis + ((r i : ℤ) : ZMod _)).valMinAbs = (x i timeAxis).valMinAbs + r i
  · rw [hts]
    congr 1
    ext i a
    rw [htv, plx_apply, plx_apply]
    by_cases ha : a = timeAxis
    · subst ha
      rw [hm, H i, if_pos rfl]; push_cast; ring
    · rw [hoff i a ha, if_neg ha, sub_zero]
  · push Not at H
    obtain ⟨i, hi⟩ := H
    have hR : (ts (plx C N p (x + shS C N p r))) = 0 := by
      by_contra hne
      have b1 := box_of_ne C hs hne i timeAxis
      rw [hts] at hne
      have b2 := box_of_ne C h0 hne i timeAxis
      rw [htv, if_pos rfl, plx_apply, hm] at b2
      rw [plx_apply, hm] at b1
      have : (x i timeAxis).valMinAbs =
          (x i timeAxis + ((r i : ℤ) : ZMod _)).valMinAbs - r i := by
        refine valMinAbs_of_box C _ _ ?_ ?_ ?_
        · rw [Int.cast_sub, ZMod.coe_valMinAbs, add_sub_cancel_right]
        · rw [Int.cast_sub, mul_sub]; exact b2.1
        · rw [Int.cast_sub, mul_sub]; exact b2.2
      exact hi (by rw [this]; ring)
    have hL : t0 (plx C N p x) = 0 := by
      by_contra hne
      have b1 := box_of_ne C h0 hne i timeAxis
      have e : t0 (plx C N p x) = ts (plx C N p x + tv (fun i => C.mesh N * r i)) := by
        rw [hts, add_sub_cancel_right]
      rw [e] at hne
      have b2 := box_of_ne C hs hne i timeAxis
      rw [htv', if_pos rfl, plx_apply] at b2
      rw [plx_apply] at b1
      apply hi
      refine valMinAbs_of_box C _ _ ?_ ?_ ?_
      · rw [Int.cast_add, ZMod.coe_valMinAbs]
      · rw [Int.cast_add, mul_add]; exact b2.1
      · rw [Int.cast_add, mul_add]; exact b2.2
    rw [hR, hL]

/-- **J2.** O smear do teste transladado é a soma do teste não transladado contra o momento
finito com os pontos transladados de `r` sítios na rede. -/
theorem smear_shift (N p : ℕ) {n : ℕ} (v : Fin n → C.Token) (t0 ts : SeparatedTest n)
    (r : Fin n → ℤ) (hts : ∀ y, ts y = t0 (y - tv (fun i => C.mesh N * r i)))
    (h0 : C.suitable p t0) (hs : C.suitable p ts) :
    C.smear N p v ts = (C.mesh N : ℂ) ^ (4 * n) * ∑ x : Fin n → Site (C.period p * C.denominator N),
      t0 (plx C N p x) * C.finiteMoment N p v (x + shS C N p r) := by
  unfold WilsonFamily.smear
  congr 1
  refine (Fintype.sum_equiv (Equiv.addRight (shS C N p r)) _ _ fun x => ?_).symm
  simp only [Equiv.coe_addRight]
  rw [show (WithLp.toLp 2 fun i => C.place N p ((x + shS C N p r) i)) =
    plx C N p (x + shS C N p r) from rfl, term_shift C N p t0 ts r hts h0 hs x]

/-- Deslocamento inteiro de `d` sítios no bloco direito. -/
def rshiftZ (m : ℕ) (d : ℤ) : Fin (m + 1 + (m + 1)) → ℤ := Fin.append (fun _ => 0) (fun _ => d)

theorem rshift_mesh (m : ℕ) (μ : ℝ) (d : ℤ) :
    rshift m (μ * d) = fun i => μ * (rshiftZ m d i : ℝ) := by
  refine funext (Fin.addCases (fun j => ?_) (fun j => ?_))
  · simp only [rshift, rshiftZ, Fin.append_left]; simp
  · simp only [rshift, rshiftZ, Fin.append_right]

/-- **J2 para o teste da ponte.** A separação `s = d·a_N` é realizada transladando o bloco
direito de `d` sítios: `smear(t_s) = a^{4n} Σₓ t₀(x) · M(x_L, x_R + d)`. -/
theorem smear_tsTest_shift {m : ℕ} (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ)
    (F : Points (m + 1 + (m + 1)) → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) (N p : ℕ) (d : ℤ) (s : ℝ)
    (hs0 : 0 ≤ s) (hsd : s = C.mesh N * d)
    (v : Fin (m + 1 + (m + 1)) → C.Token)
    (h0 : C.suitable p (tsTest h G F 0 hh hhc hG hGc hGg hF hFc le_rfl))
    (hs : C.suitable p (tsTest h G F s hh hhc hG hGc hGg hF hFc hs0)) :
    C.smear N p v (tsTest h G F s hh hhc hG hGc hGg hF hFc hs0) =
      (C.mesh N : ℂ) ^ (4 * (m + 1 + (m + 1))) *
        ∑ x : Fin (m + 1 + (m + 1)) → Site (C.period p * C.denominator N),
          tsTest h G F 0 hh hhc hG hGc hGg hF hFc le_rfl (plx C N p x) *
            C.finiteMoment N p v (x + shS C N p (rshiftZ m d)) := by
  subst hsd
  refine smear_shift C N p v _ _ (rshiftZ m d) (fun y => ?_) h0 hs
  show tsFun h G F _ y = tsFun h G F 0 _
  rw [tsFun_shift, rshift_mesh]

/-- Separação inteira `s = a` (unidades físicas) = `a·D_N` sítios, para **todo** `N`. -/
theorem nat_eq_mesh (N a : ℕ) : (a : ℝ) = C.mesh N * (((a * (C.denominator N).val : ℕ)) : ℤ) := by
  have hD : ((C.denominator N).val : ℝ) ≠ 0 := by exact_mod_cast (C.denominator N).ne_zero
  simp only [WilsonFamily.mesh]
  push_cast
  field_simp

end J2

/-! ## J0 -/

theorem denominator_dvd {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
    (hT : WilsonTrajectory B C) {N0 N : ℕ} (hN : N0 ≤ N) :
    (C.denominator N0).val ∣ (C.denominator N).val := by
  induction N, hN using Nat.le_induction with
  | base => exact dvd_rfl
  | succ N _ ih => exact ih.trans (hT.divides N)

end HB10


/-! ######## HB-091: cadeia única (tokR, separações inteiras, resto absorvível) ######## -/

namespace HB091

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V R4F
  R4G R4D R4Final R4Min R4Min.HB088 YangMills.Wilson HB08

/-- A double limit gives an eventual bound by `‖L‖ + 1`. -/
theorem eventually_norm_le_of_doubleLimit {a : ℕ → ℕ → ℂ} {row : ℕ → ℂ} {L : ℂ}
    (h1 : ∀ᶠ k in atTop, Tendsto (a k) atTop (𝓝 (row k))) (h2 : Tendsto row atTop (𝓝 L)) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop, ‖a k N‖ ≤ ‖L‖ + 1 := by
  have hr : ∀ᶠ k in atTop, ‖row k‖ < ‖L‖ + 1 / 2 :=
    h2.norm.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, hr] with k hk hrk
  exact (hk.norm.eventually (gt_mem_nhds (show ‖row k‖ < ‖L‖ + 1 by linarith))).mono
    fun N hN => hN.le

/-- Absorção (análise pura): vácuo `e^{−Δ(s−1)}‖b‖` com `b` convergente no limite duplo, mais
um resto térmico `Th → 0`, dá a forma absorvível `A e^{−Δs} + ε`, com `A = e^Δ(‖J₁‖+1)`. -/
theorem absorb_vac_thermal {a b : ℕ → ℕ → ℂ} {Th : ℕ → ℕ → ℝ} {row : ℕ → ℂ} {J1 : ℂ} {Δ s : ℝ}
    (hb1 : ∀ᶠ k in atTop, Tendsto (b k) atTop (𝓝 (row k))) (hb2 : Tendsto row atTop (𝓝 J1))
    (hsplit : ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      ‖a k N‖ ≤ Real.exp (-(Δ * (s - 1))) * ‖b k N‖ + Th k N)
    (hth : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop, Th k N ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      ‖a k N‖ ≤ (Real.exp Δ * (‖J1‖ + 1)) * Real.exp (-(Δ * s)) + ε := by
  intro ε hε
  have hbd := eventually_norm_le_of_doubleLimit hb1 hb2
  have hexp : Real.exp (-(Δ * (s - 1))) = Real.exp Δ * Real.exp (-(Δ * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  filter_upwards [hsplit, hth ε hε, hbd] with k h1 h2 h3
  filter_upwards [h1, h2, h3] with N n1 n2 n3
  have he : 0 ≤ Real.exp (-(Δ * (s - 1))) := (Real.exp_pos _).le
  calc ‖a k N‖ ≤ Real.exp (-(Δ * (s - 1))) * ‖b k N‖ + Th k N := n1
    _ ≤ Real.exp (-(Δ * (s - 1))) * (‖J1‖ + 1) + ε := add_le_add (mul_le_mul_of_nonneg_left n3 he) n2
    _ = (Real.exp Δ * (‖J1‖ + 1)) * Real.exp (-(Δ * s)) + ε := by rw [hexp]; ring

section Bridge

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

/-- **O predicado único da rede.** Separações inteiras (HB-088), palavras pareadas por reflexão
`tokR` (E5/HB-08), resto absorvível `+ ε` (HB-087/088). -/
def LatOSSplitNatR (L : ContinuumLimit lattice values volumes T) (Δ : ℝ) : Prop :=
  ∃ (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h),
    tsupport h ⊆ Ioi 0 ∧ ∫ c, h c = 1 ∧
    ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
      (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
      (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m), ∃ A : ℝ, ∀ (s t : ℕ) (hs : 1 ≤ s) (hst : s ≤ t),
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop,
          ‖latDiffR L w hl hw h G hh hhc hG hGc hGg s t (Nat.cast_nonneg s) (Nat.cast_nonneg t)
            N (volumes k)‖ ≤ A * Real.exp (-(Δ * s)) + ε

theorem splitNatR_imp_minNat (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    (hsp : LatOSSplitNatR L Δ) : ContOSDecayMinNat L.reconstruction Δ := by
  obtain ⟨P⟩ := L.vacuumSectors
  obtain ⟨h, hh, hhc, hhpos, h1, hd⟩ := hsp
  refine ⟨h, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  obtain ⟨A, hA⟩ := hd w m hl hw G hG hGc hGg
  refine ⟨A + 1, fun s t hs hst => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hbd : ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      ‖latDiffR L w hl hw h G hh hhc hG hGc hGg s t hs0 ht0 N (volumes k)‖ ≤
        (A + 1) * Real.exp (-(Δ * s)) := by
    filter_upwards [hA s t hs hst _ (Real.exp_pos (-(Δ * s)))] with k hk
    filter_upwards [hk] with N hN
    rw [add_mul, one_mul]; exact hN
  obtain ⟨r1, h11, h12⟩ := exists_doubleLimit L.smeared (tokR L.reconstruction lattice w hl)
    (tsTest h G (Fj w hl (T := T)) s hh hhc hG hGc hGg (contDiff_Fj w hl)
      (hasCompactSupport_Fj w hl hw) hs0)
  obtain ⟨r2, h21, h22⟩ := exists_doubleLimit L.smeared (tokR L.reconstruction lattice w hl)
    (tsTest h G (Fj w hl (T := T)) t hh hhc hG hGc hGg (contDiff_Fj w hl)
      (hasCompactSupport_Fj w hl hw) ht0)
  have hn := norm_le_of_doubleLimit (row := fun k => r1 k - r2 k)
    (by filter_upwards [h11, h21] with k hk1 hk2; exact hk1.sub hk2) (h12.sub h22) hbd
  rw [integral_tokR_eq_Jh L.reconstruction lattice w hl L.adjoints P hw h G hh hhc hG hGc hGg s hs0,
    integral_tokR_eq_Jh L.reconstruction lattice w hl L.adjoints P hw h G hh hhc hG hGc hGg t ht0]
    at hn
  rw [← Complex.sub_re]
  exact (Complex.re_le_norm _).trans hn

/-- **Ponte final (cadeia única).** -/
theorem bridge_lat_splitNatR (L : ContinuumLimit lattice values volumes T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hsp : LatOSSplitNatR L Δ) : HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ := by
  obtain ⟨P⟩ := L.vacuumSectors
  exact bridge_min_nat L.reconstruction L.fieldSpace P hΔ (splitNatR_imp_minNat L hsp)

/-- **Alimentação vácuo + térmico.** A forma produzida por `rp_diff`/`periodic_diff` (vácuo com a
mesma palavra à separação 1, resto térmico `Th → 0`) dá `LatOSSplitNatR`. -/
theorem vacThermal_imp_splitNatR (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1)
    (hvt : ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
      (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
      (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m), ∀ (s t : ℕ), 1 ≤ s → s ≤ t →
        ∃ Th : ℕ → ℕ → ℝ,
          (∀ᶠ k in atTop, ∀ᶠ N in atTop,
            ‖latDiffR L w hl hw h G hh hhc hG hGc hGg s t (Nat.cast_nonneg s) (Nat.cast_nonneg t)
                N (volumes k)‖ ≤
              Real.exp (-(Δ * ((s : ℝ) - 1))) *
                ‖C.smear N (volumes k) (tokR L.reconstruction lattice w hl)
                  (tsTest h G (Fj w hl (T := T)) 1 hh hhc hG hGc hGg (contDiff_Fj w hl)
                    (hasCompactSupport_Fj w hl hw) zero_le_one)‖ + Th k N) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop, Th k N ≤ ε) :
    LatOSSplitNatR L Δ := by
  obtain ⟨P⟩ := L.vacuumSectors
  refine ⟨h, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  obtain ⟨q, hq1, hq2⟩ := exists_doubleLimit L.smeared (tokR L.reconstruction lattice w hl)
    (tsTest h G (Fj w hl (T := T)) 1 hh hhc hG hGc hGg (contDiff_Fj w hl)
      (hasCompactSupport_Fj w hl hw) zero_le_one)
  rw [integral_tokR_eq_Jh L.reconstruction lattice w hl L.adjoints P hw h G hh hhc hG hGc hGg 1
    zero_le_one] at hq2
  refine ⟨Real.exp Δ * (‖Jh L.reconstruction w hl G h 1‖ + 1), fun s t hs hst => ?_⟩
  obtain ⟨Th, hsplit, hth⟩ := hvt w m hl hw G hG hGc hGg s t hs hst
  exact absorb_vac_thermal hq1 hq2 hsplit hth

/-- **J (forma inteira, palavras `tokR`).** Para `s = a ∈ ℕ`, o smear da ponte é o momento com o
bloco direito transladado de `d = a·D_N` sítios contra o teste à separação `0`. -/
theorem smear_tokR_nat (L : ContinuumLimit lattice values volumes T)
    (w : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : w.length = m + 1)
    (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ)) (h : ℝ → ℂ)
    (G : (Fin (m + 1) → ℝ) → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m)
    (a N p : ℕ)
    (h0 : C.suitable p (tsTest h G (Fj w hl (T := T)) 0 hh hhc hG hGc hGg (contDiff_Fj w hl)
      (hasCompactSupport_Fj w hl hw) le_rfl))
    (hs : C.suitable p (tsTest h G (Fj w hl (T := T)) a hh hhc hG hGc hGg (contDiff_Fj w hl)
      (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg a))) :
    C.smear N p (tokR L.reconstruction lattice w hl)
        (tsTest h G (Fj w hl (T := T)) a hh hhc hG hGc hGg (contDiff_Fj w hl)
          (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg a)) =
      (C.mesh N : ℂ) ^ (4 * (m + 1 + (m + 1))) *
        ∑ x : Fin (m + 1 + (m + 1)) → Site (C.period p * C.denominator N),
          tsTest h G (Fj w hl (T := T)) 0 hh hhc hG hGc hGg (contDiff_Fj w hl)
              (hasCompactSupport_Fj w hl hw) le_rfl (HB10.plx C N p x) *
            C.finiteMoment N p (tokR L.reconstruction lattice w hl)
              (x + HB10.shS C N p (HB10.rshiftZ m ((a * (C.denominator N).val : ℕ) : ℤ))) :=
  HB10.smear_tsTest_shift C h G _ hh hhc hG hGc hGg _ _ N p _ a _ (HB10.nat_eq_mesh C N a) _ h0 hs

end Bridge

end HB091


/-! ######## HB-091 axioms ######## -/

-- ===== HB092Trans =====

/-!
# HB-092 (1): `corr_translate` para palavras conjuntas gerais `jWord u u'`

A identidade integrada de invariância temporal (por fase), com `u ≠ u'`. Os termos mistos vêm
diretamente do lado Hilbert (`⟨χ_u, e^{−sH} χ_{u'}⟩`, `inner_osSharp_heat_correlation`), sem
polarização.
-/

set_option autoImplicit false

noncomputable section

namespace ScratchR4E

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4

open scoped ContDiff

theorem gapOff_osCuts_unit₂ {N l l' : ℕ} (hN : N = l + l') (a b : List ℝ) (ha : a.length = l)
    (hb : b.length = l') (s c c' : ℝ) (p : ℕ) (hp : p + 1 < N + 2) (hp' : p < N) :
    gapOff (n := N + 2) (imagL (osCuts (l + 1) (a ++ [c]) (b ++ [c']) s)) ⟨p + 1, hp⟩ =
      (c : ℂ) * I + gapOff (n := N) (imagL (osCuts l a b s)) ⟨p, hp'⟩ := by
  rw [gapOff_eq_sum, gapOff_eq_sum]
  unfold osCuts imagL
  rw [leftCuts_append, leftCuts_succ l a 0 (by omega), cutsFrom_append]
  have h1 : rightInd (n := N + 2) 1 ⟨p + 1, hp⟩ = 1 := by simp [rightInd]
  have h2 : rightInd (n := N + 2) (l + 1 + (0 + b.length)) ⟨p + 1, hp⟩ = 0 := by
    simp [rightInd]; omega
  have h3 : ∀ x : ℕ, rightInd (n := N + 2) (l + 1 + x) ⟨p + 1, hp⟩ =
      rightInd (n := N) (l + x) ⟨p, hp'⟩ := fun x => by
    rw [show l + 1 + x = l + x + 1 by omega, rightInd_succ]
  simp only [List.map_append, List.map_map, List.sum_append, List.map_cons, List.sum_cons,
    List.map_nil, List.sum_nil, Function.comp_def, rightInd_succ (hp := hp) (hp' := hp'), h3, ha,
    zero_add, Nat.add_sub_cancel_left]
  have h4 : rightInd (n := N) 0 ⟨p, hp'⟩ = 1 := by simp [rightInd]
  have h5 : rightInd (n := N) (l + b.length) ⟨p, hp'⟩ = 0 := by simp [rightInd]; omega
  rw [h4, h5]
  have e : ∀ x : ℕ × ℝ, (x.2 : ℂ) * I * (rightInd (n := N) x.1 ⟨p, hp'⟩ : ℂ) =
      I * x.2 * (rightInd (n := N) x.1 ⟨p, hp'⟩ : ℂ) := fun x => by ring
  simp only [e]
  push_cast
  ring_nf


section Assembly2

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

include S in
theorem jWord_unit₂ (u u' : List (T.labels.carrier × TestFunction)) :
    jWord (u ++ [uLet T]) (u' ++ [uLet T]) (A := A) =
      uLet T :: (jWord u u' (A := A) ++ [uLet T]) := by
  have h1 := adjointLabel_unit S
  simp [jWord, leftWord, adjWord, h1, conjugateTest_unitTest]

include S in
/-- **Integrated Euclidean time-translation invariance** of the sharp OS correlation, per
phase: the inner configuration can be translated by any `c > 0`. -/
theorem corr_translate₂ (hTL : Reconstruction.TableLaws T)
    (u u' : List (T.labels.carrier × TestFunction)) (a b : List ℝ)
    (ha : a.length = u.length) (hb : b.length = u'.length) (hpa : ∀ x ∈ a, 0 < x)
    (hpb : ∀ x ∈ b, 0 < x) {s : ℝ} (hs : 0 < s) {c : ℝ} (hc : 0 < c)
    (tg : Fin (jWord u u' (A := A)).length → T.Tag)
    (htg : wLabels (jWord u u' (A := A)) = fun k => T.toLabel (tg k).1 (tg k).2) :
    ∫ y : Points (jWord u u' (A := A)).length,
        T.correlation (some χ) tg
          (eucPt (fun p => c + osTimes _ u.length a b s p) y) *
          tensorTest (wTests (jWord u u' (A := A))) y =
      ∫ y : Points (jWord u u' (A := A)).length,
        T.correlation (some χ) tg (eucPt (osTimes _ u.length a b s) y) *
          tensorTest (wTests (jWord u u' (A := A))) y := by
  have hW : jWord (u ++ [uLet T]) (u' ++ [uLet T]) (A := A) =
      uLet T :: (jWord u u' (A := A) ++ [uLet T]) := jWord_unit₂ S u u'
  have hWlen : (jWord (u ++ [uLet T]) (u' ++ [uLet T]) (A := A)).length =
      (jWord u u' (A := A)).length + 2 := by rw [hW]; simp; omega
  have hnl : (jWord u u' (A := A)).length = u.length + u'.length := length_jWord u u'
  have hu'len : (u ++ [uLet T]).length = u.length + 1 := by simp
  have ha' : (a ++ [c]).length = (u ++ [uLet T]).length := by simp [ha]
  have hb' : (b ++ [c]).length = (u' ++ [uLet T]).length := by simp [hb]
  have hpa' : ∀ x ∈ a ++ [c], 0 < x := by
    intro x hx; rcases List.mem_append.1 hx with h | h
    · exact hpa x h
    · simp at h; rw [h]; exact hc
  have hpb' : ∀ x ∈ b ++ [c], 0 < x := by
    intro x hx; rcases List.mem_append.1 hx with h | h
    · exact hpb x h
    · simp at h; rw [h]; exact hc
  have htgW : wLabels (jWord (u ++ [uLet T]) (u' ++ [uLet T]) (A := A)) = fun k =>
      tagL ((Fin.cons (uTag T) (Fin.snoc tg (uTag T)) :
        Fin ((jWord u u' (A := A)).length + 2) → T.Tag) (Fin.cast hWlen k)) := by
    funext k
    obtain ⟨i, hi⟩ := k
    simp only [wLabels, List.get_eq_getElem, Fin.cast_mk]
    rw [List.getElem_of_eq hW, getElem_cons_snoc, consSnoc_apply]
    split_ifs with h0 h1
    · rfl
    · rfl
    · have := congrFun htg ⟨i - 1, by have := hi; rw [hWlen] at this; omega⟩
      simpa [wLabels, tagL] using this
  have hkW : wTests (jWord (u ++ [uLet T]) (u' ++ [uLet T]) (A := A)) = fun k =>
      (Fin.cons unitTest (Fin.snoc (wTests (jWord u u' (A := A))) unitTest) :
        Fin ((jWord u u' (A := A)).length + 2) → TestFunction) (Fin.cast hWlen k) := by
    funext k
    obtain ⟨i, hi⟩ := k
    simp only [wTests, List.get_eq_getElem, Fin.cast_mk]
    rw [List.getElem_of_eq hW, getElem_cons_snoc, consSnoc_apply]
    split_ifs with h0 h1
    · rfl
    · rfl
    · simp [wTests]
  have hmain := inner_osSharp_heat_correlation S (u ++ [uLet T]) (u' ++ [uLet T]) (a ++ [c])
    (b ++ [c]) ha' hb' hpa' hpb' hs _ htgW
  rw [osSharp_append_unit S u unitTest a ha hpa hc, osSharp_append_unit S u' unitTest b hb hpb hc,
    integral_unitTest, one_smul, one_smul,
    inner_osSharp_heat_correlation S u u' a b ha hb hpa hpb hs tg htg] at hmain
  rw [hmain, hkW, integral_corr_cast hWlen]
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  -- times of the extended configuration
  have hτ : ∀ p : Fin (jWord u u' (A := A)).length,
      osTimes (jWord (u ++ [uLet T]) (u' ++ [uLet T]) (A := A)).length (u ++ [uLet T]).length
        (a ++ [c]) (b ++ [c]) s (Fin.cast hWlen.symm p.castSucc.succ) =
        c + osTimes (jWord u u' (A := A)).length u.length a b s p := by
    intro p
    simp only [osTimes]
    rw [hu'len, gapOff_cast]
    have hp : (p.castSucc.succ : Fin ((jWord u u' (A := A)).length + 2)) =
        ⟨p.1 + 1, by omega⟩ := Fin.ext (by simp)
    rw [hp, gapOff_osCuts_unit₂ hnl a b ha hb s c c p.1 _ p.2]
    simp
  have hmono : StrictMono fun j : Fin ((jWord u u' (A := A)).length + 2) =>
      osTimes (jWord (u ++ [uLet T]) (u' ++ [uLet T]) (A := A)).length (u ++ [uLet T]).length
        (a ++ [c]) (b ++ [c]) s (Fin.cast hWlen.symm j) := by
    have ha'' : (a ++ [c]).length = u.length + 1 := by simp [ha]
    have hb'' : (b ++ [c]).length = u'.length + 1 := by simp [hb]
    obtain ⟨δ, hδ⟩ := osCuts_separated (n := (jWord u u' (A := A)).length + 2) ha'' hb'' hpa' hpb'
      hs (by omega)
    intro i j hij
    have := hδ.strictMono_im hij
    simp only [osTimes]
    rw [hu'len, gapOff_cast, gapOff_cast]
    exact this
  have hU := integral_points_unit (n := (jWord u u' (A := A)).length) (fun y => unitTest y)
    (fun y => unitTest y) (fun y => T.correlation (some χ) tg
      (eucPt (fun p => c + osTimes _ u.length a b s p) y) *
        tensorTest (wTests (jWord u u' (A := A))) y)
  rw [integral_unitTest, one_mul, mul_one] at hU
  rw [← hU]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [tensorTest_consSnoc, corr_unit_remove hTL (some χ) _ rfl
    (by rw [consSnoc_last']) _ ?inj,
    innerP_eucPt]
  · simp only [Fin.cons_succ, Fin.snoc_castSucc, hτ]
    ring
  · intro i j hij
    have := congrArg time hij
    rw [time_eucPt, time_eucPt] at this
    exact hmono.injective this

end Assembly2

end ScratchR4E

-- ===== HB092Point =====

/-!
# HB-092 (2): from the integrated identity to pointwise invariance

* `eq_of_integral_tensor`: two continuous functions on `Points n` with the same integrals against
  every product test are equal (product bump tests + positivity of the integral).
* `continuous_corr_eucPt`: at fixed injective times, `y ↦ S(eucPt τ y)` is continuous
  (`Reconstructed.smooth`).
-/

set_option autoImplicit false

noncomputable section

namespace HB092

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C

open scoped ContDiff

/-! ## 1. Bump tests -/

def bumpFun {c : Spacetime} (b : ContDiffBump c) (x : Spacetime) : ℂ := ((b x : ℝ) : ℂ)

theorem bumpFun_hasCompactSupport {c : Spacetime} (b : ContDiffBump c) :
    HasCompactSupport (bumpFun b) :=
  b.hasCompactSupport.comp_left Complex.ofReal_zero

theorem bumpFun_contDiff {c : Spacetime} (b : ContDiffBump c) : ContDiff ℝ ∞ (bumpFun b) :=
  Complex.ofRealCLM.contDiff.comp b.contDiff

def bumpTest {c : Spacetime} (b : ContDiffBump c) : TestFunction :=
  (bumpFun_hasCompactSupport b).toSchwartzMap (bumpFun_contDiff b)

theorem bumpTest_apply {c : Spacetime} (b : ContDiffBump c) (x : Spacetime) :
    bumpTest b x = ((b x : ℝ) : ℂ) := rfl

/-! ## 2. Pointwise from integrated -/

def bumpAt (c : Spacetime) {δ : ℝ} (hδ : 0 < δ) : ContDiffBump c :=
  ⟨δ / 2, δ, by linarith, by linarith⟩

theorem bumpAt_rOut (c : Spacetime) {δ : ℝ} (hδ : 0 < δ) : (bumpAt c hδ).rOut = δ := rfl

/-- Product bump on `Points n`. -/
def phiB {n : ℕ} (p : Points n) {δ : ℝ} (hδ : 0 < δ) (y : Points n) : ℝ :=
  ∏ k, bumpAt (p.ofLp k) hδ (y.ofLp k)

def fB {n : ℕ} (p : Points n) {δ : ℝ} (hδ : 0 < δ) : Fin n → TestFunction :=
  fun k => bumpTest (bumpAt (p.ofLp k) hδ)

theorem tensorTest_fB {n : ℕ} (p : Points n) {δ : ℝ} (hδ : 0 < δ) (y : Points n) :
    tensorTest (fB p hδ) y = ((phiB p hδ y : ℝ) : ℂ) := by
  unfold tensorTest fB phiB
  simp only [bumpTest_apply]
  push_cast
  rfl

theorem phiB_nonneg {n : ℕ} (p : Points n) {δ : ℝ} (hδ : 0 < δ) (y : Points n) :
    0 ≤ phiB p hδ y :=
  Finset.prod_nonneg fun k _ => (bumpAt (p.ofLp k) hδ).nonneg

theorem phiB_supp {n : ℕ} (p : Points n) {δ : ℝ} (hδ : 0 < δ) (y : Points n)
    (hy : phiB p hδ y ≠ 0) (k : Fin n) : dist (y.ofLp k) (p.ofLp k) < δ := by
  have hk : bumpAt (p.ofLp k) hδ (y.ofLp k) ≠ 0 :=
    (Finset.prod_ne_zero_iff.1 hy) k (Finset.mem_univ k)
  have hmem : y.ofLp k ∈ Function.support (bumpAt (p.ofLp k) hδ) := hk
  rw [(bumpAt (p.ofLp k) hδ).support_eq, bumpAt_rOut] at hmem
  exact hmem

theorem continuous_phiB {n : ℕ} (p : Points n) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (phiB p hδ) :=
  continuous_finsetProd _ fun k _ =>
    (bumpAt (p.ofLp k) hδ).continuous.comp ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))

theorem hasCompactSupport_phiB {n : ℕ} (p : Points n) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (phiB p hδ) := by
  have hK : IsCompact ((WithLp.toLp 2 : (Fin n → Spacetime) → Points n) ''
      Set.pi univ fun k => Metric.closedBall (p.ofLp k) δ) :=
    (isCompact_univ_pi fun k => isCompact_closedBall _ _).image (PiLp.continuous_toLp 2 _)
  refine HasCompactSupport.intro hK fun y hy => ?_
  by_contra hne
  apply hy
  refine ⟨WithLp.ofLp y, fun k _ => ?_, by simp⟩
  exact Metric.mem_closedBall.2 (phiB_supp p hδ y hne k).le

theorem phiB_self {n : ℕ} (p : Points n) {δ : ℝ} (hδ : 0 < δ) : phiB p hδ p = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  refine (bumpAt (p.ofLp k) hδ).one_of_mem_closedBall (Metric.mem_closedBall.2 ?_)
  rw [dist_self]; exact (bumpAt (p.ofLp k) hδ).rIn_pos.le

theorem continuous_tensorTest_fB {n : ℕ} (p : Points n) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun y => tensorTest (fB p hδ) y := by
  simp_rw [tensorTest_fB]
  exact Complex.continuous_ofReal.comp (continuous_phiB p hδ)

theorem hasCompactSupport_tensorTest_fB {n : ℕ} (p : Points n) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport fun y => tensorTest (fB p hδ) y := by
  simp_rw [tensorTest_fB]
  exact (hasCompactSupport_phiB p hδ).comp_left Complex.ofReal_zero

/-- Positivity near `p` gives a `δ`-box. -/
theorem exists_box {n : ℕ} {E : Points n → ℝ} (hE : Continuous E) (p : Points n) (hEp : 0 < E p) :
    ∃ δ > 0, ∀ y : Points n, (∀ k, dist (y.ofLp k) (p.ofLp k) < δ) → 0 < E y := by
  have hE' : Continuous fun q : Fin n → Spacetime => E (WithLp.toLp 2 q) :=
    hE.comp (PiLp.continuous_toLp 2 _)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hE' (WithLp.ofLp p) (E p / 2) (by linarith)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have h1 := hball (WithLp.ofLp y) ((dist_pi_lt_iff hδ).2 hy)
  simp only [WithLp.toLp_ofLp] at h1
  rw [Real.dist_eq] at h1
  have := (abs_sub_lt_iff.1 h1).2
  linarith

theorem eq_of_integral_tensor {n : ℕ} {F F' : Points n → ℂ} (hF : Continuous F)
    (hF' : Continuous F')
    (h : ∀ f : Fin n → TestFunction, ∫ y, F y * tensorTest f y = ∫ y, F' y * tensorTest f y) :
    F = F' := by
  funext p
  by_contra hp
  have hDp : F p - F' p ≠ 0 := sub_ne_zero.2 hp
  obtain ⟨E, hEdef⟩ : ∃ E : Points n → ℝ, E = fun y => ((starRingEnd ℂ) (F p - F' p) * (F y - F' y)).re :=
    ⟨_, rfl⟩
  have hE : Continuous E := by
    rw [hEdef]; exact Complex.continuous_re.comp (continuous_const.mul (hF.sub hF'))
  have hEp : 0 < E p := by
    rw [hEdef]
    show 0 < ((starRingEnd ℂ) (F p - F' p) * (F p - F' p)).re
    rw [Complex.conj_mul']
    norm_cast
    exact pow_pos (norm_pos_iff.2 hDp) 2
  obtain ⟨δ, hδ, hpos⟩ := exists_box hE p hEp
  have hG : Continuous fun y => E y * phiB p hδ y := hE.mul (continuous_phiB p hδ)
  have hGc : HasCompactSupport fun y => E y * phiB p hδ y := (hasCompactSupport_phiB p hδ).mul_left
  have hG0 : 0 ≤ fun y => E y * phiB p hδ y := by
    intro y
    by_cases hy : phiB p hδ y = 0
    · simp [hy]
    · exact mul_nonneg (hpos y (phiB_supp p hδ y hy)).le (phiB_nonneg p hδ y)
  have hGp : E p * phiB p hδ p ≠ 0 := by rw [phiB_self, mul_one]; exact hEp.ne'
  have hpos_int : 0 < ∫ y, E y * phiB p hδ y :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := (volume : Measure (Points n)))
      hG hGc hG0 hGp
  have hi1 : Integrable fun y => F y * tensorTest (fB p hδ) y :=
    (hF.mul (continuous_tensorTest_fB p hδ)).integrable_of_hasCompactSupport
      (hasCompactSupport_tensorTest_fB p hδ).mul_left
  have hi2 : Integrable fun y => F' y * tensorTest (fB p hδ) y :=
    (hF'.mul (continuous_tensorTest_fB p hδ)).integrable_of_hasCompactSupport
      (hasCompactSupport_tensorTest_fB p hδ).mul_left
  set w0 : ℂ := (starRingEnd ℂ) (F p - F' p)
  have hiw : Integrable fun y => w0 * (F y * tensorTest (fB p hδ) y - F' y * tensorTest (fB p hδ) y) :=
    (hi1.sub hi2).const_mul w0
  have hGeq : ∀ y, E y * phiB p hδ y =
      (w0 * (F y * tensorTest (fB p hδ) y - F' y * tensorTest (fB p hδ) y)).re := by
    intro y
    rw [tensorTest_fB, ← sub_mul, ← mul_assoc, Complex.re_mul_ofReal, hEdef]
  have hzero : ∫ y, E y * phiB p hδ y = 0 := by
    simp_rw [hGeq]
    have := integral_re hiw
    simp only [RCLike.re_to_complex] at this
    rw [this, integral_const_mul, integral_sub hi1 hi2, h (fB p hδ), sub_self, mul_zero,
      Complex.zero_re]
  linarith

/-! ## 3. Continuity at fixed ordered times -/

theorem continuous_eucPt_fix {n : ℕ} (τ : Fin n → ℝ) : Continuous fun y : Points n => eucPt τ y := by
  have e : (fun y : Points n => eucPt τ y) = fun y => y + tv (τ - timesOf y) :=
    funext fun y => eucPt_eq τ y
  rw [e]
  exact continuous_id.add ((continuous_tv n).comp (continuous_const.sub (continuous_timesOf n)))

theorem continuous_corr_eucPt {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (hR : T.Reconstructed) (s : Option T.Character) {n : ℕ} (tg : Fin n → T.Tag)
    {τ : Fin n → ℝ} (hτ : Function.Injective τ) :
    Continuous fun y => T.correlation s tg (eucPt τ y) :=
  (hR.smooth s tg).continuousOn.comp_continuous (continuous_eucPt_fix τ)
    fun y => eucPt_mem_separated hτ y

/-! ## 4. Coverage of ordered positive times by `osTimes` with empty left block -/

theorem cutsFrom_sum (j : ℕ) : ∀ (l : List ℝ) (k : ℕ),
    ((cutsFrom k l).map fun q => q.2 * (if q.1 ≤ j then (1 : ℝ) else 0)).sum =
      (l.take (j + 1 - k)).sum
  | [], k => by simp [cutsFrom]
  | a :: l, k => by
    simp only [cutsFrom, List.map_cons, List.sum_cons]
    rw [cutsFrom_sum j l (k + 1)]
    by_cases hk : k ≤ j
    · rw [if_pos hk, mul_one, show j + 1 - k = (j - k) + 1 by omega, List.take_succ_cons,
        List.sum_cons, show j + 1 - (k + 1) = j - k by omega]
    · rw [if_neg hk, mul_zero, zero_add, show j + 1 - k = 0 by omega,
        show j + 1 - (k + 1) = 0 by omega]
      simp

theorem list_im_sum (L : List ℂ) : L.sum.im = (L.map Complex.im).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem osTimes_nil (N : ℕ) (b : List ℝ) (s : ℝ) (j : Fin N) :
    osTimes N 0 [] b s j = s + (b.take (j.val + 1)).sum := by
  unfold osTimes osCuts
  rw [gapOff_eq_sum, list_im_sum]
  simp only [leftCuts, List.nil_append, imagL, List.map_cons, List.map_map, List.sum_cons,
    Function.comp_def, zero_add]
  have e : ∀ q : ℕ × ℝ, ((q.2 : ℂ) * I * (rightInd q.1 j : ℂ)).im =
      q.2 * (if q.1 ≤ j.val then (1 : ℝ) else 0) := by
    intro q; simp [rightInd]
  simp only [e]
  rw [cutsFrom_sum j.val b 0, Nat.sub_zero]
  simp [rightInd]

/-- Extension of `τ` to `ℕ`. -/
def extT {N : ℕ} (τ : Fin N → ℝ) (i : ℕ) : ℝ := if h : i < N then τ ⟨i, h⟩ else 0

/-- Increments. -/
def incT {N : ℕ} (τ : Fin N → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then extT τ 0 / 2 else extT τ i - extT τ (i - 1)

theorem sum_incT {N : ℕ} (τ : Fin N → ℝ) : ∀ j : ℕ,
    (((List.range (j + 1)).map (incT τ)).sum) = extT τ j - extT τ 0 / 2
  | 0 => by simp [incT]; ring
  | j + 1 => by
    rw [List.sum_range_succ, sum_incT τ j]
    simp only [incT, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    ring

/-- **Coverage.** Every strictly increasing configuration of positive times is an `osTimes`
with empty left block. -/
theorem osTimes_cover {N : ℕ} (τ : Fin N → ℝ) (hτ : StrictMono τ) (hpos : ∀ j, 0 < τ j) :
    ∃ b : List ℝ, b.length = N ∧ (∀ x ∈ b, 0 < x) ∧ ∃ s : ℝ, 0 < s ∧
      ∀ j, osTimes N 0 [] b s j = τ j := by
  have h0 : 0 ≤ extT τ 0 := by
    unfold extT; split_ifs with h
    · exact (hpos _).le
    · exact le_rfl
  refine ⟨(List.range N).map (incT τ), by simp, ?_, if 0 < N then extT τ 0 / 2 else 1, ?_, fun j => ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi' := List.mem_range.1 hi
    unfold incT
    split_ifs with h
    · subst h; unfold extT; rw [dif_pos hi']; linarith [hpos ⟨0, hi'⟩]
    · unfold extT
      rw [dif_pos hi', dif_pos (by omega : i - 1 < N)]
      have : (⟨i - 1, by omega⟩ : Fin N) < ⟨i, hi'⟩ := Fin.mk_lt_mk.2 (by omega)
      linarith [hτ this]
  · by_cases hN : 0 < N
    · have : extT τ 0 = τ ⟨0, hN⟩ := by unfold extT; rw [dif_pos hN]
      rw [if_pos hN, this]; linarith [hpos ⟨0, hN⟩]
    · rw [if_neg hN]; exact one_pos
  · rw [if_pos j.pos, osTimes_nil, ← List.map_take, List.take_range, Nat.min_eq_left (by omega : j.val + 1 ≤ N),
      sum_incT]
    have : extT τ j.val = τ j := by unfold extT; rw [dif_pos j.2]
    rw [this]; ring

/-! ## 5. Per phase: invariance for `c > 0` at ordered positive times -/

section Phase

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}

theorem translate_pos (S : Reconstruction.PhaseSource T χ H A) (hR : T.Reconstructed)
    (hTL : Reconstruction.TableLaws T) {n : ℕ} (tg : Fin n → T.Tag) {B : Fin n → ℝ}
    (hB : StrictMono B) (hpos : ∀ j, 0 < B j) {c : ℝ} (hc : 0 < c) (y : Points n) :
    T.correlation (some χ) tg (eucPt (fun j => c + B j) y) =
      T.correlation (some χ) tg (eucPt B y) := by
  have hBc : StrictMono fun j => c + B j := fun i j h => by simpa using hB h
  refine congrFun (eq_of_integral_tensor (continuous_corr_eucPt hR _ tg hBc.injective)
    (continuous_corr_eucPt hR _ tg hB.injective) fun f => ?_) y
  set u' : List (T.labels.carrier × TestFunction) :=
    List.ofFn fun k => (tagL (tg k), f k) with hu'
  have hlen : (jWord [] u' (A := A)).length = n := by simp [hu', jWord, leftWord, adjWord]
  obtain ⟨b, hbl, hbpos, s, hs, hcov⟩ := osTimes_cover
    (fun i : Fin (jWord [] u' (A := A)).length => B (Fin.cast hlen i))
    (fun i j h => hB h) (fun i => hpos _)
  have hb : b.length = u'.length := by rw [hbl]; simp [hu', jWord, leftWord, adjWord]
  set tg' : Fin (jWord [] u' (A := A)).length → T.Tag := fun k => tg (Fin.cast hlen k) with htg'def
  have htg' : wLabels (jWord [] u' (A := A)) = fun k => T.toLabel (tg' k).1 (tg' k).2 := by
    funext k
    simp [wLabels, hu', jWord, leftWord, adjWord, tagL]
    rfl
  have key := corr_translate₂ S hTL [] u' [] b rfl hb (by simp) hbpos hs hc tg' htg'
  rw [integral_corr_cast hlen, integral_corr_cast hlen] at key
  beta_reduce at key
  have e1 : (fun j => tg' (Fin.cast hlen.symm j)) = tg := by funext j; simp [htg'def]
  have e3 : ∀ j, osTimes (jWord [] u' (A := A)).length ([] : List (T.labels.carrier × TestFunction)).length
      [] b s (Fin.cast hlen.symm j) = B j := by
    intro j; rw [List.length_nil, hcov]; simp
  have e4 : (fun j => wTests (jWord [] u' (A := A)) (Fin.cast hlen.symm j)) = f := by
    funext j; simp [wTests, hu', jWord, leftWord, adjWord]
  simp only [e1, e3, e4] at key
  exact key

/-! ## 6. All real translations (identity theorem in the common complex time) -/

theorem translate_all (S : Reconstruction.PhaseSource T χ H A) (hR : T.Reconstructed)
    (hTL : Reconstruction.TableLaws T) {n : ℕ} (tg : Fin n → T.Tag) {B : Fin n → ℝ}
    (hB : StrictMono B) (c : ℝ) (y : Points n) :
    T.correlation (some χ) tg (eucPt (fun j => c + B j) y) =
      T.correlation (some χ) tg (eucPt B y) := by
  set v : Fin n → T.labels.carrier := fun k => T.toLabel (tg k).1 (tg k).2
  set gf : ℂ → ℂ := fun ζ => S.wave n (fun i => (B i : ℂ) * I + ζ * I) (spatialPoints y) v
    with hgf
  -- the correlation on the real line is `gf`
  have hA : ∀ t : ℝ, T.correlation (some χ) tg (eucPt (fun j => t + B j) y) = gf t := by
    intro t
    have hmono : StrictMono fun k => time ((eucPt (fun j => t + B j) y).ofLp k) := by
      intro i j hij; show time _ < time _; rw [time_eucPt, time_eucPt]; simpa using hB hij
    rw [← S.euclidean n tg _ hmono, spatialPoints_eucPt]
    have e : imaginaryTimes (eucPt (fun j => t + B j) y) = fun i => (B i : ℂ) * I + (t : ℂ) * I := by
      funext i
      simp only [imaginaryTimes, time_eucPt]
      push_cast; ring
    rw [e]
  -- `gf` is entire
  have hmaps : ∀ ζ : ℂ, (fun i => (B i : ℂ) * I + ζ * I) ∈ orderedTube n := by
    intro ζ i j hij
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    linarith [hB hij]
  have hdiff : Differentiable ℂ gf := by
    have hφ : Differentiable ℂ fun ζ : ℂ => (fun i => (B i : ℂ) * I + ζ * I : Fin n → ℂ) := by
      rw [differentiable_pi]; intro i; fun_prop
    have := (S.holomorphic n v (spatialPoints y)).comp (s := (univ : Set ℂ)) hφ.differentiableOn
      (fun ζ _ => hmaps ζ)
    exact differentiableOn_univ.1 this
  -- constant on a half-line
  set t0 : ℝ := 1 + ∑ j, |B j| with ht0
  have hpos0 : ∀ j, 0 < t0 + B j := by
    intro j
    have : |B j| ≤ ∑ k, |B k| :=
      Finset.single_le_sum (f := fun k => |B k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have := neg_abs_le (B j)
    linarith
  have hconst : ∀ t : ℝ, t0 < t → gf t = gf t0 := by
    intro t ht
    have hB0 : StrictMono fun j => t0 + B j := fun i j h => by simpa using hB h
    have := translate_pos S hR hTL tg hB0 (fun j => hpos0 j) (sub_pos.2 ht) y
    rw [← hA t, ← hA t0, ← this]
    congr 2; funext j; ring
  -- identity theorem
  have hana : AnalyticOnNhd ℂ gf univ := fun z _ => hdiff.analyticAt z
  have hfreq : ∃ᶠ z in 𝓝[≠] ((t0 + 1 : ℝ) : ℂ), gf z = (fun _ => gf t0) z := by
    have hz : Tendsto (fun k : ℕ => (((t0 + 1 + 1 / ((k : ℝ) + 1)) : ℝ) : ℂ)) atTop
        (𝓝[≠] ((t0 + 1 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      · have h1 : Tendsto (fun k : ℕ => t0 + 1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 (t0 + 1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h1
        exact (Complex.continuous_ofReal.tendsto _).comp h1
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    refine hz.frequently (Frequently.of_forall fun k => ?_)
    exact hconst _ (by have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                       linarith)
  have heq := hana.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    isPreconnected_univ (mem_univ _) hfreq
  have h1 : gf c = gf t0 := heq (mem_univ _)
  have h2 : gf 0 = gf t0 := by exact_mod_cast heq (mem_univ (((0 : ℝ) : ℂ)))
  rw [hA c]
  have : eucPt B y = eucPt (fun j => (0 : ℝ) + B j) y := by congr 1; funext j; ring
  rw [this, hA 0]
  exact_mod_cast h1.trans h2.symm

end Phase

/-! ## 7. `S_none` by `mixture` (no phase concentration) -/

theorem corrNone_translate {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (hR : T.Reconstructed) (hTL : Reconstruction.TableLaws T) (P : Reconstruction.Phases T)
    {n : ℕ} (tg : Fin n → T.Tag) {B : Fin n → ℝ} (hB : StrictMono B) (c : ℝ) (y : Points n) :
    T.correlation none tg (eucPt (fun j => c + B j) y) = T.correlation none tg (eucPt B y) := by
  have hBc : StrictMono fun j => c + B j := fun i j h => by simpa using hB h
  rw [← hR.mixture tg _ (eucPt_mem_separated hBc.injective y),
    ← hR.mixture tg _ (eucPt_mem_separated hB.injective y)]
  congr 1
  funext i
  exact translate_all (P.source i) hR hTL tg hB c y

end HB092

-- ===== HB092Phi =====

/-!
# HB-092 (3): `∫ t_s S_none = (∫ h) ∫ φ_s S_none`

`φ_s(x) = conj G(−τ_L∘rev) · G(τ_R − s) · margF F x` is the test paired at the plane `0`; the
separated test is `t_s(x) = h(τ_{L,0}) ∫ dc′ φ_s(x − c′ e₀)`. Fubini, translation of `x`, the
pointwise invariance `corrNone_translate` on the (ordered) support of `φ_s`, and `∫ h(a + c′) dc′
= ∫ h` give the identity.
-/

set_option autoImplicit false

noncomputable section

namespace HB092

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C

variable {m : ℕ}

theorem tv_add' {n : ℕ} (r r' : Fin n → ℝ) : tv (r + r') = tv r + tv r' := by
  ext j k
  simp [tv, PiLp.single_apply]
  split_ifs <;> simp

theorem margF_sub_tv' (F : Points (m + 1 + (m + 1)) → ℂ) (x : Points (m + 1 + (m + 1)))
    (w : Fin (m + 1 + (m + 1)) → ℝ) : margF F (x - tv w) = margF F x := by
  unfold margF
  have e : ∀ r, x - tv w - tv r = x - tv (w + r) := fun r => by rw [tv_add']; abel
  simp_rw [e]
  exact integral_add_left_eq_self (fun r => F (x - tv r)) w

/-- Common time vector. -/
def cst (n : ℕ) (c : ℝ) : Fin n → ℝ := fun _ => c

/-- The paired time kernel. -/
def PhiT (G : (Fin (m + 1) → ℝ) → ℂ) (s : ℝ) (τ : Fin (m + 1 + (m + 1)) → ℝ) : ℂ :=
  (starRingEnd ℂ) (G fun j => -τ (Fin.castAdd (m + 1) (Fin.rev j))) *
    G fun k => τ (Fin.natAdd (m + 1) k) - s

/-- **The test `φ_s` paired at the plane `0`.** -/
def phiS (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ) (s : ℝ)
    (x : Points (m + 1 + (m + 1))) : ℂ :=
  PhiT G s (timesOf x) * margF F x

theorem Kfun_eq_int (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ) (s : ℝ)
    (τ : Fin (m + 1 + (m + 1)) → ℝ) :
    Kfun h G s τ = h (τ (Fin.castAdd (m + 1) 0)) * ∫ c', PhiT G s (τ - cst _ c') := by
  unfold Kfun PhiT cst
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun c' => ?_)
  simp only [Pi.sub_apply]
  have e1 : (fun j => c' - τ (Fin.castAdd (m + 1) (Fin.rev j))) =
      fun j => -(τ (Fin.castAdd (m + 1) (Fin.rev j)) - c') := by funext j; ring
  have e2 : (fun k => τ (Fin.natAdd (m + 1) k) - (c' + s)) =
      fun k => τ (Fin.natAdd (m + 1) k) - c' - s := by funext k; ring
  rw [e1, e2]

theorem tsFun_eq_int (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ)
    (s : ℝ) (x : Points (m + 1 + (m + 1))) :
    tsFun h G F s x =
      h (timesOf x (Fin.castAdd (m + 1) 0)) * ∫ c', phiS G F s (x - tv (cst _ c')) := by
  unfold tsFun
  rw [Kfun_eq_int, mul_assoc, ← integral_mul_const]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun c' => ?_)
  simp only [phiS, timesOf_sub, margF_sub_tv']

/-! ## Support of `φ_s`: compact and ordered -/

/-- Compact set containing the support of `φ_s`. -/
def phiK (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ) (s : ℝ) :
    Set (Points (m + 1 + (m + 1))) :=
  (fun q : (Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × Points (m + 1 + (m + 1))) =>
      eucPt (absT s 0 q.1 q.2.1) q.2.2) '' (tsupport G ×ˢ (tsupport G ×ˢ tsupport F))

theorem isCompact_phiK (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ) (s : ℝ)
    (hGc : HasCompactSupport G) (hFc : HasCompactSupport F) : IsCompact (phiK G F s) := by
  refine (hGc.isCompact.prod (hGc.isCompact.prod hFc.isCompact)).image ?_
  have h1 : Continuous fun q : (Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × Points (m + 1 + (m + 1))) =>
      ((0 : ℝ), (q.1, q.2.1)) := by fun_prop
  have h2 := (continuous_absT (m := m) s).comp h1
  have h4 : Continuous fun q : (Fin (m + 1) → ℝ) × ((Fin (m + 1) → ℝ) × Points (m + 1 + (m + 1))) =>
      q.2.2 := by fun_prop
  simp only [eucPt_eq]
  exact h4.add ((continuous_tv _).comp (h2.sub ((continuous_timesOf _).comp h4)))

theorem support_phiS_subset (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ)
    (s : ℝ) : Function.support (phiS G F s) ⊆ phiK G F s := by
  intro x hx
  simp only [Function.mem_support, phiS, PhiT, margF, mul_ne_zero_iff, map_ne_zero] at hx
  obtain ⟨⟨hL, hR⟩, hM⟩ := hx
  obtain ⟨r, hr⟩ : ∃ r, F (x - tv r) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hM (integral_eq_zero_of_ae (Filter.Eventually.of_forall hcon))
  set σL : Fin (m + 1) → ℝ := fun j => -timesOf x (Fin.castAdd (m + 1) (Fin.rev j))
  set σR : Fin (m + 1) → ℝ := fun k => timesOf x (Fin.natAdd (m + 1) k) - s
  refine ⟨(σL, (σR, x - tv r)), ⟨subset_tsupport _ hL, subset_tsupport _ hR,
    subset_tsupport _ hr⟩, ?_⟩
  simp only
  have : absT s 0 σL σR = timesOf x := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [absT, Fin.append_left, σL, Fin.rev_rev]; ring
    · simp only [absT, Fin.append_right, σR]; ring
  rw [this, eucPt_timesOf_sub]

theorem hasCompactSupport_phiS (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ)
    (s : ℝ) (hGc : HasCompactSupport G) (hFc : HasCompactSupport F) :
    HasCompactSupport (phiS G F s) :=
  HasCompactSupport.intro (isCompact_phiK G F s hGc hFc) fun x hx => by
    by_contra hne; exact hx (support_phiS_subset G F s hne)

/-- Points of `phiK` are ordered configurations `eucPt τ y`. -/
theorem phiK_ordered (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ) {s : ℝ}
    (hs : 0 ≤ s) (hGg : tsupport G ⊆ R4C.Good m) {x : Points (m + 1 + (m + 1))}
    (hx : x ∈ phiK G F s) :
    ∃ τ : Fin (m + 1 + (m + 1)) → ℝ, StrictMono τ ∧ ∃ y, x = eucPt τ y := by
  obtain ⟨q, ⟨hL, hR, -⟩, rfl⟩ := hx
  exact ⟨_, absT_strictMono hs 0 (hGg hL) (hGg hR), q.2.2, rfl⟩

/-! ## The identity -/

theorem continuous_phiS (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ) (s : ℝ)
    (hG : Continuous G) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) :
    Continuous (phiS G F s) := by
  unfold phiS PhiT
  have hm := (contDiff_margF F hF hFc).continuous
  have ht := continuous_timesOf (m + 1 + (m + 1))
  refine (Continuous.mul ?_ ?_).mul hm
  · exact Complex.continuous_conj.comp
      (hG.comp (continuous_pi fun j => ((continuous_apply _).comp ht).neg))
  · exact hG.comp (continuous_pi fun k => ((continuous_apply _).comp ht).sub continuous_const)

theorem eucPt_add_cst {n : ℕ} (τ : Fin n → ℝ) (y : Points n) (c : ℝ) :
    eucPt τ y + tv (cst n c) = eucPt (fun j => c + τ j) y := by
  rw [eucPt_eq, eucPt_eq, add_assoc, ← tv_add']
  congr 2
  funext j
  simp only [cst, Pi.add_apply, Pi.sub_apply]
  ring

theorem phiK_translate_mem (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ) {s : ℝ}
    (hs : 0 ≤ s) (hGg : tsupport G ⊆ R4C.Good m) {x : Points (m + 1 + (m + 1))}
    (hx : x ∈ phiK G F s) (c : ℝ) :
    x + tv (cst _ c) ∈ (WilsonFamily.separated (m + 1 + (m + 1)) : Set _) := by
  obtain ⟨τ, hτ, y, rfl⟩ := phiK_ordered G F hs hGg hx
  rw [eucPt_add_cst]
  exact eucPt_mem_separated (fun i j h => by simpa using hτ.injective (by simpa using h)) y

theorem tsupport_phiS_subset (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ)
    {s : ℝ} (hs : 0 ≤ s) (hGc : HasCompactSupport G) (hFc : HasCompactSupport F)
    (hGg : tsupport G ⊆ R4C.Good m) : tsupport (phiS G F s) ⊆ phiK G F s :=
  closure_minimal (support_phiS_subset G F s) (isCompact_phiK G F s hGc hFc).isClosed

section Main

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem phiK_translate_corr (hR : T.Reconstructed) (hTL : Reconstruction.TableLaws T)
    (P : Reconstruction.Phases T) (tg : Fin (m + 1 + (m + 1)) → T.Tag)
    (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ) {s : ℝ}
    (hs : 0 ≤ s) (hGg : tsupport G ⊆ R4C.Good m) {x : Points (m + 1 + (m + 1))}
    (hx : x ∈ phiK G F s) (c : ℝ) :
    T.correlation none tg (x + tv (cst _ c)) = T.correlation none tg x := by
  obtain ⟨τ, hτ, y, rfl⟩ := phiK_ordered G F hs hGg hx
  rw [eucPt_add_cst]
  exact corrNone_translate hR hTL P tg hτ c y

/-- **Step 8.** `∫ t_s S_none = (∫ h) ∫ φ_s S_none`. -/
theorem integral_tsFun_eq_phiS (hR : T.Reconstructed) (hTL : Reconstruction.TableLaws T)
    (P : Reconstruction.Phases T) (tg : Fin (m + 1 + (m + 1)) → T.Tag)
    (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ) (s : ℝ)
    (hh : Continuous h) (hhc : HasCompactSupport h) (hG : Continuous G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ R4C.Good m) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) (hs : 0 ≤ s) :
    ∫ x, tsFun h G F s x * T.correlation none tg x =
      (∫ c, h c) * ∫ x, phiS G F s x * T.correlation none tg x := by
  set Sx : Points (m + 1 + (m + 1)) → ℂ := T.correlation none tg with hSx
  set U : Set (Points (m + 1 + (m + 1))) :=
    SetLike.coe (WilsonFamily.separated (m + 1 + (m + 1))) with hUdef
  have hU : IsOpen U := (WilsonFamily.separated (m + 1 + (m + 1))).isOpen
  have hSc : ContinuousOn Sx U := (hR.smooth none tg).continuousOn
  set a : Points (m + 1 + (m + 1)) → ℝ := fun x => timesOf x (Fin.castAdd (m + 1) 0) with ha
  have hac : Continuous a :=
    (continuous_apply (Fin.castAdd (m + 1) (0 : Fin (m + 1)))).comp (continuous_timesOf (m + 1 + (m + 1)))
  have hphic := continuous_phiS G F s hG hF hFc
  have hKc := isCompact_phiK G F s hGc hFc
  have hsupp := tsupport_phiS_subset G F hs hGc hFc hGg
  have hKU : phiK G F s ⊆ U := fun x hx => by
    obtain ⟨τ, hτ, y, rfl⟩ := phiK_ordered G F hs hGg hx
    exact eucPt_mem_separated (fun i j h => by simpa using hτ.injective (by simpa using h)) y
  -- `w = φ_s · S`
  have hw : Continuous fun x => phiS G F s x * Sx x :=
    continuous_mul_of_tsupport hU hphic hSc (hsupp.trans hKU)
  have hwc : HasCompactSupport fun x => phiS G F s x * Sx x :=
    (hasCompactSupport_phiS G F s hGc hFc).mul_right
  -- first kernel
  set k1 : Points (m + 1 + (m + 1)) → ℝ → ℂ :=
    fun x c => h (a x) * phiS G F s (x - tv (cst _ c)) * Sx x with hk1
  have hk1i : Integrable (Function.uncurry k1) ((volume : Measure (Points _)).prod volume) := by
    set f1 : Points (m + 1 + (m + 1)) × ℝ → ℂ :=
      fun p => h (a p.1) * phiS G F s (p.1 - tv (cst _ p.2))
    have hf1 : Continuous f1 :=
      (hh.comp (hac.comp continuous_fst)).mul (hphic.comp (continuous_fst.sub
        ((continuous_tv _).comp (continuous_pi fun _ => continuous_snd))))
    set K1 : Set (Points (m + 1 + (m + 1)) × ℝ) :=
      (fun q : ℝ × Points (m + 1 + (m + 1)) =>
        (q.2 + tv (cst _ (q.1 - a q.2)), q.1 - a q.2)) '' (tsupport h ×ˢ phiK G F s)
    have hK1 : IsCompact K1 := (hhc.isCompact.prod hKc).image (by
      refine Continuous.prodMk ?_ ?_
      · exact continuous_snd.add ((continuous_tv _).comp (continuous_pi fun _ =>
          continuous_fst.sub (hac.comp continuous_snd)))
      · exact continuous_fst.sub (hac.comp continuous_snd))
    have hsub1 : Function.support f1 ⊆ K1 := by
      intro p hp
      simp only [Function.mem_support, f1, mul_ne_zero_iff] at hp
      refine ⟨(a p.1, p.1 - tv (cst _ p.2)), ⟨subset_tsupport _ hp.1,
        hsupp (subset_tsupport _ hp.2)⟩, ?_⟩
      have e : a (p.1 - tv (cst _ p.2)) = a p.1 - p.2 := by
        simp only [ha, timesOf_sub, Pi.sub_apply, cst]
      simp only [e, sub_sub_cancel, sub_add_cancel]
    have htf1 : tsupport f1 ⊆ K1 := closure_minimal hsub1 hK1.isClosed
    have hK1U : K1 ⊆ {p | p.1 ∈ U} := by
      rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      exact phiK_translate_mem G F hs hGg hq _
    have hcont : Continuous fun p : Points (m + 1 + (m + 1)) × ℝ => f1 p * Sx p.1 :=
      continuous_mul_of_tsupport (U := {p | p.1 ∈ U}) (hU.preimage continuous_fst) hf1
        (hSc.comp continuous_fst.continuousOn (fun p hp => hp)) (htf1.trans hK1U)
    have hcs : HasCompactSupport fun p : Points (m + 1 + (m + 1)) × ℝ => f1 p * Sx p.1 :=
      (HasCompactSupport.intro hK1 fun p hp => by
        by_contra hne; exact hp (hsub1 hne)).mul_right
    rw [← Measure.volume_eq_prod]
    exact hcont.integrable_of_hasCompactSupport hcs
  -- second kernel
  set k2 : Points (m + 1 + (m + 1)) → ℝ → ℂ :=
    fun x c => h (a x + c) * (phiS G F s x * Sx x) with hk2
  have hk2i : Integrable (Function.uncurry k2) ((volume : Measure (Points _)).prod volume) := by
    have hcont : Continuous fun p : Points (m + 1 + (m + 1)) × ℝ =>
        h (a p.1 + p.2) * (phiS G F s p.1 * Sx p.1) :=
      (hh.comp ((hac.comp continuous_fst).add continuous_snd)).mul (hw.comp continuous_fst)
    set K2 : Set (Points (m + 1 + (m + 1)) × ℝ) :=
      (fun q : ℝ × Points (m + 1 + (m + 1)) => (q.2, q.1 - a q.2)) ''
        (tsupport h ×ˢ tsupport fun x => phiS G F s x * Sx x)
    have hK2 : IsCompact K2 := (hhc.isCompact.prod hwc.isCompact).image (by
      exact continuous_snd.prodMk (continuous_fst.sub (hac.comp continuous_snd)))
    have hcs : HasCompactSupport fun p : Points (m + 1 + (m + 1)) × ℝ =>
        h (a p.1 + p.2) * (phiS G F s p.1 * Sx p.1) := by
      refine HasCompactSupport.intro hK2 fun p hp => ?_
      by_contra hne0
      have hne := mul_ne_zero_iff.mp hne0
      apply hp
      refine ⟨(a p.1 + p.2, p.1), ⟨subset_tsupport _ hne.1, subset_tsupport _ hne.2⟩, ?_⟩
      simp
    rw [← Measure.volume_eq_prod]
    exact hcont.integrable_of_hasCompactSupport hcs
  -- per `c`: translation of `x` and invariance
  have hper : ∀ c : ℝ, ∫ x, k1 x c = ∫ x, k2 x c := by
    intro c
    rw [← integral_add_right_eq_self (fun x => k1 x c) (tv (cst _ c))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hk1, hk2, add_sub_cancel_right]
    have e : a (x + tv (cst _ c)) = a x + c := by simp only [ha, timesOf_add, Pi.add_apply, cst]
    rw [e]
    by_cases hx : phiS G F s x = 0
    · simp [hx]
    · rw [hSx, phiK_translate_corr hR hTL P tg G F hs hGg (support_phiS_subset G F s hx) c]
      ring
  calc ∫ x, tsFun h G F s x * Sx x = ∫ x, ∫ c, k1 x c := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hk1, tsFun_eq_int, ← integral_const_mul, ← integral_mul_const, ha]
    _ = ∫ c, ∫ x, k1 x c := integral_integral_swap hk1i
    _ = ∫ c, ∫ x, k2 x c := by simp_rw [hper]
    _ = ∫ x, ∫ c, k2 x c := (integral_integral_swap hk2i).symm
    _ = ∫ x, (∫ c, h c) * (phiS G F s x * Sx x) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hk2]
        rw [integral_mul_const, integral_add_left_eq_self (fun c => h c) (a x)]
    _ = (∫ c, h c) * ∫ x, phiS G F s x * Sx x := integral_const_mul _ _

end Main

end HB092

-- ===== HB-092: auditoria de axiomas =====

-- ===== HB093 (rebase sobre hb092) =====

/-! # HB-093: uniform lattice rate from E8 (C) and the generalized vacuum + thermal feed

1. `kernel_rate_nat`, `uniform_rate_of_seed`: under the seed, E8's `KernelPackage` gives on
   `Ω⊥` the contraction `‖K^{a·D_N} v‖ ≤ e^{−gapTarget ℓ · a} ‖v‖`, uniformly in `N`
   (`mesh N · D_N = 1`). The uniform gap is a theorem under the seed, not a hypothesis.
2. `vacThermalGen_imp_splitNatR`: the feed into `LatOSSplitNatR` with an arbitrary vacuum
   coefficient `b k N` that converges in the double limit (no longer necessarily the smear of
   the same test at separation 1). This is the form that a Cauchy–Schwarz bound of a
   non-diagonal (sesquilinear) vacuum row produces.
3. `vacRow_sesq_le`: abstract vacuum row of a sesquilinear periodic form, `aᵢⱼ` complex
   (not `≥ 0`): `|Σⱼ (λⱼˢ − λⱼᵗ) cⱼ| ≤ r^{s−s₀} (Σ λⱼ^{s₀}|αⱼ|² + Σ λⱼ^{s₀}|βⱼ|²)/2`. -/

set_option autoImplicit false

noncomputable section

namespace HB093

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V R4F
  R4G R4D R4Final R4Min R4Min.HB088 YangMills.Wilson HB08 MassGapBridge.TransferKernel

/-! ## 1. Uniform rate from E8 (part C) -/

section Rate

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

theorem mesh_mul_den (N : ℕ) : C.mesh N * ((C.denominator N).val : ℝ) = 1 := by
  have hD : ((C.denominator N).val : ℝ) ≠ 0 := by exact_mod_cast (C.denominator N).ne_zero
  simp only [WilsonFamily.mesh]
  field_simp

/-- `r_N^{a·D_N} = e^{−gapTarget ℓ · a}`: the per-site rate in physical units. -/
theorem pow_rate_nat (ℓ : ℝ) (N a : ℕ) :
    Real.exp (-(C.mesh N * gapTarget ℓ)) ^ (a * (C.denominator N).val) =
      Real.exp (-(gapTarget ℓ * a)) := by
  rw [← Real.exp_nat_mul]
  congr 1
  have h := mesh_mul_den (C := C) N
  push_cast
  calc ((a : ℝ) * ((C.denominator N).val : ℝ)) * -(C.mesh N * gapTarget ℓ)
      = -(gapTarget ℓ * a * (C.mesh N * ((C.denominator N).val : ℝ))) := by ring
    _ = -(gapTarget ℓ * a) := by rw [h, mul_one]

/-- Iterating the `KernelPackage` contraction on the invariant `Ω⊥`. -/
theorem kernel_pow_contract {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : E →L[ℂ] E) (Ω : E) {r : ℝ}
    (hinv : ∀ v, inner ℂ Ω v = 0 → inner ℂ Ω (K v) = 0)
    (hc : ∀ v, inner ℂ Ω v = 0 → ‖K v‖ ≤ r * ‖v‖) (hr : 0 ≤ r) :
    ∀ (n : ℕ) (v : E), inner ℂ Ω v = 0 →
      inner ℂ Ω ((K ^ n) v) = 0 ∧ ‖(K ^ n) v‖ ≤ r ^ n * ‖v‖ := by
  intro n
  induction n with
  | zero => intro v hv; simp [hv]
  | succ n ih =>
    intro v hv
    obtain ⟨h1, h2⟩ := ih v hv
    rw [pow_succ']; change inner ℂ Ω (K ((K ^ n) v)) = 0 ∧ ‖K ((K ^ n) v)‖ ≤ _
    refine ⟨hinv _ h1, (hc _ h1).trans ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hr

/-- **C, per lattice.** `KernelPackage` ⇒ on `Ω⊥`, `‖K^{a·D_N} v‖ ≤ e^{−gapTarget ℓ · a} ‖v‖`. -/
theorem kernel_rate_nat (hT : WilsonTrajectory B C) {ℓ : ℝ} {N p : ℕ}
    (hK : KernelPackage hT ℓ N p) :
    ∃ Ω : SliceSpace g (SeedPublic.side C N p), ‖Ω‖ = 1 ∧ kernelAt hT N p Ω = Ω ∧
      ∀ v, inner ℂ Ω v = 0 → ∀ a : ℕ,
        ‖(kernelAt hT N p ^ (a * (C.denominator N).val)) v‖ ≤
          Real.exp (-(gapTarget ℓ * a)) * ‖v‖ := by
  obtain ⟨-, -, -, ι, b, μ, j0, -, -, -, hn, hfix, -, hinv, hc, -⟩ := hK
  refine ⟨b j0, hn, hfix, fun v hv a => ?_⟩
  have := (kernel_pow_contract (kernelAt hT N p) (b j0) hinv hc (Real.exp_pos _).le
    (a * (C.denominator N).val) v hv).2
  rwa [pow_rate_nat] at this

/-- **C, along the family.** Under the seed, in the contract's quantifier order, the rate in
physical units is uniform in `N`: it is E8, not a new hypothesis of the bridge. -/
theorem uniform_rate_of_seed (hT : WilsonTrajectory B C) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : RectangularSeedAt C ℓ) :
    ∀ᶠ p in atTop, 2 * ℓ ≤ (C.period p).val → ∀ᶠ N in atTop,
      ∃ Ω : SliceSpace g (SeedPublic.side C N p), ‖Ω‖ = 1 ∧ kernelAt hT N p Ω = Ω ∧
        ∀ v, inner ℂ Ω v = 0 → ∀ a : ℕ,
          ‖(kernelAt hT N p ^ (a * (C.denominator N).val)) v‖ ≤
            Real.exp (-(gapTarget ℓ * a)) * ‖v‖ :=
  (transferKernel_of_seed hT hℓ h).mono fun _ hp hper =>
    (hp hper).mono fun _ hK => kernel_rate_nat hT hK

end Rate

/-! ## 2. Generalized vacuum + thermal feed -/

section Feed

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

/-- **Feed with a general vacuum coefficient.** If for every word the lattice difference is bounded
by `e^{−Δ(s−1)} ‖b k N‖ + Th k N` with `b` convergent in the double limit (any lattice quantity,
e.g. `√(P_L P_R)` of two reflection-positive smears) and `Th → 0`, then `LatOSSplitNatR`. -/
theorem vacThermalGen_imp_splitNatR (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1)
    (hvt : ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
      (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
      (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m),
        ∃ (b : ℕ → ℕ → ℂ) (row : ℕ → ℂ) (J : ℂ),
          (∀ᶠ k in atTop, Tendsto (b k) atTop (𝓝 (row k))) ∧ Tendsto row atTop (𝓝 J) ∧
          ∀ (s t : ℕ), 1 ≤ s → s ≤ t → ∃ Th : ℕ → ℕ → ℝ,
            (∀ᶠ k in atTop, ∀ᶠ N in atTop,
              ‖latDiffR L w hl hw h G hh hhc hG hGc hGg s t (Nat.cast_nonneg s)
                  (Nat.cast_nonneg t) N (volumes k)‖ ≤
                Real.exp (-(Δ * ((s : ℝ) - 1))) * ‖b k N‖ + Th k N) ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop, Th k N ≤ ε) :
    HB091.LatOSSplitNatR L Δ := by
  refine ⟨h, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  obtain ⟨b, row, J, hb1, hb2, hd⟩ := hvt w m hl hw G hG hGc hGg
  refine ⟨Real.exp Δ * (‖J‖ + 1), fun s t hs hst => ?_⟩
  obtain ⟨Th, hsplit, hth⟩ := hd s t hs hst
  exact HB091.absorb_vac_thermal hb1 hb2 hsplit hth

/-- The general feed, composed with the bridge. -/
theorem bridge_of_vacThermalGen (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    (hΔ : 0 < Δ) (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1)
    (hvt : ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
      (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
      (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m),
        ∃ (b : ℕ → ℕ → ℂ) (row : ℕ → ℂ) (J : ℂ),
          (∀ᶠ k in atTop, Tendsto (b k) atTop (𝓝 (row k))) ∧ Tendsto row atTop (𝓝 J) ∧
          ∀ (s t : ℕ), 1 ≤ s → s ≤ t → ∃ Th : ℕ → ℕ → ℝ,
            (∀ᶠ k in atTop, ∀ᶠ N in atTop,
              ‖latDiffR L w hl hw h G hh hhc hG hGc hGg s t (Nat.cast_nonneg s)
                  (Nat.cast_nonneg t) N (volumes k)‖ ≤
                Real.exp (-(Δ * ((s : ℝ) - 1))) * ‖b k N‖ + Th k N) ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop, Th k N ≤ ε) :
    HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ :=
  HB091.bridge_lat_splitNatR L hΔ (vacThermalGen_imp_splitNatR L h hh hhc hhpos h1 hvt)

end Feed

/-! ## 3. Vacuum row of a sesquilinear periodic form -/

section Sesq

variable {ι : Type*}

/-- **Vacuum row, non-diagonal coefficients.** For `0 ≤ λⱼ ≤ 1`, `λⱼ ≤ r` off `j0`, `λ_{j0} = 1`
and complex `cⱼ = conj αⱼ · βⱼ` (summable weights), the vacuum-row difference is controlled by
the two positive forms at `s₀`:
`‖Σⱼ (λⱼˢ − λⱼᵗ) cⱼ‖ ≤ r^{s−s₀} (Σ λⱼ^{s₀}‖αⱼ‖² + Σ λⱼ^{s₀}‖βⱼ‖²)/2`. -/
theorem vacRow_sesq_le {lam : ι → ℝ} (hl0 : ∀ j, 0 ≤ lam j) (hl1 : ∀ j, lam j ≤ 1) {j0 : ι}
    (htop : lam j0 = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ j, j ≠ j0 → lam j ≤ r)
    (α β : ι → ℂ) {s0 s t : ℕ} (h0 : s0 ≤ s) (hst : s ≤ t)
    (hα : Summable fun j => lam j ^ s0 * ‖α j‖ ^ 2)
    (hβ : Summable fun j => lam j ^ s0 * ‖β j‖ ^ 2) :
    (Summable fun j => ‖((lam j ^ s - lam j ^ t : ℝ) : ℂ) * ((starRingEnd ℂ) (α j) * β j)‖) ∧
    ‖∑' j, ((lam j ^ s - lam j ^ t : ℝ) : ℂ) * ((starRingEnd ℂ) (α j) * β j)‖ ≤
      r ^ (s - s0) * ((∑' j, lam j ^ s0 * ‖α j‖ ^ 2) + (∑' j, lam j ^ s0 * ‖β j‖ ^ 2)) / 2 := by
  classical
  set A := fun j => Real.sqrt (lam j ^ s0) * ‖α j‖
  set Bf := fun j => Real.sqrt (lam j ^ s0) * ‖β j‖
  have hA2 : ∀ j, A j ^ 2 = lam j ^ s0 * ‖α j‖ ^ 2 := fun j => by
    simp only [A, mul_pow, Real.sq_sqrt (pow_nonneg (hl0 j) _)]
  have hB2 : ∀ j, Bf j ^ 2 = lam j ^ s0 * ‖β j‖ ^ 2 := fun j => by
    simp only [Bf, mul_pow, Real.sq_sqrt (pow_nonneg (hl0 j) _)]
  have hA : Summable fun j => A j ^ 2 := by simp_rw [hA2]; exact hα
  have hB : Summable fun j => Bf j ^ 2 := by simp_rw [hB2]; exact hβ
  -- pointwise: |λˢ − λᵗ| ‖ᾱβ‖ ≤ r^{s−s₀} · (A j · B j)
  have hpt : ∀ j, ‖((lam j ^ s - lam j ^ t : ℝ) : ℂ) * ((starRingEnd ℂ) (α j) * β j)‖ ≤
      r ^ (s - s0) * (A j * Bf j) := by
    intro j
    have hAB : A j * Bf j = lam j ^ s0 * (‖α j‖ * ‖β j‖) := by
      simp only [A, Bf]
      have := Real.mul_self_sqrt (pow_nonneg (hl0 j) s0)
      calc Real.sqrt (lam j ^ s0) * ‖α j‖ * (Real.sqrt (lam j ^ s0) * ‖β j‖)
          = (Real.sqrt (lam j ^ s0) * Real.sqrt (lam j ^ s0)) * (‖α j‖ * ‖β j‖) := by ring
        _ = _ := by rw [this]
    rw [hAB, norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs]
    have hpow : lam j ^ t ≤ lam j ^ s := pow_le_pow_of_le_one (hl0 j) (hl1 j) hst
    have hab : 0 ≤ ‖α j‖ * ‖β j‖ := by positivity
    rw [abs_of_nonneg (sub_nonneg.2 hpow), ← mul_assoc (r ^ (s - s0))]
    refine mul_le_mul_of_nonneg_right ?_ hab
    by_cases hj : j = j0
    · subst hj; simp [htop]; positivity
    · have e : lam j ^ s = lam j ^ s0 * lam j ^ (s - s0) := by
        rw [← pow_add]; congr 1; omega
      have h1 : lam j ^ (s - s0) ≤ r ^ (s - s0) := pow_le_pow_left₀ (hl0 j) (hr j hj) _
      have h2 : 0 ≤ lam j ^ s0 := pow_nonneg (hl0 j) _
      have h3 : 0 ≤ lam j ^ t := pow_nonneg (hl0 j) _
      nlinarith
  -- Cauchy–Schwarz for the product A·B
  have hABs : Summable fun j => A j * Bf j := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) ((hA.add hB).div_const 2)
    nlinarith [sq_nonneg (A j - Bf j)]
  have hsum : Summable fun j =>
      ‖((lam j ^ s - lam j ^ t : ℝ) : ℂ) * ((starRingEnd ℂ) (α j) * β j)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hABs.mul_left _)
  refine ⟨hsum, ?_⟩
  have hAB2 : ∀ j, A j * Bf j ≤ (A j ^ 2 + Bf j ^ 2) / 2 := fun j => by
    nlinarith [sq_nonneg (A j - Bf j)]
  calc ‖∑' j, ((lam j ^ s - lam j ^ t : ℝ) : ℂ) * ((starRingEnd ℂ) (α j) * β j)‖
      ≤ ∑' j, ‖((lam j ^ s - lam j ^ t : ℝ) : ℂ) * ((starRingEnd ℂ) (α j) * β j)‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' j, r ^ (s - s0) * (A j * Bf j) := hsum.tsum_le_tsum hpt (hABs.mul_left _)
    _ = r ^ (s - s0) * ∑' j, A j * Bf j := tsum_mul_left
    _ ≤ r ^ (s - s0) * ∑' j, (A j ^ 2 + Bf j ^ 2) / 2 :=
        mul_le_mul_of_nonneg_left (hABs.tsum_le_tsum hAB2 ((hA.add hB).div_const 2))
          (pow_nonneg hr0 _)
    _ = _ := by
        rw [tsum_div_const, (hA.tsum_add hB)]
        simp_rw [hA2, hB2]
        ring

end Sesq

end HB093

-- ===== HB093Split =====

/-! # HB-093r: two-slab factorization of window observables

On the torus of time extent `r + (m₁ + (m₂ + 1) + 2)`, an observable `I_L · I_R` with `I_L`
reading only the links of the left sub-slab (times `r … r+m₁+1`) and `I_R` only those of the right
sub-slab (times `r+m₁+1 … r+m₁+m₂+2`) has slab observable `F_L ⊠ F_R`; hence
`Σᵢ ⟪bᵢ, T^{r+1} A_{F_L} A_{F_R} bᵢ⟫ = ∫ I_L I_R e^{-βS}`. -/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5

noncomputable section

namespace MassGapBridge.Slab

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}
local notation "SConfig" => YangMillsMassGap.R5.SConfigG G
local notation "TConfig" => YangMillsMassGap.R5.TConfigG G
local notation "transferOp" => YangMillsMassGap.R5.transferOpG G
local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

variable {m₁ m₂ : ℕ}

/-- Links of the left sub-slab. -/
def InSlabL (r m₁ m₂ : ℕ) (ℓ : Link (RTorus (r + (m₁ + (m₂ + 1) + 2)) S)) : Prop :=
  r ≤ ℓ.site.1.val ∧ ℓ.site.1.val ≤ r + m₁ + 1 ∧ (ℓ.dir = 0 → ℓ.site.1.val ≤ r + m₁)

/-- Links of the right sub-slab. -/
def InSlabR (r m₁ m₂ : ℕ) (ℓ : Link (RTorus (r + (m₁ + (m₂ + 1) + 2)) S)) : Prop :=
  r + m₁ + 1 ≤ ℓ.site.1.val ∧ (ℓ.dir = 0 → ℓ.site.1.val ≤ r + m₁ + (m₂ + 1))

def LocalL (r m₁ m₂ : ℕ) {E : Type*} (I : GaugeConfig G (RTorus (r + (m₁ + (m₂ + 1) + 2)) S) → E) :
    Prop :=
  ∀ U U', (∀ ℓ, InSlabL r m₁ m₂ ℓ → U ℓ = U' ℓ) → I U = I U'

def LocalR (r m₁ m₂ : ℕ) {E : Type*} (I : GaugeConfig G (RTorus (r + (m₁ + (m₂ + 1) + 2)) S) → E) :
    Prop :=
  ∀ U U', (∀ ℓ, InSlabR r m₁ m₂ ℓ → U ℓ = U' ℓ) → I U = I U'

omit [∀ k, NeZero (S k)] in
theorem fillConfig_L (r : ℕ) (x x' : SlabObs G S (m₁ + (m₂ + 1)))
    (h : splitL (m₂ := m₂) x = splitL x') (ℓ : Link (RTorus (r + (m₁ + (m₂ + 1) + 2)) S))
    (hℓ : InSlabL r m₁ m₂ ℓ) : fillConfig r (m₁ + (m₂ + 1)) x ℓ = fillConfig r (m₁ + (m₂ + 1)) x' ℓ := by
  obtain ⟨h1, h2, h3⟩ := hℓ
  have h1' := congrArg Prod.fst h
  have h2' := congrArg Prod.snd h
  unfold fillConfig
  rw [dif_pos h1, dif_pos h1]
  by_cases h0 : ℓ.dir = 0
  · rw [dif_pos h0, dif_pos h0, dif_pos (by have := h3 h0; omega), dif_pos (by have := h3 h0; omega)]
    have := congrFun h2' ⟨ℓ.site.1.val - r, by have := h3 h0; omega⟩
    exact congrFun this _
  · rw [dif_neg h0, dif_neg h0]
    have := congrFun h1' ⟨ℓ.site.1.val - r, by omega⟩
    exact congrFun this _

omit [∀ k, NeZero (S k)] in
theorem fillConfig_R (r : ℕ) (x x' : SlabObs G S (m₁ + (m₂ + 1)))
    (h : splitR (m₁ := m₁) x = splitR x') (ℓ : Link (RTorus (r + (m₁ + (m₂ + 1) + 2)) S))
    (hℓ : InSlabR r m₁ m₂ ℓ) : fillConfig r (m₁ + (m₂ + 1)) x ℓ = fillConfig r (m₁ + (m₂ + 1)) x' ℓ := by
  obtain ⟨h1, h3⟩ := hℓ
  have ht : ℓ.site.1.val < r + (m₁ + (m₂ + 1) + 2) := ZMod.val_lt _
  have h1' := congrArg Prod.fst h
  have h2' := congrArg Prod.snd h
  unfold fillConfig
  rw [dif_pos (by omega : r ≤ ℓ.site.1.val), dif_pos (by omega : r ≤ ℓ.site.1.val)]
  by_cases h0 : ℓ.dir = 0
  · rw [dif_pos h0, dif_pos h0, dif_pos (by have := h3 h0; omega), dif_pos (by have := h3 h0; omega)]
    have := congrFun (congrFun h2' ⟨ℓ.site.1.val - r - (m₁ + 1), by have := h3 h0; omega⟩) ℓ.site.2
    simp only [splitR] at this
    have e : (⟨ℓ.site.1.val - r - (m₁ + 1) + (m₁ + 1), by have := h3 h0; omega⟩ :
        Fin (m₁ + (m₂ + 1) + 1)) = ⟨ℓ.site.1.val - r, by have := h3 h0; omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [e] at this
    exact this
  · rw [dif_neg h0, dif_neg h0]
    have := congrFun (congrFun h1' ⟨ℓ.site.1.val - r - (m₁ + 1), by omega⟩) (ℓ.site.2, ℓ.dir.pred h0)
    simp only [splitR] at this
    have e : (⟨ℓ.site.1.val - r - (m₁ + 1) + (m₁ + 1), by omega⟩ :
        Fin (m₁ + (m₂ + 1) + 2)) = ⟨ℓ.site.1.val - r, by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [e] at this
    exact this

/-- A composite argument with prescribed left part. -/
def extL (y : SlabObs G S m₁) : SlabObs G S (m₁ + (m₂ + 1)) :=
  (fun t => if h : t.val < m₁ + 2 then y.1 ⟨t.val, h⟩ else y.1 0,
   fun t => if h : t.val < m₁ + 1 then y.2 ⟨t.val, h⟩ else y.2 0)

/-- A composite argument with prescribed right part. -/
def extR (y : SlabObs G S m₂) : SlabObs G S (m₁ + (m₂ + 1)) :=
  (fun t => if h : m₁ + 1 ≤ t.val then y.1 ⟨t.val - (m₁ + 1), by omega⟩ else y.1 0,
   fun t => if h : m₁ + 1 ≤ t.val then y.2 ⟨t.val - (m₁ + 1), by omega⟩ else y.2 0)

omit [∀ k, NeZero (S k)] in
theorem splitL_extL (y : SlabObs G S m₁) : splitL (m₂ := m₂) (extL y) = y := by
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
  · simp [splitL, extL]
  · simp only [splitL, extL]; rw [dif_pos t.isLt]

omit [∀ k, NeZero (S k)] in
theorem splitR_extR (y : SlabObs G S m₂) : splitR (m₁ := m₁) (extR y) = y := by
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
  · simp only [splitR, extR]; rw [dif_pos (by omega)]; congr 1; ext; simp
  · simp only [splitR, extR]; rw [dif_pos (by omega)]; congr 1; ext; simp

omit [∀ k, NeZero (S k)] in
theorem measurable_extL : Measurable (extL (G := G) (S := S) (m₁ := m₁) (m₂ := m₂)) := by
  refine Measurable.prodMk (measurable_pi_lambda _ fun t => ?_) (measurable_pi_lambda _ fun t => ?_)
  · by_cases h : t.val < m₁ + 2
    · simp only [extL, dif_pos h]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [extL, dif_neg h]; exact (measurable_pi_apply _).comp measurable_fst
  · by_cases h : t.val < m₁ + 1
    · simp only [extL, dif_pos h]; exact (measurable_pi_apply _).comp measurable_snd
    · simp only [extL, dif_neg h]; exact (measurable_pi_apply _).comp measurable_snd

omit [∀ k, NeZero (S k)] in
theorem measurable_extR : Measurable (extR (G := G) (S := S) (m₁ := m₁) (m₂ := m₂)) := by
  refine Measurable.prodMk (measurable_pi_lambda _ fun t => ?_) (measurable_pi_lambda _ fun t => ?_)
  · by_cases h : m₁ + 1 ≤ t.val
    · simp only [extR, dif_pos h]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [extR, dif_neg h]; exact (measurable_pi_apply _).comp measurable_fst
  · by_cases h : m₁ + 1 ≤ t.val
    · simp only [extR, dif_pos h]; exact (measurable_pi_apply _).comp measurable_snd
    · simp only [extR, dif_neg h]; exact (measurable_pi_apply _).comp measurable_snd

/-- Left slab observable of a left-local `I`. -/
def obsL (r : ℕ) (I : GaugeConfig G (RTorus (r + (m₁ + (m₂ + 1) + 2)) S) → ℂ) :
    SlabObs G S m₁ → ℂ :=
  fun y => slabObsOf r (m₁ + (m₂ + 1)) I (extL (m₂ := m₂) y)

/-- Right slab observable of a right-local `I`. -/
def obsR (r : ℕ) (I : GaugeConfig G (RTorus (r + (m₁ + (m₂ + 1) + 2)) S) → ℂ) :
    SlabObs G S m₂ → ℂ :=
  fun y => slabObsOf r (m₁ + (m₂ + 1)) I (extR (m₁ := m₁) y)

omit [∀ k, NeZero (S k)] in
theorem slabObsOf_mul {r : ℕ} {IL IR : GaugeConfig G (RTorus (r + (m₁ + (m₂ + 1) + 2)) S) → ℂ}
    (hL : LocalL r m₁ m₂ IL) (hR : LocalR r m₁ m₂ IR) :
    slabObsOf r (m₁ + (m₂ + 1)) (fun U => IL U * IR U) = prodObsC (obsL r IL) (obsR r IR) := by
  funext x
  show IL (fillConfig r _ x) * IR (fillConfig r _ x) =
    IL (fillConfig r _ (extL (splitL x))) * IR (fillConfig r _ (extR (splitR x)))
  rw [hL _ _ (fun ℓ hℓ => fillConfig_L r x _ (splitL_extL _).symm ℓ hℓ),
    hR _ _ (fun ℓ hℓ => fillConfig_R r x _ (splitR_extR _).symm ℓ hℓ)]

omit [∀ k, NeZero (S k)] in
theorem measurable_obsL {r : ℕ} {I : GaugeConfig G (RTorus (r + (m₁ + (m₂ + 1) + 2)) S) → ℂ}
    (hI : Measurable I) : Measurable (obsL (m₂ := m₂) r I) :=
  hI.comp ((measurable_fillConfig r _).comp measurable_extL)

omit [∀ k, NeZero (S k)] in
theorem measurable_obsR {r : ℕ} {I : GaugeConfig G (RTorus (r + (m₁ + (m₂ + 1) + 2)) S) → ℂ}
    (hI : Measurable I) : Measurable (obsR (m₁ := m₁) r I) :=
  hI.comp ((measurable_fillConfig r _).comp measurable_extR)

omit [∀ k, NeZero (S k)] in
theorem norm_obsL_le {r : ℕ} {I : GaugeConfig G (RTorus (r + (m₁ + (m₂ + 1) + 2)) S) → ℂ}
    {C : ℝ} (hC : ∀ U, ‖I U‖ ≤ C) (y : SlabObs G S m₁) : ‖obsL (m₂ := m₂) r I y‖ ≤ C := hC _

omit [∀ k, NeZero (S k)] in
theorem norm_obsR_le {r : ℕ} {I : GaugeConfig G (RTorus (r + (m₁ + (m₂ + 1) + 2)) S) → ℂ}
    {C : ℝ} (hC : ∀ U, ‖I U‖ ≤ C) (y : SlabObs G S m₂) : ‖obsR (m₁ := m₁) r I y‖ ≤ C := hC _

omit [∀ k, NeZero (S k)] in
theorem windowLocal_mul {r : ℕ} {IL IR : GaugeConfig G (RTorus (r + (m₁ + (m₂ + 1) + 2)) S) → ℂ}
    (hL : LocalL r m₁ m₂ IL) (hR : LocalR r m₁ m₂ IR) :
    WindowLocal r (m₁ + (m₂ + 1)) (fun U => IL U * IR U) := by
  intro U U' h
  have ht : ∀ ℓ : Link (RTorus (r + (m₁ + (m₂ + 1) + 2)) S),
      ℓ.site.1.val < r + (m₁ + (m₂ + 1) + 2) := fun ℓ => ZMod.val_lt _
  simp only
  rw [hL U U' fun ℓ hℓ => h ℓ ⟨hℓ.1, fun h0 => by have := hℓ.2.2 h0; omega⟩,
    hR U U' fun ℓ hℓ => h ℓ ⟨by have := hℓ.1; omega, fun h0 => by have := hℓ.2 h0; omega⟩]

/-- **Two-slab trace identity.** `Σᵢ ⟪bᵢ, T^{r+1} A_{F_L} A_{F_R} bᵢ⟫ = ∫ I_L I_R e^{-βS}`. -/
theorem hasSum_trace_window_split {β : ℝ} (hβ : 0 ≤ β) {r : ℕ}
    {IL IR : GaugeConfig G (RTorus (r + (m₁ + (m₂ + 1) + 2)) S) → ℂ}
    (hL : LocalL r m₁ m₂ IL) (hR : LocalR r m₁ m₂ IR) (hLm : Measurable IL) (hRm : Measurable IR)
    {CL CR : ℝ} (hCL : ∀ U, ‖IL U‖ ≤ CL) (hCR : ∀ U, ‖IR U‖ ≤ CR) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => inner ℂ (b i) (((transferOp hβ) ^ (r + 1))
        (slabOpC hβ (measurable_obsL (m₂ := m₂) hLm) (norm_obsL_le hCL)
          (slabOpC hβ (measurable_obsR (m₁ := m₁) hRm) (norm_obsR_le hCR) (b i)))))
      (((∫ U, (IL U * IR U).re * boltz β U
          ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m₁ + (m₂ + 1) + 2)) S)) : ℝ) : ℂ) +
        Complex.I * ((∫ U, (IL U * IR U).im * boltz β U
          ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m₁ + (m₂ + 1) + 2)) S)) : ℝ) : ℂ)) := by
  have hm : Measurable fun U => IL U * IR U := hLm.mul hRm
  have hC : ∀ U, ‖IL U * IR U‖ ≤ CL * CR := fun U => by
    rw [norm_mul]
    exact mul_le_mul (hCL U) (hCR U) (norm_nonneg _) ((norm_nonneg _).trans (hCL U))
  have h := hasSum_trace_windowC hβ (windowLocal_mul hL hR) hm hC b
  have key : slabOpC hβ (hm.comp (measurable_fillConfig r _)) (fun _ => hC _) =
      (slabOpC hβ (measurable_obsL (m₂ := m₂) hLm) (norm_obsL_le hCL)).comp
        (slabOpC hβ (measurable_obsR (m₁ := m₁) hRm) (norm_obsR_le hCR)) := by
    rw [slabOpC_comp]
    exact slabOpC_congr hβ (slabObsOf_mul hL hR) _ _ _ _
  rw [key] at h
  exact h

end MassGapBridge.Slab

namespace MassGapBridge.Public

open MassGapBridge.TransferKernel YangMillsMassGap.PublicBridge

variable (g : YangMills.GaugeGroup)

theorem time_succ_val {r m : ℕ} (s : YangMills.Site (lw r m)) :
    ((s + Pi.single YangMills.timeAxis (1 : ZMod (lw r m).val) : YangMills.Site (lw r m))
      YangMills.timeAxis) = s YangMills.timeAxis + 1 := by
  simp

/-- Public locality in the left sub-window ⇒ `LocalL`. -/
theorem localL_of_publicLocal {r m₁ m₂ : ℕ} (hr : 1 ≤ r)
    {sites : Finset (YangMills.Site (lw r (m₁ + (m₂ + 1))))}
    (hs : ∀ s ∈ sites, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1)
    {E : Type*} {I : YangMills.Configuration g (lw r (m₁ + (m₂ + 1))) → E}
    (hI : PublicLocal g (lw r (m₁ + (m₂ + 1))) sites I) :
    Slab.LocalL (G := toUGroup g) (S := ![(lw r (m₁ + (m₂ + 1))).val, (lw r (m₁ + (m₂ + 1))).val,
      (lw r (m₁ + (m₂ + 1))).val]) r m₁ m₂ (fun U => I (toPublic g (lw r (m₁ + (m₂ + 1))) U)) := by
  intro U U' h
  apply hI
  rintro ⟨s, i⟩ hs1 hs2
  apply (imageEquiv g).injective
  rw [toPublic_apply, toPublic_apply]
  apply h
  refine ⟨(hs s hs1).1, (hs s hs1).2, fun h0 => ?_⟩
  have h0' : axisPerm.symm i = 0 := h0
  have hi : i = YangMills.timeAxis := by
    clear h0 hs2 h
    revert h0'; fin_cases i <;> decide
  subst hi
  have hs2' : s + Pi.single YangMills.timeAxis (1 : ZMod (lw r (m₁ + (m₂ + 1))).val) ∈ sites := hs2
  have h2 := hs _ hs2'
  rw [time_succ_val] at h2
  have h1 := (hs s hs1).2
  show (s YangMills.timeAxis).val ≤ r + m₁
  by_contra hc
  have hlt : (s YangMills.timeAxis).val + 1 < (lw r (m₁ + (m₂ + 1))).val := by
    show _ < r + (m₁ + (m₂ + 1) + 2); omega
  have hone : (1 : ZMod (lw r (m₁ + (m₂ + 1))).val).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt (by show 1 < r + (m₁ + (m₂ + 1) + 2); omega)
  have hadd := ZMod.val_add_of_lt (a := s YangMills.timeAxis) (b := 1) (by rw [hone]; exact hlt)
  rw [hadd, hone] at h2
  omega

/-- Public locality in the right sub-window ⇒ `LocalR`. -/
theorem localR_of_publicLocal {r m₁ m₂ : ℕ}
    {sites : Finset (YangMills.Site (lw r (m₁ + (m₂ + 1))))}
    (hs : ∀ s ∈ sites, r + m₁ + 1 ≤ (s YangMills.timeAxis).val)
    {E : Type*} {I : YangMills.Configuration g (lw r (m₁ + (m₂ + 1))) → E}
    (hI : PublicLocal g (lw r (m₁ + (m₂ + 1))) sites I) :
    Slab.LocalR (G := toUGroup g) (S := ![(lw r (m₁ + (m₂ + 1))).val, (lw r (m₁ + (m₂ + 1))).val,
      (lw r (m₁ + (m₂ + 1))).val]) r m₁ m₂ (fun U => I (toPublic g (lw r (m₁ + (m₂ + 1))) U)) := by
  intro U U' h
  apply hI
  rintro ⟨s, i⟩ hs1 hs2
  apply (imageEquiv g).injective
  rw [toPublic_apply, toPublic_apply]
  apply h
  refine ⟨hs s hs1, fun h0 => ?_⟩
  have h0' : axisPerm.symm i = 0 := h0
  have hi : i = YangMills.timeAxis := by
    clear h0 hs2 h
    revert h0'; fin_cases i <;> decide
  subst hi
  have hs2' : s + Pi.single YangMills.timeAxis (1 : ZMod (lw r (m₁ + (m₂ + 1))).val) ∈ sites := hs2
  have h2 := hs _ hs2'
  rw [time_succ_val] at h2
  have h1 := hs s hs1
  show (s YangMills.timeAxis).val ≤ r + m₁ + (m₂ + 1)
  by_contra hc
  have hv : (s YangMills.timeAxis).val = (lw r (m₁ + (m₂ + 1))).val - 1 := by
    have := ZMod.val_lt (s YangMills.timeAxis)
    show _ = r + (m₁ + (m₂ + 1) + 2) - 1
    have : (s YangMills.timeAxis).val < r + (m₁ + (m₂ + 1) + 2) := this
    omega
  have := val_add_one_last (n := (lw r (m₁ + (m₂ + 1))).val)
    (by show 2 ≤ r + (m₁ + (m₂ + 1) + 2); omega) _ hv
  omega

/-- **Two-slab public trace identity.** For bounded measurable public observables `I_L`, `I_R`
local in sites with times in `[r, r+m₁+1]` and `[r+m₁+1, r+m+1]` respectively (`m = m₁+(m₂+1)`),
`Σᵢ ⟪bᵢ, T^{r+1} A_{F_L} A_{F_R} bᵢ⟫ = ∫ I_L I_R e^{-βE}` (real and imaginary parts). -/
theorem exists_slab_split_public (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    {r m₁ m₂ : ℕ} (hr : 1 ≤ r) {sL sR : Finset (YangMills.Site (lw r (m₁ + (m₂ + 1))))}
    (hsL : ∀ s ∈ sL, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1)
    (hsR : ∀ s ∈ sR, r + m₁ + 1 ≤ (s YangMills.timeAxis).val)
    {IL IR : YangMills.Configuration g (lw r (m₁ + (m₂ + 1))) → ℂ}
    (hIL : PublicLocal g _ sL IL) (hIR : PublicLocal g _ sR IR)
    (hLm : Measurable IL) (hRm : Measurable IR) {KL KR : ℝ}
    (hKL : ∀ V, ‖IL V‖ ≤ KL) (hKR : ∀ V, ‖IR V‖ ≤ KR) {ι : Type*}
    (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
      ![(lw r (m₁ + (m₂ + 1))).val, (lw r (m₁ + (m₂ + 1))).val, (lw r (m₁ + (m₂ + 1))).val])) :
    ∃ (FL : Slab.SlabObs (toUGroup g) ![(lw r (m₁ + (m₂ + 1))).val, (lw r (m₁ + (m₂ + 1))).val,
          (lw r (m₁ + (m₂ + 1))).val] m₁ → ℂ) (hFL : Measurable FL) (hFLK : ∀ y, ‖FL y‖ ≤ KL)
      (FR : Slab.SlabObs (toUGroup g) ![(lw r (m₁ + (m₂ + 1))).val, (lw r (m₁ + (m₂ + 1))).val,
          (lw r (m₁ + (m₂ + 1))).val] m₂ → ℂ) (hFR : Measurable FR) (hFRK : ∀ y, ‖FR y‖ ≤ KR),
      HasSum (fun i => inner ℂ (b i)
          (((YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![(lw r (m₁ + (m₂ + 1))).val,
              (lw r (m₁ + (m₂ + 1))).val, (lw r (m₁ + (m₂ + 1))).val]) hβ) ^ (r + 1))
            (Slab.slabOpC hβ hFL hFLK (Slab.slabOpC hβ hFR hFRK (b i)))))
        (((∫ V, (IL V * IR V).re * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site (lw r (m₁ + (m₂ + 1))) × YangMills.Axis => C.haar) : ℝ) : ℂ) +
          Complex.I * ((∫ V, (IL V * IR V).im * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site (lw r (m₁ + (m₂ + 1))) × YangMills.Axis => C.haar) : ℝ) : ℂ)) := by
  rw [integral_public_eq g _ C β (fun V => (IL V * IR V).re),
    integral_public_eq g _ C β (fun V => (IL V * IR V).im)]
  have hL' := localL_of_publicLocal g hr hsL hIL
  have hR' := localR_of_publicLocal g (m₂ := m₂) hsR hIR
  have hLm' := hLm.comp (toPublic g (lw r (m₁ + (m₂ + 1)))).measurable
  have hRm' := hRm.comp (toPublic g (lw r (m₁ + (m₂ + 1)))).measurable
  exact ⟨_, _, Slab.norm_obsL_le (fun U => hKL _), _, _, Slab.norm_obsR_le (fun U => hKR _),
    Slab.hasSum_trace_window_split hβ hL' hR' hLm' hRm' (fun U => hKL _) (fun U => hKR _) b⟩

/-- The same for any public side `l = r + (m₁ + (m₂ + 1)) + 2`. -/
theorem exists_slab_split_public_l (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    {r m₁ m₂ : ℕ} (hr : 1 ≤ r) {l : ℕ+} (hl : l = lw r (m₁ + (m₂ + 1)))
    {sL sR : Finset (YangMills.Site l)}
    (hsL : ∀ s ∈ sL, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1)
    (hsR : ∀ s ∈ sR, r + m₁ + 1 ≤ (s YangMills.timeAxis).val)
    {IL IR : YangMills.Configuration g l → ℂ}
    (hIL : PublicLocal g _ sL IL) (hIR : PublicLocal g _ sR IR)
    (hLm : Measurable IL) (hRm : Measurable IR) {KL KR : ℝ}
    (hKL : ∀ V, ‖IL V‖ ≤ KL) (hKR : ∀ V, ‖IR V‖ ≤ KR) {ι : Type*}
    (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g) ![l.val, l.val, l.val])) :
    ∃ (FL : Slab.SlabObs (toUGroup g) ![l.val, l.val, l.val] m₁ → ℂ) (hFL : Measurable FL)
      (hFLK : ∀ y, ‖FL y‖ ≤ KL)
      (FR : Slab.SlabObs (toUGroup g) ![l.val, l.val, l.val] m₂ → ℂ) (hFR : Measurable FR)
      (hFRK : ∀ y, ‖FR y‖ ≤ KR),
      HasSum (fun i => inner ℂ (b i)
          (((YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![l.val, l.val, l.val]) hβ) ^ (r + 1))
            (Slab.slabOpC hβ hFL hFLK (Slab.slabOpC hβ hFR hFRK (b i)))))
        (((∫ V, (IL V * IR V).re * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ) +
          Complex.I * ((∫ V, (IL V * IR V).im * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ)) := by
  subst hl
  exact exists_slab_split_public g C hβ hr hsL hsR hIL hIR hLm hRm hKL hKR b

/-- **`exists_slab_finiteMoment_split`.** On the public torus of side
`l = period p · denominator N = r + (m₁ + (m₂ + 1)) + 2` (`1 ≤ r`), let the left insertions have
stencils with times in `[r, r+m₁+1]` and the right ones with times `≥ r+m₁+1`. Then
`Zpub · finiteMoment N p (lL ++ lR) (xL ++ xR) = Σᵢ ⟪bᵢ, T^{r+1} A_{F_L} A_{F_R} bᵢ⟫` for two bounded
measurable slab observables `F_L` (length `m₁`) and `F_R` (length `m₂`), in any Hilbert basis. -/
theorem exists_slab_finiteMoment_split (C : YangMills.WilsonFamily g)
    (hreg : YangMills.WilsonRegularity C) {r m₁ m₂ : ℕ} (hr : 1 ≤ r) (N p : ℕ)
    (hβ : 0 ≤ C.beta N p) (hl : C.period p * C.denominator N = lw r (m₁ + (m₂ + 1)))
    {n₁ n₂ : ℕ} (lL : Fin n₁ → C.Token) (lR : Fin n₂ → C.Token)
    (xL : Fin n₁ → YangMills.Site (C.period p * C.denominator N))
    (xR : Fin n₂ → YangMills.Site (C.period p * C.denominator N))
    (SL : Fin n₁ → Finset (YangMills.Site (C.period p * C.denominator N)))
    (SR : Fin n₂ → Finset (YangMills.Site (C.period p * C.denominator N)))
    (hlocL : ∀ i, PublicLocal g _ (SL i) (C.insertion N p (lL i) (xL i)))
    (hlocR : ∀ i, PublicLocal g _ (SR i) (C.insertion N p (lR i) (xR i)))
    (hsL : ∀ i, ∀ s ∈ SL i, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1)
    (hsR : ∀ i, ∀ s ∈ SR i, r + m₁ + 1 ≤ (s YangMills.timeAxis).val)
    {ι : Type*} (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
      ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
        (C.period p * C.denominator N).val])) :
    ∃ (KL KR : ℝ)
      (FL : Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
        (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] m₁ → ℂ)
      (hFL : Measurable FL) (hFLK : ∀ y, ‖FL y‖ ≤ KL)
      (FR : Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
        (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] m₂ → ℂ)
      (hFR : Measurable FR) (hFRK : ∀ y, ‖FR y‖ ≤ KR),
      HasSum (fun i => inner ℂ (b i)
          (((YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![(C.period p * C.denominator N).val,
              (C.period p * C.denominator N).val, (C.period p * C.denominator N).val]) hβ) ^ (r + 1))
            (Slab.slabOpC hβ hFL hFLK (Slab.slabOpC hβ hFR hFRK (b i)))))
        ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
          C.finiteMoment N p (Fin.append lL lR) (Fin.append xL xR)) := by
  obtain ⟨KL, hKL⟩ := exists_bound_prod_insertion g C hreg N p lL xL
  obtain ⟨KR, hKR⟩ := exists_bound_prod_insertion g C hreg N p lR xR
  have hsL' : ∀ s ∈ Finset.univ.biUnion SL,
      r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1 := fun s hs' => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hs'
    exact hsL i s hi
  have hsR' : ∀ s ∈ Finset.univ.biUnion SR, r + m₁ + 1 ≤ (s YangMills.timeAxis).val :=
    fun s hs' => by
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hs'
      exact hsR i s hi
  obtain ⟨FL, hFL, hFLK, FR, hFR, hFRK, h⟩ := exists_slab_split_public_l g C hβ hr hl hsL' hsR'
    (publicLocal_prod g SL hlocL) (publicLocal_prod g SR hlocR)
    (measurable_prod_insertion g C hreg N p lL xL) (measurable_prod_insertion g C hreg N p lR xR)
    hKL hKR b
  refine ⟨KL, KR, FL, hFL, hFLK, FR, hFR, hFRK, ?_⟩
  have hprod : ∀ V, (∏ i, C.insertion N p (Fin.append lL lR i) (Fin.append xL xR i) V) =
      (∏ i, C.insertion N p (lL i) (xL i) V) * ∏ i, C.insertion N p (lR i) (xR i) V := fun V => by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  rw [Zpub_mul_finiteMoment_prod g C hreg N p hβ]
  simp_rw [hprod]
  exact h

end MassGapBridge.Public

-- ===== HB094Marg =====

set_option autoImplicit false

noncomputable section

namespace HB094

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C

/-- **`margF` of a tensor test factorizes over the points** (each time is marginalized
separately): no coupling between the left and right blocks. -/
theorem margF_tensorTest {m : ℕ} (f : Fin (m + 1 + (m + 1)) → TestFunction)
    (x : Points (m + 1 + (m + 1))) :
    margF (tensorTest f) x =
      ∏ i, ∫ t : ℝ, f i (x.ofLp i - EuclideanSpace.single timeAxis t) := by
  unfold margF tensorTest
  have e : ∀ r : Fin (m + 1 + (m + 1)) → ℝ, ∀ i,
      (x - tv r).ofLp i = x.ofLp i - EuclideanSpace.single timeAxis (r i) := fun r i => rfl
  simp_rw [e]
  rw [volume_pi]
  exact integral_fintype_prod_eq_prod (fun i t => f i (x.ofLp i - EuclideanSpace.single timeAxis t))

end HB094

-- ===== auditoria de axiomas =====

-- ===== HB094Split =====

/-! # HB-094r (A1): two-slab moment identity with the window reached by a common translation -/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5

noncomputable section

namespace MassGapBridge.Public

open MassGapBridge.TransferKernel
open YangMillsMassGap.PublicBridge

variable (g : YangMills.GaugeGroup)

theorem val_shift_eq {n r : ℕ} [NeZero n] (c a : ZMod n) (h : (c - a).val + r < n) :
    (c + ((r : ZMod n) - a)).val = (c - a).val + r := by
  have e : c + ((r : ZMod n) - a) = (c - a) + (r : ZMod n) := by ring
  have hr : (r : ZMod n).val = r := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [e, ZMod.val_add, hr, Nat.mod_eq_of_lt h]

/-- **Two-slab moment identity, window by translation.** There are stencils `st v` such that,
on the public lattice of side `l = r + (m₁ + (m₂ + 1)) + 2` (`1 ≤ r`), if for some `a` the
shifted stencil times of the left insertions lie in `[0, m₁+1]` and those of the right insertions
in `[m₁+1, m₁+(m₂+1)+1]`, then `Zpub · finiteMoment N p (lL ++ lR) (xL ++ xR) =
Σᵢ ⟪bᵢ, T^{r+1} A_{F_L} A_{F_R} bᵢ⟫`. -/
theorem exists_slab_finiteMoment_split_translate {B : YangMills.Maxwell.Reference g}
    {C : YangMills.WilsonFamily g} (D : YangMills.Wilson.WilsonData B C)
    (hreg : YangMills.WilsonRegularity C) :
    ∃ st : C.Token → Finset (YangMills.Axis → ℤ),
      (∀ (v : C.Token) (N p : ℕ) (x : YangMills.Site (C.period p * C.denominator N)),
        PublicLocal g _ ((st v).image fun z =>
          (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x)) ∧
      ∀ {r m₁ m₂ : ℕ} (_ : 1 ≤ r) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
        (_ : C.period p * C.denominator N = lw r (m₁ + (m₂ + 1))) {n₁ n₂ : ℕ}
        (lL : Fin n₁ → C.Token) (lR : Fin n₂ → C.Token)
        (xL : Fin n₁ → YangMills.Site (C.period p * C.denominator N))
        (xR : Fin n₂ → YangMills.Site (C.period p * C.denominator N))
        (a : ZMod (C.period p * C.denominator N).val)
        (_ : ∀ i, ∀ z ∈ st (lL i),
          (((z YangMills.timeAxis : ℤ) : ZMod (C.period p * C.denominator N).val) +
            xL i YangMills.timeAxis - a).val ≤ m₁ + 1)
        (_ : ∀ j, ∀ z ∈ st (lR j),
          m₁ + 1 ≤ (((z YangMills.timeAxis : ℤ) : ZMod (C.period p * C.denominator N).val) +
            xR j YangMills.timeAxis - a).val ∧
          (((z YangMills.timeAxis : ℤ) : ZMod (C.period p * C.denominator N).val) +
            xR j YangMills.timeAxis - a).val ≤ m₁ + (m₂ + 1) + 1)
        {ι : Type*} (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
          ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val])),
        ∃ (KL KR : ℝ)
          (FL : Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] m₁ → ℂ)
          (hFL : Measurable FL) (hFLK : ∀ y, ‖FL y‖ ≤ KL)
          (FR : Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] m₂ → ℂ)
          (hFR : Measurable FR) (hFRK : ∀ y, ‖FR y‖ ≤ KR),
          HasSum (fun i => inner ℂ (b i)
              (((YangMillsMassGap.R5.transferOpG (toUGroup g)
                (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
                  (C.period p * C.denominator N).val]) hβ) ^ (r + 1))
                (Slab.slabOpC hβ hFL hFLK (Slab.slabOpC hβ hFR hFRK (b i)))))
            ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
              C.finiteMoment N p (Fin.append lL lR) (Fin.append xL xR)) := by
  choose st hst using fun v => publicLocal_insertion g C hreg v
  refine ⟨st, fun v N p x => hst v N p x, ?_⟩
  intro r m₁ m₂ hr N p hβ hl n₁ n₂ lL lR xL xR a hfL hfR ι b
  have hLval : (C.period p * C.denominator N).val = r + (m₁ + (m₂ + 1) + 2) := congrArg PNat.val hl
  haveI : NeZero (C.period p * C.denominator N).val := ⟨by omega⟩
  set bv : YangMills.Site (C.period p * C.denominator N) :=
    Pi.single YangMills.timeAxis ((r : ZMod (C.period p * C.denominator N).val) - a) with hbv
  have hcoord : ∀ (z : YangMills.Axis → ℤ) (y : YangMills.Site (C.period p * C.denominator N)),
      ((fun j => (z j : ZMod (C.period p * C.denominator N).val)) + (y + bv)) YangMills.timeAxis =
        (((z YangMills.timeAxis : ℤ) : ZMod (C.period p * C.denominator N).val) +
          y YangMills.timeAxis) + ((r : ZMod (C.period p * C.denominator N).val) - a) := by
    intro z y
    simp only [Pi.add_apply, hbv, Pi.single_eq_same]
    ring
  have hsL : ∀ i, ∀ s ∈ (st (lL i)).image (fun z =>
      (fun j => (z j : ZMod (C.period p * C.denominator N).val)) + (xL i + bv)),
      r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1 := by
    intro i s hsi
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hsi
    rw [hcoord, val_shift_eq _ _ (by have := hfL i z hz; omega)]
    have := hfL i z hz
    omega
  have hsR : ∀ j, ∀ s ∈ (st (lR j)).image (fun z =>
      (fun k => (z k : ZMod (C.period p * C.denominator N).val)) + (xR j + bv)),
      r + m₁ + 1 ≤ (s YangMills.timeAxis).val := by
    intro j s hsj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hsj
    rw [hcoord, val_shift_eq _ _ (by have := hfR j z hz; omega)]
    have := (hfR j z hz).1
    omega
  obtain ⟨KL, KR, FL, hFL, hFLK, FR, hFR, hFRK, hsum⟩ :=
    exists_slab_finiteMoment_split g C hreg hr N p hβ hl lL lR (fun i => xL i + bv)
      (fun j => xR j + bv) _ _ (fun i => hst (lL i) N p (xL i + bv))
      (fun j => hst (lR j) N p (xR j + bv)) hsL hsR b
  refine ⟨KL, KR, FL, hFL, hFLK, FR, hFR, hFRK, ?_⟩
  have happ : (Fin.append (fun i => xL i + bv) (fun j => xR j + bv)) =
      fun k => Fin.append xL xR k + bv := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  rw [happ] at hsum
  have hmom : (Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
        C.finiteMoment N p (Fin.append lL lR) (Fin.append xL xR) =
      (Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
        C.finiteMoment N p (Fin.append lL lR) (fun k => Fin.append xL xR k + bv) := by
    rw [Zpub_mul_finiteMoment_prod g C hreg N p hβ _ (Fin.append xL xR),
      Zpub_mul_finiteMoment_prod g C hreg N p hβ _ (fun k => Fin.append xL xR k + bv),
      integral_prod_insertion_translate g D (C.beta N p) N p _ (Fin.append xL xR) bv Complex.re,
      integral_prod_insertion_translate g D (C.beta N p) N p _ (Fin.append xL xR) bv Complex.im]
  rw [hmom]
  exact hsum

end MassGapBridge.Public

-- ===== HB094Geom =====

/-! # HB-094r (A2): periodic geometry of the bridge test supports and the pointwise two-slab
identification of the lattice moments of `tsK`-supported configurations -/

set_option autoImplicit false

noncomputable section

namespace HB094

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C
open MassGapBridge.Public YangMillsMassGap.PublicBridge
open scoped ContDiff

/-! ## G1. Uniform bounds on the good region -/

theorem good_bounds {m : ℕ} {G : (Fin (m + 1) → ℝ) → ℂ} (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) :
    ∃ ε R : ℝ, 0 < ε ∧ ε ≤ R ∧ ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R := by
  rcases (tsupport G).eq_empty_or_nonempty with he | hne
  · exact ⟨1, 1, one_pos, le_rfl, by simp [he]⟩
  obtain ⟨σ0, hσ0, hmin⟩ := hGc.isCompact.exists_isMinOn hne (continuous_apply 0).continuousOn
  obtain ⟨R, hR⟩ := hGc.isCompact.isBounded.exists_norm_le
  have hε : 0 < σ0 0 := (hGg hσ0).2
  refine ⟨σ0 0, max R (σ0 0), hε, le_max_right _ _, fun σ hσ j => ⟨?_, ?_⟩⟩
  · exact (isMinOn_iff.mp hmin σ hσ).trans ((hGg hσ).1.monotone (Fin.zero_le j))
  · have h1 : |σ j| ≤ R := by
      have := (norm_le_pi_norm σ j).trans (hR σ hσ)
      rwa [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (h1.trans (le_max_left _ _))

/-! ## G2. Times of the points of `tsK` -/

theorem tsK_times {m : ℕ} {h : ℝ → ℂ} {G : (Fin (m + 1) → ℝ) → ℂ}
    {F : Points (m + 1 + (m + 1)) → ℂ} {s ε R : ℝ}
    (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R) {x : Points (m + 1 + (m + 1))}
    (hx : x ∈ tsK h G F s) :
    ∃ c : ℝ, (∀ i, c - R ≤ time (x.ofLp (Fin.castAdd (m + 1) i)) ∧
        time (x.ofLp (Fin.castAdd (m + 1) i)) ≤ c - ε) ∧
      ∀ j, c + s + ε ≤ time (x.ofLp (Fin.natAdd (m + 1) j)) ∧
        time (x.ofLp (Fin.natAdd (m + 1) j)) ≤ c + s + R := by
  obtain ⟨q, ⟨-, hL, hR, -⟩, rfl⟩ := hx
  refine ⟨q.1, fun i => ?_, fun j => ?_⟩
  · rw [time_eucPt]
    simp only [absT, Fin.append_left]
    have := hb _ hL (Fin.rev i)
    constructor <;> linarith [this.1, this.2]
  · rw [time_eucPt]
    simp only [absT, Fin.append_right]
    have := hb _ hR j
    constructor <;> linarith [this.1, this.2]

/-! ## G3. Integer windows -/

theorem left_win {D c ε R : ℝ} (hD : 0 < D) {k : ℕ} {z T : ℤ} (hz : |z| ≤ k)
    (h1 : c - R ≤ T / D) (h2 : T / D ≤ c - ε) :
    0 ≤ z + T - (⌊(c - R) * D⌋ - k) ∧
      ((z + T - (⌊(c - R) * D⌋ - k) : ℤ) : ℝ) < (R - ε) * D + 2 * k + 1 := by
  have hT1 : (c - R) * D ≤ T := by rwa [le_div_iff₀ hD] at h1
  have hT2 : (T : ℝ) ≤ (c - ε) * D := by rwa [div_le_iff₀ hD] at h2
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  have hf : ⌊(c - R) * D⌋ ≤ T := Int.floor_le_iff.mpr (by linarith)
  have hz1' : -(k : ℤ) ≤ z := by exact_mod_cast hz1
  refine ⟨by omega, ?_⟩
  have hfl := Int.lt_floor_add_one ((c - R) * D)
  have hz2' : (z : ℝ) ≤ k := by exact_mod_cast hz2
  push_cast
  linarith

theorem right_win {D c ε R s : ℝ} (hD : 0 < D) {k : ℕ} {z T : ℤ} (hz : |z| ≤ k)
    (h1 : c + s + ε ≤ T / D) (h2 : T / D ≤ c + s + R) :
    (R + s + ε) * D ≤ ((z + T - (⌊(c - R) * D⌋ - k) : ℤ) : ℝ) ∧
      ((z + T - (⌊(c - R) * D⌋ - k) : ℤ) : ℝ) ≤ (s + 2 * R) * D + 2 * k + 1 := by
  have hT1 : (c + s + ε) * D ≤ T := by rwa [le_div_iff₀ hD] at h1
  have hT2 : (T : ℝ) ≤ (c + s + R) * D := by rwa [div_le_iff₀ hD] at h2
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  have hz1' : -(k : ℝ) ≤ z := by exact_mod_cast hz1
  have hz2' : (z : ℝ) ≤ k := by exact_mod_cast hz2
  have hfl := Int.lt_floor_add_one ((c - R) * D)
  have hfl' := Int.floor_le ((c - R) * D)
  push_cast
  constructor <;> linarith

theorem val_bounds {n : ℕ} [NeZero n] (w : ℤ) (h0 : 0 ≤ w) (lo hi : ℕ) (hlo : (lo : ℝ) ≤ w)
    (hhi : (w : ℝ) ≤ hi) (hn : hi < n) :
    lo ≤ ((w : ZMod n)).val ∧ ((w : ZMod n)).val ≤ hi := by
  have hlo' : (lo : ℤ) ≤ w := by exact_mod_cast hlo
  have hhi' : w ≤ (hi : ℤ) := by exact_mod_cast hhi
  have e : (w : ZMod n) = ((w.toNat : ℕ) : ZMod n) := by
    conv_lhs => rw [← Int.toNat_of_nonneg h0]
    exact Int.cast_natCast _
  rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

theorem cast_shift {n : ℕ} (z : ℤ) (y : ZMod n) (A : ℤ) :
    ((z : ZMod n) + y - (A : ZMod n)) = (((z + y.valMinAbs - A : ℤ)) : ZMod n) := by
  push_cast
  rfl

theorem time_place {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ)
    (y : Site (C.period p * C.denominator N)) :
    time (C.place N p y) = ((y timeAxis).valMinAbs : ℝ) / (C.denominator N : ℝ) := by
  simp only [time, WilsonFamily.place, WilsonFamily.mesh]
  rw [inv_mul_eq_div]

/-! ## G4. Pointwise two-slab identification on `tsK` -/

section Main

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

/-- **Two slabs on the support of the bridge tests.** For lattice tokens `lab` (left block the
first `m+1`, right block the last `m+1`) there are `N0`, `L0` and slab lengths `M1 N` such that
for `N ≥ N0`, `period p ≥ L0`, `β ≥ 0`, every lattice configuration `x` whose physical point lies
in `tsK h G F s` (the support of every `t_s`) satisfies
`Zpub · finiteMoment N p lab x = Σᵢ ⟪bᵢ, T² A_{F_L} A_{F_R} bᵢ⟫`, with `F_L` of length `M1 N`
and `F_R` of length `l − 4 − M1 N`. -/
theorem twoSlab_of_tsK (D : YangMills.Wilson.WilsonData B C) (hreg : WilsonRegularity C)
    {m : ℕ} (lab : Fin (m + 1 + (m + 1)) → C.Token) (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ)
    (F : Points (m + 1 + (m + 1)) → ℂ) {s : ℝ} (hs : 0 ≤ s) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) :
    ∃ (N0 : ℕ) (L0 : ℝ) (M1 : ℕ → ℕ), ∀ N ≥ N0, ∀ p, L0 ≤ ((C.period p : ℕ) : ℝ) →
      ∀ (hβ : 0 ≤ C.beta N p) (x : Fin (m + 1 + (m + 1)) → Site (C.period p * C.denominator N)),
      (WithLp.toLp 2 fun i => C.place N p (x i) : Points _) ∈ tsK h G F s →
      ∀ {ι : Type} (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
          ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val])),
      ∃ (KL KR : ℝ)
        (FL : MassGapBridge.Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
          (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] (M1 N) → ℂ)
        (hFL : Measurable FL) (hFLK : ∀ y, ‖FL y‖ ≤ KL)
        (FR : MassGapBridge.Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
          (C.period p * C.denominator N).val, (C.period p * C.denominator N).val]
          ((C.period p * C.denominator N).val - 4 - M1 N) → ℂ)
        (hFR : Measurable FR) (hFRK : ∀ y, ‖FR y‖ ≤ KR),
        HasSum (fun i => inner ℂ (b i)
            (((YangMillsMassGap.R5.transferOpG (toUGroup g)
              (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
                (C.period p * C.denominator N).val]) hβ) ^ (1 + 1))
              (MassGapBridge.Slab.slabOpC hβ hFL hFLK
                (MassGapBridge.Slab.slabOpC hβ hFR hFRK (b i)))))
          ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
            C.finiteMoment N p lab x) := by
  obtain ⟨st, -, hsplit⟩ := exists_slab_finiteMoment_split_translate g D hreg
  set k : ℕ := Finset.univ.sup fun i => (st (lab i)).sup fun z => (z timeAxis).natAbs with hk
  have hkz : ∀ i, ∀ z ∈ st (lab i), |(z timeAxis : ℤ)| ≤ (k : ℤ) := by
    intro i z hz
    have h1 : (z timeAxis).natAbs ≤ (st (lab i)).sup fun z => (z timeAxis).natAbs :=
      Finset.le_sup (f := fun z => (z timeAxis).natAbs) hz
    have h2 : ((st (lab i)).sup fun z => (z timeAxis).natAbs) ≤ k :=
      Finset.le_sup (f := fun i => (st (lab i)).sup fun z => (z timeAxis).natAbs)
        (Finset.mem_univ i)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans h2
  obtain ⟨ε, R, hε, hεR, hb⟩ := good_bounds hGc hGg
  refine ⟨⌈max ((k + 1) / ε) (2 * k + 5)⌉₊, s + 2 * R + 1,
    fun N => 2 * k + ⌈(R - ε) * ((C.denominator N : ℕ) : ℝ)⌉₊, ?_⟩
  intro N hN p hP hβ x hx ι b
  set Dn : ℝ := ((C.denominator N : ℕ) : ℝ) with hDn
  have hDN : (N : ℝ) ≤ Dn := by
    rw [hDn]
    exact_mod_cast C.denominatorStrict.id_le N
  have hNge : max ((k + 1) / ε) (2 * k + 5) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hD0 : 0 < Dn := by rw [hDn]; exact_mod_cast (C.denominator N).pos
  have hD1 : (k + 1 : ℝ) ≤ ε * Dn := by
    have := (le_max_left _ _).trans (hNge.trans hDN)
    rw [div_le_iff₀ hε] at this
    linarith only [this]
  have hD2 : (2 * k + 5 : ℝ) ≤ Dn := (le_max_right _ _).trans (hNge.trans hDN)
  obtain ⟨c, hcL, hcR⟩ := tsK_times hb hx
  have hlv : (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) = ((C.period p : ℕ) : ℝ) * Dn := by
    rw [hDn, PNat.mul_coe]; push_cast; ring
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = 2 * k + ⌈(R - ε) * Dn⌉₊ := ⟨_, rfl⟩
  have hRε : 0 ≤ R - ε := sub_nonneg.mpr hεR
  have hRe : 0 ≤ (R - ε) * Dn := mul_nonneg hRε hD0.le
  have hceil : (⌈(R - ε) * Dn⌉₊ : ℝ) < (R - ε) * Dn + 1 := Nat.ceil_lt_add_one hRe
  have hPD : (s + 2 * R + 1) * Dn ≤ ((C.period p : ℕ) : ℝ) * Dn :=
    mul_le_mul_of_nonneg_right hP hD0.le
  have hsD : 0 ≤ s * Dn := mul_nonneg hs hD0.le
  have hRD : 0 ≤ (R + ε) * Dn := mul_nonneg (add_nonneg (hε.le.trans hεR) hε.le) hD0.le
  have hm₁l : m₁ + 4 ≤ ((C.period p * C.denominator N : ℕ+) : ℕ) := by
    have : (m₁ : ℝ) + 4 ≤ (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
      rw [hlv, hm₁]
      push_cast
      linarith only [hceil, hPD, hD2, hsD, hRD]
    exact_mod_cast this
  obtain ⟨m₂, hm₂⟩ : ∃ m₂, m₂ = ((C.period p * C.denominator N : ℕ+) : ℕ) - 4 - m₁ := ⟨_, rfl⟩
  have hlw : C.period p * C.denominator N = lw 1 (m₁ + (m₂ + 1)) := by
    apply PNat.eq
    have e : ((lw 1 (m₁ + (m₂ + 1)) : ℕ+) : ℕ) = 1 + (m₁ + (m₂ + 1) + 2) := rfl
    rw [e]
    omega
  haveI : NeZero ((C.period p * C.denominator N : ℕ+) : ℕ) := ⟨(C.period p * C.denominator N).ne_zero⟩
  have hLc : ∀ i, ∀ z ∈ st (lab (Fin.castAdd (m + 1) i)),
      (((z timeAxis : ℤ) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ)) +
        x (Fin.castAdd (m + 1) i) timeAxis -
          (((⌊(c - R) * Dn⌋ - k : ℤ)) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ))).val ≤
        m₁ + 1 := by
    intro i z hz
    rw [cast_shift]
    have ht := hcL i
    simp only [WithLp.ofLp_toLp, time_place] at ht
    obtain ⟨w0, wlt⟩ := left_win hD0 (hkz _ z hz) ht.1 ht.2
    refine (val_bounds _ w0 0 (m₁ + 1) (by exact_mod_cast w0) ?_ (by omega)).2
    rw [hm₁]
    push_cast at wlt ⊢
    linarith only [wlt, Nat.le_ceil ((R - ε) * Dn)]
  have hRc : ∀ j, ∀ z ∈ st (lab (Fin.natAdd (m + 1) j)),
      m₁ + 1 ≤ (((z timeAxis : ℤ) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ)) +
        x (Fin.natAdd (m + 1) j) timeAxis -
          (((⌊(c - R) * Dn⌋ - k : ℤ)) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ))).val ∧
      (((z timeAxis : ℤ) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ)) +
        x (Fin.natAdd (m + 1) j) timeAxis -
          (((⌊(c - R) * Dn⌋ - k : ℤ)) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ))).val ≤
        m₁ + (m₂ + 1) + 1 := by
    intro j z hz
    rw [cast_shift]
    have ht := hcR j
    simp only [WithLp.ofLp_toLp, time_place] at ht
    obtain ⟨w1, w2⟩ := right_win hD0 (hkz _ z hz) ht.1 ht.2
    have hw0 : (0 : ℝ) ≤ ((z timeAxis + (x (Fin.natAdd (m + 1) j) timeAxis).valMinAbs -
        (⌊(c - R) * Dn⌋ - k) : ℤ) : ℝ) := le_trans (by linarith only [hRD, hsD]) w1
    have hnat : m₁ + (m₂ + 1) + 1 + 2 = ((C.period p * C.denominator N : ℕ+) : ℕ) := by omega
    have hnatR : ((m₁ + (m₂ + 1) + 1 : ℕ) : ℝ) + 2 =
        (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hnat
    refine val_bounds _ (by exact_mod_cast hw0) (m₁ + 1) (m₁ + (m₂ + 1) + 1) ?_ ?_ (by omega)
    · refine le_trans ?_ w1
      rw [hm₁]
      push_cast
      linarith only [hceil, hD1, hsD]
    · refine w2.trans ?_
      have : (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) - 2 ≥ (s + 2 * R) * Dn + 2 * k + 1 := by
        rw [hlv]; linarith only [hPD, hD2]
      linarith only [this, hnatR]
  have key := hsplit (r := 1) (m₁ := m₁) (m₂ := m₂) le_rfl N p hβ hlw
    (fun i => lab (Fin.castAdd (m + 1) i)) (fun j => lab (Fin.natAdd (m + 1) j))
    (fun i => x (Fin.castAdd (m + 1) i)) (fun j => x (Fin.natAdd (m + 1) j))
    (((⌊(c - R) * Dn⌋ - k : ℤ)) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ)) hLc hRc b
  simp only [Fin.append_castAdd_natAdd] at key
  subst hm₂
  subst hm₁
  exact key

end Main

/-! ## G5. `β ≥ 0` eventually, and the smear -/

section Smear

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

/-- From `WilsonRegularity.running`: eventually in the mesh, `β ≥ 0` in every volume. -/
theorem beta_nonneg_eventually (hreg : WilsonRegularity C) :
    ∀ᶠ N : ℕ in atTop, ∀ p, 0 ≤ C.beta N p := by
  obtain ⟨slope, hpos, hrun⟩ := hreg.running
  filter_upwards [hrun (slope / 2) (half_pos hpos), eventually_ge_atTop 2] with N hN hN2 p
  have hD : (2 : ℝ) ≤ ((C.denominator N : ℕ) : ℝ) := by
    have := C.denominatorStrict.id_le N
    exact_mod_cast hN2.trans this
  have hlog : 0 < Real.log (C.mesh N)⁻¹ := by
    rw [WilsonFamily.mesh, inv_inv]
    exact Real.log_pos (by linarith)
  have h1 := hN p
  rw [abs_lt] at h1
  have h2 : 0 < C.beta N p / Real.log (C.mesh N)⁻¹ := by linarith [h1.1]
  exact ((div_pos_iff_of_pos_right hlog).mp h2).le

/-- **The bridge smear as a sum of lattice moments** (definition of `smear`). -/
theorem Zpub_mul_smear {n : ℕ} (N p : ℕ) (lab : Fin n → C.Token) (t : SeparatedTest n) :
    (Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) * C.smear N p lab t =
      (C.mesh N : ℂ) ^ (4 * n) * ∑ x : Fin n → Site (C.period p * C.denominator N),
        t (WithLp.toLp 2 fun i => C.place N p (x i)) *
          ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) * C.finiteMoment N p lab x) := by
  unfold WilsonFamily.smear
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **Prioridade A (pontual).** For the bridge test `t_s` (any `h`, `G`, `F`) and any lattice
tokens: eventually in `N`, for `period p ≥ L0`, every nonzero term of
`Zpub · smear = mesh^{4n} Σₓ t_s(x) · Zpub · finiteMoment(x)` has the two-slab trace form
`Σᵢ ⟪bᵢ, T² A_{F_L} A_{F_R} bᵢ⟫`. -/
theorem smear_twoSlab (D : YangMills.Wilson.WilsonData B C) (hreg : WilsonRegularity C)
    {m : ℕ} (lab : Fin (m + 1 + (m + 1)) → C.Token) (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ)
    (F : Points (m + 1 + (m + 1)) → ℂ) (s : ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hhc : HasCompactSupport h) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    (hs : 0 ≤ s) :
    ∃ (N0 : ℕ) (L0 : ℝ) (M1 : ℕ → ℕ), ∀ N ≥ N0, ∀ p, L0 ≤ ((C.period p : ℕ) : ℝ) →
      ∃ hβ : 0 ≤ C.beta N p,
      ∀ x : Fin (m + 1 + (m + 1)) → Site (C.period p * C.denominator N),
      tsTest h G F s hh hhc hG hGc hGg hF hFc hs (WithLp.toLp 2 fun i => C.place N p (x i)) ≠ 0 →
      ∀ {ι : Type} (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
          ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val])),
      ∃ (KL KR : ℝ)
        (FL : MassGapBridge.Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
          (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] (M1 N) → ℂ)
        (hFL : Measurable FL) (hFLK : ∀ y, ‖FL y‖ ≤ KL)
        (FR : MassGapBridge.Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
          (C.period p * C.denominator N).val, (C.period p * C.denominator N).val]
          ((C.period p * C.denominator N).val - 4 - M1 N) → ℂ)
        (hFR : Measurable FR) (hFRK : ∀ y, ‖FR y‖ ≤ KR),
        HasSum (fun i => inner ℂ (b i)
            (((YangMillsMassGap.R5.transferOpG (toUGroup g)
              (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
                (C.period p * C.denominator N).val]) hβ) ^ (1 + 1))
              (MassGapBridge.Slab.slabOpC hβ hFL hFLK
                (MassGapBridge.Slab.slabOpC hβ hFR hFRK (b i)))))
          ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
            C.finiteMoment N p lab x) := by
  obtain ⟨N0, L0, M1, hmain⟩ := twoSlab_of_tsK D hreg lab h G F hs hGc hGg
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (beta_nonneg_eventually hreg)
  refine ⟨max N0 N1, L0, M1, fun N hN p hP => ⟨hN1 N (le_of_max_le_right hN) p, ?_⟩⟩
  intro x hx ι b
  exact hmain N (le_of_max_le_left hN) p hP _ x (support_tsFun_subset h G F s hx) b

end Smear

end HB094

-- ===== auditoria de axiomas =====
