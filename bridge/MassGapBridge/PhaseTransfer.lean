import MassGapBridge.MixedRate

/-!
# Phase 2.6, Mission B: transfer of an integrated heat rate to every phase

Setting: a compact space of phases `X` with a finite measure `μ` of full support
(`IsOpenPosMeasure`), and for every phase `i` a Wightman theory `θ i` (W0) with a vector
`ψ i`. Write `q i s = ⟨ψ i, e^{-sH_i} ψ i⟩ = heat (θ i) (ψ i) s`.

This file proves, with no hypothesis on any concrete theory:

* `le_of_ae_le_of_continuous`: a continuous inequality that holds `μ`-a.e. holds
  everywhere (full support);
* `measure_null_of_markov_rate`: Markov bound through the outer measure: no
  measurability of the exceptional set is needed;
* `heat_add_le_of_low_null`: no spectral mass below `Δ` gives
  `q(s + t) ≤ e^{-Δ t} q(s)`;
* `ae_low_null_of_integrated_rate`: an integrated rate `∫ q i s dμ ≤ A e^{-Δ' s}` (for every
  `Δ' < Δ`, along some sequence `s → ∞`) kills the spectral mass below every `Δ'' < Δ`
  for `μ`-a.e. phase;
* **`heat_le_all_phases`**: if moreover `i ↦ q i s` is continuous for each `s > 0`, then
  **every** phase satisfies `q i s ≤ ‖ψ i‖² e^{-Δ s}` (no atom, no uniqueness of phase);
* `variance_eq_zero_of_rate`: if the unselected truncated value is
  `∫ q + Var` with both terms `≥ 0` and `Var` independent of `s`, a decaying bound forces
  `Var = 0` and passes the bound to `∫ q`;
* `hasGapsAt_selected_of_phase_rate`: composition with the selected-phase gap criterion of
  `MixedRate`.

The two inputs (`hcont`: continuity in the phase; `hdecay`: integrated rate) are **explicit
hypotheses** here. For the Euclidean OS vectors, both need a bound on the phase correlations
that is uniform in the phase (dominated convergence and Fubini across phases); the public
API provides continuity in the phase only pointwise (`Reconstructed.characterContinuity`,
`Phases.characterContinuity`). See `PHASE2_6_REPORT.md` §3. Nothing here proves a gap.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Tube

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap

/-! ## 1. Full support: from almost every phase to every phase -/

section FullSupport

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- A continuous inequality that holds almost everywhere for a measure of full support holds
everywhere. -/
theorem le_of_ae_le_of_continuous [μ.IsOpenPosMeasure] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hae : ∀ᵐ i ∂μ, f i ≤ g i) (i : X) : f i ≤ g i := by
  have hO : IsOpen {j | g j < f j} := isOpen_lt hg hf
  have h0 : μ {j | g j < f j} = 0 := by
    rw [ae_iff] at hae
    simpa [not_le] using hae
  have hemp : {j | g j < f j} = ∅ := (hO.measure_eq_zero_iff μ).1 h0
  by_contra hlt
  have : i ∈ {j | g j < f j} := not_le.1 hlt
  rw [hemp] at this
  exact this

/-- **Markov through the outer measure.** If on an arbitrary set `E` a nonnegative
integrable `g s` is at least `c s > 0`, and `c s · μ(E)` cannot stay positive along a
sequence where `∫ g s / c s → 0`, then `μ E = 0`. Stated with an explicit bound. -/
theorem measure_null_of_markov_rate [IsFiniteMeasure μ] (E : Set X) (g : ℝ → X → ℝ)
    (c b : ℝ → ℝ)
    (hfreq : ∃ᶠ s in atTop, 0 < c s ∧ (∀ i, 0 ≤ g s i) ∧ Integrable (g s) μ ∧
      (∀ i ∈ E, c s ≤ g s i) ∧ (∫ i, g s i ∂μ) ≤ c s * b s)
    (hb : Tendsto b atTop (𝓝 0)) : μ E = 0 := by
  set m := μ.real E with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hle : ∃ᶠ s in atTop, m ≤ b s := by
    refine hfreq.mono fun s ⟨hc, hg0, hgi, hE, hint⟩ => ?_
    have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hg0) hgi (c s)
    have hsub : μ.real E ≤ μ.real {i | c s ≤ g s i} := measureReal_mono (fun i hi => hE i hi)
    have : c s * m ≤ c s * b s :=
      ((mul_le_mul_of_nonneg_left hsub hc.le).trans hmk).trans hint
    exact le_of_mul_le_mul_left this hc
  have hm_le : m ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    have hev : ∀ᶠ s in atTop, b s < m := hb.eventually (gt_mem_nhds hpos)
    obtain ⟨s, h1, h2⟩ := (hle.and_eventually hev).exists
    linarith
  have hreal : μ.real E = 0 := le_antisymm hm_le hm0
  exact (measureReal_eq_zero_iff (measure_ne_top μ E)).1 hreal

end FullSupport

/-! ## 2. Semigroup form of the spectral exclusion -/

section Spectral

variable {H : HilbertSpace} {Labels : FieldLabels} {T : WightmanTheory H Labels}

/-- No mass below `Δ` gives `q(s + t) ≤ e^{-Δ t} q(s)` for `s, t ≥ 0`. -/
theorem heat_add_le_of_low_null (hT : T.W0) (ψ : H.carrier) {Δ : ℝ}
    (hlow : T.energyMomentum.diagonal ψ {p | time p < Δ} = 0) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    heat T ψ (s + t) ≤ Real.exp (-(Δ * t)) * heat T ψ s := by
  set ν := T.energyMomentum.diagonal ψ
  have hae : ∀ᵐ p ∂ν, Δ ≤ time p := by
    have := measure_eq_zero_iff_ae_notMem.1 hlow
    filter_upwards [this] with p hp
    simpa using hp
  calc heat T ψ (s + t) = ∫ p, Real.exp (-((s + t) * time p)) ∂ν := rfl
    _ ≤ ∫ p, Real.exp (-(Δ * t)) * Real.exp (-(s * time p)) ∂ν := by
        refine integral_mono_ae (integrable_exp_heat hT ψ (by linarith))
          ((integrable_exp_heat hT ψ hs).const_mul _) ?_
        filter_upwards [hae] with p hp
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
    _ = Real.exp (-(Δ * t)) * heat T ψ s := by rw [integral_const_mul]; rfl

end Spectral

/-! ## 3. Integrated rate ⇒ every phase -/

section Phases

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [CompactSpace X] [T2Space X] (μ : Measure X) [IsFiniteMeasure μ]
  {Labels : FieldLabels} (θ : X → Σ H : HilbertSpace, WightmanTheory H Labels)
  (ψ : ∀ i, (θ i).1.carrier)

/-- A continuous function on a compact space is integrable for a finite measure. -/
theorem integrable_of_continuous_compactSpace {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  have h := hf.continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  simpa using h

/-- **Integrated rate kills the low spectrum for almost every phase.** -/
theorem ae_low_null_of_integrated_rate (hW0 : ∀ i, (θ i).2.W0)
    (hcont : ∀ s : ℝ, 0 < s → Continuous fun i => heat (θ i).2 (ψ i) s)
    {Δ'' Δ' : ℝ} (hlt : Δ'' < Δ') {A : ℝ}
    (hdecay : ∃ᶠ s in atTop, ∫ i, heat (θ i).2 (ψ i) s ∂μ ≤ A * Real.exp (-(Δ' * s))) :
    ∀ᵐ i ∂μ, ((θ i).2.energyMomentum.diagonal (ψ i)) {p | time p < Δ''} = 0 := by
  -- the exceptional set at level `ε = 1/(k+1)`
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
      refine ⟨by positivity, fun i => heat_nonneg' _ _ _,
        integrable_of_continuous_compactSpace μ (hcont s hs0), fun i hi => ?_, ?_⟩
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

variable [μ.IsOpenPosMeasure]

/-- **Every phase inherits the semigroup rate** `q(s + t) ≤ e^{-Δ'' t} q(s)`, `Δ'' < Δ`. -/
theorem heat_add_le_all_phases (hW0 : ∀ i, (θ i).2.W0)
    (hcont : ∀ s : ℝ, 0 < s → Continuous fun i => heat (θ i).2 (ψ i) s)
    {Δ'' Δ' : ℝ} (hlt : Δ'' < Δ') {A : ℝ}
    (hdecay : ∃ᶠ s in atTop, ∫ i, heat (θ i).2 (ψ i) s ∂μ ≤ A * Real.exp (-(Δ' * s)))
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (i : X) :
    heat (θ i).2 (ψ i) (s + t) ≤ Real.exp (-(Δ'' * t)) * heat (θ i).2 (ψ i) s := by
  refine le_of_ae_le_of_continuous (μ := μ) (hcont (s + t) (by linarith))
    (continuous_const.mul (hcont s hs)) ?_ i
  filter_upwards [ae_low_null_of_integrated_rate μ θ ψ hW0 hcont hlt hdecay] with j hj
  exact heat_add_le_of_low_null (hW0 j) (ψ j) hj hs.le ht

/-- **Mission B, abstract transfer.** Continuity in the phase and an integrated rate for
every `Δ' < Δ` give the rate `Δ` at **every** phase, with constant `‖ψ i‖²`
(`= ν_i(ℝ⁴)`). No atom at any phase and no uniqueness of the phase is used. -/
theorem heat_le_all_phases (hW0 : ∀ i, (θ i).2.W0)
    (hcont : ∀ s : ℝ, 0 < s → Continuous fun i => heat (θ i).2 (ψ i) s) {Δ : ℝ}
    (hdecay : ∀ Δ' < Δ, ∃ A : ℝ,
      ∃ᶠ s in atTop, ∫ i, heat (θ i).2 (ψ i) s ∂μ ≤ A * Real.exp (-(Δ' * s)))
    (i : X) {s : ℝ} (hs : 0 ≤ s) :
    heat (θ i).2 (ψ i) s ≤
      ((θ i).2.energyMomentum.diagonal (ψ i)).real univ * Real.exp (-(Δ * s)) := by
  refine heat_le_of_frequently (hW0 i) (ψ i) (fun Δ'' hΔ'' => ?_) hs
  obtain ⟨A, hA⟩ := hdecay ((Δ'' + Δ) / 2) (by linarith)
  refine ⟨heat (θ i).2 (ψ i) 1 * Real.exp Δ'', Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr
  have h := heat_add_le_all_phases μ θ ψ hW0 hcont (show Δ'' < (Δ'' + Δ) / 2 by linarith) hA
    one_pos (show 0 ≤ r - 1 by linarith) i
  rw [show (1 : ℝ) + (r - 1) = r by ring] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_comm, mul_assoc, ← Real.exp_add]
  ring_nf

end Phases

/-! ## 4. The variance term is forced to vanish -/

/-- If the unselected truncated value is `∫ q + Var` with `∫ q ≥ 0`, `Var ≥ 0` independent
of `s`, and it is bounded by `A e^{-Δ s}` with `Δ > 0`, then `Var = 0` and `∫ q` inherits the
bound. (Point 3 of the Mission B checklist.) -/
theorem variance_eq_zero_of_rate {U Q : ℝ → ℝ} {V A Δ : ℝ} (hΔ : 0 < Δ)
    (hdec : ∀ s, 0 < s → U s = Q s + V) (hQ : ∀ s, 0 < s → 0 ≤ Q s) (hV : 0 ≤ V)
    (hU : ∀ s, 0 < s → U s ≤ A * Real.exp (-(Δ * s))) :
    V = 0 ∧ ∀ s, 0 < s → Q s ≤ A * Real.exp (-(Δ * s)) := by
  have hlim : Tendsto (fun s : ℝ => A * Real.exp (-(Δ * s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => Δ * s) atTop atTop := tendsto_id.const_mul_atTop hΔ
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul A
  have hVle : V ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have := hU s hs
    rw [hdec s hs] at this
    linarith [hQ s hs]
  refine ⟨le_antisymm hVle hV, fun s hs => ?_⟩
  have := hU s hs
  rw [hdec s hs] at this
  linarith

/-! ## 5. Composition with the selected-phase gap criterion -/

/-- **Selected phase without an atom.** For every word `w`, let `ψ_i(w)` be the centered word
vector in phase `i`. If `i ↦ ⟨ψ_i(w), e^{-sH_i} ψ_i(w)⟩` is continuous for `s > 0` and its
phase average has the rate `Δ' < Δ` along some sequence, the selected theory has the energy
and mass gaps at `Δ`. -/
theorem hasGapsAt_selected_of_phase_rate {g : GaugeGroup} {C : WilsonFamily g}
    {T : Hierarchy C} (P : Reconstruction.Phases T) [T.phaseMeasure.IsOpenPosMeasure]
    [IsFiniteMeasure T.phaseMeasure] {Δ : ℝ} (hΔ : 0 < Δ)
    (hcont : ∀ w : List (T.labels.carrier × TestFunction), ∀ s : ℝ, 0 < s →
      Continuous fun i => heat (P.phaseTheory i).2
        (centerL (P.phaseTheory i).2.fields.vacuum.1 ((P.phaseTheory i).2.fields.vector w).1) s)
    (hdecay : ∀ w : List (T.labels.carrier × TestFunction), ∀ Δ' < Δ, ∃ A : ℝ,
      ∃ᶠ s in atTop, ∫ i, heat (P.phaseTheory i).2
        (centerL (P.phaseTheory i).2.fields.vacuum.1 ((P.phaseTheory i).2.fields.vector w).1) s
          ∂T.phaseMeasure ≤ A * Real.exp (-(Δ' * s))) :
    HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ := by
  haveI := T.characterCompact
  haveI := T.characterBorel
  refine hasGapsAt_selected_of_wordExt_rate P hΔ fun w Δ' hΔ' => ?_
  set θ := P.phaseTheory
  set ψ : ∀ i, (θ i).1.carrier := fun i =>
    centerL (θ i).2.fields.vacuum.1 ((θ i).2.fields.vector w).1
  have hW0 : ∀ i, (θ i).2.W0 := fun i => (P.source i).axioms.w0
  refine ⟨((θ T.selected).2.energyMomentum.diagonal (ψ T.selected)).real univ,
    Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop 0] with s hs
  have h := heat_le_all_phases T.phaseMeasure θ ψ hW0 (hcont w) (hdecay w) T.selected hs
  rw [wordExt_imag_eq_heat (P.source T.selected) w hs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (heat_nonneg' _ _ _)]
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) measureReal_nonneg)
  nlinarith

end MassGapBridge.Tube
