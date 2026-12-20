import MassGapBridge.Contract
import EX02.Excited

/-! # Single phase from clustering, and the vacuum projection from the energy gap

`Clusters` is a HYPOTHESIS in this file: it is the statement that the *unselected* Wilson
correlations factorize at large Euclidean time. It is derived from the seed in `SPPoints.lean`
(`SPhase.clusters_of_seedData`).

Credit: the mechanism (the connected correlation of the unselected state dominates the variance
between phases) is from D. Bhattacharjee et al., 4Y-M, version of 13 Nov 2026, Section 7,
Theorems E and F. See `docs/RELATED_WORK.md`. -/

set_option autoImplicit false
noncomputable section

namespace SinglePhase
open YangMills YangMills.Wilson YangMills.Wilson.ObservablePhases Filter MeasureTheory Set
open scoped Topology InnerProductSpace

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

/-- Each separated word decorrelates from its own OS adjoint in the unselected state. -/
def Clusters (D : WilsonData B C) (T : Hierarchy C) : Prop :=
  ∀ w : SeparatedWord C,
    Tendsto (fun n : ℕ => read T none (train D ![w, w] ![true, false] n)) atTop
      (𝓝 (star (read T none w.val) * read T none w.val))

theorem word_separated (w : SeparatedWord C) :
    (WithLp.toLp 2 (fun i : Fin w.val.length => (w.val.get i).1) : Points w.val.length) ∈
      WilsonFamily.separated w.val.length := by
  show Function.Injective (fun i : Fin w.val.length => (w.val.get i).1)
  intro i j hij
  have h := List.nodup_iff_injective_get.1 w.2
  have e : (⟨i.1, by simp⟩ : Fin (w.val.map Prod.fst).length) = ⟨j.1, by simp⟩ := by
    apply h
    simpa using hij
  exact Fin.ext (by simpa using congrArg Fin.val e)

theorem signature_continuous {T : Hierarchy C} (hR : T.Reconstructed) (w : SeparatedWord C) :
    Continuous (fun χ => signature T χ w) :=
  hR.characterContinuity _ _ (word_separated w)

theorem signature_eq_none {D : WilsonData B C} {T : Hierarchy C} (hR : T.Reconstructed)
    (hL : Law D T) (hC : Clusters D T) (w : SeparatedWord C) (χ : T.Character) :
    signature T χ w = read T none w.val := by
  haveI := hR.normalized
  haveI := hR.fullSupport
  set m := read T none w.val with hm
  have hcont := signature_continuous hR w
  have hint : ∀ f : T.Character → ℂ, Continuous f → Integrable f T.phaseMeasure := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hmix : ∫ χ, signature T χ w ∂T.phaseMeasure = m :=
    hR.mixture _ _ (word_separated w)
  have h2 : ∫ χ, star (signature T χ w) * signature T χ w ∂T.phaseMeasure = star m * m := by
    have h := hL.trains 2 ![w, w] ![true, false]
    have := tendsto_nhds_unique h (hC w)
    simpa [Fin.prod_univ_two] using this
  have hstar : ∫ χ, star (signature T χ w) ∂T.phaseMeasure = star m := by
    rw [← hmix]; exact integral_conj
  have hzero : ∫ χ, star (signature T χ w - m) * (signature T χ w - m) ∂T.phaseMeasure = 0 := by
    have e : (fun χ => star (signature T χ w - m) * (signature T χ w - m)) =
        fun χ => (star (signature T χ w) * signature T χ w - star (signature T χ w) * m) -
          (star m * signature T χ w - star m * m) := by
      funext χ; rw [star_sub]; ring
    rw [e, integral_sub, integral_sub, integral_sub, h2, integral_mul_const, hstar,
      integral_const_mul, hmix, integral_const]
    · simp
    all_goals exact hint _ (by fun_prop)
  have hre : ∫ χ, ‖signature T χ w - m‖ ^ 2 ∂T.phaseMeasure = 0 := by
    have e : (fun χ => star (signature T χ w - m) * (signature T χ w - m)) =
        fun χ => ((‖signature T χ w - m‖ ^ 2 : ℝ) : ℂ) := by
      funext χ
      have := Complex.conj_mul' (signature T χ w - m)
      simpa using this
    rw [e] at hzero
    have h3 := integral_ofReal (𝕜 := ℂ) (μ := T.phaseMeasure)
      (f := fun χ => ‖signature T χ w - m‖ ^ 2)
    exact Complex.ofReal_eq_zero.1 (h3.symm.trans hzero)
  have hc2 : Continuous fun χ => ‖signature T χ w - m‖ ^ 2 := by fun_prop
  have hi2 : Integrable (fun χ => ‖signature T χ w - m‖ ^ 2) T.phaseMeasure :=
    hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun χ => by positivity) hi2).1 hre
  have hall := (hc2.ae_eq_iff_eq T.phaseMeasure continuous_zero).1 hae
  have := congrFun hall χ
  simp only [Pi.zero_apply] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this))

/-- **(A)** Clustering of the unselected state forces a single phase. -/
theorem subsingleton_of_clusters {D : WilsonData B C} {T : Hierarchy C} (hR : T.Reconstructed)
    (hL : Law D T) (hC : Clusters D T) : Subsingleton T.Character :=
  ⟨fun a b => hL.separates (funext fun w => by
    rw [signature_eq_none hR hL hC, signature_eq_none hR hL hC])⟩

theorem phaseMeasure_eq_dirac {T : Hierarchy C} (hR : T.Reconstructed)
    [Subsingleton T.Character] : T.phaseMeasure = Measure.dirac T.selected := by
  haveI := hR.normalized
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  by_cases h : T.selected ∈ s
  · have : s = univ := eq_univ_of_forall fun x => by rwa [Subsingleton.elim x T.selected]
    simp [this]
  · have : s = ∅ := eq_empty_of_forall_notMem fun x hx => h (by rwa [Subsingleton.elim T.selected x])
    simp [this]

/-- Converse: with a single phase, the unselected state clusters. -/
theorem clusters_of_subsingleton {D : WilsonData B C} {T : Hierarchy C} (hR : T.Reconstructed)
    (hL : Law D T) [Subsingleton T.Character] : Clusters D T := by
  intro w
  have h := hL.trains 2 ![w, w] ![true, false]
  have hmix : ∫ χ, signature T χ w ∂T.phaseMeasure = read T none w.val :=
    hR.mixture _ _ (word_separated w)
  rw [phaseMeasure_eq_dirac hR, integral_dirac] at hmix
  rw [phaseMeasure_eq_dirac hR, integral_dirac] at h
  simpa [Fin.prod_univ_two, hmix] using h

/-- **(B)** An energy gap, with the Wightman axioms, makes the low-energy projection the
projection onto the vacuum line. -/
theorem lowEnergyIsVacuum {T : Hierarchy C} (hR : T.Reconstructed) {Δ : ℝ}
    (hgap : MassGapBridge.HasEnergyGapAt T.theory Δ) :
    MassGapBridge.LowEnergyIsVacuum T.theory Δ := by
  obtain ⟨hΔ, hE⟩ := hgap
  set A := T.theory with hA
  set Ω : T.H.carrier := A.fields.vacuum.1 with hΩdef
  have hΩ : ‖Ω‖ = 1 := hR.axioms.w1.domain.normalizedVacuum
  have mt : Measurable (fun q : Spacetime => time q) := by unfold YangMills.time; fun_prop
  have mlow : MeasurableSet (MassGapBridge.lowEnergyRegion Δ) :=
    (measurableSet_lt measurable_const mt).inter (measurableSet_lt mt measurable_const)
  have m0 : MeasurableSet (MassGapBridge.lowEnergyRegionWithZero Δ) :=
    (measurableSet_le measurable_const mt).inter (measurableSet_lt mt measurable_const)
  have mz : MeasurableSet ({0}ᶜ : Set Spacetime) := (measurableSet_singleton 0).compl
  have diag0 : ∀ {R : Set Spacetime}, MeasurableSet R → ∀ ψ, A.energyMomentum.projection R ψ = 0 →
      A.energyMomentum.diagonal ψ R = 0 := by
    intro R hRm ψ h
    have h1 := A.energyMomentum.diagonalIdentity hRm ψ
    rw [h, inner_zero_right] at h1
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (by exact_mod_cast h1)
  have normsq : ∀ {R : Set Spacetime}, MeasurableSet R → ∀ ψ,
      ⟪A.energyMomentum.projection R ψ, A.energyMomentum.projection R ψ⟫_ℂ =
        ⟪ψ, A.energyMomentum.projection R ψ⟫_ℂ := by
    intro R hRm ψ
    conv_lhs => rw [← ContinuousLinearMap.adjoint_inner_right, A.energyMomentum.selfAdjoint hRm,
      ← ContinuousLinearMap.comp_apply, A.energyMomentum.intersection hRm hRm, inter_self]
  have proj0 : ∀ {R : Set Spacetime}, MeasurableSet R → ∀ ψ, A.energyMomentum.diagonal ψ R = 0 →
      A.energyMomentum.projection R ψ = 0 := by
    intro R hRm ψ h
    have h1 := A.energyMomentum.diagonalIdentity hRm ψ
    rw [measureReal_def, h] at h1
    rw [← inner_self_eq_zero (𝕜 := ℂ), normsq hRm, ← h1]; simp
  have hdirac : A.energyMomentum.diagonal Ω = Measure.dirac 0 := by
    apply Measure.ext_of_charFun
    funext x
    rw [hR.axioms.w0.spectralRepresentation, charFun_dirac]
    have hinv : A.translations.operator x Ω = Ω := by
      rw [← A.translationCompatibility]; exact hR.axioms.w2.vacuumInvariant _
    rw [hinv, inner_self_eq_norm_sq_to_K, hΩ]; simp
  have hPΩ : A.energyMomentum.projection (MassGapBridge.lowEnergyRegionWithZero Δ) Ω = Ω := by
    have hin : ⟪Ω, A.energyMomentum.projection (MassGapBridge.lowEnergyRegionWithZero Δ) Ω⟫_ℂ = 1 := by
      rw [← A.energyMomentum.diagonalIdentity m0, hdirac, measureReal_def, Measure.dirac_apply' _ m0]
      have : (0 : Spacetime) ∈ MassGapBridge.lowEnergyRegionWithZero Δ := by
        constructor <;> simp [YangMills.time, hΔ]
      simp [this]
    have hself : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ]; simp
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, normsq m0, hin, hself,
      ← inner_conj_symm, hin]
    simp
  have hQP : ∀ ψ, A.energyMomentum.projection ({0}ᶜ)
      (A.energyMomentum.projection (MassGapBridge.lowEnergyRegionWithZero Δ) ψ) = 0 := by
    intro ψ
    rw [← ContinuousLinearMap.comp_apply, A.energyMomentum.intersection mz m0]
    apply proj0 (mz.inter m0)
    have h1 := diag0 mlow ψ (by rw [hE]; rfl)
    have h2 := diag0 (EX02.forwardCone_measurable).compl ψ
      (by rw [hR.axioms.w0.positiveEnergy]; rfl)
    refine measure_mono_null ?_ (measure_union_null h1 h2)
    rintro q ⟨hq0, hq1, hq2⟩
    rcases hq1.lt_or_eq with h | h
    · exact Or.inl ⟨h, hq2⟩
    · refine Or.inr fun hc => hq0 ?_
      have hc' : ‖spatial q‖ ≤ time q := hc
      rw [← h] at hc'
      have hs : spatial q = 0 := norm_le_zero_iff.1 hc'
      show q = 0
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact h.symm
      · exact congrFun (congrArg WithLp.ofLp hs) j
  have hQΩ : A.energyMomentum.projection ({0}ᶜ) Ω = 0 := by
    apply proj0 mz
    rw [hdirac, Measure.dirac_apply' _ mz]; simp
  intro ψ
  by_contra hne
  have hself : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ]; simp
  refine EX02.diagonal_compl_zero_ne_zero T hR (sub_ne_zero.2 hne) ?_ ?_
  · rw [inner_sub_right, inner_smul_right]
    have : ⟪Ω, A.energyMomentum.projection (MassGapBridge.lowEnergyRegionWithZero Δ) ψ⟫_ℂ =
        ⟪Ω, ψ⟫_ℂ := by
      conv_lhs => rw [← A.energyMomentum.selfAdjoint m0, ContinuousLinearMap.adjoint_inner_right, hPΩ]
    show ⟪Ω, _⟫_ℂ - ⟪Ω, ψ⟫_ℂ * ⟪Ω, Ω⟫_ℂ = 0
    rw [this, hself, mul_one, sub_self]
  · apply diag0 mz
    rw [map_sub, map_smul, hQP]
    show 0 - _ • A.energyMomentum.projection ({0}ᶜ) Ω = 0
    rw [hQΩ, smul_zero, sub_zero]

end SinglePhase

#print axioms SinglePhase.subsingleton_of_clusters
#print axioms SinglePhase.phaseMeasure_eq_dirac
#print axioms SinglePhase.clusters_of_subsingleton
#print axioms SinglePhase.lowEnergyIsVacuum
