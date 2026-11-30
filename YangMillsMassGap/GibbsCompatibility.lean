import YangMillsMassGap.GibbsSpecification

/-!
# G4-D3: compatibility of Gibbs kernels for nested regions

Abstract setting of `GibbsSpecification`: `μ` a probability measure on `Ω`, and two Markov
kernels `γ_Δ`, `γ_Λ` satisfying the DLR condition (`IsGibbsKernel`) for the outside
σ-algebras `F_Δ`, `F_Λ`, with `F_Δ ≤ F_Λ` (this is `Λ ⊆ Δ`: what lies outside `Δ` also lies
outside `Λ`).

**Convention.** `Γ_Λ f (ω) = ∫ f(η) γ_Λ(ω, dη)` and

  `(Γ_Δ Γ_Λ) f (ω) = ∫ (Γ_Λ f)(η) γ_Δ(ω, dη)`:

starting from `ω`, *first* resample the larger region `Δ`, *then* the smaller region `Λ`.
As a kernel this is Mathlib's `γ_Λ ∘ₖ γ_Δ` (`κ ∘ₖ η` applies `η` first), see
`Kernel.lintegral_comp`.

Results:

* `IsGibbsKernel.setLIntegral_lintegral`: DLR for functions,
  `∫_A Γ_Δ h dμ = ∫_A h dμ` for `A ∈ F_Δ`, `h ≥ 0` measurable;
* `IsGibbsKernel.comp_apply_ae_eq`: for each measurable `S`,
  `(γ_Λ ∘ₖ γ_Δ)(ω, S) = γ_Δ(ω, S)` for `μ`-a.e. `ω` (both sides are `F_Δ`-measurable and have
  the same integrals over `F_Δ`-sets);
* `ae_kernel_eq_of_forall_measurableSet`: if `Ω` is countably generated, the exceptional set
  can be chosen independently of `S`. A countable π-system generating the σ-algebra
  (`piGen`, finite intersections of `countableGeneratingSet`) is a determining class, so
  equality on it for a.e. `ω` (one countable union of null sets) gives equality of measures;
* `IsGibbsKernel.comp_ae_eq`: `γ_Λ ∘ₖ γ_Δ = γ_Δ` as measures, `μ`-a.e. — one null set;
* `IsGibbsKernel.compat_ae`: the operator form `(Γ_Δ Γ_Λ) f = Γ_Δ f`, for all measurable
  `f ≥ 0` simultaneously, outside one `μ`-null set.

The identity holds only `μ`-a.e.: off the support of `μ` the kernels are not constrained by
the DLR condition. Nothing here concerns infinite volume.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.Gibbs

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

/-! ## A countable determining class -/

section Determining

variable {α : Type*} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]

/-- An enumeration of `countableGeneratingSet α`. -/
def genSeq (α : Type*) [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] :
    ℕ → Set α :=
  (MeasurableSpace.countable_countableGeneratingSet.exists_eq_range
    MeasurableSpace.nonempty_countableGeneratingSet).choose

theorem range_genSeq :
    MeasurableSpace.countableGeneratingSet α = range (genSeq α) :=
  (MeasurableSpace.countable_countableGeneratingSet.exists_eq_range
    MeasurableSpace.nonempty_countableGeneratingSet).choose_spec

/-- Finite intersections of generators: `piGen s = ⋂_{i ∈ s} genSeq i`. -/
def piGen (s : Finset ℕ) : Set α := ⋂ i ∈ s, genSeq α i

theorem measurableSet_genSeq (i : ℕ) : MeasurableSet (genSeq α i) :=
  MeasurableSpace.measurableSet_countableGeneratingSet (by rw [range_genSeq]; exact ⟨i, rfl⟩)

theorem measurableSet_piGen (s : Finset ℕ) : MeasurableSet (piGen s : Set α) :=
  Finset.measurableSet_biInter s fun i _ => measurableSet_genSeq i

theorem isPiSystem_piGen : IsPiSystem (range (piGen : Finset ℕ → Set α)) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
  refine ⟨s ∪ t, ?_⟩
  ext x
  simp only [piGen, mem_iInter, mem_inter_iff, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨h1, h2⟩ i (hi | hi)
    · exact h1 i hi
    · exact h2 i hi

theorem generateFrom_piGen :
    ‹MeasurableSpace α› = MeasurableSpace.generateFrom (range (piGen : Finset ℕ → Set α)) := by
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := α)]
    refine MeasurableSpace.generateFrom_mono ?_
    rw [range_genSeq]
    rintro _ ⟨i, rfl⟩
    refine ⟨{i}, ?_⟩
    simp [piGen]
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨s, rfl⟩
    exact measurableSet_piGen s

/-- **Countable determining class**: if `κ x S = η x S` a.e. for each measurable `S`, then
`κ x = η x` a.e. (one exceptional set for all `S`). -/
theorem ae_kernel_eq_of_forall_measurableSet {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {κ η : Kernel β α} [IsFiniteKernel κ]
    (h : ∀ S, MeasurableSet S → ∀ᵐ x ∂ν, κ x S = η x S) : ∀ᵐ x ∂ν, κ x = η x := by
  have hall : ∀ᵐ x ∂ν, ∀ s : Finset ℕ, κ x (piGen s) = η x (piGen s) :=
    ae_all_iff.2 fun s => h _ (measurableSet_piGen s)
  filter_upwards [hall] with x hx
  refine Measure.ext_of_generate_finite _ generateFrom_piGen isPiSystem_piGen ?_ ?_
  · rintro _ ⟨s, rfl⟩
    exact hx s
  · have h0 : (piGen (∅ : Finset ℕ) : Set α) = univ := by simp [piGen]
    rw [← h0]
    exact hx ∅

end Determining

/-! ## Compatibility -/

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- DLR for functions: `∫_A (∫ h dγ(x)) dμ(x) = ∫_A h dμ` for `A ∈ F`. -/
theorem IsGibbsKernel.setLIntegral_lintegral {mO : MeasurableSpace Ω} {K : Kernel Ω Ω}
    (hK : IsGibbsKernel mO μ K) {A : Set Ω} (hA : MeasurableSet[mO] A) {h : Ω → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ x in A, ∫⁻ y, h y ∂K x ∂μ = ∫⁻ y in A, h y ∂μ := by
  have hbind : (μ.restrict A).bind K = μ.restrict A := by
    ext B hB
    rw [Measure.bind_apply hB K.measurable.aemeasurable, Measure.restrict_apply hB,
      hK.dlr A B hA hB, inter_comm]
  rw [← Measure.lintegral_bind K.measurable.aemeasurable (by rw [hbind]; exact hh.aemeasurable),
    hbind]

/-- `x ↦ ∫ h dγ(x)` is measurable for the outside σ-algebra. -/
theorem IsGibbsKernel.measurable_lintegral {mO : MeasurableSpace Ω} {K : Kernel Ω Ω}
    (hK : IsGibbsKernel mO μ K) {h : Ω → ℝ≥0∞} (hh : Measurable h) :
    Measurable[mO] fun x => ∫⁻ y, h y ∂K x := by
  have hKm : Measurable[mO] fun x => K x :=
    @Measure.measurable_of_measurable_coe _ _ _ mO (fun x => K x) fun s hs =>
      hK.measurable_out s hs
  exact (Measure.measurable_lintegral hh).comp hKm

variable [IsProbabilityMeasure μ]

/-- **Compatibility, one set at a time**: for `F_Δ ≤ F_Λ`,
`(γ_Λ ∘ₖ γ_Δ)(x, S) = γ_Δ(x, S)` for `μ`-a.e. `x`. -/
theorem IsGibbsKernel.comp_apply_ae_eq {mΔ mΛ : MeasurableSpace Ω} {KΔ KΛ : Kernel Ω Ω}
    (hΔ : IsGibbsKernel mΔ μ KΔ) (hΛ : IsGibbsKernel mΛ μ KΛ) (hle : mΔ ≤ mΛ)
    {S : Set Ω} (hS : MeasurableSet S) :
    (fun x => (KΛ ∘ₖ KΔ) x S) =ᵐ[μ] fun x => KΔ x S := by
  have hf : Measurable[mΔ] fun x => (KΛ ∘ₖ KΔ) x S := by
    simp_rw [Kernel.comp_apply' _ _ _ hS]
    exact hΔ.measurable_lintegral (Kernel.measurable_coe KΛ hS)
  have hg : Measurable[mΔ] fun x => KΔ x S := hΔ.measurable_out S hS
  refine ae_eq_of_ae_eq_trim (hm := hΔ.le) ?_
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf hg fun A hA _ => ?_
  rw [setLIntegral_trim_ae hΔ.le hf.aemeasurable hA,
    setLIntegral_trim_ae hΔ.le hg.aemeasurable hA]
  simp_rw [Kernel.comp_apply' _ _ _ hS]
  rw [hΔ.setLIntegral_lintegral hA (Kernel.measurable_coe KΛ hS),
    hΛ.dlr A S (hle A hA) hS, hΔ.dlr A S hA hS]

variable [MeasurableSpace.CountablyGenerated Ω]

/-- **Compatibility of kernels** (`Λ ⊆ Δ`, i.e. `F_Δ ≤ F_Λ`): `γ_Λ ∘ₖ γ_Δ = γ_Δ` as measures,
outside one `μ`-null set. -/
theorem IsGibbsKernel.comp_ae_eq {mΔ mΛ : MeasurableSpace Ω} {KΔ KΛ : Kernel Ω Ω}
    [IsMarkovKernel KΔ] [IsMarkovKernel KΛ]
    (hΔ : IsGibbsKernel mΔ μ KΔ) (hΛ : IsGibbsKernel mΛ μ KΛ) (hle : mΔ ≤ mΛ) :
    ∀ᵐ x ∂μ, (KΛ ∘ₖ KΔ) x = KΔ x :=
  ae_kernel_eq_of_forall_measurableSet fun _ hS => hΔ.comp_apply_ae_eq hΛ hle hS

/-- **Operator form** `(Γ_Δ Γ_Λ) f = Γ_Δ f` (first `Δ`, then `Λ`), for all measurable `f ≥ 0`
simultaneously, outside one `μ`-null set. -/
theorem IsGibbsKernel.compat_ae {mΔ mΛ : MeasurableSpace Ω} {KΔ KΛ : Kernel Ω Ω}
    [IsMarkovKernel KΔ] [IsMarkovKernel KΛ]
    (hΔ : IsGibbsKernel mΔ μ KΔ) (hΛ : IsGibbsKernel mΛ μ KΛ) (hle : mΔ ≤ mΛ) :
    ∀ᵐ x ∂μ, ∀ f : Ω → ℝ≥0∞, Measurable f →
      ∫⁻ y, (∫⁻ z, f z ∂KΛ y) ∂KΔ x = ∫⁻ z, f z ∂KΔ x := by
  filter_upwards [hΔ.comp_ae_eq hΛ hle] with x hx f hf
  rw [← Kernel.lintegral_comp KΛ KΔ x hf, hx]

end YangMillsMassGap.Gibbs
