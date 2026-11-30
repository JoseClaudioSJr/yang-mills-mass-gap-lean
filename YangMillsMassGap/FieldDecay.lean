import YangMillsMassGap.Decay

/-!
# G6-B (first part): the gap from decay of the field vectors themselves

`energyGap_of_decay` (G6-A, `Decay.lean`) needs a set `S` whose closed span contains `Ω^⊥`.
Here `S` is produced from the public axioms instead of assumed: it is the set of
**centred field vectors**

  `ψ_w^⊥ = ψ_w − ⟨Ω, ψ_w⟩ Ω`,   `ψ_w = φ(f₁) ⋯ φ(f_n) Ω`  (`w` a finite word of smeared fields),

i.e. the states created by finite words of fields, with their vacuum component removed.

* `dense_centeredWords`: under W1 (the domain is dense and is the span of the `ψ_w`, with
  `‖Ω‖ = 1`), every `φ ⊥ Ω` lies in the closed span of the `ψ_w^⊥`. Proof: the projection
  `P = 1 − |Ω⟩⟨Ω|` is continuous, sends `ψ_w` to `ψ_w^⊥` and fixes `φ`, and `φ` is a limit
  of combinations of the `ψ_w`.
* `energyGap_of_centered_field_decay`: if every `ψ_w^⊥` satisfies
  `⟨ψ_w^⊥, e^{−tH} ψ_w^⊥⟩ ≤ A_w e^{−Δt}` for `t ≥ 0` (one rate `Δ > 0`, constants depending on
  the word), then `EnergyGap T Δ`, hence `MassGap T Δ` (`energyGap_iff_massGap`).

The vacuum is handled explicitly (it is removed from each vector, and `EnergyGap` concerns
`p ≠ 0`). The decay hypothesis is **the open input**: it is assumed, not proved. It is not a
disguised gap: it is a statement about the vectors `ψ_w^⊥` one at a time, and the closure
argument is what turns it into a statement about the whole of `Ω^⊥`. Relating
`⟨ψ_w^⊥, e^{−tH} ψ_w^⊥⟩` to the Euclidean correlations of the published construction is the
second part of G6-B, not done here.
-/

noncomputable section

namespace YangMillsMassGap

open YangMills Set Topology

variable {H : HilbertSpace} {Labels : FieldLabels} {T : WightmanTheory H Labels}

/-- The vacuum vector `Ω`. -/
abbrev vac (T : WightmanTheory H Labels) : H.carrier := T.fields.vacuum.1

/-- The field vector `ψ_w` of a word `w`. -/
abbrev wordVec (T : WightmanTheory H Labels) (w : List (Labels.carrier × TestFunction)) :
    H.carrier :=
  (T.fields.vector w).1

/-- The centred field vector `ψ_w − ⟨Ω, ψ_w⟩ Ω`. -/
def centeredWord (T : WightmanTheory H Labels) (w : List (Labels.carrier × TestFunction)) :
    H.carrier :=
  wordVec T w - inner ℂ (vac T) (wordVec T w) • vac T

/-- `P = 1 − |Ω⟩⟨Ω|`. -/
def centerCLM (T : WightmanTheory H Labels) : H.carrier →L[ℂ] H.carrier :=
  ContinuousLinearMap.id ℂ H.carrier - (innerSL ℂ (vac T)).smulRight (vac T)

theorem centerCLM_apply (x : H.carrier) :
    centerCLM T x = x - inner ℂ (vac T) x • vac T := by
  simp [centerCLM, innerSL_apply_apply]

/-- **The centred field vectors are total in `Ω^⊥`.** -/
theorem dense_centeredWords (hT : T.fields.DomainAxioms) {φ : H.carrier}
    (hφ : inner ℂ (vac T) φ = 0) :
    φ ∈ closure (Submodule.span ℂ (Set.range (centeredWord T)) : Set H.carrier) := by
  have hle : Submodule.span ℂ (Set.range (wordVec T)) ≤
      (Submodule.span ℂ (Set.range (centeredWord T))).comap
        (centerCLM T : H.carrier →ₗ[ℂ] H.carrier) := by
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe, centerCLM_apply]
    exact Submodule.subset_span ⟨w, rfl⟩
  have hcl : closure (Submodule.span ℂ (Set.range (wordVec T)) : Set H.carrier) ⊆
      centerCLM T ⁻¹' closure (Submodule.span ℂ (Set.range (centeredWord T)) : Set H.carrier) :=
    closure_minimal (fun x hx => subset_closure (Submodule.mem_comap.1 (hle hx)))
      (isClosed_closure.preimage (centerCLM T).continuous)
  have hφcl : φ ∈ closure (Submodule.span ℂ (Set.range (wordVec T)) : Set H.carrier) := by
    have h := hT.denseDomain φ
    rwa [hT.cyclicVacuum] at h
  have h := hcl hφcl
  rwa [Set.mem_preimage, centerCLM_apply, hφ, zero_smul, sub_zero] at h

/-- **Energy gap from decay of the centred field vectors.** -/
theorem energyGap_of_centered_field_decay (hT : T.Axioms) {Δ : ℝ} (hΔ : 0 < Δ)
    (hdecay : ∀ w, ∃ A : ℝ, ∀ t : ℝ, 0 ≤ t →
      heat T (centeredWord T w) t ≤ A * Real.exp (-(Δ * t))) :
    EnergyGap T Δ :=
  energyGap_of_decay hT hΔ (Set.range (centeredWord T))
    (fun _ hφ => dense_centeredWords hT.w1.domain hφ)
    (by
      rintro _ ⟨w, rfl⟩
      exact hdecay w)

/-- **Mass gap from decay of the centred field vectors.** -/
theorem massGap_of_centered_field_decay (hT : T.Axioms) {Δ : ℝ} (hΔ : 0 < Δ)
    (hdecay : ∀ w, ∃ A : ℝ, ∀ t : ℝ, 0 ≤ t →
      heat T (centeredWord T w) t ≤ A * Real.exp (-(Δ * t))) :
    MassGap T Δ :=
  (energyGap_iff_massGap hT.w0 Δ).1 (energyGap_of_centered_field_decay hT hΔ hdecay)

end YangMillsMassGap
