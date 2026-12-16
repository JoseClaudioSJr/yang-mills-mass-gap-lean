import MassGapBridge.SchwartzComplete
import MassGapBridge.MultiGap

/-!
# Phase 2.7, Attack A: uniform regularity of the phases (Banach–Steinhaus)

`Phases.characterContinuity` says that for every word `v` and every test `f`, the boundary
functional `i ↦ (P.source i).surface n v f` is continuous on the compact space of phases.

* `exists_surface_bound` (**Banach–Steinhaus**): the family `{surface_i}` is equicontinuous:
  one finite set of Schwartz seminorms and one constant bound **all** phases,
  `‖surface_i f‖ ≤ C · (s.sup p) f`. The proof uses the completeness of `𝓢`
  (`SchwartzComplete`), pointwise boundedness from continuity on a compact space, and
  Mathlib's `Seminorm.continuous_iSup` (barrelled spaces).
* `exists_surface_translate_bound`: for a fixed test, the translated boundary values grow at most
  polynomially, **uniformly in the phase**.
* `exists_extO_real_bound`, `continuous_extO_real`: hence the multi-gap extension `extO` of
  every phase, at real offsets, is bounded by `C (1 + ‖timeShift c‖)^K` uniformly in the phase,
  and continuous in the phase.

Only the public API is used: no hypothesis is added.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy MassGapBridge.Tube

section Uniform

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} (P : Reconstruction.Phases T)

/-- **Banach–Steinhaus for the phase boundary functionals.** -/
theorem exists_surface_bound (n : ℕ) (v : Fin n → T.labels.carrier) :
    ∃ (s : Finset (ℕ × ℕ)) (B : ℝ), 0 ≤ B ∧ ∀ (i : T.Character) (f : Reconstruction.JointTest n),
      ‖(P.source i).surface n v f‖ ≤ B * (s.sup (schwartzSeminormFamily ℂ (Points n) ℂ)) f := by
  set p : T.Character → Seminorm ℂ (Reconstruction.JointTest n) :=
    fun i => (normSeminorm ℂ ℂ).comp ((P.source i).surface n v).toLinearMap with hpdef
  have hp : ∀ i f, p i f = ‖(P.source i).surface n v f‖ := fun i f => rfl
  have hbdd : BddAbove (range p) := by
    rw [Seminorm.bddAbove_range_iff]
    intro f
    have hc : Continuous fun i => ‖(P.source i).surface n v f‖ :=
      continuous_norm.comp (P.characterContinuity n v f)
    simpa [hp] using (isCompact_range hc).bddAbove
  have hcont : Continuous (⨆ i, p i) :=
    Seminorm.continuous_iSup p (fun i => continuous_norm.comp ((P.source i).surface n v).continuous)
      hbdd
  have hcont' : Continuous ⇑(⨆ i, p i) := by rw [Seminorm.coe_iSup_eq hbdd]; exact hcont
  obtain ⟨s, B, -, hle⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Points n) ℂ) _ hcont'
  refine ⟨s, B, B.2, fun i f => ?_⟩
  have h1 : p i f ≤ (⨆ j, p j) f := by
    rw [Seminorm.coe_iSup_eq hbdd, iSup_apply]
    exact le_ciSup (Seminorm.bddAbove_range_iff.1 hbdd f) i
  have h2 := h1.trans (hle f)
  rw [hp] at h2
  simpa [Seminorm.smul_apply, NNReal.smul_def] using h2

/-- **Uniform polynomial growth of translated boundary values.** -/
theorem exists_surface_translate_bound (n : ℕ) (v : Fin n → T.labels.carrier)
    (f : Reconstruction.JointTest n) :
    ∃ K : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ (i : T.Character) (a : Points n),
      ‖(P.source i).surface n v (SchwartzMap.compSubConstCLM ℂ a f)‖ ≤ D * (1 + ‖a‖) ^ K := by
  obtain ⟨s, B, hB, hb⟩ := exists_surface_bound P n v
  obtain ⟨-, K, C', hC', hf⟩ := MassGapBridge.Schwartz.exists_finsetSup_compSubConst_le (𝕜 := ℂ) s f
  refine ⟨K, B * C', mul_nonneg hB hC', fun i a => ?_⟩
  calc _ ≤ B * (s.sup (schwartzSeminormFamily ℂ (Points n) ℂ))
        (SchwartzMap.compSubConstCLM ℂ a f) := hb i _
    _ ≤ B * (C' * (1 + ‖a‖) ^ K) := mul_le_mul_of_nonneg_left (hf a) hB
    _ = B * C' * (1 + ‖a‖) ^ K := by ring

/-- `extO` of every phase at real offsets: bound uniform in the phase. -/
theorem exists_extO_real_bound (n : ℕ) (v : Fin n → T.labels.carrier)
    (f : Reconstruction.JointTest n) :
    ∃ K : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ (i : T.Character) (c : Fin n → ℝ),
      ‖extO (P.source i) v f (fun j => (c j : ℂ))‖ ≤ D * (1 + ‖timeShift c‖) ^ K := by
  obtain ⟨K, D, hD, hb⟩ := exists_surface_translate_bound P n v f
  refine ⟨K, D, hD, fun i c => ?_⟩
  rw [extO_real]
  exact hb i _

/-- `extO` at real offsets is continuous in the phase. -/
theorem continuous_extO_real_phase (n : ℕ) (v : Fin n → T.labels.carrier)
    (f : Reconstruction.JointTest n) (c : Fin n → ℝ) :
    Continuous fun i : T.Character => extO (P.source i) v f (fun j => (c j : ℂ)) := by
  simp_rw [extO_real]
  exact P.characterContinuity n v _

end Uniform

end MassGapBridge.Euclid
