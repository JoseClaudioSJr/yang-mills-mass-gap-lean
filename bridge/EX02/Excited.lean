import YangMills.Existence

/-!
# EX-02C: from `TraceTest` to an excited state and nonempty positive spectrum

Upstream `c1bb5a5` (read-only). No new hypotheses: everything is derived from
`Hierarchy.Reconstructed` and `Hierarchy.TraceTest`, which are clauses of
`Wilson.ContinuumLimit`. The mass gap is NOT assumed.

Proof outline.
1. `centeredTrace ≠ 0`: otherwise `traceTwo` vanishes for `r > 0`
   (`linearInsertion`), contradicting `shortDistance` with `amplitudePositive`.
2. Its label is nonzero (`Reconstructed.injective`), so some smeared field
   `Θ_c(f)` is a nonzero operator (`Reconstructed.faithful`).
3. If every vector were a multiple of the vacuum `Ω`, then
   `Θ_c(f) = ⟪Ω, Θ_c(f) Ω⟫ • id = 0` (`TraceTest.centered`): contradiction.
   Hence there is `ψ ≠ 0` with `ψ ⟂ Ω`.
4. If the spectral measure of `ψ` were carried by `{0}`, its characteristic
   function would be constant, so `⟪ψ, U(x) ψ⟫ = ‖ψ‖²`, hence `U(x) ψ = ψ`
   (unitarity), hence `ψ ∈ ℂΩ` (`W0.uniqueVacuum`), hence `ψ = 0`.
   With `W0.positiveEnergy`, the spectral measure of `ψ` charges
   `forwardCone \ {0}`.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills.EX02
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The two insertion points of `traceTwo` are distinct for `r > 0`. -/
theorem timePair_separated {r : ℝ} (hr : 0 < r) :
    Hierarchy.timePair r ∈ WilsonFamily.separated 2 := by
  show Function.Injective (Hierarchy.timePair r).ofLp
  intro i j hij
  have ht := congrArg (fun p : Spacetime => p (Fin.last 3)) hij
  fin_cases i <;> fin_cases j <;>
    simp [Hierarchy.timePair, Fin.snoc, Fin.append, Fin.addCases] at ht ⊢ <;> linarith

/-- Step 1. -/
theorem centeredTrace_ne_zero (hT : T.TraceTest) : T.centeredTrace ≠ 0 := by
  intro h0
  have hzero : ∀ r : ℝ, 0 < r → T.traceTwo r = 0 := by
    intro r hr
    obtain ⟨L, hL⟩ := hT.linearInsertion (some T.selected) (n := 1) (Hierarchy.timePair r)
      (timePair_separated hr) (fun _ => ⟨4, T.centeredTrace⟩)
    have h := hL 0
    rw [map_zero] at h
    have hfun : (fun _ : Fin 2 => (⟨4, T.centeredTrace⟩ : Σ d, T.Field d)) =
        Fin.cons ⟨4, 0⟩ (fun _ : Fin 1 => (⟨4, T.centeredTrace⟩ : Σ d, T.Field d)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [h0]
    unfold Hierarchy.traceTwo
    rw [hfun, ← h]
  have hev : (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r) =ᶠ[𝓝[>] 0]
      (fun _ => (0 : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp [hzero r hr]
  have hlim := hT.shortDistance.congr' hev
  have heq := tendsto_nhds_unique hlim tendsto_const_nhds
  have hpos := hT.amplitudePositive
  have : ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact this heq

/-- Step 3: a nonzero state orthogonal to the vacuum. -/
theorem exists_orthogonal_state (hR : T.Reconstructed) (hT : T.TraceTest) :
    ∃ ψ : T.H.carrier, ψ ≠ 0 ∧ ⟪(T.theory.fields.vacuum : T.H.carrier), ψ⟫_ℂ = 0 := by
  set F := T.theory.fields with hF
  have hΩ : ‖(F.vacuum : T.H.carrier)‖ = 1 := hR.axioms.w1.domain.normalizedVacuum
  have hΩΩ : ⟪(F.vacuum : T.H.carrier), (F.vacuum : T.H.carrier)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩ]; simp
  by_contra hcon
  push Not at hcon
  have hspan : ∀ ψ : T.H.carrier,
      ψ = ⟪(F.vacuum : T.H.carrier), ψ⟫_ℂ • (F.vacuum : T.H.carrier) := by
    intro ψ
    by_contra hne
    apply hcon _ (sub_ne_zero.mpr hne)
    rw [inner_sub_right, inner_smul_right, hΩΩ, mul_one, sub_self]
  have hlabel : T.toLabel 4 T.centeredTrace ≠ 0 := by
    intro h
    apply centeredTrace_ne_zero T hT
    exact (hR.injective 4) (h.trans (map_zero _).symm)
  obtain ⟨f, hf⟩ := hR.faithful _ hlabel
  apply hf
  have hcent := hT.centered f
  apply LinearMap.ext
  intro d
  apply Subtype.ext
  have hd : d = ⟪(F.vacuum : T.H.carrier), (d : T.H.carrier)⟫_ℂ • F.vacuum :=
    Subtype.ext (hspan d)
  rw [hd, map_smul]
  have hv := hspan ((F.field (T.toLabel 4 T.centeredTrace) f F.vacuum : F.domain) : T.H.carrier)
  simp only [LinearMap.zero_apply, Submodule.coe_smul, Submodule.coe_zero]
  have hcent' : ⟪(F.vacuum : T.H.carrier),
      ((F.field (T.toLabel 4 T.centeredTrace) f F.vacuum : F.domain) : T.H.carrier)⟫_ℂ = 0 :=
    hcent
  rw [hv, hcent', zero_smul, smul_zero]

/-- Step 4 (core): the spectral measure of a nonzero state orthogonal to the vacuum
is not carried by `{0}`. -/
theorem diagonal_compl_zero_ne_zero (hR : T.Reconstructed)
    {ψ : T.H.carrier} (hψ : ψ ≠ 0)
    (horth : ⟪(T.theory.fields.vacuum : T.H.carrier), ψ⟫_ℂ = 0) :
    T.theory.energyMomentum.diagonal ψ {0}ᶜ ≠ 0 := by
  set A := T.theory with hA
  set μ := A.energyMomentum.diagonal ψ
  intro hμ
  have w0 := hR.axioms.w0
  have hae : ∀ᵐ y ∂μ, y = 0 := by
    rw [ae_iff]; exact hμ
  have hconst : ∀ x : Spacetime, charFun μ x = charFun μ 0 := by
    intro x
    rw [charFun_apply, charFun_apply]
    apply integral_congr_ae
    filter_upwards [hae] with y hy
    simp [hy]
  have hinner : ∀ x : Spacetime,
      ⟪ψ, A.translations.operator x ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    intro x
    rw [← w0.spectralRepresentation, hconst, w0.spectralRepresentation,
      A.translations.identity]
    rfl
  have hfix : ∀ x : Spacetime, A.translations.operator x ψ = ψ := by
    intro x
    have hn := A.translations.unitary x ψ
    have h2 : ‖A.translations.operator x ψ - ψ‖ ^ 2 = 0 := by
      have hre : RCLike.re ⟪A.translations.operator x ψ, ψ⟫_ℂ = ‖ψ‖ ^ 2 := by
        rw [← inner_conj_symm, hinner x, RCLike.conj_re, inner_self_eq_norm_sq]
      rw [@norm_sub_sq ℂ, hn, hre]
      ring
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  obtain ⟨c, hc⟩ := w0.uniqueVacuum ψ hfix
  have hΩ : ‖(A.fields.vacuum : T.H.carrier)‖ = 1 := hR.axioms.w1.domain.normalizedVacuum
  have hΩΩ : ⟪(A.fields.vacuum : T.H.carrier), (A.fields.vacuum : T.H.carrier)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩ]; simp
  rw [← hc, inner_smul_right, hΩΩ, mul_one] at horth
  apply hψ
  rw [← hc, horth, zero_smul]

theorem forwardCone_measurable : MeasurableSet forwardCone := by
  have hs : Continuous spatial := by
    unfold spatial
    fun_prop
  have ht : Continuous time := by
    unfold time
    fun_prop
  exact (isClosed_le (continuous_norm.comp hs) ht).measurableSet

/-- EX-02C, abstract form: an excited state exists, and its spectral measure charges
`forwardCone \ {0}`, so the positive-energy spectrum is nonempty. -/
theorem excited_state (hR : T.Reconstructed) (hT : T.TraceTest) :
    ∃ ψ : T.H.carrier, ψ ≠ 0 ∧ ⟪(T.theory.fields.vacuum : T.H.carrier), ψ⟫_ℂ = 0 ∧
      T.theory.energyMomentum.diagonal ψ (forwardCone ∩ {0}ᶜ) ≠ 0 ∧
      T.theory.energyMomentum.projection (forwardCone ∩ {0}ᶜ) ≠ 0 := by
  obtain ⟨ψ, hψ, horth⟩ := exists_orthogonal_state T hR hT
  set E := T.theory.energyMomentum
  have hne := diagonal_compl_zero_ne_zero T hR hψ horth
  have hm : MeasurableSet forwardCone := forwardCone_measurable
  have hm0 : MeasurableSet ({0}ᶜ : Set Spacetime) := (measurableSet_singleton 0).compl
  -- the spectral measure gives no mass outside the cone
  have hout : E.diagonal ψ forwardConeᶜ = 0 := by
    have h := E.diagonalIdentity hm.compl ψ
    rw [hR.axioms.w0.positiveEnergy] at h
    simp only [zero_apply, inner_zero_right, Complex.ofReal_eq_zero] at h
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
  have hdiag : E.diagonal ψ (forwardCone ∩ {0}ᶜ) ≠ 0 := by
    intro h0
    apply hne
    apply le_antisymm _ bot_le
    calc E.diagonal ψ {0}ᶜ
        ≤ E.diagonal ψ (forwardCone ∩ {0}ᶜ) + E.diagonal ψ forwardConeᶜ := by
          calc E.diagonal ψ {0}ᶜ
              ≤ E.diagonal ψ ((forwardCone ∩ {0}ᶜ) ∪ forwardConeᶜ) := by
                apply measure_mono
                intro y hy
                by_cases hc : y ∈ forwardCone
                · exact Or.inl ⟨hc, hy⟩
                · exact Or.inr hc
            _ ≤ _ := measure_union_le _ _
      _ = 0 := by rw [h0, hout, add_zero]
  refine ⟨ψ, hψ, horth, hdiag, ?_⟩
  intro hP
  apply hdiag
  have h := E.diagonalIdentity (hm.inter hm0) ψ
  rw [hP] at h
  simp only [zero_apply, inner_zero_right, Complex.ofReal_eq_zero] at h
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h

end YangMills.EX02
