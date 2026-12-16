import MassGapBridge.OSSharp

/-!
# Phase 2.5, step 4: totality of the OS vectors

* `tendsto_osAux_replicate`: with all Euclidean separations equal to `a`, the OS vector
  `osAux u (a, …, a)` tends to the word vector as `a → 0⁺` (the Cauchy kernel is an
  approximate identity: `∫ K_a(w) F(w) dw = ∫ K_1(v) F(a v) dv`).
* `topologicalClosure_span_osVec`: the OS vectors (all words, all positive separations,
  one per letter) span a **dense** subspace. Uses only the public W1 axioms
  `cyclicVacuum` (the domain is spanned by word vectors) and `denseDomain`.
* `eq_zero_of_orth_osCentVec`: a vector orthogonal to `Ω` and to every centered OS vector
  vanishes, i.e. the centered OS vectors are total in `Ω⊥`.

No field is applied outside its domain: the OS vectors are Bochner integrals of word vectors
with translated tests. Seed-independent; no TrainClustering, no 9F.

Scope: this is totality of the **time-smeared** OS vectors `osVec` (Euclidean separations
`a > 0`, tests smeared in real time). Totality of the **sharp-time** family `osSharp` is not
claimed (see the Phase 2.5 report for the precise missing statement).
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set Real YangMills YangMills.Hierarchy
  YangMillsMassGap MassGapBridge.Tube

/-! ## A. The Cauchy kernel as an approximate identity -/

theorem cauchyK_scale {a : ℝ} (ha : 0 < a) (v : ℝ) : cauchyK a (a * v) = a⁻¹ * cauchyK 1 v := by
  unfold cauchyK
  have : a ^ 2 + 4 * π ^ 2 * (a * v) ^ 2 = a ^ 2 * (1 ^ 2 + 4 * π ^ 2 * v ^ 2) := by ring
  rw [this]
  have h1 : (0 : ℝ) < 1 ^ 2 + 4 * π ^ 2 * v ^ 2 := by positivity
  field_simp

/-- `∫ K_a(w) • G(w) dw = ∫ K_1(v) • G(a v) dv`. -/
theorem integral_cauchyK_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : ℝ} (ha : 0 < a) (G : ℝ → E) :
    ∫ w, (cauchyK a w : ℂ) • G w = ∫ v, (cauchyK 1 v : ℂ) • G (a * v) := by
  have h := Measure.integral_comp_mul_left (fun w => (cauchyK a w : ℂ) • G w) a
  simp only [cauchyK_scale ha] at h
  have h2 : ∫ v, ((a⁻¹ * cauchyK 1 v : ℝ) : ℂ) • G (a * v) =
      (a⁻¹ : ℝ) • ∫ v, (cauchyK 1 v : ℂ) • G (a * v) := by
    rw [← integral_smul]
    congr 1
    funext v
    rw [ofReal_mul, mul_smul]
    rfl
  rw [h2, abs_of_pos (inv_pos.2 ha)] at h
  have := congrArg (fun x : E => (a : ℝ) • x) h
  simp only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul] at this
  exact this.symm

/-! ## B. OS vectors tend to word vectors -/

section Limit

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (u : List (T.labels.carrier × TestFunction))

include S in
theorem tendsto_osAux_replicate (l : ℕ) :
    ∀ (k : ℕ) (b₀ : Fin u.length → ℝ),
      Tendsto (fun p : ℝ × (Fin u.length → ℝ) => osAux A u (List.replicate l p.1) k p.2)
        (𝓝[>] 0 ×ˢ 𝓝 b₀) (𝓝 (wVec A u b₀)) := by
  obtain ⟨M, -, hM⟩ := exists_wVec_bound S u
  induction l with
  | zero =>
    intro k b₀
    exact ((continuous_wVec S u).tendsto b₀).comp tendsto_snd
  | succ l ih =>
    intro k b₀
    have hrep : ∀ a : ℝ, List.replicate (l + 1) a = a :: List.replicate l a := fun a => rfl
    -- rewrite eventually with the rescaled integral
    have hev : ∀ᶠ p : ℝ × (Fin u.length → ℝ) in 𝓝[>] 0 ×ˢ 𝓝 b₀,
        osAux A u (List.replicate (l + 1) p.1) k p.2 =
          ∫ v, (cauchyK 1 v : ℂ) • osAux A u (List.replicate l p.1) (k + 1)
            (p.2 + fun j => 2 * π * (p.1 * v) * rightInd k j) := by
      filter_upwards [prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp
      rw [hrep, osAux]
      exact integral_cauchyK_scale (G := fun w => osAux A u (List.replicate l p.1) (k + 1)
        (p.2 + fun j => 2 * π * w * rightInd k j)) hp.1
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    have hK1 := integrable_cauchyK (a := 1) one_pos
    have h0 : wVec A u b₀ = ∫ v, (cauchyK 1 v : ℂ) • wVec A u b₀ := by
      rw [integral_smul_const, integral_complex_ofReal, integral_cauchyK one_pos, ofReal_one,
        one_smul]
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun v => cauchyK 1 v * M) ?_ ?_
      (hK1.mul_const M) ?_
    · filter_upwards [prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp
      have hc := (osAux_props S u hM (List.replicate l p.1)
        (fun a ha => (List.eq_of_mem_replicate ha) ▸ hp.1) (k + 1)).1
      refine ((continuous_ofReal.comp (continuous_cauchyK one_pos)).smul
        (hc.comp ?_)).aestronglyMeasurable
      exact continuous_const.add (continuous_pi fun j => by fun_prop)
    · filter_upwards [prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp
      refine Eventually.of_forall fun v => ?_
      have hb := (osAux_props S u hM (List.replicate l p.1)
        (fun a ha => (List.eq_of_mem_replicate ha) ▸ hp.1) (k + 1)).2
      rw [norm_smul, norm_real, Real.norm_of_nonneg (cauchyK_nonneg one_pos v)]
      exact mul_le_mul_of_nonneg_left (hb _) (cauchyK_nonneg one_pos v)
    · refine Eventually.of_forall fun v => ?_
      refine Tendsto.const_smul ?_ _
      have hmap : Tendsto (fun p : ℝ × (Fin u.length → ℝ) =>
          (p.1, p.2 + fun j => 2 * π * (p.1 * v) * rightInd k j))
          (𝓝[>] 0 ×ˢ 𝓝 b₀) (𝓝[>] 0 ×ˢ 𝓝 b₀) := by
        refine tendsto_fst.prodMk ?_
        have hc : Continuous fun p : ℝ × (Fin u.length → ℝ) =>
            p.2 + fun j => 2 * π * (p.1 * v) * rightInd k j :=
          continuous_snd.add (continuous_pi fun j => by fun_prop)
        have h1 := hc.tendsto ((0 : ℝ), b₀)
        simp only [zero_mul, mul_zero] at h1
        have h2 : (b₀ + fun _ : Fin u.length => (0 : ℝ)) = b₀ := by funext j; simp
        rw [h2] at h1
        refine h1.mono_left ?_
        rw [nhds_prod_eq]
        exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
      exact (ih (k + 1) b₀).comp hmap

theorem wVec_zero : wVec A u 0 = (A.fields.vector u).1 := by
  have h : extShift (0 : Fin u.length → ℝ) = fun _ => 0 := by
    funext i; simp [extShift]
  rw [wVec, h, shiftWord_zero]

include S in
/-- **OS vectors with separations `a → 0⁺` tend to the word vector.** -/
theorem tendsto_osVec_replicate :
    Tendsto (fun a : ℝ => osVec A u (List.replicate u.length a)) (𝓝[>] 0)
      (𝓝 (A.fields.vector u).1) := by
  rw [← wVec_zero]
  have h := tendsto_osAux_replicate S u u.length 0 0
  exact h.comp (tendsto_id.prodMk tendsto_const_nhds)

end Limit

/-! ## C. Totality -/

section Totality

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- The admissible OS vectors: every word, one positive separation per letter. -/
def osSet (A : WightmanTheory H T.labels) : Set H.carrier :=
  {x | ∃ (u : List (T.labels.carrier × TestFunction)) (as : List ℝ),
    as.length = u.length ∧ (∀ a ∈ as, 0 < a) ∧ x = osVec A u as}

include S in
theorem vector_mem_closure_span_osSet (u : List (T.labels.carrier × TestFunction)) :
    (A.fields.vector u).1 ∈ (Submodule.span ℂ (osSet A)).topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  refine mem_closure_of_tendsto (tendsto_osVec_replicate S u) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact Submodule.subset_span ⟨u, _, List.length_replicate, fun b hb =>
    (List.eq_of_mem_replicate hb) ▸ ha, rfl⟩

include S in
/-- **Totality (success criterion C, time-smeared OS vectors).** The OS vectors span a dense
subspace of `H`. -/
theorem topologicalClosure_span_osSet :
    (Submodule.span ℂ (osSet A)).topologicalClosure = ⊤ := by
  have hsub : A.fields.domain ≤ (Submodule.span ℂ (osSet A)).topologicalClosure := by
    rw [S.axioms.w1.domain.cyclicVacuum, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact vector_mem_closure_span_osSet S w
  have hd : Dense ((Submodule.span ℂ (osSet A)).topologicalClosure : Set H.carrier) :=
    S.axioms.w1.domain.denseDomain.mono hsub
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  rw [Submodule.topologicalClosure_coe] at hd
  exact dense_closure.1 hd

include S in
/-- **Totality in `Ω⊥`.** A vector orthogonal to `Ω` and to every centered OS vector
`x − ⟨Ω, x⟩ Ω` vanishes. -/
theorem eq_zero_of_orth_osCentVec {ψ : H.carrier}
    (hΩ : inner ℂ ψ A.fields.vacuum.1 = 0)
    (h : ∀ x ∈ osSet A, inner ℂ ψ (x - inner ℂ A.fields.vacuum.1 x • A.fields.vacuum.1) = 0) :
    ψ = 0 := by
  have h' : ∀ x ∈ osSet A, inner ℂ ψ x = 0 := by
    intro x hx
    have := h x hx
    rwa [inner_sub_right, inner_smul_right, hΩ, mul_zero, sub_zero] at this
  have hle : Submodule.span ℂ (osSet A) ≤ LinearMap.ker ((innerSL ℂ ψ : H.carrier →L[ℂ] ℂ) : H.carrier →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]
    intro x hx
    simp [h' x hx]
  have hcl : (Submodule.span ℂ (osSet A)).topologicalClosure ≤ LinearMap.ker ((innerSL ℂ ψ : H.carrier →L[ℂ] ℂ) : H.carrier →ₗ[ℂ] ℂ) :=
    Submodule.topologicalClosure_minimal _ hle (ContinuousLinearMap.isClosed_ker _)
  rw [topologicalClosure_span_osSet S] at hcl
  have hψ : ψ ∈ LinearMap.ker ((innerSL ℂ ψ : H.carrier →L[ℂ] ℂ) : H.carrier →ₗ[ℂ] ℂ) := hcl Submodule.mem_top
  simpa using hψ

end Totality

end MassGapBridge.Euclid
