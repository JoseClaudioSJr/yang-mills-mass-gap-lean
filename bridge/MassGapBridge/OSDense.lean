import MassGapBridge.OSBump
import YM.Space.Configurations

/-!
# Phase 2.6, Mission A (part 3b): time-smeared OS vectors from shifted sharp ones

For a word `u`, separations `as` and `n : ℕ`, let

`V n t = osSharpB (bumpWord n t u) as t`   (`t : Fin u.length → ℝ`)

be the sharp OS vector whose letter `j` sits at real time `t j`, with test multiplied by the
time bump `σ n (time · - t j)`. For every OS vector `osVec v as'`:

* `inner_osVec_bump`: `⟨osVec v as', V n t⟩` is a half-sharp `wave` integral whose tensor test
  is the **unbumped** test times the product kernel `bK n (τ y) t`;
* `tendsto_Xi_osVec`: `∫ ⟨osVec v as', V n t⟩ dt → ⟨osVec v as', osVec u as⟩` (Fubini, then the
  approximate identity of `OSBump`, then dominated convergence).

Seed-independent.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set Real YangMills YangMills.Hierarchy
  YangMillsMassGap MassGapBridge.Tube

/-! ## A. Reindexing the half-sharp integral -/

section Cast

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- The half-sharp `wave` integral. -/
def halfI (n : ℕ) (L : Fin n → T.labels.carrier) (k : Fin n → TestFunction) (c : Fin n → ℝ)
    (o : Fin n → ℂ) : ℂ :=
  ∫ y : Points n, S.wave n (cfg (scaleL n c y) 0 o) (spatialPoints y) L * tensorTest k y

theorem halfI_cast {n n' : ℕ} (h : n = n') (L : Fin n' → T.labels.carrier)
    (k : Fin n' → TestFunction) (c : Fin n' → ℝ) (o : Fin n' → ℂ) :
    halfI S n' L k c o =
      halfI S n (L ∘ Fin.cast h) (k ∘ Fin.cast h) (c ∘ Fin.cast h) (o ∘ Fin.cast h) := by
  subst h; rfl

end Cast

/-! ## B. The bumped half-sharp integrand -/

section Bumped

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (v u : List (T.labels.carrier × TestFunction))

theorem length_leftWord : (leftWord A v).length = v.length := by simp [leftWord, adjWord]

theorem length_jWord_bump (n : ℕ) (t : ℕ → ℝ) :
    (jWord v u (A := A)).length = (jWord v (bumpWord n t u) (A := A)).length := by
  simp [length_jWord]

/-- Real times of the right letters of a joint configuration. -/
def tauR (y : Points (jWord v u (A := A)).length) : Fin u.length → ℝ :=
  fun j => time (y.ofLp (Fin.cast (length_jWord v u).symm (Fin.natAdd v.length j)))

theorem labels_bump (n : ℕ) (t : ℕ → ℝ) :
    wLabels (jWord v (bumpWord n t u) (A := A)) ∘ Fin.cast (length_jWord_bump v u n t) =
      wLabels (jWord v u (A := A)) := by
  funext p
  simp only [Function.comp, wLabels, List.get_eq_getElem, Fin.val_cast, List.getElem_append,
    length_bumpWord]
  split_ifs with h
  · rfl
  · rw [getElem_bumpWord]

theorem tests_bump (n : ℕ) (t : ℕ → ℝ) (p : Fin (jWord v u (A := A)).length) (z : Spacetime) :
    (wTests (jWord v (bumpWord n t u) (A := A)) ∘ Fin.cast (length_jWord_bump v u n t)) p z =
      wTests (jWord v u (A := A)) p z *
        (if v.length ≤ (p : ℕ) then ((σb n (time z - t (p - v.length)) : ℝ) : ℂ) else 1) := by
  have hl := length_leftWord (A := A) v
  simp only [Function.comp, wTests, List.get_eq_getElem, Fin.val_cast, List.getElem_append]
  split_ifs with h1 h2 h2
  · omega
  · simp
  · simp only [getElem_bumpWord, bumpT_apply, hl]; ring
  · omega

theorem tensor_bump (n : ℕ) (t : Fin u.length → ℝ) (y : Points (jWord v u (A := A)).length) :
    tensorTest (wTests (jWord v (bumpWord n (extShift t) u) (A := A)) ∘
        Fin.cast (length_jWord_bump v u n (extShift t))) y =
      tensorTest (wTests (jWord v u (A := A))) y * (bK n (tauR v u y) t : ℂ) := by
  unfold tensorTest
  simp_rw [tests_bump v u n (extShift t)]
  rw [Finset.prod_mul_distrib]
  congr 1
  set G : ℕ → ℂ := fun q => if hq : q < (jWord v u (A := A)).length then
    ((σb n (time (y.ofLp ⟨q, hq⟩) - extShift t (q - v.length)) : ℝ) : ℂ) else 1 with hGdef
  have h1 : ∀ p : Fin (jWord v u (A := A)).length, (if v.length ≤ (p : ℕ) then
      ((σb n (time (y.ofLp p) - extShift t (p - v.length)) : ℝ) : ℂ) else 1) =
      (if v.length ≤ (p : ℕ) then G p else 1) := by
    intro p
    split_ifs
    · simp only [hGdef, dif_pos p.isLt, Fin.eta]
    · rfl
  rw [Finset.prod_congr rfl fun p _ => h1 p, prod_ite_ge (length_jWord v u) G]
  unfold bK
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : v.length + (j : ℕ) < (jWord v u (A := A)).length := by
    have := length_jWord (A := A) v u; omega
  simp only [hGdef, dif_pos hj, tauR]
  have e1 : (⟨v.length + (j : ℕ), hj⟩ : Fin (jWord v u (A := A)).length) =
      Fin.cast (length_jWord v u).symm (Fin.natAdd v.length j) := Fin.ext (by simp)
  have e2 : extShift t (v.length + (j : ℕ) - v.length) = t j := by
    simp [extShift]
  rw [e1, e2]

/-- The half-sharp `wave` at right real times `t`. -/
def Wf (as' as : List ℝ) (y : Points (jWord v u (A := A)).length) (t : Fin u.length → ℝ) : ℂ :=
  S.wave _ (cfg (scaleL _ (fun j => wt v.length 1 0 j) y) 0
      (fun p => osOff v.length (fun _ => 0) (extShift t) as' as p))
    (spatialPoints y) (wLabels (jWord v u (A := A)))

/-- **Bumped half-sharp scalar.** -/
theorem inner_osVec_bump (as' as : List ℝ) (hlen' : as'.length = v.length)
    (hlen : as.length = u.length) (has' : ∀ a ∈ as', 0 < a) (has : ∀ a ∈ as, 0 < a)
    (n : ℕ) (t : Fin u.length → ℝ) :
    inner ℂ (osVec A v as') (osSharpB A (bumpWord n (extShift t) u) as (extShift t)) =
      ∫ y, Wf S v u as' as y t *
        (tensorTest (wTests (jWord v u (A := A))) y * (bK n (tauR v u y) t : ℂ)) := by
  have h1 := inner_osAux_osSharpB S v (bumpWord n (extShift t) u) as' as hlen'
    (by simp [hlen]) has' has (fun _ => 0) (extShift t)
  have e : osVec A v as' = osAux A v as' 0 (fun j => (fun _ : ℕ => (0 : ℝ)) j) := rfl
  rw [e, h1]
  change halfI S _ (wLabels (jWord v (bumpWord n (extShift t) u) (A := A)))
    (wTests (jWord v (bumpWord n (extShift t) u) (A := A))) (fun j => wt v.length 1 0 j)
    (fun p => osOff v.length (fun _ => 0) (extShift t) as' as p) = _
  rw [halfI_cast S (length_jWord_bump v u n (extShift t)), labels_bump]
  unfold halfI
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [tensor_bump]
  rfl

end Bumped

/-! ## C. Fubini and the limit `n → ∞` -/

section Limit

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (v u : List (T.labels.carrier × TestFunction))

theorem continuous_osOff_extShift (as' as : List ℝ) (m q : ℕ) :
    Continuous fun t : Fin u.length → ℝ => osOff m (fun _ => 0) (extShift t) as' as q := by
  unfold osOff offN extShift
  split_ifs <;> fun_prop

theorem continuous_tauR : Continuous (tauR (A := A) v u) := by
  unfold tauR
  refine continuous_pi fun j => ?_
  simp only [time]
  fun_prop

theorem continuous_tensorTest {n : ℕ} (k : Fin n → TestFunction) :
    Continuous (tensorTest k) := by
  unfold tensorTest
  refine continuous_finsetProd _ fun i _ => (k i).continuous.comp ?_
  fun_prop

theorem cfg_tauR (as' as : List ℝ) (y : Points (jWord v u (A := A)).length) :
    cfg (scaleL _ (fun j => wt v.length 1 0 j) y) 0
        (fun p => osOff v.length (fun _ => 0) (extShift (tauR v u y)) as' as p) =
      cfg y 0 (fun p => osOff v.length (fun _ => 0) (fun _ => 0) as' as p) := by
  funext p
  simp only [cfg, scaleL_apply, time_tscL, zero_mul, add_zero, osOff, offN, wt]
  by_cases hp : (p : ℕ) < v.length
  · simp [hp]
  · have hq : (p : ℕ) - v.length < u.length := by
      have := p.isLt; have h2 := length_jWord (A := A) v u; omega
    simp only [hp, if_false, zero_mul, ofReal_zero, zero_add, extShift, dif_pos hq, tauR]
    have e : Fin.cast (length_jWord v u).symm (Fin.natAdd v.length ⟨(p : ℕ) - v.length, hq⟩) = p :=
      Fin.ext (by simp; omega)
    rw [e]

theorem continuous_Wf_left (as' as : List ℝ) {δ : ℝ}
    (hsep : ∀ t : Fin u.length → ℝ, Separated
      (fun p : Fin (jWord v u (A := A)).length =>
        osOff v.length (fun _ => 0) (extShift t) as' as p) δ)
    (y : Points (jWord v u (A := A)).length) :
    Continuous fun t : Fin u.length → ℝ => Wf S v u as' as y t := by
  have hc := S.continuous _ (wLabels (jWord v u (A := A)))
  refine hc.comp_continuous (f := fun t : Fin u.length → ℝ =>
    (cfg (scaleL _ (fun j => wt v.length 1 0 j) y) 0
      (fun q => osOff v.length (fun _ => 0) (extShift t) as' as q), spatialPoints y)) ?_
    fun t => ⟨cfg_zero_mem_orderedTube _ (hsep t), trivial⟩
  refine Continuous.prodMk ?_ continuous_const
  refine continuous_pi fun j => ?_
  simp only [cfg]
  exact continuous_const.add (continuous_osOff_extShift u as' as v.length (j : ℕ))

theorem continuous_Wf (as' as : List ℝ) {δ : ℝ}
    (hsep : ∀ t : Fin u.length → ℝ, Separated
      (fun p : Fin (jWord v u (A := A)).length =>
        osOff v.length (fun _ => 0) (extShift t) as' as p) δ) :
    Continuous fun p : (Fin u.length → ℝ) × Points (jWord v u (A := A)).length =>
      Wf S v u as' as p.2 p.1 := by
  set N := (jWord v u (A := A)).length
  haveI : ContinuousSMul ℝ (Points N) := IsBoundedSMul.continuousSMul
  have hc := S.continuous N (wLabels (jWord v u (A := A)))
  refine hc.comp_continuous (f := fun p : (Fin u.length → ℝ) × Points N =>
    (cfg (scaleL _ (fun j => wt v.length 1 0 j) p.2) 0
      (fun q => osOff v.length (fun _ => 0) (extShift p.1) as' as q), spatialPoints p.2)) ?_
    fun p => ⟨cfg_zero_mem_orderedTube _ (hsep p.1), trivial⟩
  have hsc : Continuous fun y : Points N => scaleL N (fun j => wt v.length 1 0 j) y :=
    LinearMap.continuous_of_finiteDimensional _
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun j => ?_
    simp only [cfg, time]
    have h1 := (continuous_osOff_extShift u as' as v.length (j : ℕ)).comp
      (continuous_fst (X := Fin u.length → ℝ) (Y := Points N))
    have h2 : Continuous fun p : (Fin u.length → ℝ) × Points N =>
        ((scaleL N (fun j => wt v.length 1 0 j) p.2).ofLp j) timeAxis :=
      (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis).comp
        ((PiLp.continuous_apply 2 _ j).comp (hsc.comp continuous_snd))
    exact ((continuous_ofReal.comp h2).add continuous_const).add h1
  · refine continuous_pi fun j => ?_
    simp only [spatialPoints, spatial]
    fun_prop

include S in
/-- **Limit of the bumped sharp scalars**: integrability in `t` for each `n`, and convergence to
the time-smeared Gram element. -/
theorem tendsto_Xi_osVec (as' as : List ℝ) (hlen' : as'.length = v.length)
    (hlen : as.length = u.length) (has' : ∀ a ∈ as', 0 < a) (has : ∀ a ∈ as, 0 < a) :
    (∀ n : ℕ, Integrable (fun t : Fin u.length → ℝ =>
      inner ℂ (osVec A v as') (osSharpB A (bumpWord n (extShift t) u) as (extShift t)))) ∧
    Tendsto (fun n : ℕ => ∫ t : Fin u.length → ℝ,
      inner ℂ (osVec A v as') (osSharpB A (bumpWord n (extShift t) u) as (extShift t)))
      atTop (𝓝 (inner ℂ (osVec A v as') (osVec A u as))) := by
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
  -- the integrand on the product space `t × y`
  set F : ℕ → (Fin u.length → ℝ) × Points N → ℂ := fun n p =>
    Wf S v u as' as p.2 p.1 * (Tt p.2 * (bK n (tauR v u p.2) p.1 : ℂ)) with hFdef
  have hFc : ∀ n, Continuous (F n) := fun n => by
    have hK := (continuous_bK n).comp ((hτc.comp continuous_snd).prodMk continuous_fst)
    exact hWc.mul ((hTc.comp continuous_snd).mul (continuous_ofReal.comp hK))
  have hgc : ∀ n, Continuous fun p : (Fin u.length → ℝ) × Points N =>
      B * (‖Tt p.2‖ * bK n (tauR v u p.2) p.1) := fun n => by
    have hK := (continuous_bK n).comp ((hτc.comp continuous_snd).prodMk continuous_fst)
    exact continuous_const.mul ((hTc.comp continuous_snd).norm.mul hK)
  have hgint : ∀ n, Integrable (fun p : (Fin u.length → ℝ) × Points N =>
      B * (‖Tt p.2‖ * bK n (tauR v u p.2) p.1)) (volume.prod volume) := by
    intro n
    rw [integrable_prod_iff' (hgc n).aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · exact ((integrable_bK n (tauR v u y)).const_mul ‖Tt y‖).const_mul B
    · have he : (fun y : Points N => ∫ t, ‖B * (‖Tt y‖ * bK n (tauR v u y) t)‖) =
          fun y => B * ‖Tt y‖ := by
        funext y
        have hnn : ∀ t, ‖B * (‖Tt y‖ * bK n (tauR v u y) t)‖ = B * ‖Tt y‖ * bK n (tauR v u y) t :=
          fun t => by
            rw [Real.norm_of_nonneg (mul_nonneg hB0 (mul_nonneg (norm_nonneg _)
              (bK_nonneg n _ t)))]
            ring
        simp_rw [hnn]
        rw [integral_const_mul, integral_bK, mul_one]
      rw [he]
      exact hT.norm.const_mul B
  have hFint : ∀ n, Integrable (F n) (volume.prod volume) := fun n =>
    (hgint n).mono' (hFc n).aestronglyMeasurable (Eventually.of_forall fun p => by
      simp only [hFdef, norm_mul, norm_real, Real.norm_of_nonneg (bK_nonneg n _ _)]
      calc ‖Wf S v u as' as p.2 p.1‖ * (‖Tt p.2‖ * bK n (tauR v u p.2) p.1)
          ≤ B * (‖Tt p.2‖ * bK n (tauR v u p.2) p.1) :=
            mul_le_mul_of_nonneg_right (hWb _ _)
              (mul_nonneg (norm_nonneg _) (bK_nonneg n _ _))
        _ = B * (‖Tt p.2‖ * bK n (tauR v u p.2) p.1) := rfl)
  have hinner : ∀ n (t : Fin u.length → ℝ),
      inner ℂ (osVec A v as') (osSharpB A (bumpWord n (extShift t) u) as (extShift t)) =
        ∫ y, F n (t, y) := fun n t =>
    inner_osVec_bump S v u as' as hlen' hlen has' has n t
  refine ⟨fun n => ?_, ?_⟩
  · have := (hFint n).integral_prod_left
    exact this.congr (Eventually.of_forall fun t => (hinner n t).symm)
  -- Fubini
  set G : ℕ → Points N → ℂ := fun n y => ∫ t, Wf S v u as' as y t * (bK n (tauR v u y) t : ℂ)
    with hGdef
  have hswap : ∀ n, ∫ t : Fin u.length → ℝ,
      inner ℂ (osVec A v as') (osSharpB A (bumpWord n (extShift t) u) as (extShift t)) =
        ∫ y, Tt y * G n y := by
    intro n
    simp_rw [hinner n]
    rw [integral_integral_swap (f := fun t y => F n (t, y)) (hFint n)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hGdef, hFdef]
    rw [← integral_const_mul]
    congr 1
    funext t
    ring
  simp_rw [hswap]
  -- identification of the limit
  have hlimval : inner ℂ (osVec A v as') (osVec A u as) =
      ∫ y, Tt y * Wf S v u as' as y (tauR v u y) := by
    have h := inner_osAux_tube' S v u as' as hlen' hlen has' has (fun _ => 0) (fun _ => 0)
    have e : osVec A v as' = osAux A v as' 0 (fun j => (fun _ : ℕ => (0 : ℝ)) j) := rfl
    have e' : osVec A u as = osAux A u as 0 (fun j => (fun _ : ℕ => (0 : ℝ)) j) := rfl
    rw [e, e', h]
    unfold tubeInt
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Wf, cfg_tauR]
    rw [mul_comm]
  rw [hlimval]
  refine tendsto_integral_of_dominated_convergence (fun y => B * ‖Tt y‖) (fun n => ?_)
    (hT.norm.const_mul B) (fun n => Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_)
  · have hm : AEStronglyMeasurable (fun p : Points N × (Fin u.length → ℝ) =>
        Wf S v u as' as p.1 p.2 * (bK n (tauR v u p.1) p.2 : ℂ)) (volume.prod volume) := by
      have hK := (continuous_bK n).comp ((hτc.comp continuous_fst).prodMk continuous_snd)
      exact ((hWc.comp continuous_swap).mul (continuous_ofReal.comp hK)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun y => G n y) volume := hm.integral_prod_right'
    exact hTc.aestronglyMeasurable.mul h2
  · rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_integral_le_of_norm_le ((integrable_bK n (tauR v u y)).const_mul B)
      (Eventually.of_forall fun t => ?_)).trans ?_
    · rw [norm_mul, norm_real, Real.norm_of_nonneg (bK_nonneg n _ _)]
      exact mul_le_mul_of_nonneg_right (hWb y t) (bK_nonneg n _ _)
    · rw [integral_const_mul, integral_bK, mul_one]
  · have hWt : Continuous fun t : Fin u.length → ℝ => Wf S v u as' as y t :=
      continuous_Wf_left S v u as' as hsep y
    exact (tendsto_integral_mul_bK hWt (hWb y) (tauR v u y)).const_mul (Tt y)

end Limit

/-! ## D. Uniform bound on the bumped sharp vectors -/

section Norm

theorem mp_points (N : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin N → Spacetime)).symm volume volume :=
  YM.Points.volume_product N

/-- `∫` over `Points N` of a product of one-point functions. -/
theorem integral_points_prod {N : ℕ} (G : Fin N → Spacetime → ℝ) :
    ∫ y : Points N, ∏ p, G p (y.ofLp p) = ∏ p, ∫ z, G p z := by
  have h1 := (mp_points N).integral_comp' (fun x : Fin N → Spacetime => ∏ p, G p (x p))
  have h2 := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (μ := fun _ : Fin N => (volume : Measure Spacetime)) G
  rw [← volume_pi] at h2
  exact h1.trans h2

theorem integrable_points_prod {N : ℕ} (G : Fin N → Spacetime → ℝ) (hG : ∀ p, Integrable (G p)) :
    Integrable (fun y : Points N => ∏ p, G p (y.ofLp p)) := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin N => (volume : Measure Spacetime))
    (f := G) hG
  rw [← volume_pi] at h
  exact ((mp_points N).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).2 h

theorem integrable_onePt (n : ℕ) (h : TestFunction) (s : ℝ) :
    Integrable (fun z : Spacetime => ‖h z‖ * σb n (time z - s)) := by
  obtain ⟨Cσ, hCσ⟩ := (continuous_σb n).bounded_above_of_compact_support (hasCompactSupport_σb n)
  have hc : Continuous fun z : Spacetime => ‖h z‖ * σb n (time z - s) := by
    refine h.continuous.norm.mul ((continuous_σb n).comp ?_)
    simp only [time]; fun_prop
  refine Integrable.mono' (h.integrable.norm.mul_const Cσ) hc.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (σb_nonneg n _))]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have := hCσ (time z - s)
  rwa [Real.norm_of_nonneg (σb_nonneg n _)] at this

/-- Letter index of a position of `adj(w)ʳᵉᵛ ++ w`. -/
def jIdx (l p : ℕ) : ℕ := if p < l then l - 1 - p else p - l

theorem prod_jIdx {N l : ℕ} (h : N = l + l) (F : ℕ → ℝ) :
    ∏ p : Fin N, F (jIdx l p) = (∏ j : Fin l, F j) ^ 2 := by
  subst h
  rw [Fin.prod_univ_add, sq]
  congr 1
  · have h1 : ∀ i : Fin l, F (jIdx l (Fin.castAdd l i : Fin (l + l))) = F (Fin.revPerm i) := by
      intro i
      simp [jIdx, Fin.coe_castAdd, Fin.revPerm_apply, Fin.val_rev]
      congr 1; omega
    rw [Finset.prod_congr rfl fun i _ => h1 i]
    exact Equiv.prod_comp Fin.revPerm (fun i : Fin l => F i)
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [jIdx, Fin.coe_natAdd]

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (u : List (T.labels.carrier × TestFunction))

/-- The sharp `wave` integral (Gram form). -/
def sharpI (n : ℕ) (L : Fin n → T.labels.carrier) (k : Fin n → TestFunction) (o : Fin n → ℂ) : ℂ :=
  ∫ y : Points n, S.wave n o (spatialPoints y) L * tensorTest k y

theorem sharpI_cast {n n' : ℕ} (h : n = n') (L : Fin n' → T.labels.carrier)
    (k : Fin n' → TestFunction) (o : Fin n' → ℂ) :
    sharpI S n' L k o = sharpI S n (L ∘ Fin.cast h) (k ∘ Fin.cast h) (o ∘ Fin.cast h) := by
  subst h; rfl

theorem length_jWord_bump2 (n : ℕ) (t : ℕ → ℝ) :
    (jWord u u (A := A)).length = (jWord (bumpWord n t u) (bumpWord n t u) (A := A)).length := by
  simp [leftWord, adjWord]

theorem labels_bump2 (n : ℕ) (t : ℕ → ℝ) :
    wLabels (jWord (bumpWord n t u) (bumpWord n t u) (A := A)) ∘
        Fin.cast (length_jWord_bump2 u n t) = wLabels (jWord u u (A := A)) := by
  funext p
  simp only [Function.comp, wLabels, List.get_eq_getElem, Fin.val_cast, leftWord, adjWord,
    List.getElem_append, List.getElem_map, List.length_map, List.getElem_reverse,
    List.length_reverse, length_bumpWord]
  split_ifs <;> simp [getElem_bumpWord]

theorem conjugateTest_apply (f : TestFunction) (z : Spacetime) :
    conjugateTest f z = (starRingEnd ℂ) (f z) := rfl

theorem tests_bump2 (n : ℕ) (t : ℕ → ℝ) (p : Fin (jWord u u (A := A)).length) (z : Spacetime) :
    (wTests (jWord (bumpWord n t u) (bumpWord n t u) (A := A)) ∘
        Fin.cast (length_jWord_bump2 u n t)) p z =
      wTests (jWord u u (A := A)) p z * ((σb n (time z - t (jIdx u.length p)) : ℝ) : ℂ) := by
  simp only [Function.comp, wTests, List.get_eq_getElem, Fin.val_cast, leftWord, adjWord,
    List.getElem_append, List.getElem_map, List.length_map, List.getElem_reverse,
    List.length_reverse, length_bumpWord, jIdx]
  split_ifs with h1
  · simp only [getElem_bumpWord, conjugateTest_apply, bumpT_apply, map_mul, conj_ofReal]
    ring
  · simp only [getElem_bumpWord, bumpT_apply]
    ring

theorem norm_wTests_jWord (p : Fin (jWord u u (A := A)).length) (z : Spacetime)
    (hp : jIdx u.length p < u.length) :
    ‖wTests (jWord u u (A := A)) p z‖ = ‖(u[jIdx u.length p]'hp).2 z‖ := by
  simp only [wTests, List.get_eq_getElem, leftWord, adjWord, List.getElem_append,
    List.getElem_map, List.length_map, List.getElem_reverse, List.length_reverse, jIdx] at hp ⊢
  split_ifs with h1
  · simp [conjugateTest_apply]
  · rfl

theorem jIdx_lt (p : Fin (jWord u u (A := A)).length) : jIdx u.length p < u.length := by
  have h1 := p.isLt
  have h2 := length_jWord (A := A) u u
  unfold jIdx; split_ifs <;> omega

/-- Time-bump `L¹` profile of letter `j`. -/
def aB (n : ℕ) (j : Fin u.length) (s : ℝ) : ℝ := ∫ z, ‖(u[j]).2 z‖ * σb n (time z - s)

theorem aB_nonneg (n : ℕ) (j : Fin u.length) (s : ℝ) : 0 ≤ aB u n j s :=
  integral_nonneg fun z => mul_nonneg (norm_nonneg _) (σb_nonneg n _)

theorem integrable_aB_and (n : ℕ) (h : TestFunction) :
    Integrable (fun p : ℝ × Spacetime => ‖h p.2‖ * σb n (time p.2 - p.1)) (volume.prod volume) := by
  have hc : Continuous fun p : ℝ × Spacetime => ‖h p.2‖ * σb n (time p.2 - p.1) := by
    refine (h.continuous.comp continuous_snd).norm.mul ((continuous_σb n).comp ?_)
    simp only [time]; fun_prop
  rw [integrable_prod_iff' hc.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun z => ?_, ?_⟩
  · exact ((integrable_σb n).comp_sub_left (time z)).const_mul ‖h z‖
  · have he : (fun z : Spacetime => ∫ s, ‖‖h z‖ * σb n (time z - s)‖) = fun z => ‖h z‖ := by
      funext z
      have hnn : ∀ s, ‖‖h z‖ * σb n (time z - s)‖ = ‖h z‖ * σb n (time z - s) := fun s =>
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (σb_nonneg n _))
      simp_rw [hnn]
      rw [integral_const_mul, integral_sub_left_eq_self (σb n) volume (time z), integral_σb, mul_one]
    rw [he]
    exact h.integrable.norm

theorem integrable_aB (n : ℕ) (j : Fin u.length) : Integrable (aB u n j) :=
  (integrable_aB_and n (u[j]).2).integral_prod_left

theorem integral_aB (n : ℕ) (j : Fin u.length) : ∫ s, aB u n j s = ∫ z, ‖(u[j]).2 z‖ := by
  have h := integral_integral_swap (f := fun s z => ‖(u[j]).2 z‖ * σb n (time z - s))
    (integrable_aB_and n (u[j]).2)
  unfold aB
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [integral_const_mul, integral_sub_left_eq_self (σb n) volume (time z), integral_σb, mul_one]

include S in
/-- **Uniform norm bound** for bumped shifted sharp vectors. -/
theorem exists_norm_bump_le (as : List ℝ) (hlen : as.length = u.length) (has : ∀ a ∈ as, 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) (t : Fin u.length → ℝ),
      ‖osSharpB A (bumpWord n (extShift t) u) as (extShift t)‖ ≤
        M * ∏ j : Fin u.length, aB u n j (t j) := by
  obtain ⟨δ0, hδ0, hle0⟩ := exists_lower_bound as has
  obtain ⟨K, mm, hK, hbd⟩ := wave_sep_bound_unif S (wLabels (jWord u u (A := A)))
  set B := K * (min δ0 1)⁻¹ ^ mm with hBdef
  have hB0 : 0 ≤ B := mul_nonneg hK (pow_nonneg (inv_nonneg.2 (le_min hδ0.le zero_le_one)) _)
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, fun n t => ?_⟩
  set w := bumpWord n (extShift t) u with hwdef
  have hwl : as.length = w.length := by simp [hwdef, hlen]
  have hin := inner_osSharpB S w w as as hwl hwl has has (extShift t) (extShift t)
  have hsep := osOff_separated_le (A := A) u u as as hlen hlen hδ0 (fun a ha => by
    rcases List.mem_append.1 ha with h | h <;> exact hle0 a h) (extShift t) (extShift t)
  have hP : 0 ≤ ∏ j : Fin u.length, aB u n j (t j) :=
    Finset.prod_nonneg fun j _ => aB_nonneg u n j _
  have hsq : ‖osSharpB A w as (extShift t)‖ ^ 2 ≤ B * (∏ j : Fin u.length, aB u n j (t j)) ^ 2 := by
    have h1 : ‖osSharpB A w as (extShift t)‖ ^ 2 =
        ‖inner ℂ (osSharpB A w as (extShift t)) (osSharpB A w as (extShift t))‖ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [h1, hin]
    change ‖sharpI S _ (wLabels (jWord w w (A := A))) (wTests (jWord w w (A := A)))
      (fun p : Fin (jWord w w (A := A)).length => osOff w.length (extShift t) (extShift t) as as p)‖
        ≤ _
    rw [sharpI_cast S (length_jWord_bump2 u n (extShift t)), labels_bump2]
    unfold sharpI
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ y : Points (jWord u u (A := A)).length,
        ‖S.wave _ ((fun p : Fin (jWord w w (A := A)).length =>
            osOff w.length (extShift t) (extShift t) as as p) ∘
            Fin.cast (length_jWord_bump2 u n (extShift t))) (spatialPoints y)
            (wLabels (jWord u u (A := A))) *
          tensorTest (wTests (jWord w w (A := A)) ∘ Fin.cast (length_jWord_bump2 u n (extShift t))) y‖
          ≤ B * ∏ p, ‖wTests (jWord u u (A := A)) p (y.ofLp p)‖ *
              σb n (time (y.ofLp p) - extShift t (jIdx u.length p)) := by
      intro y
      rw [norm_mul]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) hB0
      · have hb := hbd ((fun p : Fin (jWord w w (A := A)).length =>
            osOff w.length (extShift t) (extShift t) as as p) ∘
            Fin.cast (length_jWord_bump2 u n (extShift t))) δ0 ?_ (scaleL _ 0 y)
        · rw [cfg_scaleL_zero, spatialPoints_scaleL] at hb
          exact hb
        · convert hsep using 1
          funext p
          simp [hwdef]
      · unfold tensorTest
        rw [norm_prod]
        refine le_of_eq (Finset.prod_congr rfl fun p _ => ?_)
        rw [tests_bump2, norm_mul, norm_real, Real.norm_of_nonneg (σb_nonneg n _)]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _) ?_
      (Eventually.of_forall hpt)).trans ?_
    · refine Integrable.const_mul ?_ B
      exact integrable_points_prod (fun p z => ‖wTests (jWord u u (A := A)) p z‖ *
        σb n (time z - extShift t (jIdx u.length p))) fun p => integrable_onePt n _ _
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hB0
      rw [integral_points_prod (fun p z => ‖wTests (jWord u u (A := A)) p z‖ *
        σb n (time z - extShift t (jIdx u.length p)))]
      set F : ℕ → ℝ := fun q => if hq : q < u.length then aB u n ⟨q, hq⟩ (t ⟨q, hq⟩) else 1
        with hFdef
      have hF : ∀ p : Fin (jWord u u (A := A)).length,
          ∫ z, ‖wTests (jWord u u (A := A)) p z‖ * σb n (time z - extShift t (jIdx u.length p)) =
            F (jIdx u.length p) := by
        intro p
        have hp := jIdx_lt u (A := A) p
        simp only [hFdef, dif_pos hp, aB, extShift, dif_pos hp]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only
        rw [norm_wTests_jWord u p z hp]
        rfl
      rw [Finset.prod_congr rfl fun p _ => hF p,
        prod_jIdx (by rw [length_jWord]) F]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [hFdef, j.isLt]
  have hsq' : ‖osSharpB A w as (extShift t)‖ ≤ Real.sqrt (B * (∏ j, aB u n j (t j)) ^ 2) :=
    Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul hB0, Real.sqrt_sq hP] at hsq'
  exact hsq'

end Norm

/-! ## E. Totality of the sharp-time OS vectors (Mission A) -/

section Totality

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- The time-zero sharp OS vectors: every word, one positive separation per letter. -/
def osSharpSet (A : WightmanTheory H T.labels) : Set H.carrier :=
  {x | ∃ (u : List (T.labels.carrier × TestFunction)) (as : List ℝ),
    as.length = u.length ∧ (∀ a ∈ as, 0 < a) ∧ x = osSharp A u as}

/-- Abstract density step: a dominated family of vectors whose integrals against a dense set
converge to `x`, and which is orthogonal to `ψ`, forces `ψ ⊥ x`. -/
theorem inner_eq_zero_of_dense_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [MeasureSpace ι] (D : Set E) (V : ℕ → ι → E) (a : ℕ → ι → ℝ) (x : E)
    (M C0 : ℝ) (ha : ∀ n, Integrable (a n)) (hai : ∀ n, ∫ t, a n t = C0)
    (hV : ∀ n t, ‖V n t‖ ≤ M * a n t)
    (hint : ∀ φ ∈ D, ∀ n, Integrable (fun t => inner ℂ φ (V n t)))
    (hlim : ∀ φ ∈ D, Tendsto (fun n => ∫ t, inner ℂ φ (V n t)) atTop (𝓝 (inner ℂ φ x)))
    (ψ : E) (hψD : ψ ∈ closure D) (hψ : ∀ n t, inner ℂ ψ (V n t) = 0) :
    inner ℂ ψ x = 0 := by
  have hbound : ∀ φ ∈ D, ‖inner ℂ φ x‖ ≤ ‖φ - ψ‖ * (M * C0) := by
    intro φ hφ
    refine le_of_tendsto (hlim φ hφ).norm (Eventually.of_forall fun n => ?_)
    have hpt : ∀ t, ‖inner ℂ φ (V n t)‖ ≤ ‖φ - ψ‖ * M * a n t := by
      intro t
      have he : inner ℂ φ (V n t) = inner ℂ (φ - ψ) (V n t) := by
        rw [inner_sub_left, hψ n t, sub_zero]
      rw [he, mul_assoc]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hV n t) (norm_nonneg _))
    calc ‖∫ t, inner ℂ φ (V n t)‖ ≤ ∫ t, ‖φ - ψ‖ * M * a n t :=
          norm_integral_le_of_norm_le ((ha n).const_mul _) (Eventually.of_forall hpt)
      _ = ‖φ - ψ‖ * (M * C0) := by rw [integral_const_mul, hai]; ring
  obtain ⟨φ, hφmem, hφlim⟩ := mem_closure_iff_seq_limit.1 hψD
  have h1 : Tendsto (fun k => inner ℂ (φ k) x) atTop (𝓝 (inner ℂ ψ x)) :=
    Filter.Tendsto.inner hφlim tendsto_const_nhds
  have h2 : Tendsto (fun k => ‖φ k - ψ‖ * (M * C0)) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hφlim).mul_const (M * C0)
  have h3 : Tendsto (fun k => ‖inner ℂ (φ k) x‖) atTop (𝓝 0) :=
    squeeze_zero (fun k => norm_nonneg _) (fun k => hbound _ (hφmem k)) h2
  exact norm_eq_zero.1 (tendsto_nhds_unique h1.norm h3)

/-- Integrals of a product of one-variable integrable functions over `Fin l → ℝ`. -/
theorem integrable_and_integral_prod {l : ℕ} (f : Fin l → ℝ → ℝ) (hf : ∀ j, Integrable (f j)) :
    Integrable (fun t : Fin l → ℝ => ∏ j, f j (t j)) ∧
      ∫ t : Fin l → ℝ, ∏ j, f j (t j) = ∏ j, ∫ s, f j s := by
  constructor
  · have h := Integrable.fintype_prod (μ := fun _ : Fin l => (volume : Measure ℝ)) (f := f) hf
    rwa [← volume_pi] at h
  · have h := integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (μ := fun _ : Fin l => (volume : Measure ℝ)) f
    rwa [← volume_pi] at h

include S in
/-- The bumped limit, extended linearly to the span of the OS set. -/
theorem tendsto_bump_span (u : List (T.labels.carrier × TestFunction)) (as : List ℝ)
    (hlen : as.length = u.length) (has : ∀ a ∈ as, 0 < a) :
    ∀ φ ∈ (Submodule.span ℂ (osSet A) : Set H.carrier),
      (∀ n : ℕ, Integrable (fun t : Fin u.length → ℝ =>
        inner ℂ φ (osSharpB A (bumpWord n (extShift t) u) as (extShift t)))) ∧
      Tendsto (fun n : ℕ => ∫ t : Fin u.length → ℝ,
        inner ℂ φ (osSharpB A (bumpWord n (extShift t) u) as (extShift t)))
        atTop (𝓝 (inner ℂ φ (osVec A u as))) := by
  intro φ hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, as', hlen', has', rfl⟩ := hx
    exact tendsto_Xi_osVec S v u as' as hlen' hlen has' has
  | zero =>
    simp only [inner_zero_left, integral_zero]
    exact ⟨fun n => integrable_zero _ _ _, tendsto_const_nhds⟩
  | add x y _ _ hx hy =>
    refine ⟨fun n => ?_, ?_⟩
    · simp only [inner_add_left]; exact (hx.1 n).add (hy.1 n)
    · simp only [inner_add_left]
      refine (hx.2.add hy.2).congr fun n => ?_
      rw [integral_add (hx.1 n) (hy.1 n)]
  | smul c x _ hx =>
    refine ⟨fun n => ?_, ?_⟩
    · simp only [inner_smul_left]; exact (hx.1 n).const_mul _
    · simp only [inner_smul_left]
      refine (hx.2.const_mul ((starRingEnd ℂ) c)).congr fun n => ?_
      rw [integral_const_mul]

include S in
/-- **From shifted sharp vectors to time-smeared ones.** -/
theorem inner_osVec_eq_zero_of_orth_osSharpB (ψ : H.carrier)
    (hψ : ∀ (w : List (T.labels.carrier × TestFunction)) (as : List ℝ) (d : ℕ → ℝ),
      as.length = w.length → (∀ a ∈ as, 0 < a) → inner ℂ ψ (osSharpB A w as d) = 0)
    (u : List (T.labels.carrier × TestFunction)) (as : List ℝ) (hlen : as.length = u.length)
    (has : ∀ a ∈ as, 0 < a) :
    inner ℂ ψ (osVec A u as) = 0 := by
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
    (fun n => ?_) hM (fun φ hφ => (hP φ hφ).1) (fun φ hφ => (hP φ hφ).2) ψ hψmem
    (fun n t => hψ _ as _ (by simp [hlen]) has)
  rw [(integrable_and_integral_prod _ (integrable_aB u n)).2]
  exact Finset.prod_congr rfl fun j _ => integral_aB u n j

include S in
/-- A vector orthogonal to every time-zero sharp OS vector vanishes. -/
theorem eq_zero_of_orth_osSharpSet (ψ : H.carrier) (h : ∀ x ∈ osSharpSet A, inner ℂ ψ x = 0) :
    ψ = 0 := by
  have hB : ∀ (w : List (T.labels.carrier × TestFunction)) (as : List ℝ) (d : ℕ → ℝ),
      as.length = w.length → (∀ a ∈ as, 0 < a) → inner ℂ ψ (osSharpB A w as d) = 0 :=
    fun w as d hl hp => inner_osSharpB_eq_zero S w ψ
      (fun w' as' hl' hp' => h _ ⟨w', as', hl', hp', rfl⟩) as hl hp d
  have hV : ∀ x ∈ osSet A, inner ℂ ψ x = 0 := by
    rintro _ ⟨u, as, hl, hp, rfl⟩
    exact inner_osVec_eq_zero_of_orth_osSharpB S ψ hB u as hl hp
  have hle : Submodule.span ℂ (osSet A) ≤
      LinearMap.ker ((innerSL ℂ ψ : H.carrier →L[ℂ] ℂ) : H.carrier →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]
    intro x hx
    simp [hV x hx]
  have hcl : (Submodule.span ℂ (osSet A)).topologicalClosure ≤
      LinearMap.ker ((innerSL ℂ ψ : H.carrier →L[ℂ] ℂ) : H.carrier →ₗ[ℂ] ℂ) :=
    Submodule.topologicalClosure_minimal _ hle (ContinuousLinearMap.isClosed_ker _)
  rw [topologicalClosure_span_osSet S] at hcl
  have hψ : ψ ∈ LinearMap.ker ((innerSL ℂ ψ : H.carrier →L[ℂ] ℂ) : H.carrier →ₗ[ℂ] ℂ) :=
    hcl Submodule.mem_top
  simpa using hψ

include S in
/-- **Totality of the sharp-time OS vectors** (Mission A). -/
theorem topologicalClosure_span_osSharpSet :
    (Submodule.span ℂ (osSharpSet A)).topologicalClosure = ⊤ := by
  set K := (Submodule.span ℂ (osSharpSet A)).topologicalClosure with hKdef
  haveI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro ψ hψ
  refine eq_zero_of_orth_osSharpSet S ψ fun x hx => ?_
  have hxK : x ∈ K := Submodule.le_topologicalClosure _ (Submodule.subset_span hx)
  exact Submodule.inner_left_of_mem_orthogonal hxK hψ

include S in
/-- **The first missing theorem of Phase 2.5 §6.2.** -/
theorem osVec_mem_closure_span_osSharp (u : List (T.labels.carrier × TestFunction))
    (as : List ℝ) :
    osVec A u as ∈ (Submodule.span ℂ (osSharpSet A)).topologicalClosure := by
  rw [topologicalClosure_span_osSharpSet S]
  trivial

include S in
/-- **Totality in `Ω⊥` for the sharp family.** -/
theorem eq_zero_of_orth_osSharpCent {ψ : H.carrier}
    (hΩ : inner ℂ ψ A.fields.vacuum.1 = 0)
    (h : ∀ x ∈ osSharpSet A,
      inner ℂ ψ (x - inner ℂ A.fields.vacuum.1 x • A.fields.vacuum.1) = 0) :
    ψ = 0 := by
  refine eq_zero_of_orth_osSharpSet S ψ fun x hx => ?_
  have := h x hx
  rwa [inner_sub_right, inner_smul_right, hΩ, mul_zero, sub_zero] at this

end Totality

end MassGapBridge.Euclid
