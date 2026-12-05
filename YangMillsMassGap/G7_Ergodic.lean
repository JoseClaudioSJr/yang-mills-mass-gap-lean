import YangMillsMassGap.G7_ExactNeighbors

/-!
# G7 — Ergodicity: the kernel of the heat-bath operator is the constants

For the finite-volume SU(2) Wilson measure `μ = ymMeasure β` (`β ≥ 0`), let `P_ℓ` be the
single-link conditional expectations on `L²(μ)` and `H = Σ_ℓ (I − P_ℓ)`.

* `ae_const_of_condProj_eq`: if `P_ℓ f = f` for every link, then `f` is a.e. constant.
  Proof: each invariance makes (truncations of) `f` a.e. equal, under the product Haar measure,
  to a function that does not depend on `U_ℓ`. The Haar averages `haarAvg B` over blocks compose,
  `haarAvg B ∘ haarAvg B' = haarAvg (B ∪ B')` (`haarAvg_comp`), and respect a.e. equality, so by
  induction `haarAvg univ F = ∫ F` is a.e. equal to `F`. The measures `μ` and Haar are mutually
  absolutely continuous (positive Boltzmann weight).
* `ker_heatbath_const`: `H f = 0 ⇒ f` a.e. constant.
* `mem_closure_range_of_integral_zero`: every `f` with `∫ f dμ = 0` lies in the closure of the
  range of `H` (`= (ker H)ᗮ`).
* Consequently the strong-coupling gaps hold on all mean-zero `f`:
  `strong_coupling_gap_mean_zero`, `torus_gap_mean_zero` (`β ≤ ln(19/18)/4`, gap
  `≥ 1 − 18(e^{4β} − 1)`, uniform in `L ≥ 3`) and `torus_gap_mean_zero_explicit`
  (`β ≤ 1/100`, gap `≥ 1/4`).
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G7

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C5

section General

variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]

/-! ## Block updates -/

theorem blockUpd_blockUpd (B B' : Finset (Link Site)) (U V W : GaugeConfig Site) :
    blockUpd B' (blockUpd B U V) W = blockUpd (B ∪ B') U (blockUpd B' V W) := by
  funext l
  by_cases h' : l ∈ B'
  · simp [blockUpd, h']
  · by_cases h : l ∈ B
    · simp [blockUpd, h, h']
    · simp [blockUpd, h, h']

theorem blockUpd_empty (U V : GaugeConfig Site) : blockUpd ∅ U V = U := by
  funext l
  simp [blockUpd]

theorem blockUpd_univ (U V : GaugeConfig Site) : blockUpd Finset.univ U V = V := by
  funext l
  simp [blockUpd]

theorem blockUpd_singleton (ℓ : Link Site) (U V : GaugeConfig Site) :
    blockUpd {ℓ} U V = Function.update U ℓ (V ℓ) := by
  funext l
  by_cases h : l = ℓ
  · subst h
    simp [blockUpd]
  · simp [blockUpd, h, Function.update_of_ne h]

/-! ## Haar averages over blocks -/

/-- Average over the links of `B` under the product Haar measure. -/
def haarAvg (B : Finset (Link Site)) (F : GaugeConfig Site → ℝ) (U : GaugeConfig Site) : ℝ :=
  ∫ V, F (blockUpd B U V) ∂haarConfig

theorem measurable_haarAvg (B : Finset (Link Site)) {F : GaugeConfig Site → ℝ}
    (hF : Measurable F) : Measurable (haarAvg B F) :=
  ((hF.comp (measurable_blockUpd B)).stronglyMeasurable.integral_prod_right'
    (ν := haarConfig (Site := Site))).measurable

theorem abs_haarAvg_le (B : Finset (Link Site)) {F : GaugeConfig Site → ℝ} {C : ℝ}
    (hC : ∀ V, |F V| ≤ C) (U : GaugeConfig Site) : |haarAvg B F U| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := haarConfig (Site := Site))
    (f := fun V => F (blockUpd B U V)) (C := C)
    (Filter.Eventually.of_forall fun V => by rw [Real.norm_eq_abs]; exact hC _)
  rw [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one, Real.norm_eq_abs] at h
  exact h

/-- **Composition**: `haarAvg B (haarAvg B' F) = haarAvg (B ∪ B') F`. -/
theorem haarAvg_comp (B B' : Finset (Link Site)) {F : GaugeConfig Site → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ V, |F V| ≤ C) (U : GaugeConfig Site) :
    haarAvg B (haarAvg B' F) U = haarAvg (B ∪ B') F U := by
  have hG : Integrable (fun Z => F (blockUpd (B ∪ B') U Z)) haarConfig :=
    Integrable.of_bound (hF.comp (measurable_blockUpd_right _ U)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun Z => by rw [Real.norm_eq_abs]; exact hC _)
  have h := integral_resample_block B' hG
  unfold haarAvg
  rw [h]
  simp_rw [blockUpd_blockUpd]

/-- `haarAvg B` respects a.e. equality under Haar (it is induced by a measure-preserving map). -/
theorem haarAvg_ae_congr (B : Finset (Link Site)) {F G : GaugeConfig Site → ℝ}
    (h : F =ᵐ[haarConfig] G) : haarAvg B F =ᵐ[haarConfig] haarAvg B G := by
  have h1 : ∀ᵐ q ∂(haarConfig (Site := Site)).prod haarConfig,
      F (blockUpd B q.1 q.2) = G (blockUpd B q.1 q.2) := by
    refine ae_of_ae_map (p := fun y => F y = G y) (measurable_blockUpd B).aemeasurable ?_
    rw [haarConfig_resample_block]
    exact h
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with U hU
  exact integral_congr_ae hU

theorem haarAvg_singleton_ae {ℓ : Link Site} {F g : GaugeConfig Site → ℝ}
    (hg : ∀ U a, g (Function.update U ℓ a) = g U) (hFg : F =ᵐ[haarConfig] g) :
    haarAvg {ℓ} F =ᵐ[haarConfig] F := by
  have h1 := haarAvg_ae_congr {ℓ} hFg
  have h2 : ∀ U, haarAvg {ℓ} g U = g U := fun U => by
    simp only [haarAvg, blockUpd_singleton, hg]
    simp
  filter_upwards [h1, hFg] with U hU hU'
  rw [hU, h2, hU']

/-- **Ergodicity under Haar**: a bounded measurable `F` that, for every link `ℓ`, is a.e. equal
to a function not depending on `U_ℓ`, is a.e. constant. -/
theorem haar_ae_const_of_invariant {F : GaugeConfig Site → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ V, |F V| ≤ C)
    (hinv : ∀ ℓ : Link Site, ∃ g : GaugeConfig Site → ℝ,
      (∀ U a, g (Function.update U ℓ a) = g U) ∧ F =ᵐ[haarConfig] g) :
    F =ᵐ[haarConfig] fun _ => ∫ V, F V ∂haarConfig := by
  have key : ∀ B : Finset (Link Site), haarAvg B F =ᵐ[haarConfig] F := by
    intro B
    refine Finset.induction_on B ?_ ?_
    · exact Filter.Eventually.of_forall fun U => by simp [haarAvg, blockUpd_empty]
    · intro ℓ B _ ih
      obtain ⟨g, hg, hFg⟩ := hinv ℓ
      have e : ∀ U, haarAvg (insert ℓ B) F U = haarAvg {ℓ} (haarAvg B F) U := fun U => by
        rw [haarAvg_comp {ℓ} B hF hC, Finset.insert_eq]
      have h1 := haarAvg_ae_congr {ℓ} ih
      have h2 := haarAvg_singleton_ae hg hFg
      filter_upwards [h1, h2] with U hU1 hU2
      rw [e, hU1, hU2]
  filter_upwards [key Finset.univ] with U hU
  rw [← hU]
  simp [haarAvg, blockUpd_univ]

/-! ## From `L²` invariance to a.e. constancy -/

theorem invariant_of_stronglyMeasurable_mOut {ℓ : Link Site} {g : GaugeConfig Site → ℝ}
    (hg : StronglyMeasurable[mOut ℓ] g) (U : GaugeConfig Site) (a : SU2) :
    g (Function.update U ℓ a) = g U := by
  have hs : MeasurableSet[MeasurableSpace.comap (restrictOut ℓ) inferInstance]
      (g ⁻¹' {g U}) := hg.measurable (measurableSet_singleton _)
  obtain ⟨t, -, ht⟩ := MeasurableSpace.measurableSet_comap.1 hs
  have hr : restrictOut ℓ (Function.update U ℓ a) = restrictOut ℓ U := by
    funext l
    exact Function.update_of_ne l.2 _ _
  have hU : U ∈ g ⁻¹' {g U} := Set.mem_singleton _
  have hmem : Function.update U ℓ a ∈ g ⁻¹' {g U} := by
    rw [← ht] at hU ⊢
    show restrictOut ℓ (Function.update U ℓ a) ∈ t
    rw [hr]
    exact hU
  exact hmem

theorem haar_ac_ym {β : ℝ} : (haarConfig (Site := Site)) ≪ ymMeasure β := by
  unfold ymMeasure
  refine (withDensity_absolutelyContinuous' ?_ ?_).smul_right ?_
  · exact (continuous_boltz β).measurable.ennreal_ofReal.aemeasurable
  · exact Filter.Eventually.of_forall fun U =>
      (ENNReal.ofReal_pos.2 (Real.exp_pos (-wilsonAction β U))).ne'
  · exact ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top

theorem ym_ac_haar {β : ℝ} : ymMeasure (Site := Site) β ≪ haarConfig := by
  unfold ymMeasure
  exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

theorem trunc_eq {n x : ℝ} (h : |x| ≤ n) : max (-n) (min x n) = x := by
  rw [abs_le] at h
  rw [min_eq_left h.2, max_eq_right h.1]

/-- **Ergodicity**: an `L²` class fixed by every single-link conditional expectation is
a.e. constant. -/
theorem ae_const_of_condProj_eq {β : ℝ} (hβ : 0 ≤ β) (f : Lp ℝ 2 (ymMeasure (Site := Site) β))
    (hf : ∀ ℓ, linkProj β ℓ f = f) :
    ∃ c : ℝ, (f : GaugeConfig Site → ℝ) =ᵐ[ymMeasure β] fun _ => c := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Site) hβ
  have hg : ∀ ℓ, ∃ g : GaugeConfig Site → ℝ, StronglyMeasurable[mOut ℓ] g ∧
      (f : GaugeConfig Site → ℝ) =ᵐ[ymMeasure β] g := by
    intro ℓ
    have hmem : f ∈ lpMeas ℝ ℝ (mOut ℓ) 2 (ymMeasure β) := by
      rw [← hf ℓ]
      exact (condExpL2 ℝ ℝ (mOut_le ℓ) f).2
    obtain ⟨g, hgm, hfg⟩ := mem_lpMeas_iff_aestronglyMeasurable.1 hmem
    exact ⟨g, hgm, hfg⟩
  have hf0 : Measurable (f : GaugeConfig Site → ℝ) := (Lp.stronglyMeasurable f).measurable
  let φ : ℕ → ℝ → ℝ := fun n x => max (-(n : ℝ)) (min x n)
  have hφm : ∀ n, Measurable (φ n) := fun n =>
    measurable_const.max (measurable_id.min measurable_const)
  have hφb : ∀ n x, |φ n x| ≤ n := fun n x => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      (min_le_right _ _)⟩
  have hn : ∀ n : ℕ, ∀ᵐ U ∂ymMeasure β,
      φ n ((f : GaugeConfig Site → ℝ) U) =
        ∫ V, φ n ((f : GaugeConfig Site → ℝ) V) ∂haarConfig := by
    intro n
    have hconst := haar_ae_const_of_invariant ((hφm n).comp hf0) (fun V => hφb n _)
      (fun ℓ => by
        obtain ⟨g, hgm, hfg⟩ := hg ℓ
        refine ⟨fun U => φ n (g U), fun U a => ?_, ?_⟩
        · show φ n (g (Function.update U ℓ a)) = φ n (g U)
          rw [invariant_of_stronglyMeasurable_mOut hgm U a]
        · refine (haar_ac_ym (β := β)).ae_le ?_
          filter_upwards [hfg] with U hU
          show φ n ((f : GaugeConfig Site → ℝ) U) = φ n (g U)
          rw [hU])
    exact (ym_ac_haar (β := β)).ae_le hconst
  have hall := ae_all_iff.2 hn
  obtain ⟨U0, hU0⟩ := hall.exists
  refine ⟨(f : GaugeConfig Site → ℝ) U0, ?_⟩
  filter_upwards [hall] with U hU
  obtain ⟨n, hnb⟩ := exists_nat_ge (max |(f : GaugeConfig Site → ℝ) U|
    |(f : GaugeConfig Site → ℝ) U0|)
  have e1 : φ n ((f : GaugeConfig Site → ℝ) U) = (f : GaugeConfig Site → ℝ) U :=
    trunc_eq ((le_max_left _ _).trans hnb)
  have e2 : φ n ((f : GaugeConfig Site → ℝ) U0) = (f : GaugeConfig Site → ℝ) U0 :=
    trunc_eq ((le_max_right _ _).trans hnb)
  show (f : GaugeConfig Site → ℝ) U = (f : GaugeConfig Site → ℝ) U0
  rw [← e1, ← e2, hU n, hU0 n]

/-! ## The kernel of `H` and the mean-zero subspace -/

theorem condProj_eq_of_heatbath_zero {β : ℝ} {f : Lp ℝ 2 (ymMeasure (Site := Site) β)}
    (h : Angle.heatbathOp Finset.univ (linkProj (Site := Site) β) f = 0) (ℓ : Link Site) :
    linkProj β ℓ f = f := by
  have hid := Block.dirichlet_identity Finset.univ (linkProj (Site := Site) β)
    (fun ℓ => Gibbs.condProj_idem (μ := ymMeasure β) (mOut_le ℓ))
    (fun ℓ => Gibbs.condProj_symm (μ := ymMeasure β) (mOut_le ℓ)) f
  have hsum : ∑ x ∈ Finset.univ, (linkProj β x f - f) = 0 := by
    rw [Angle.heatbathOp_apply] at h
    rw [show (∑ x ∈ Finset.univ, (linkProj β x f - f)) =
        -∑ x ∈ Finset.univ, (f - linkProj β x f) by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun x _ => (neg_sub _ _).symm, h, neg_zero]
  rw [hsum, inner_zero_right, neg_zero] at hid
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => sq_nonneg ‖f - linkProj β x f‖)).1 hid.symm ℓ (Finset.mem_univ ℓ)
  have h1 : ‖f - linkProj β ℓ f‖ = 0 := (pow_eq_zero_iff two_ne_zero).1 h0
  rw [norm_eq_zero, sub_eq_zero] at h1
  exact h1.symm

/-- **The kernel of the heat-bath operator consists of the a.e. constants.** -/
theorem ker_heatbath_const {β : ℝ} (hβ : 0 ≤ β) {f : Lp ℝ 2 (ymMeasure (Site := Site) β)}
    (h : Angle.heatbathOp Finset.univ (linkProj (Site := Site) β) f = 0) :
    ∃ c : ℝ, (f : GaugeConfig Site → ℝ) =ᵐ[ymMeasure β] fun _ => c :=
  ae_const_of_condProj_eq hβ f (condProj_eq_of_heatbath_zero h)

theorem heatbath_symm (β : ℝ) (u v : Lp ℝ 2 (ymMeasure (Site := Site) β)) :
    inner ℝ (Angle.heatbathOp Finset.univ (linkProj β) u) v =
      inner ℝ u (Angle.heatbathOp Finset.univ (linkProj β) v) := by
  rw [Angle.heatbathOp_apply, Angle.heatbathOp_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sub_left, inner_sub_right, Gibbs.condProj_symm]

/-- **Mean-zero functions lie in the closure of the range of `H`** (`= (ker H)ᗮ`). -/
theorem mem_closure_range_of_integral_zero {β : ℝ} (hβ : 0 ≤ β)
    {f : Lp ℝ 2 (ymMeasure (Site := Site) β)} (hf : ∫ U, f U ∂ymMeasure β = 0) :
    f ∈ closure (Set.range (Angle.heatbathOp Finset.univ (linkProj (Site := Site) β))) := by
  have hset : Set.range (Angle.heatbathOp Finset.univ (linkProj (Site := Site) β)) =
      (LinearMap.range
        ((Angle.heatbathOp Finset.univ (linkProj (Site := Site) β)) :
          Lp ℝ 2 (ymMeasure (Site := Site) β) →ₗ[ℝ] Lp ℝ 2 (ymMeasure (Site := Site) β)) :
        Set (Lp ℝ 2 (ymMeasure (Site := Site) β))) := by
    ext x
    simp [LinearMap.mem_range]
  rw [hset, ← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure,
    SetLike.mem_coe, Submodule.mem_orthogonal]
  intro w hw
  have h1 : inner ℝ (Angle.heatbathOp Finset.univ (linkProj (Site := Site) β)
      (Angle.heatbathOp Finset.univ (linkProj (Site := Site) β) w)) w = 0 :=
    (Submodule.mem_orthogonal _ _).1 hw _
      (LinearMap.mem_range_self
        ((Angle.heatbathOp Finset.univ (linkProj (Site := Site) β)) :
          Lp ℝ 2 (ymMeasure (Site := Site) β) →ₗ[ℝ] Lp ℝ 2 (ymMeasure (Site := Site) β))
        (Angle.heatbathOp Finset.univ (linkProj (Site := Site) β) w))
  rw [heatbath_symm] at h1
  have hHw : Angle.heatbathOp Finset.univ (linkProj (Site := Site) β) w = 0 :=
    inner_self_eq_zero.1 h1
  obtain ⟨c, hc⟩ := ker_heatbath_const hβ hHw
  rw [MeasureTheory.L2.inner_def]
  calc ∫ a, inner ℝ ((w : GaugeConfig Site → ℝ) a) ((f : GaugeConfig Site → ℝ) a) ∂ymMeasure β
      = ∫ a, c * (f : GaugeConfig Site → ℝ) a ∂ymMeasure β := by
        refine integral_congr_ae ?_
        filter_upwards [hc] with a ha
        rw [show (w : GaugeConfig Site → ℝ) a = c from ha]
        simp [mul_comm]
    _ = c * ∫ a, (f : GaugeConfig Site → ℝ) a ∂ymMeasure β := integral_const_mul c _
    _ = 0 := by rw [hf, mul_zero]

/-- **Strong-coupling gap on all mean-zero functions.** -/
theorem strong_coupling_gap_mean_zero {β : ℝ} (hβ : 0 ≤ β) (S : ℝ) (hS : S ≤ 1)
    (hrow : ∀ ℓ : Link Site, ∑ ℓ' ∈ Finset.univ.erase ℓ, pairConst β ℓ ℓ' ≤ S)
    {f : Lp ℝ 2 (ymMeasure (Site := Site) β)} (hf : ∫ U, f U ∂ymMeasure β = 0) :
    (1 - S) * ‖f‖ ^ 2 ≤ inner ℝ (Angle.heatbathOp Finset.univ (linkProj β) f) f :=
  strong_coupling_gap hβ S hS hrow (mem_closure_range_of_integral_zero hβ hf)

end General

/-! ## The torus, uniformly in `L ≥ 3` -/

variable {L : ℕ} [NeZero L]

/-- **Heat-bath gap `≥ 1 − 18(e^{4β} − 1)` on all mean-zero functions**, on `(ℤ/L)⁴`, uniformly
in `L ≥ 3`, for `0 ≤ β ≤ ln(19/18)/4`. -/
theorem torus_gap_mean_zero (hL : 3 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β ≤ Real.log (19 / 18) / 4)
    {f : Lp ℝ 2 (ymMeasure (Site := Torus4D L) β)} (hf : ∫ U, f U ∂ymMeasure β = 0) :
    (1 - 18 * (Real.exp (4 * β) - 1)) * ‖f‖ ^ 2 ≤
      inner ℝ (Angle.heatbathOp Finset.univ (linkProj β) f) f :=
  torus_strong_coupling_gap_exact hL hβ (exact_window hβ1)
    (mem_closure_range_of_integral_zero hβ hf)

/-- **Explicit form**: for `0 ≤ β ≤ 1/100`, every `L ≥ 3` and every mean-zero `f`,
`⟨H f, f⟩ ≥ ‖f‖²/4`. -/
theorem torus_gap_mean_zero_explicit (hL : 3 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 100)
    {f : Lp ℝ 2 (ymMeasure (Site := Torus4D L) β)} (hf : ∫ U, f U ∂ymMeasure β = 0) :
    (1 / 4) * ‖f‖ ^ 2 ≤ inner ℝ (Angle.heatbathOp Finset.univ (linkProj β) f) f :=
  torus_strong_coupling_gap_exact_explicit hL hβ hβ1 (mem_closure_range_of_integral_zero hβ hf)

end YangMillsMassGap.G7
