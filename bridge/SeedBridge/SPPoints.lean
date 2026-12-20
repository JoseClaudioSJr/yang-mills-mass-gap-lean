import SPPhase
import SinglePhase

/-! # Single phase, step 4: from smears to points -/

set_option autoImplicit false
noncomputable section

namespace SPhase

open MeasureTheory Filter Topology YangMills YangMills.Wilson YangMills.Hierarchy MassGapBridge
  YangMillsMassGap MassGapBridge.Tube MassGapBridge.Euclid ScratchR4 ScratchR4E R4C R4H R4P R4V
  R4F R4G R4D R4Final R4Min HB08 HB092 HB097 HB114 Set
open scoped InnerProductSpace

/-! ## 1. Concentrating one-sided tests -/

section Tests

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {m : ℕ}

/-- The word with labels `v` and bumps of radius `δ` at `x0`. -/
def wT (v : Fin (m + 1) → T.labels.carrier) (x0 : Points (m + 1)) {δ : ℝ} (hδ : 0 < δ) :
    List (T.labels.carrier × TestFunction) := List.ofFn fun j => (v j, fT (x0.ofLp j) hδ)

theorem length_wT (v : Fin (m + 1) → T.labels.carrier) (x0 : Points (m + 1)) {δ : ℝ} (hδ : 0 < δ) :
    (wT v x0 hδ).length = m + 1 := by simp [wT]

theorem wT_cs (v : Fin (m + 1) → T.labels.carrier) (x0 : Points (m + 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ p ∈ wT v x0 hδ, HasCompactSupport (p.2 : Spacetime → ℂ) := by
  intro p hp
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp
  exact bT_cs _ hδ

theorem f1_wT (v : Fin (m + 1) → T.labels.carrier) (x0 : Points (m + 1)) {δ : ℝ} (hδ : 0 < δ)
    (j : Fin (m + 1)) : f1 (wT v x0 hδ) (length_wT v x0 hδ) j = fT (x0.ofLp j) hδ := by
  simp only [f1, wT, List.getElem_ofFn]

theorem labU_wT (v : Fin (m + 1) → T.labels.carrier) (x0 : Points (m + 1)) {δ : ℝ} (hδ : 0 < δ)
    (j : Fin (m + 1)) : labU (wT v x0 hδ) (length_wT v x0 hδ) j = v j := by
  simp only [labU, wT, List.getElem_ofFn]

/-- Centre of the time profile: the times of `x0`, minus the unit shift of `tmFun`. -/
def sg (x0 : Points (m + 1)) : Fin (m + 1) → ℝ := fun j => time (x0.ofLp j) - 1

def GT (x0 : Points (m + 1)) {δ : ℝ} (hδ : 0 < δ) (σ : Fin (m + 1) → ℝ) : ℂ :=
  ((gB (sg x0) hδ σ : ℝ) : ℂ)

theorem GT_cs (x0 : Points (m + 1)) {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (GT x0 hδ) :=
  (gB (sg x0) hδ).hasCompactSupport.comp_left Complex.ofReal_zero

theorem GT_cd (x0 : Points (m + 1)) {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ (⊤ : ℕ∞) (GT x0 hδ) :=
  Complex.ofRealCLM.contDiff.comp (gB (sg x0) hδ).contDiff

theorem GT_ts (x0 : Points (m + 1)) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (GT x0 hδ) ⊆ Metric.closedBall (sg x0) δ := by
  refine closure_minimal (fun σ hσ => ?_) Metric.isClosed_closedBall
  have : gB (sg x0) hδ σ ≠ 0 := fun h => hσ (by simp [GT, h])
  have h2 : σ ∈ Function.support (gB (sg x0) hδ) := this
  rw [(gB (sg x0) hδ).support_eq] at h2
  exact Metric.ball_subset_closedBall h2

/-- The real one-sided test. -/
def tT (x0 : Points (m + 1)) {δ : ℝ} (hδ : 0 < δ) (x : Points (m + 1)) : ℝ :=
  gB (sg x0) hδ (fun j => timesOf x j - 1) * ∏ j, mB (x0.ofLp j) hδ (x.ofLp j)

theorem tmFun_wT (v : Fin (m + 1) → T.labels.carrier) (x0 : Points (m + 1)) {δ : ℝ} (hδ : 0 < δ)
    (x : Points (m + 1)) :
    tmFun (GT x0 hδ) (F1 (T := T) (wT v x0 hδ) (length_wT v x0 hδ)) x = ((tT x0 hδ x : ℝ) : ℂ) := by
  unfold tmFun K1 tT GT
  rw [F1_eq, margN_tensorTest]
  simp only [f1_wT, mfac_fT]
  push_cast
  rfl

theorem tT_nonneg (x0 : Points (m + 1)) {δ : ℝ} (hδ : 0 < δ) (x : Points (m + 1)) :
    0 ≤ tT x0 hδ x :=
  mul_nonneg (gB (sg x0) hδ).nonneg (Finset.prod_nonneg fun _ _ => mB_nonneg _ _ _)

theorem tT_pos (x0 : Points (m + 1)) {δ : ℝ} (hδ : 0 < δ) : 0 < tT x0 hδ x0 := by
  refine mul_pos ?_ (Finset.prod_pos fun _ _ => mB_pos _ _)
  have : gB (sg x0) hδ (fun j => timesOf x0 j - 1) = 1 :=
    (gB (sg x0) hδ).one_of_mem_closedBall (Metric.mem_closedBall_self (by
      show (0 : ℝ) ≤ δ / 2; positivity))
  rw [this]; exact one_pos

set_option maxHeartbeats 2000000 in
theorem tT_support (v : Fin (m + 1) → T.labels.carrier) (x0 : Points (m + 1)) :
    ∀ V ∈ 𝓝 x0, ∃ δ0 > 0, ∀ δ (hδ : 0 < δ), δ ≤ δ0 → Function.support (tT x0 hδ) ⊆ V := by
  intro V hV
  set Q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → Spacetime) → Points (m + 1) :=
    fun q => eucPt q.1 (WithLp.toLp 2 q.2) with hQ
  have hQc : Continuous Q := continuous_eucPt'.comp
    (continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp continuous_snd))
  have hQ0 : Q (timesOf x0, x0.ofLp) = x0 := by
    have := eucPt_timesOf_sub x0 0
    have e : x0 - tv (0 : Fin (m + 1) → ℝ) = x0 := by
      ext j k; simp [tv]
    rw [e] at this
    exact this
  have hV' : Q ⁻¹' V ∈ 𝓝 (timesOf x0, x0.ofLp) := hQc.continuousAt (by rw [hQ0]; exact hV)
  obtain ⟨δ0, hδ0, hball⟩ := Metric.mem_nhds_iff.1 hV'
  refine ⟨δ0 / 2, by positivity, fun δ hδ hle x hx => ?_⟩
  have hx' : tmFun (GT x0 hδ) (F1 (T := T) (wT v x0 hδ) (length_wT v x0 hδ)) x ≠ 0 := by
    rw [tmFun_wT]; exact_mod_cast hx
  obtain ⟨⟨σ, y⟩, ⟨hσ, hy⟩, rfl⟩ := support_tmFun_subset _ _ hx'
  have hσ' := GT_ts x0 hδ (tsupport_K1_subset _ hσ)
  have hy' : ∀ j, y.ofLp j ∈ Metric.closedBall (x0.ofLp j) δ := by
    have hcl : IsClosed {y : Points (m + 1) | ∀ j, y.ofLp j ∈ Metric.closedBall (x0.ofLp j) δ} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun j => Metric.isClosed_closedBall.preimage (by fun_prop)
    refine (closure_minimal (fun y hy j => ?_) hcl) hy
    rw [Function.mem_support, F1_eq] at hy
    have h0 := Finset.prod_ne_zero_iff.1 hy j (Finset.mem_univ j)
    rw [f1_wT, fT_apply] at h0
    have h2 : y.ofLp j ∈ Function.support (bT (x0.ofLp j) hδ) := fun h => h0 (by rw [h]; simp)
    rw [(bT (x0.ofLp j) hδ).support_eq] at h2
    exact Metric.ball_subset_closedBall h2
  have hmem : (σ, y.ofLp) ∈ Metric.ball (timesOf x0, x0.ofLp) δ0 := by
    rw [Metric.mem_ball, Prod.dist_eq]
    refine lt_of_le_of_lt (max_le ?_ ?_) (show δ0 / 2 < δ0 by linarith)
    · refine (dist_pi_le_iff (by positivity)).2 fun j => ?_
      have h := (dist_pi_le_iff hδ.le).1 (Metric.mem_closedBall.1 hσ') j
      rw [Real.dist_eq] at h ⊢
      have e : σ j - timesOf x0 j = σ j - 1 - sg x0 j := by simp only [sg, timesOf]; ring
      rw [e]; exact h.trans hle
    · exact (dist_pi_le_iff (by positivity)).2 fun j => (Metric.mem_closedBall.1 (hy' j)).trans hle
  exact hball hmem

end Tests

/-! ## 2. Ordered points -/

section Ordered

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

theorem corr_some_congr (P : Reconstruction.Phases T) (i : T.Character) {n : ℕ}
    (a b : Fin n → T.Tag)
    (hab : ∀ k, T.toLabel (a k).1 (a k).2 = T.toLabel (b k).1 (b k).2) (x : Points n)
    (hx : StrictMono fun k => time (x k)) :
    T.correlation (some i) a x = T.correlation (some i) b x := by
  rw [← (P.source i).euclidean n a x hx, ← (P.source i).euclidean n b x hx]
  congr 1
  funext k
  exact hab k

theorem isOpen_Good (m : ℕ) : IsOpen (Good m) := by
  have : Good m = (⋂ i : Fin (m + 1), ⋂ j : Fin (m + 1), {σ | i < j → σ i < σ j}) ∩ {σ | 0 < σ 0} := by
    ext σ
    simp only [Good, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact Iff.rfl.and Iff.rfl
  rw [this]
  refine (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_).inter
    (isOpen_lt continuous_const (continuous_apply _))
  by_cases hij : i < j
  · simp only [hij, true_imp_iff]
    exact isOpen_lt (continuous_apply _) (continuous_apply _)
  · simp only [hij, false_imp_iff, Set.setOf_true]
    exact isOpen_univ

/-- **Ordered configurations with times `> 1`: the phase correlation is the unselected one.** -/
theorem corr_eq_ordered (hT : WilsonTrajectory B C) (Sd : SeedPublic.SeedData C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) {m : ℕ} (a : Fin (m + 1) → T.Tag)
    (x0 : Points (m + 1)) (hx : StrictMono fun k => time (x0 k)) (h1 : 1 < time (x0 0)) :
    ∀ i, T.correlation (some i) a x0 = T.correlation none a x0 := by
  have hR := L.reconstruction
  obtain ⟨P⟩ := L.vacuumSectors
  haveI := hR.normalized
  haveI := hR.fullSupport
  set v : Fin (m + 1) → T.labels.carrier := fun j => T.toLabel (a j).1 (a j).2 with hv
  have hsep := separated_of_strictMono hx
  -- radii
  have hgood : sg x0 ∈ Good m := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · have := hx hij
      simp only at this
      simp only [sg]; linarith
    · simp only [sg]; linarith
  obtain ⟨δ1, hδ1, hball⟩ := Metric.isOpen_iff.1 (isOpen_Good m) _ hgood
  set d : ℕ → ℝ := fun n => δ1 / 2 / (n + 1) with hd
  have hdpos : ∀ n, 0 < d n := fun n => by positivity
  have hdle : ∀ n, d n ≤ δ1 / 2 := fun n => by
    refine div_le_self (by positivity) ?_
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hGg : ∀ n, tsupport (GT x0 (hdpos n)) ⊆ Good m := fun n =>
    (GT_ts x0 (hdpos n)).trans ((Metric.closedBall_subset_ball
      (lt_of_le_of_lt (hdle n) (by linarith))).trans hball)
  -- the tags of the word
  have htg : ∀ n, ∀ k, T.toLabel (tg1 hR (wT v x0 (hdpos n)) (length_wT v x0 (hdpos n)) k).1
      (tg1 hR (wT v x0 (hdpos n)) (length_wT v x0 (hdpos n)) k).2 = v k := fun n k => by
    unfold tg1
    rw [toLabel_tagOf, labU_wT]
  set tg : Fin (m + 1) → T.Tag := fun j => tagOf hR (v j) with htgdef
  have htgn : ∀ n, tg1 hR (wT v x0 (hdpos n)) (length_wT v x0 (hdpos n)) = tg := fun n => by
    funext j; simp only [tg1, labU_wT, htgdef]
  have hall : ∀ᵐ i ∂T.phaseMeasure, ∀ n : ℕ,
      ∫ x, ((tT x0 (hdpos n) x : ℝ) : ℂ) * T.correlation (some i) tg x =
        ∫ x, ((tT x0 (hdpos n) x : ℝ) : ℂ) * T.correlation none tg x := by
    refine ae_all_iff.2 fun n => ?_
    have h := smear_ae_const hT Sd hvolS L (wT v x0 (hdpos n)) m (length_wT v x0 (hdpos n))
      (wT_cs v x0 (hdpos n)) (GT x0 (hdpos n)) (GT_cd x0 _) (GT_cs x0 _) (hGg n)
    filter_upwards [h] with i hi
    simp only [tmFun_wT] at hi
    rw [htgn n] at hi
    exact hi
  set U : Set (Points (m + 1)) := SetLike.coe (WilsonFamily.separated (m + 1)) with hUdef
  have hU : IsOpen U := (WilsonFamily.separated (m + 1)).isOpen
  have hco : ∀ s, ContinuousOn (T.correlation s tg) U := fun s => (hR.smooth s tg).continuousOn
  have hTe : ∀ n, (fun x => ((tT x0 (hdpos n) x : ℝ) : ℂ)) =
      tmFun (GT x0 (hdpos n)) (F1 (T := T) (wT v x0 (hdpos n)) (length_wT v x0 (hdpos n))) :=
    fun n => funext fun x => (tmFun_wT v x0 _ x).symm
  have hF1c := fun n => hasCompactSupport_F1 (T := T) (wT v x0 (hdpos n)) (length_wT v x0 (hdpos n))
    (wT_cs v x0 (hdpos n))
  have hTc : ∀ n, Continuous fun x => ((tT x0 (hdpos n) x : ℝ) : ℂ) := fun n => by
    rw [hTe]; exact (contDiff_tmFun _ _ (GT_cd x0 _) (contDiff_F1 _ _) (hF1c n)).continuous
  have hTs : ∀ n, HasCompactSupport fun x => ((tT x0 (hdpos n) x : ℝ) : ℂ) := fun n => by
    rw [hTe]; exact hasCompactSupport_tmFun _ _ (GT_cs x0 _) (hF1c n)
  have hTt : ∀ n, tsupport (fun x => ((tT x0 (hdpos n) x : ℝ) : ℂ)) ⊆ U := fun n => by
    rw [hTe]; exact tsupport_tmFun_subset _ _ (GT_cs x0 _) (hF1c n) (hGg n)
  have hTi : ∀ n s, Integrable fun x => ((tT x0 (hdpos n) x : ℝ) : ℂ) * T.correlation s tg x :=
    fun n s => (continuous_mul_of_tsupport hU (hTc n) (hco s) (hTt n)).integrable_of_hasCompactSupport
      (hTs n).mul_right
  have hae : ∀ᵐ i ∂T.phaseMeasure, T.correlation (some i) tg x0 = T.correlation none tg x0 := by
    filter_upwards [hall] with i hi
    have h := eq_zero_of_tests (μ := (volume : Measure (Points (m + 1)))) hU
      (D := fun x => T.correlation (some i) tg x - T.correlation none tg x)
      ((hco _).sub (hco _)) hsep (t := fun n => tT x0 (hdpos n))
      (fun n => by
        have := Complex.continuous_re.comp (hTc n)
        simpa [Function.comp_def] using this)
      (fun n => tT_nonneg x0 _) (fun n => tT_pos x0 _)
      (fun V hV => by
        obtain ⟨δ0, hδ0, hsub⟩ := tT_support (T := T) v x0 V hV
        obtain ⟨n, hn⟩ := exists_nat_gt (δ1 / 2 / δ0)
        refine ⟨n, hsub _ (hdpos n) ?_⟩
        rw [hd]
        simp only
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hδ0] at hn
        nlinarith)
      (fun n => by
        simp only [mul_sub]
        exact (hTi n _).sub (hTi n _))
      (fun n => by
        simp only [mul_sub]
        rw [integral_sub (hTi n _) (hTi n _), hi n, sub_self])
    exact sub_eq_zero.1 h
  have hcont := hR.characterContinuity tg x0 hsep
  have hev := (hcont.ae_eq_iff_eq T.phaseMeasure
    (continuous_const (y := T.correlation none tg x0))).1 hae
  intro i
  have hlab : ∀ k, T.toLabel (a k).1 (a k).2 = T.toLabel (tg k).1 (tg k).2 := fun k =>
    (toLabel_tagOf hR (v k)).symm
  rw [corr_some_congr P i a tg hlab x0 hx, corr_none_congr hR P a tg hlab x0 hx]
  exact congrFun hev i

end Ordered

/-! ## 3. All separated configurations -/

section Separated

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

theorem corr_eq_strictMono (hT : WilsonTrajectory B C) (Sd : SeedPublic.SeedData C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) {m : ℕ} (a : Fin (m + 1) → T.Tag)
    (x : Points (m + 1)) (hx : StrictMono fun k => time (x k)) (i : T.Character) :
    T.correlation (some i) a x = T.correlation none a x := by
  obtain ⟨P⟩ := L.vacuumSectors
  set c : ℝ := 2 - time (x 0) with hc
  have hB : StrictMono (timesOf x) := hx
  have e0 : eucPt (timesOf x) x = x := by
    have := eucPt_timesOf_sub x 0
    have e : x - tv (0 : Fin (m + 1) → ℝ) = x := by ext j k; simp [tv]
    rwa [e] at this
  have hBc : StrictMono fun j => c + timesOf x j := fun i j h => by simpa using hB h
  have h := corr_eq_ordered hT Sd hvolS L a (eucPt (fun j => c + timesOf x j) x)
    (by
      have e : (fun k => time ((eucPt (fun j => c + timesOf x j) x) k)) = fun j => c + timesOf x j :=
        funext fun k => time_eucPt _ _ k
      rw [e]; exact hBc)
    (by
      have e : time ((eucPt (fun j => c + timesOf x j) x) 0) = c + timesOf x 0 := time_eucPt _ _ 0
      rw [e]; simp only [hc, timesOf]; linarith) i
  rw [translate_all (P.source i) L.reconstruction L.fieldSpace a hB c x,
    corrNone_translate L.reconstruction L.fieldSpace P a hB c x, e0] at h
  exact h

theorem corr_eq_injective (hT : WilsonTrajectory B C) (Sd : SeedPublic.SeedData C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) {m : ℕ} (a : Fin (m + 1) → T.Tag)
    (x : Points (m + 1)) (hx : Function.Injective (timesOf x)) (i : T.Character) :
    T.correlation (some i) a x = T.correlation none a x := by
  have hsep : x ∈ WilsonFamily.separated (m + 1) := fun p q hpq => hx (congrArg time hpq)
  set σ := Tuple.sort (timesOf x)
  have hmono : StrictMono (timesOf x ∘ σ) :=
    (Tuple.monotone_sort (timesOf x)).strictMono_of_injective (hx.comp σ.injective)
  rw [← L.reconstruction.permutation (some i) a x hsep σ, ← L.reconstruction.permutation none a x hsep σ]
  exact corr_eq_strictMono hT Sd hvolS L (a ∘ σ) (WithLp.toLp 2 (x.ofLp ∘ σ)) hmono i

/-- **Seed ⇒ every phase correlation is the unselected correlation** (at least one insertion). -/
theorem corr_eq_succ (hT : WilsonTrajectory B C) (Sd : SeedPublic.SeedData C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) {m : ℕ} (a : Fin (m + 1) → T.Tag)
    (x : Points (m + 1)) (hx : x ∈ WilsonFamily.separated (m + 1)) (i : T.Character) :
    T.correlation (some i) a x = T.correlation none a x := by
  have hR := L.reconstruction
  set y : ℝ → Points (m + 1) := fun ε => x + tv fun j => ε * ((j : ℕ) : ℝ) with hy
  have hyc : Continuous y := by
    refine continuous_const.add ((continuous_tv _).comp (continuous_pi fun j => ?_))
    fun_prop
  have hy0 : y 0 = x := by ext j k; simp [hy, tv]
  have hty : ∀ ε j, timesOf (y ε) j = timesOf x j + ε * ((j : ℕ) : ℝ) := fun ε j => by
    simp [hy, timesOf, tv, time]
  have hlim : Tendsto y (𝓝[≠] 0) (𝓝 x) := by
    have := (hyc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rwa [hy0] at this
  have hinj : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Function.Injective (timesOf (y ε)) := by
    have hpair : ∀ p q : Fin (m + 1), p ≠ q → ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        timesOf (y ε) p ≠ timesOf (y ε) q := by
      intro p q hpq
      have hne : ((p : ℕ) : ℝ) - ((q : ℕ) : ℝ) ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast fun h => hpq (Fin.ext h)
      by_cases he : timesOf x p = timesOf x q
      · filter_upwards [self_mem_nhdsWithin] with ε hε h
        rw [hty, hty, he] at h
        have : ε * (((p : ℕ) : ℝ) - ((q : ℕ) : ℝ)) = 0 := by linarith
        rcases mul_eq_zero.1 this with h0 | h0
        · exact hε h0
        · exact hne h0
      · have hc : Continuous fun ε => timesOf (y ε) p - timesOf (y ε) q := by
          simp only [hty]; fun_prop
        have h0 : timesOf (y 0) p - timesOf (y 0) q ≠ 0 := by rw [hy0]; exact sub_ne_zero.2 he
        have := (hc.continuousAt.eventually_ne h0).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
        filter_upwards [this] with ε hε using sub_ne_zero.1 hε
    have : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ p q : Fin (m + 1), p ≠ q →
        timesOf (y ε) p ≠ timesOf (y ε) q :=
      eventually_all.2 fun p => eventually_all.2 fun q => by
        by_cases hpq : p = q
        · exact Eventually.of_forall fun _ h => absurd hpq h
        · exact (hpair p q hpq).mono fun _ h _ => h
    filter_upwards [this] with ε hε p q h
    by_contra hpq
    exact hε p q hpq h
  have hca : ∀ s, Tendsto (fun ε => T.correlation s a (y ε)) (𝓝[≠] 0) (𝓝 (T.correlation s a x)) :=
    fun s => (((hR.smooth s a).continuousOn.continuousAt
      ((WilsonFamily.separated (m + 1)).isOpen.mem_nhds hx)).tendsto).comp hlim
  exact tendsto_nhds_unique_of_eventuallyEq (hca (some i)) (hca none)
    (hinj.mono fun ε hε => corr_eq_injective hT Sd hvolS L a (y ε) hε i)

theorem corr_eq_zero (hT : WilsonTrajectory B C) (Sd : SeedPublic.SeedData C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) (a : Fin 0 → T.Tag)
    (x : Points 0) (i : T.Character) : T.correlation (some i) a x = T.correlation none a x := by
  have hs : (0 : Points 1) ∈ WilsonFamily.separated 1 := fun p q _ => Subsingleton.elim p q
  have h1 := L.trace.unitInsertion (some i) 0 hs a
  have h2 := L.trace.unitInsertion none 0 hs a
  have h3 := corr_eq_succ hT Sd hvolS L (Fin.cons ⟨4, T.unitAtFour⟩ a) 0 hs i
  have e : x = WithLp.toLp 2 (fun j : Fin 0 => (0 : Points 1) j.succ) := by
    ext j; exact j.elim0
  rw [e, ← h1, ← h2]
  exact h3

/-- **Seed ⇒ phase correlations coincide with the unselected ones.** -/
theorem corr_eq (hT : WilsonTrajectory B C) (Sd : SeedPublic.SeedData C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) {n : ℕ} (a : Fin n → T.Tag)
    (x : Points n) (hx : x ∈ WilsonFamily.separated n) (i : T.Character) :
    T.correlation (some i) a x = T.correlation none a x := by
  cases n with
  | zero => exact corr_eq_zero hT Sd hvolS L a x i
  | succ m => exact corr_eq_succ hT Sd hvolS L a x hx i

/-- **Seed ⇒ a single phase.** -/
theorem subsingleton_of_seedData (hT : WilsonTrajectory B C) (Sd : SeedPublic.SeedData C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) : Subsingleton T.Character :=
  ⟨fun i j => L.phaseCorrelations.separates (funext fun w =>
    (corr_eq hT Sd hvolS L _ _ (SinglePhase.word_separated w) i).trans
      (corr_eq hT Sd hvolS L _ _ (SinglePhase.word_separated w) j).symm)⟩

/-- **Seed ⇒ factorization** of the unselected correlations at large Euclidean time. -/
theorem clusters_of_seedData (hT : WilsonTrajectory B C) (Sd : SeedPublic.SeedData C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) : SinglePhase.Clusters lattice T := by
  haveI := subsingleton_of_seedData hT Sd hvolS L
  exact SinglePhase.clusters_of_subsingleton L.reconstruction L.phaseCorrelations

end Separated

end SPhase

#print axioms SPhase.heat_le_vac_sq
#print axioms SPhase.corr_eq
#print axioms SPhase.subsingleton_of_seedData
#print axioms SPhase.clusters_of_seedData
