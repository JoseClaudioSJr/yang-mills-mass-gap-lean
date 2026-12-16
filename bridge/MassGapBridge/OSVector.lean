import MassGapBridge.OSWords

/-!
# Phase 2.5, step 3 (part 2): multi-field OS vectors as iterated Bochner integrals

For a word `u = [(l₀,h₀), …, (l_{m-1},h_{m-1})]` and Euclidean separations
`a₀, …, a_{m-1} > 0`, the OS vector

`osVec u as = ∫ K_{a₀}(w₀) ∫ K_{a₁}(w₁) ⋯ vector(h_j translated by 2π Σ_{i ≤ j} w_i) dw`

is the rigorous meaning of `e^{-a₀H} φ(h₀) e^{-a₁H} φ(h₁) ⋯ Ω`: every `e^{-aH}` is the Cauchy
average of time translations (`HeatSemigroup.lean`), pushed through the fields by W2.
**No field is ever applied outside its domain**: the integrand is a word vector with
translated tests.

* `continuous_wVec`, `norm_wVec_le`: the translated word vectors are continuous and
  bounded in the shifts (Gram form = `extO` at real offsets, jointly continuous).
* `osAux`: the iterated integral; continuous and bounded in the base shift.
* `inner_osAux_left/right`, `translate_osAux`: inner products and translations.
* `inner_osVec_heat`: `⟨osVec u as, e^{-sH} osVec u as'⟩` is the multi-gap mixed object
  `extO` of the word `adj(u)ʳᵉᵛ ++ u` at the **imaginary** offset
  `Σ_cuts i·(separation)`, with cuts `m-k` (left letters), `m` (the gap `s`) and `m+k`
  (right letters).

Seed-independent. The sharp-time (Euclidean) limit is in `OSEuclid.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set Real YangMills YangMills.Hierarchy
  YangMillsMassGap MassGapBridge.Tube

/-! ## A. Joint continuity of `extO` -/

section JointCont

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) {n : ℕ} (v : Fin n → T.labels.carrier)
  (f : Reconstruction.JointTest n)

theorem continuous_cfg_offset (x : Points n) (ζ : ℂ) :
    Continuous fun o : Fin n → ℂ => cfg x ζ o := by
  refine continuous_pi fun j => ?_
  simp only [cfg]
  exact continuous_const.add (continuous_apply j)

theorem waveInt_continuousOn_offset {y : ℝ} (hy : 0 < y) :
    ContinuousOn (fun o => waveInt S v o f ((y : ℂ) * I)) {o : Fin n → ℂ | MonoIm o} := by
  obtain ⟨K, -, m, hbd⟩ := exists_wave_bound' S v
  have hyim : 0 < ((y : ℂ) * I).im := by simpa using hy
  refine continuousOn_of_dominated
    (bound := fun x => K * (min ((y : ℂ) * I).im 1)⁻¹ ^ m * ‖f x‖)
    (fun o ho => ((continuous_wave_cfg S v hyim ho).mul f.continuous).aestronglyMeasurable)
    (fun o ho => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbd x _ _ ho hyim) (norm_nonneg _))
    (f.integrable.norm.const_mul _) (Eventually.of_forall fun x => ?_)
  refine ContinuousOn.mul ?_ continuousOn_const
  have hc := S.continuous n v
  refine hc.comp (f := fun o => (cfg x ((y : ℂ) * I) o, spatialPoints x))
    ((continuous_cfg_offset x _).prodMk continuous_const).continuousOn fun o ho => ?_
  exact ⟨cfg_mem_orderedTube x hyim ho, trivial⟩

/-- **Joint continuity** of `extO` on offsets with monotone imaginary parts. -/
theorem extO_continuousOn : ContinuousOn (extO S v f) {o : Fin n → ℂ | MonoIm o} := by
  obtain ⟨M, hM, hr⟩ := exists_extO_rate S v f
  have hU : TendstoUniformlyOn
      (fun j : ℕ => fun o => waveInt S v o f (((1 / ((j : ℝ) + 1)) : ℝ) * I))
      (extO S v f) atTop {o : Fin n → ℂ | MonoIm o} := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h0 : Tendsto (fun j : ℕ => M * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul M
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with j hj o ho
    have hy : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have hy1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    rw [dist_comm, dist_eq_norm]
    exact (hr _ ho _ hy hy1).trans_lt hj
  exact hU.continuousOn (Eventually.of_forall fun j =>
    waveInt_continuousOn_offset S v f (by positivity)).frequently

theorem continuous_extO_real :
    Continuous fun d : Fin n → ℝ => extO S v f (fun j => (d j : ℂ)) := by
  have hc : Continuous fun d : Fin n → ℝ => (fun j => (d j : ℂ)) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  exact (extO_continuousOn S v f).comp_continuous hc fun d => monoIm_real d

end JointCont

/-! ## Generic: continuity from a continuous Gram form -/

theorem continuous_of_gram {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : X → E)
    (hG : Continuous fun p : X × X => inner ℂ (V p.1) (V p.2)) : Continuous V := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ x, ‖V x - V x₀‖ ^ 2 = RCLike.re (inner ℂ (V x) (V x)) -
      2 * RCLike.re (inner ℂ (V x) (V x₀)) + RCLike.re (inner ℂ (V x₀) (V x₀)) := by
    intro x
    rw [@norm_sub_sq ℂ, @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ]
  have hc : Continuous fun x => RCLike.re (inner ℂ (V x) (V x)) -
      2 * RCLike.re (inner ℂ (V x) (V x₀)) + RCLike.re (inner ℂ (V x₀) (V x₀)) := by
    have h1 : Continuous fun x => inner ℂ (V x) (V x) :=
      hG.comp (continuous_id.prodMk continuous_id)
    have h2 : Continuous fun x => inner ℂ (V x) (V x₀) :=
      hG.comp (continuous_id.prodMk continuous_const)
    exact ((RCLike.continuous_re.comp h1).sub
      (continuous_const.mul (RCLike.continuous_re.comp h2))).add continuous_const
  have hlim : Tendsto (fun x => RCLike.re (inner ℂ (V x) (V x)) -
      2 * RCLike.re (inner ℂ (V x) (V x₀)) + RCLike.re (inner ℂ (V x₀) (V x₀))) (𝓝 x₀)
      (𝓝 0) := by
    have := hc.tendsto x₀
    have h0 : RCLike.re (inner ℂ (V x₀) (V x₀)) - 2 * RCLike.re (inner ℂ (V x₀) (V x₀)) +
        RCLike.re (inner ℂ (V x₀) (V x₀)) = 0 := by ring
    rwa [h0] at this
  have hs := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at hs
  refine hs.congr fun x => ?_
  simp only [Function.comp_apply]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-! ## B. Translated word vectors -/

section WordVectors

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (u : List (T.labels.carrier × TestFunction))

/-- The joint word `adj(u)ʳᵉᵛ ++ u'`. -/
abbrev jWord (u' : List (T.labels.carrier × TestFunction)) :
    List (T.labels.carrier × TestFunction) := leftWord A u ++ u'

/-- The vacuum functional of the joint word at a real offset. -/
def jPsi (u' : List (T.labels.carrier × TestFunction))
    (d : Fin (jWord u u' (A := A)).length → ℝ) : ℂ :=
  extO S (wLabels (jWord u u' (A := A))) (wTest S (jWord u u' (A := A))) (fun j => (d j : ℂ))

/-- The word vector with letter `j` translated by `c j`. -/
def wVec (A : WightmanTheory H T.labels) (u : List (T.labels.carrier × TestFunction))
    (c : Fin u.length → ℝ) : H.carrier := (A.fields.vector (shiftWord A (extShift c) u)).1

theorem length_jWord (u' : List (T.labels.carrier × TestFunction)) :
    (jWord u u' (A := A)).length = u.length + u'.length := by
  simp [jWord, leftWord, adjWord]

/-- Joint real offset: reversed `c` on the left block, `c'` on the right block. -/
def joinN (A : WightmanTheory H T.labels) (u u' : List (T.labels.carrier × TestFunction))
    (c : Fin u.length → ℝ) (c' : Fin u'.length → ℝ) : Fin (jWord u u' (A := A)).length → ℝ :=
  fun j => if (j : ℕ) < u.length then extShift c (u.length - 1 - j)
    else extShift c' (j - u.length)

theorem timeVec_zero : timeVec 0 = 0 := by simp [timeVec]

/-- **Gram form.** `⟨wVec c, U(t e₀) wVec c'⟩ = Ψ(joinN c (c' + t))`. -/
theorem inner_wVec_translate (u' : List (T.labels.carrier × TestFunction)) (c : Fin u.length → ℝ) (c' : Fin u'.length → ℝ)
    (t : ℝ) :
    inner ℂ (wVec A u c) (A.translations.operator (timeVec t) (wVec A u' c')) =
      jPsi S u u' (joinN A u u' c (c' + fun _ => t)) := by
  rw [wVec, wVec, inner_shiftWord_eq_extO S, jPsi]
  have hl : (leftWord A u).length = u.length := by simp [leftWord, adjWord]
  congr 2
  funext j
  have hj : (j : ℕ) < u.length + u'.length := by
    have := j.isLt; simp only [List.length_append, hl] at this; exact this
  simp only [joinN]
  split_ifs with h1
  · rfl
  · have : (j : ℕ) - u.length < u'.length := by omega
    simp [extShift, this]

theorem inner_wVec (u' : List (T.labels.carrier × TestFunction)) (c : Fin u.length → ℝ) (c' : Fin u'.length → ℝ) :
    inner ℂ (wVec A u c) (wVec A u' c') = jPsi S u u' (joinN A u u' c c') := by
  have h := inner_wVec_translate S u u' c c' 0
  rw [timeVec_zero, A.translations.identity, ContinuousLinearMap.id_apply] at h
  rw [h]
  congr 2
  funext j; simp

theorem continuous_joinN (A : WightmanTheory H T.labels)
    (u u' : List (T.labels.carrier × TestFunction)) :
    Continuous fun p : (Fin u.length → ℝ) × (Fin u'.length → ℝ) => joinN A u u' p.1 p.2 := by
  refine continuous_pi fun j => ?_
  simp only [joinN, extShift]
  split_ifs
  · exact (continuous_apply _).comp continuous_fst
  · exact continuous_const
  · exact (continuous_apply _).comp continuous_snd
  · exact continuous_const

include S in
theorem continuous_wVec : Continuous (wVec A u) := by
  refine continuous_of_gram _ ?_
  simp_rw [inner_wVec S u u]
  exact (continuous_extO_real S _ _).comp (continuous_joinN A u u)

include S in
theorem exists_wVec_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ c, ‖wVec A u c‖ ≤ M := by
  obtain ⟨N, hN⟩ := extO_bounded S (wLabels (jWord u u (A := A))) (wTest S (jWord u u (A := A)))
  refine ⟨Real.sqrt |N|, Real.sqrt_nonneg _, fun c => ?_⟩
  have h1 : ‖wVec A u c‖ ^ 2 ≤ |N| := by
    rw [@norm_sq_eq_re_inner ℂ, inner_wVec S u u]
    refine (RCLike.re_le_norm _).trans ((hN _ (monoIm_real _)).trans (le_abs_self N))
  calc ‖wVec A u c‖ = Real.sqrt (‖wVec A u c‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt |N| := Real.sqrt_le_sqrt h1

include S in
/-- Global time translations act on the shifts. -/
theorem translate_wVec (c : Fin u.length → ℝ) (t : ℝ) :
    A.translations.operator (timeVec t) (wVec A u c) = wVec A u (c + fun _ => t) := by
  rw [wVec, translate_vector A S.axioms.w2, transWord_shiftWord A S.translations, wVec]
  congr 2
  refine shiftWord_congr A _ fun i hi => ?_
  simp [extShift, hi]

end WordVectors

/-! ## C. The iterated Bochner integral -/

section OSVectors

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (u : List (T.labels.carrier × TestFunction))

/-- `osAux A u (a₀ :: as) k b = ∫ K_{a₀}(w) · osAux A u as (k+1) (b + 2πw 1_{j ≥ k}) dw`. -/
def osAux (A : WightmanTheory H T.labels) (u : List (T.labels.carrier × TestFunction)) :
    List ℝ → ℕ → (Fin u.length → ℝ) → H.carrier
  | [], _, b => wVec A u b
  | a :: as, k, b => ∫ w : ℝ, (cauchyK a w : ℂ) •
      osAux A u as (k + 1) (b + fun j => 2 * π * w * rightInd k j)

/-- **The OS vector** `e^{-a₀H} φ(h₀) e^{-a₁H} φ(h₁) ⋯ Ω` (rigorous form). -/
def osVec (A : WightmanTheory H T.labels) (u : List (T.labels.carrier × TestFunction))
    (as : List ℝ) : H.carrier :=
  osAux A u as 0 0

/-- Cuts `k, k+1, …` paired with the separations. -/
def cutsFrom : ℕ → List ℝ → List (ℕ × ℝ)
  | _, [] => []
  | k, a :: as => (k, a) :: cutsFrom (k + 1) as

theorem continuous_shift_param {m : ℕ} (k : ℕ) :
    Continuous fun p : (Fin m → ℝ) × ℝ => p.1 + fun j => 2 * π * p.2 * rightInd k j :=
  continuous_fst.add (continuous_pi fun j => by fun_prop)

include S in
theorem osAux_props {M : ℝ} (hM : ∀ c, ‖wVec A u c‖ ≤ M) (as : List ℝ)
    (has : ∀ a ∈ as, 0 < a) : ∀ k, Continuous (osAux A u as k) ∧ ∀ b, ‖osAux A u as k b‖ ≤ M := by
  induction as with
  | nil => intro k; exact ⟨continuous_wVec S u, hM⟩
  | cons a as ih =>
    intro k
    have ha : 0 < a := has a (by simp)
    obtain ⟨hc, hb⟩ := ih (fun x hx => has x (by simp [hx])) (k + 1)
    have hcont2 : Continuous fun p : (Fin u.length → ℝ) × ℝ => (cauchyK a p.2 : ℂ) •
        osAux A u as (k + 1) (p.1 + fun j => 2 * π * p.2 * rightInd k j) :=
      (Complex.continuous_ofReal.comp ((continuous_cauchyK ha).comp continuous_snd)).smul
        (hc.comp (continuous_shift_param k))
    have hbd : ∀ b w, ‖(cauchyK a w : ℂ) •
        osAux A u as (k + 1) (b + fun j => 2 * π * w * rightInd k j)‖ ≤ cauchyK a w * M := by
      intro b w
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cauchyK_nonneg ha w)]
      exact mul_le_mul_of_nonneg_left (hb _) (cauchyK_nonneg ha w)
    refine ⟨?_, fun b => ?_⟩
    · show Continuous fun b => ∫ w : ℝ, (cauchyK a w : ℂ) •
        osAux A u as (k + 1) (b + fun j => 2 * π * w * rightInd k j)
      exact continuous_of_dominated
        (fun b => (hcont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun b => Eventually.of_forall fun w => hbd b w)
        ((integrable_cauchyK ha).mul_const M)
        (Eventually.of_forall fun w => hcont2.comp (continuous_id.prodMk continuous_const))
    · show ‖∫ w : ℝ, (cauchyK a w : ℂ) •
        osAux A u as (k + 1) (b + fun j => 2 * π * w * rightInd k j)‖ ≤ M
      calc _ ≤ ∫ w, cauchyK a w * M :=
            norm_integral_le_of_norm_le ((integrable_cauchyK ha).mul_const M)
              (Eventually.of_forall fun w => hbd b w)
        _ = M := by rw [integral_mul_const, integral_cauchyK ha, one_mul]

include S in
theorem integrable_osIntegrand (as : List ℝ) (has : ∀ x ∈ as, 0 < x) {a : ℝ} (ha : 0 < a)
    (k : ℕ) (b : Fin u.length → ℝ) :
    Integrable fun w : ℝ => (cauchyK a w : ℂ) •
      osAux A u as (k + 1) (b + fun j => 2 * π * w * rightInd k j) := by
  obtain ⟨M, -, hM⟩ := exists_wVec_bound S u
  obtain ⟨hc, hb⟩ := osAux_props S u hM as has (k + 1)
  refine ((integrable_cauchyK ha).mul_const M).mono' ?_ (Eventually.of_forall fun w => ?_)
  · exact ((Complex.continuous_ofReal.comp (continuous_cauchyK ha)).smul
      (hc.comp ((continuous_shift_param k).comp
        (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cauchyK_nonneg ha w)]
    exact mul_le_mul_of_nonneg_left (hb _) (cauchyK_nonneg ha w)

/-! ## D. Inner products and translations -/

include S in
theorem inner_osAux_right (X : H.carrier) (as : List ℝ) (has : ∀ a ∈ as, 0 < a) (k : ℕ)
    (b : Fin u.length → ℝ) :
    inner ℂ X (osAux A u as k b) =
      cauchyAvgR (fun c => inner ℂ X (wVec A u c)) (cutsFrom k as) b := by
  induction as generalizing k b with
  | nil => rfl
  | cons a as ih =>
    have ha : 0 < a := has a (by simp)
    have has' : ∀ x ∈ as, 0 < x := fun x hx => has x (by simp [hx])
    show inner ℂ X (∫ w : ℝ, (cauchyK a w : ℂ) •
        osAux A u as (k + 1) (b + fun j => 2 * π * w * rightInd k j)) = _
    rw [← integral_inner (integrable_osIntegrand S u as has' ha k b)]
    simp only [cutsFrom, cauchyAvgR]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [inner_smul_right, ih has']

include S in
theorem inner_osAux_left (Y : H.carrier) (as : List ℝ) (has : ∀ a ∈ as, 0 < a) (k : ℕ)
    (b : Fin u.length → ℝ) :
    inner ℂ (osAux A u as k b) Y =
      cauchyAvgR (fun c => inner ℂ (wVec A u c) Y) (cutsFrom k as) b := by
  induction as generalizing k b with
  | nil => rfl
  | cons a as ih =>
    have ha : 0 < a := has a (by simp)
    have has' : ∀ x ∈ as, 0 < x := fun x hx => has x (by simp [hx])
    show inner ℂ (∫ w : ℝ, (cauchyK a w : ℂ) •
        osAux A u as (k + 1) (b + fun j => 2 * π * w * rightInd k j)) Y = _
    rw [← inner_conj_symm, ← integral_inner (integrable_osIntegrand S u as has' ha k b),
      ← integral_conj]
    simp only [cutsFrom, cauchyAvgR]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [inner_conj_symm, inner_smul_left, Complex.conj_ofReal, ih has']

include S in
theorem translate_osAux (t : ℝ) (as : List ℝ) (has : ∀ a ∈ as, 0 < a) (k : ℕ)
    (b : Fin u.length → ℝ) :
    A.translations.operator (timeVec t) (osAux A u as k b) =
      osAux A u as k (b + fun _ => t) := by
  induction as generalizing k b with
  | nil => exact translate_wVec S u b t
  | cons a as ih =>
    have ha : 0 < a := has a (by simp)
    have has' : ∀ x ∈ as, 0 < x := fun x hx => has x (by simp [hx])
    show A.translations.operator (timeVec t) (∫ w : ℝ, (cauchyK a w : ℂ) •
        osAux A u as (k + 1) (b + fun j => 2 * π * w * rightInd k j)) =
      ∫ w : ℝ, (cauchyK a w : ℂ) •
        osAux A u as (k + 1) ((b + fun _ => t) + fun j => 2 * π * w * rightInd k j)
    rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_osIntegrand S u as has' ha k b)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [map_smul, ih has', add_right_comm]

theorem cauchyAvgR_append {m : ℕ} (Ψ : (Fin m → ℝ) → ℂ) (l₁ l₂ : List (ℕ × ℝ))
    (b : Fin m → ℝ) :
    cauchyAvgR (fun c => cauchyAvgR Ψ l₂ c) l₁ b = cauchyAvgR Ψ (l₁ ++ l₂) b := by
  induction l₁ generalizing b with
  | nil => rfl
  | cons p l ih =>
    simp only [cauchyAvgR, List.cons_append]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [ih]

include S in
/-- `⟨X, e^{-sH} osAux⟩` adds one Cauchy level with cut `0`. -/
theorem inner_heat_osAux (X : H.carrier) {s : ℝ} (hs : 0 < s) (as : List ℝ)
    (has : ∀ a ∈ as, 0 < a) (b : Fin u.length → ℝ) :
    inner ℂ X (heatOp A s (osAux A u as 0 b)) =
      cauchyAvgR (fun c => inner ℂ X (wVec A u c)) ((0, s) :: cutsFrom 0 as) b := by
  rw [heatOp, ← integral_inner (integrable_heatIntegrand hs _)]
  simp only [cauchyAvgR]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [heatIntegrand, inner_smul_right, translate_osAux S u _ as has, inner_osAux_right S u X as has]
  congr 2
  funext j
  simp [rightInd]

/-! ## E. Transport to the joint word -/

theorem jPsi_shift (u' : List (T.labels.carrier × TestFunction)) (d : Fin (jWord u u' (A := A)).length → ℝ) (t : ℝ) :
    jPsi S u u' (d + fun _ => t) = jPsi S u u' d := by
  rw [jPsi, jPsi, extO_wTest_real, extO_wTest_real]
  have hshift : shiftWord A (extShift (d + fun _ => t)) (jWord u u' (A := A)) =
      shiftWord A (fun i => extShift d i + t) (jWord u u' (A := A)) :=
    shiftWord_congr A _ fun i hi => by
      have hi' : i < (leftWord A u).length + u'.length := by simpa using hi
      simp [extShift, hi']
  rw [hshift, ← transWord_shiftWord A S.translations, ← translate_vector A S.axioms.w2,
    ← translate_vacuum A S.axioms.w2 (timeVec t), inner_translate]
  rw [translate_vacuum A S.axioms.w2]

theorem cauchyAvgR_shift {m : ℕ} (Φ : (Fin m → ℝ) → ℂ)
    (hΦ : ∀ d t, Φ (d + fun _ => t) = Φ d) (l : List (ℕ × ℝ)) (d : Fin m → ℝ) (t : ℝ) :
    cauchyAvgR Φ l (d + fun _ => t) = cauchyAvgR Φ l d := by
  induction l generalizing d with
  | nil => exact hΦ d t
  | cons p l ih =>
    simp only [cauchyAvgR]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [add_right_comm, ih]

theorem joinN_right_shift (u' : List (T.labels.carrier × TestFunction)) (c : Fin u.length → ℝ) (b' : Fin u'.length → ℝ) (k : ℕ)
    (w : ℝ) :
    joinN A u u' c (b' + fun j => 2 * π * w * rightInd k j) =
      joinN A u u' c b' + fun j => 2 * π * w * rightInd (u.length + k) j := by
  funext j
  have hj : (j : ℕ) < u.length + u'.length := by
    have := j.isLt; simpa [jWord, leftWord, adjWord] using this
  simp only [joinN, Pi.add_apply, extShift, rightInd]
  by_cases h1 : (j : ℕ) < u.length
  · have : ¬ u.length + k ≤ (j : ℕ) := by omega
    simp [h1, this]
  · have h2 : (j : ℕ) - u.length < u'.length := by omega
    simp only [h1, if_false, h2, dif_pos]
    by_cases h3 : k ≤ (j : ℕ) - u.length
    · have h4 : u.length + k ≤ (j : ℕ) := by omega
      simp [h3, h4]
    · have h4 : ¬ u.length + k ≤ (j : ℕ) := by omega
      simp [h3, h4]

theorem cauchyAvgR_joinN_right (u' : List (T.labels.carrier × TestFunction)) (Φ : (Fin (jWord u u' (A := A)).length → ℝ) → ℂ)
    (c : Fin u.length → ℝ) (l : List (ℕ × ℝ)) (b' : Fin u'.length → ℝ) :
    cauchyAvgR (fun c' => Φ (joinN A u u' c c')) l b' =
      cauchyAvgR Φ (l.map fun p => (u.length + p.1, p.2)) (joinN A u u' c b') := by
  induction l generalizing b' with
  | nil => rfl
  | cons p l ih =>
    simp only [cauchyAvgR, List.map_cons]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [ih, joinN_right_shift]

/-- Left cuts `m - k, m - (k+1), …`. -/
def leftCuts (m : ℕ) : ℕ → List ℝ → List (ℕ × ℝ)
  | _, [] => []
  | k, a :: as => (m - k, a) :: leftCuts m (k + 1) as

theorem joinN_left_shift (u' : List (T.labels.carrier × TestFunction)) (b : Fin u.length → ℝ) (c₁ : Fin u'.length → ℝ) (k : ℕ)
    (w : ℝ) :
    joinN A u u' (b + fun j => 2 * π * w * rightInd k j) c₁ =
      (joinN A u u' b c₁ + fun j => 2 * π * (-w) * rightInd (u.length - k) j) +
        fun _ => 2 * π * w := by
  funext j
  have hj : (j : ℕ) < u.length + u'.length := by
    have := j.isLt; simpa [jWord, leftWord, adjWord] using this
  simp only [joinN, Pi.add_apply, extShift, rightInd]
  by_cases h1 : (j : ℕ) < u.length
  · have h2 : u.length - 1 - (j : ℕ) < u.length := by omega
    simp only [h1, if_true, h2, dif_pos]
    by_cases h3 : k ≤ u.length - 1 - (j : ℕ)
    · have h4 : ¬ u.length - k ≤ (j : ℕ) := by omega
      simp [h3, h4]
    · have h4 : u.length - k ≤ (j : ℕ) := by omega
      simp [h3, h4]
  · have h4 : u.length - k ≤ (j : ℕ) := by omega
    simp [h1, h4]

theorem cauchyK_neg (a w : ℝ) : cauchyK a (-w) = cauchyK a w := by
  simp [cauchyK]

theorem cauchyAvgR_joinN_left (u' : List (T.labels.carrier × TestFunction)) (Φ : (Fin (jWord u u' (A := A)).length → ℝ) → ℂ)
    (hΦ : ∀ d t, Φ (d + fun _ => t) = Φ d) (c₁ : Fin u'.length → ℝ) (as : List ℝ) (k : ℕ)
    (b : Fin u.length → ℝ) :
    cauchyAvgR (fun c => Φ (joinN A u u' c c₁)) (cutsFrom k as) b =
      cauchyAvgR Φ (leftCuts u.length k as) (joinN A u u' b c₁) := by
  induction as generalizing k b with
  | nil => rfl
  | cons a as ih =>
    simp only [cutsFrom, leftCuts, cauchyAvgR]
    have hinv := cauchyAvgR_shift Φ hΦ (leftCuts u.length (k + 1) as)
    have h1 : ∀ w : ℝ, (cauchyK a w : ℂ) *
        cauchyAvgR (fun c => Φ (joinN A u u' c c₁)) (cutsFrom (k + 1) as)
          (b + fun j => 2 * π * w * rightInd k j) =
        (fun w => (cauchyK a w : ℂ) * cauchyAvgR Φ (leftCuts u.length (k + 1) as)
          (joinN A u u' b c₁ + fun j => 2 * π * w * rightInd (u.length - k) j)) (-w) := by
      intro w
      simp only
      rw [ih, joinN_left_shift, hinv, cauchyK_neg]
    simp_rw [h1]
    exact integral_neg_eq_self (fun w : ℝ => (cauchyK a w : ℂ) *
      cauchyAvgR Φ (leftCuts u.length (k + 1) as)
        (joinN A u u' b c₁ + fun j => 2 * π * w * rightInd (u.length - k) j)) volume

/-! ## F. The OS matrix element of `e^{-sH}` -/

include S in
/-- **Main identity (Hilbert side).** `⟨osAux b, e^{-sH} osAux b'⟩` is the iterated Cauchy
average of the vacuum functional of `adj(u)ʳᵉᵛ ++ u` with left cuts `m-k`, the cut `m`
for `s`, and right cuts `m+k`. -/
theorem inner_osAux_heat (u' : List (T.labels.carrier × TestFunction)) (as as' : List ℝ) (has : ∀ a ∈ as, 0 < a) (has' : ∀ a ∈ as', 0 < a)
    {s : ℝ} (hs : 0 < s) (b : Fin u.length → ℝ) (b' : Fin u'.length → ℝ) :
    inner ℂ (osAux A u as 0 b) (heatOp A s (osAux A u' as' 0 b')) =
      cauchyAvgR (jPsi S u u') (leftCuts u.length 0 as ++
        ((0, s) :: cutsFrom 0 as').map fun p => (u.length + p.1, p.2)) (joinN A u u' b b') := by
  rw [inner_osAux_left S u _ as has]
  have hin : ∀ c, inner ℂ (wVec A u c) (heatOp A s (osAux A u' as' 0 b')) =
      cauchyAvgR (jPsi S u u') (((0, s) :: cutsFrom 0 as').map fun p => (u.length + p.1, p.2))
        (joinN A u u' c b') := by
    intro c
    rw [inner_heat_osAux S u' _ hs as' has']
    simp_rw [inner_wVec S u u']
    exact cauchyAvgR_joinN_right u u' (jPsi S u u') c _ b'
  simp_rw [hin]
  rw [cauchyAvgR_joinN_left u u' _ (cauchyAvgR_shift _ (jPsi_shift S u u') _) b' as 0 b,
    cauchyAvgR_append]

include S in
/-- Same without the heat operator: `⟨osAux b, osAux b'⟩`. -/
theorem inner_osAux_osAux (u' : List (T.labels.carrier × TestFunction)) (as as' : List ℝ) (has : ∀ a ∈ as, 0 < a)
    (has' : ∀ a ∈ as', 0 < a) (b : Fin u.length → ℝ) (b' : Fin u'.length → ℝ) :
    inner ℂ (osAux A u as 0 b) (osAux A u' as' 0 b') =
      cauchyAvgR (jPsi S u u') (leftCuts u.length 0 as ++
        (cutsFrom 0 as').map fun p => (u.length + p.1, p.2)) (joinN A u u' b b') := by
  rw [inner_osAux_left S u _ as has]
  have hin : ∀ c, inner ℂ (wVec A u c) (osAux A u' as' 0 b') =
      cauchyAvgR (jPsi S u u') ((cutsFrom 0 as').map fun p => (u.length + p.1, p.2))
        (joinN A u u' c b') := by
    intro c
    rw [inner_osAux_right S u' _ as' has']
    simp_rw [inner_wVec S u u']
    exact cauchyAvgR_joinN_right u u' (jPsi S u u') c _ b'
  simp_rw [hin]
  rw [cauchyAvgR_joinN_left u u' _ (cauchyAvgR_shift _ (jPsi_shift S u u') _) b' as 0 b,
    cauchyAvgR_append]

end OSVectors

end MassGapBridge.Euclid
