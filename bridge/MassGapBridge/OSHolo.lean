import MassGapBridge.OSShift

/-!
# Phase 2.6, Mission A (part 2): holomorphy of shifted sharp vectors in a tail variable

For a word `u`, separations `as` and real shifts `d`, fix a letter `k < u.length` and the
**tail variable** `z ∈ ℂ`:

* the real part `Re z` translates the letters `j ≥ k` rigidly in real time
  (`d ↦ d + Re z · tail k`);
* the imaginary part `Im z` is added to the single separation `a_k`
  (`as ↦ addAt k (Im z) as`).

In the joint offset this moves the right letters `p ≥ m + k` by exactly `z`
(`osOff_tail`). Consequently

* `differentiableOn_inner_osVec_tail`: `z ↦ ⟨osVec v as', V(z)⟩` is holomorphic on
  `{Im z > -a_k}` for every OS vector `osVec v as'` (public `wave` holomorphy);
* `norm_osSharpB_tail_le`: `‖V(z)‖` is bounded on every `{Im z ≥ -a_k + γ}`;
* `differentiableOn_inner_tail`: hence `z ↦ ⟨ψ, V(z)⟩` is holomorphic for **every** `ψ`
  (density of OS vectors, `OSTotal`, and locally uniform limits).

Seed-independent.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set Real YangMills YangMills.Hierarchy
  YangMillsMassGap MassGapBridge.Tube

/-! ## A. List arithmetic of the tail variable -/

section Lists

/-- Add `y` to the `k`-th entry of a list. -/
def addAt : ℕ → ℝ → List ℝ → List ℝ
  | _, _, [] => []
  | 0, y, a :: as => (a + y) :: as
  | k + 1, y, a :: as => a :: addAt k y as

@[simp] theorem length_addAt (k : ℕ) (y : ℝ) (as : List ℝ) :
    (addAt k y as).length = as.length := by
  induction as generalizing k with
  | nil => cases k <;> rfl
  | cons a as ih => cases k <;> simp [addAt, ih]

theorem addAt_zero (k : ℕ) (as : List ℝ) : addAt k 0 as = as := by
  induction as generalizing k with
  | nil => cases k <;> rfl
  | cons a as ih => cases k <;> simp [addAt, ih]

theorem addAt_addAt (k : ℕ) (y y' : ℝ) (as : List ℝ) :
    addAt k y' (addAt k y as) = addAt k (y + y') as := by
  induction as generalizing k with
  | nil => cases k <;> rfl
  | cons a as ih => cases k <;> simp [addAt, ih, add_assoc]

/-- Every entry of `addAt k y as` is an entry of `as` or `as[k] + y`. -/
theorem mem_addAt {k : ℕ} {y : ℝ} {as : List ℝ} {b : ℝ} (hb : b ∈ addAt k y as) :
    b ∈ as ∨ ∃ h : k < as.length, b = as[k] + y := by
  induction as generalizing k with
  | nil => cases k <;> simp [addAt] at hb
  | cons a as ih =>
    cases k with
    | zero =>
      simp only [addAt, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact Or.inr ⟨by simp, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ hb)
    | succ k =>
      simp only [addAt, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih hb with h | ⟨hk, rfl⟩
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr ⟨by simpa using hk, rfl⟩

theorem addAt_pos {k : ℕ} {y : ℝ} {as : List ℝ} (has : ∀ a ∈ as, 0 < a)
    (hk : ∀ h : k < as.length, 0 < as[k] + y) : ∀ b ∈ addAt k y as, 0 < b := by
  intro b hb
  rcases mem_addAt hb with h | ⟨h, rfl⟩
  · exact has b h
  · exact hk h

theorem addAt_ge {k : ℕ} {y δ : ℝ} {as : List ℝ} (has : ∀ a ∈ as, δ ≤ a)
    (hk : ∀ h : k < as.length, δ ≤ as[k] + y) : ∀ b ∈ addAt k y as, δ ≤ b := by
  intro b hb
  rcases mem_addAt hb with h | ⟨h, rfl⟩
  · exact has b h
  · exact hk h

/-- Real weight of a cut list at position `p`. -/
def gR (l : List (ℕ × ℝ)) (p : ℕ) : ℝ := (l.map fun q => q.2 * if q.1 ≤ p then 1 else 0).sum

theorem gR_append (l₁ l₂ : List (ℕ × ℝ)) (p : ℕ) : gR (l₁ ++ l₂) p = gR l₁ p + gR l₂ p := by
  simp [gR]

theorem gapN_imagL (l : List (ℕ × ℝ)) (p : ℕ) : gapN (imagL l) p = (gR l p : ℂ) * I := by
  induction l with
  | nil => simp [gapN, imagL, gR]
  | cons q l ih =>
    simp only [imagL, List.map_cons] at ih ⊢
    simp only [gapN, ih, gR, List.map_cons, List.sum_cons]
    push_cast
    split_ifs <;> ring

theorem map_cutsFrom (m s : ℕ) (as : List ℝ) :
    (cutsFrom s as).map (fun q => (m + q.1, q.2)) = cutsFrom (m + s) as := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [cutsFrom, List.map_cons, ih (s + 1)]
    rfl

/-- **Cut weights of `addAt`.** -/
theorem gR_cutsFrom_addAt (s k : ℕ) (y : ℝ) (as : List ℝ) (hk : k < as.length) (p : ℕ) :
    gR (cutsFrom s (addAt k y as)) p =
      gR (cutsFrom s as) p + y * if s + k ≤ p then 1 else 0 := by
  induction as generalizing s k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero =>
      simp only [addAt, cutsFrom, gR, List.map_cons, List.sum_cons, add_zero]
      split_ifs <;> ring
    | succ k =>
      have hk' : k < as.length := by simpa using hk
      have := ih (s + 1) k hk'
      simp only [gR] at this ⊢
      simp only [addAt, cutsFrom, List.map_cons, List.sum_cons, this]
      have he : s + 1 + k = s + (k + 1) := by ring
      rw [he]; ring

theorem gR_osCuts0_addAt (m k : ℕ) (y : ℝ) (as' as : List ℝ) (hk : k < as.length) (p : ℕ) :
    gR (osCuts0 m as' (addAt k y as)) p =
      gR (osCuts0 m as' as) p + y * if m + k ≤ p then 1 else 0 := by
  simp only [osCuts0, gR_append, map_cutsFrom, add_zero]
  rw [gR_cutsFrom_addAt m k y as hk]
  ring

/-- Indicator of the tail `j ≥ k`. -/
def tail (k j : ℕ) : ℝ := if k ≤ j then 1 else 0

theorem offN_tail (m k : ℕ) (d' d : ℕ → ℝ) (c : ℝ) (p : ℕ) :
    offN m d' (d + fun j => c * tail k j) p =
      offN m d' d p + c * if m + k ≤ p then 1 else 0 := by
  by_cases h1 : p < m
  · have h2 : ¬ m + k ≤ p := by omega
    simp [offN, h1, h2]
  · have h3 : (k ≤ p - m) ↔ (m + k ≤ p) := by omega
    simp only [offN, h1, if_false, Pi.add_apply, tail]
    by_cases h4 : m + k ≤ p
    · simp [h4, h3.2 h4]
    · simp [h4, mt h3.1 h4]

/-- **The tail variable moves the right letters `p ≥ m + k` by exactly `z`.** -/
theorem osOff_tail (m k : ℕ) (d' d : ℕ → ℝ) (as' as : List ℝ) (hk : k < as.length) (z : ℂ)
    (p : ℕ) :
    osOff m d' (d + fun j => z.re * tail k j) as' (addAt k z.im as) p =
      osOff m d' d as' as p + z * ((if m + k ≤ p then 1 else 0 : ℝ) : ℂ) := by
  simp only [osOff, gapN_imagL, gR_osCuts0_addAt m k z.im as' as hk, offN_tail]
  conv_rhs => rw [← Complex.re_add_im z]
  push_cast
  split_ifs <;> ring

end Lists

/-! ## B. Uniform separation and uniform `wave` bounds -/

section Uniform

theorem cuts_separated_le {n m m' : ℕ} {as as' : List ℝ} (hlen : as.length = m)
    (hlen' : as'.length = m') {δ : ℝ} (hδ : 0 < δ) (hle : ∀ a ∈ as ++ as', δ ≤ a)
    (L : List (ℕ × ℝ)) (hL : ∀ p ∈ L, 0 < p.2) (hleft : ∀ p ∈ leftCuts m 0 as, p ∈ L)
    (hright : ∀ p ∈ cutsFrom 0 as', (m + p.1, p.2) ∈ L) (hn : n = m + m') :
    Separated (gapOff (n := n) (imagL L)) δ := by
  refine ⟨hδ, fun a b hab => ?_⟩
  refine gapOff_im_sep _ (fun p hp => (hL p hp).le) hab.le ?_
  have hab' : (a : ℕ) < b := hab
  have hb := b.isLt
  by_cases h1 : (a : ℕ) + 1 ≤ m
  · have hj : m - 1 - (a : ℕ) < as.length := by omega
    refine ⟨(m - (0 + (m - 1 - (a : ℕ))), as[m - 1 - (a : ℕ)]), ?_, ?_, ?_, ?_⟩
    · exact hleft _ (getElem_mem_leftCuts m as 0 _ hj)
    · show (a : ℕ) < m - (0 + (m - 1 - (a : ℕ))); omega
    · show m - (0 + (m - 1 - (a : ℕ))) ≤ (b : ℕ); omega
    · exact hle _ (List.mem_append_left _ (List.getElem_mem _))
  · have hj : (a : ℕ) + 1 - m < as'.length := by omega
    refine ⟨(m + (0 + ((a : ℕ) + 1 - m)), as'[(a : ℕ) + 1 - m]), ?_, ?_, ?_, ?_⟩
    · exact hright _ (getElem_mem_cutsFrom as' 0 _ hj)
    · show (a : ℕ) < m + (0 + ((a : ℕ) + 1 - m)); omega
    · show m + (0 + ((a : ℕ) + 1 - m)) ≤ (b : ℕ); omega
    · exact hle _ (List.mem_append_right _ (List.getElem_mem _))

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- **Explicit separation of shifted OS offsets**: the smallest separation separates. -/
theorem osOff_separated_le (v u : List (T.labels.carrier × TestFunction)) (as' as : List ℝ)
    (hlen' : as'.length = v.length) (hlen : as.length = u.length) {δ : ℝ} (hδ : 0 < δ)
    (hle : ∀ a ∈ as' ++ as, δ ≤ a) (d' d : ℕ → ℝ) :
    Separated (fun p : Fin (jWord v u (A := A)).length => osOff v.length d' d as' as p) δ := by
  have hpos' : ∀ a ∈ as', 0 < a := fun a ha => hδ.trans_le (hle a (List.mem_append_left _ ha))
  have hpos : ∀ a ∈ as, 0 < a := fun a ha => hδ.trans_le (hle a (List.mem_append_right _ ha))
  have h0 : Separated (gapOff (n := (jWord v u (A := A)).length)
      (imagL (osCuts0 v.length as' as))) δ :=
    cuts_separated_le hlen' hlen hδ hle _ (osCuts0_pos v.length hpos' hpos)
      (fun p hp => List.mem_append_left _ hp)
      (fun p hp => by
        simp only [osCuts0, List.mem_append, List.mem_map]
        exact Or.inr ⟨p, hp, rfl⟩) (length_jWord v u)
  have h := h0.add_real fun p : Fin (jWord v u (A := A)).length => offN v.length d' d p
  convert h using 1
  funext p
  simp [osOff, gapOff_eq_gapN]

/-- **Uniform `wave` bound** in terms of the separation only. -/
theorem wave_sep_bound_unif {n : ℕ} (v : Fin n → T.labels.carrier) :
    ∃ K : ℝ, ∃ m : ℕ, 0 ≤ K ∧ ∀ (o : Fin n → ℂ) (δ : ℝ), Separated o δ →
      ∀ x : Points n, ‖S.wave n (cfg x 0 o) (spatialPoints x) v‖ ≤ K * (min δ 1)⁻¹ ^ m := by
  obtain ⟨m, K, hK, hb⟩ := S.sliceGrowth n v
  refine ⟨K, m, hK, fun o δ h x => ?_⟩
  have hγ1 : min δ 1 ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min h.1 one_pos, min_le_right _ _⟩
  have hg := hb (cfgHeight 0 o) (min δ 1) hγ1 (fun a b hab => by
      have h1 := h.2 a b hab
      simp only [cfgHeight, zero_im, zero_mul, zero_add]
      linarith [min_le_left δ 1])
    (x + timeShift (cfgShift 0 o))
  rwa [← cfg_eq_complexShift, spatialPoints_add_timeShift] at hg

theorem continuous_wave_scaleL {n : ℕ} (v : Fin n → T.labels.carrier) {o : Fin n → ℂ} {δ : ℝ}
    (h : Separated o δ) (c : Fin n → ℝ) :
    Continuous fun y : Points n => S.wave n (cfg (scaleL n c y) 0 o) (spatialPoints y) v := by
  haveI : ContinuousSMul ℝ (Points n) := IsBoundedSMul.continuousSMul
  have h1 := continuous_wave_sep S v h
  have h2 : Continuous (fun y : Points n => scaleL n c y) :=
    LinearMap.continuous_of_finiteDimensional _
  refine (h1.comp h2).congr fun y => ?_
  simp only [Function.comp_apply, spatialPoints_scaleL]

theorem differentiableAt_wave_dir {n : ℕ} (v : Fin n → T.labels.carrier) (y : Points n)
    (c : Fin n → ℝ) (o₀ e : Fin n → ℂ) (w : ℂ) {δ : ℝ}
    (h : Separated (fun p => o₀ p + w * e p) δ) :
    DifferentiableAt ℂ (fun w : ℂ => S.wave n (cfg (scaleL n c y) 0 (fun p => o₀ p + w * e p))
      (spatialPoints y) v) w := by
  have hmem := cfg_zero_mem_orderedTube (scaleL n c y) h
  have hW := (S.holomorphic n v (spatialPoints y)).differentiableAt
    (isOpen_orderedTube.mem_nhds hmem)
  have hc : DifferentiableAt ℂ (fun w : ℂ => cfg (scaleL n c y) 0 (fun p => o₀ p + w * e p)) w := by
    refine differentiableAt_pi.2 fun j => ?_
    simp only [cfg]
    fun_prop
  exact hW.comp w hc

end Uniform

/-! ## C. Holomorphy against OS vectors -/

section HoloOS

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (v u : List (T.labels.carrier × TestFunction))

/-- Direction of the tail variable in the joint offset. -/
def tailDir (m k N : ℕ) : Fin N → ℂ := fun p => ((if m + k ≤ (p : ℕ) then 1 else 0 : ℝ) : ℂ)

theorem sep_tail (as' as : List ℝ) (hlen' : as'.length = v.length) (hlen : as.length = u.length)
    (d' d : ℕ → ℝ) {k : ℕ} (hk : k < as.length) {δ : ℝ} (hδ : 0 < δ)
    (hle : ∀ a ∈ as' ++ as, δ ≤ a) (w : ℂ) (hw : δ ≤ as[k] + w.im) :
    Separated (fun p : Fin (jWord v u (A := A)).length =>
      osOff v.length d' d as' as p + w * tailDir v.length k _ p) δ := by
  have h := osOff_separated_le (A := A) v u as' (addAt k w.im as) hlen'
    (by simpa using hlen) hδ (fun a ha => by
      rcases List.mem_append.1 ha with h | h
      · exact hle a (List.mem_append_left _ h)
      · exact addAt_ge (fun b hb => hle b (List.mem_append_right _ hb)) (fun _ => hw) a h)
    d' (d + fun j => w.re * tail k j)
  convert h using 1
  funext p
  rw [osOff_tail v.length k d' d as' as hk w]
  rfl

theorem inner_osVec_tail (as' as : List ℝ) (hlen' : as'.length = v.length)
    (hlen : as.length = u.length) (has' : ∀ a ∈ as', 0 < a) (has : ∀ a ∈ as, 0 < a)
    (d : ℕ → ℝ) {k : ℕ} (hk : k < as.length) (z : ℂ) (hz : 0 < as[k] + z.im) :
    inner ℂ (osVec A v as') (osSharpB A u (addAt k z.im as) (d + fun j => z.re * tail k j)) =
      ∫ y : Points (jWord v u (A := A)).length,
        S.wave _ (cfg (scaleL _ (fun j => wt v.length 1 0 j) y) 0
            (fun p => osOff v.length (fun _ => 0) d as' as p + z * tailDir v.length k _ p))
          (spatialPoints y) (wLabels (jWord v u (A := A))) *
          tensorTest (wTests (jWord v u (A := A))) y := by
  have h := inner_osAux_osSharpB S v u as' (addAt k z.im as) hlen' (by simpa using hlen) has'
    (addAt_pos has (fun _ => hz)) (fun _ => 0) (d + fun j => z.re * tail k j)
  have e : osVec A v as' = osAux A v as' 0 (fun j => (fun _ : ℕ => (0 : ℝ)) j) := rfl
  rw [e, h]
  simp only [osOff_tail v.length k (fun _ => (0 : ℝ)) d as' as hk z, tailDir]

include S in
theorem integrable_tensor_jWord :
    Integrable (tensorTest (wTests (jWord v u (A := A)))) := by
  obtain ⟨f, hf, -⟩ := S.tensor _ (wLabels (jWord v u (A := A))) (wTests (jWord v u (A := A)))
  have : tensorTest (wTests (jWord v u (A := A))) = f := funext fun x => (hf x).symm
  rw [this]; exact f.integrable

include S in
/-- **Holomorphy against OS vectors.** -/
theorem differentiableOn_inner_osVec_tail (as' as : List ℝ) (hlen' : as'.length = v.length)
    (hlen : as.length = u.length) (has' : ∀ a ∈ as', 0 < a) (has : ∀ a ∈ as, 0 < a)
    (d : ℕ → ℝ) {k : ℕ} (hk : k < as.length) :
    DifferentiableOn ℂ (fun z : ℂ =>
      inner ℂ (osVec A v as') (osSharpB A u (addAt k z.im as) (d + fun j => z.re * tail k j)))
      {z : ℂ | 0 < as[k] + z.im} := by
  obtain ⟨δ0, hδ0, hle0⟩ := exists_lower_bound (as' ++ as) fun a ha => by
    rcases List.mem_append.1 ha with h | h
    · exact has' a h
    · exact has a h
  obtain ⟨K, mm, -, hbd⟩ := wave_sep_bound_unif S (wLabels (jWord v u (A := A)))
  have hint := integrable_tensor_jWord S v u
  intro z0 hz0
  have hz0' : 0 < as[k] + z0.im := hz0
  set γ := min δ0 ((as[k] + z0.im) / 2) with hγdef
  have hγ : 0 < γ := lt_min hδ0 (by linarith)
  set U : Set ℂ := {z : ℂ | γ < as[k] + z.im} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.add continuous_im)
  have hz0U : z0 ∈ U := by
    show γ < as[k] + z0.im
    have : γ ≤ (as[k] + z0.im) / 2 := min_le_right _ _
    linarith
  set o : ℂ → Fin (jWord v u (A := A)).length → ℂ :=
    fun w p => osOff v.length (fun _ => 0) d as' as p + w * tailDir v.length k _ p with hodef
  have hsep : ∀ w ∈ U, Separated (o w) γ := fun w hw =>
    sep_tail (A := A) v u as' as hlen' hlen (fun _ => 0) d hk hγ
      (fun a ha => (min_le_left _ _).trans (hle0 a ha)) w (le_of_lt hw)
  set wt0 : Fin (jWord v u (A := A)).length → ℝ := fun j => wt v.length 1 0 j
  have hG : DifferentiableOn ℂ (fun w => ∫ y : Points (jWord v u (A := A)).length,
      S.wave _ (cfg (scaleL _ wt0 y) 0 (o w)) (spatialPoints y) (wLabels (jWord v u (A := A))) *
        tensorTest (wTests (jWord v u (A := A))) y) U := by
    refine differentiableOn_integral_of_bounded hU
      (fun w y => S.wave _ (cfg (scaleL _ wt0 y) 0 (o w)) (spatialPoints y)
        (wLabels (jWord v u (A := A)))) ?_ ?_ (B := K * (min γ 1)⁻¹ ^ mm) ?_ hint
    · intro y w hw
      exact (differentiableAt_wave_dir S (wLabels (jWord v u (A := A))) y wt0
        (fun p => osOff v.length (fun _ => 0) d as' as p) (tailDir v.length k _) w
        (hsep w hw)).differentiableWithinAt
    · intro w hw
      exact (continuous_wave_scaleL S (wLabels (jWord v u (A := A))) (hsep w hw)
        wt0).aestronglyMeasurable
    · intro w hw y
      have := hbd _ γ (hsep w hw) (scaleL _ wt0 y)
      rwa [spatialPoints_scaleL] at this
  have hev : (fun z : ℂ =>
      inner ℂ (osVec A v as') (osSharpB A u (addAt k z.im as) (d + fun j => z.re * tail k j)))
      =ᶠ[𝓝 z0] (fun w => ∫ y : Points (jWord v u (A := A)).length,
      S.wave _ (cfg (scaleL _ wt0 y) 0 (o w)) (spatialPoints y) (wLabels (jWord v u (A := A))) *
        tensorTest (wTests (jWord v u (A := A))) y) := by
    filter_upwards [hU.mem_nhds hz0U] with w hw
    exact inner_osVec_tail S v u as' as hlen' hlen has' has d hk w (hγ.trans hw)
  exact (((hG z0 hz0U).differentiableAt (hU.mem_nhds hz0U)).congr_of_eventuallyEq
    hev).differentiableWithinAt

end HoloOS

/-! ## D. Norm bound and holomorphy against every vector -/

section HoloAll

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (u : List (T.labels.carrier × TestFunction))

include S in
/-- **Uniform norm bound** for shifted sharp vectors with separations `≥ δ`. -/
theorem exists_norm_osSharpB_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ (as : List ℝ) (d : ℕ → ℝ), as.length = u.length → (∀ a ∈ as, δ ≤ a) →
      ‖osSharpB A u as d‖ ≤ M := by
  obtain ⟨K, mm, hK, hbd⟩ := wave_sep_bound_unif S (wLabels (jWord u u (A := A)))
  have hint := integrable_tensor_jWord S u u
  refine ⟨Real.sqrt (K * (min δ 1)⁻¹ ^ mm *
    ∫ y, ‖tensorTest (wTests (jWord u u (A := A))) y‖), fun as d hlen hle => ?_⟩
  have has : ∀ a ∈ as, 0 < a := fun a ha => hδ.trans_le (hle a ha)
  have hsep := osOff_separated_le (A := A) u u as as hlen hlen hδ (fun a ha => by
    rcases List.mem_append.1 ha with h | h <;> exact hle a h) d d
  have hin := inner_osSharpB S u u as as hlen hlen has has d d
  rw [Real.le_sqrt (norm_nonneg _)]
  have h1 : ‖osSharpB A u as d‖ ^ 2 = ‖inner ℂ (osSharpB A u as d) (osSharpB A u as d)‖ := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [h1, hin]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
    (hint.norm.const_mul _) (Eventually.of_forall fun y => ?_)
  have hb := hbd _ δ hsep (scaleL _ 0 y)
  rw [cfg_scaleL_zero, spatialPoints_scaleL] at hb
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  exact mul_nonneg (mul_nonneg hK (pow_nonneg (inv_nonneg.2 (le_min hδ.le zero_le_one)) _))
    (integral_nonneg fun _ => norm_nonneg _)

include S in
/-- **Holomorphy in the tail variable against every vector.** -/
theorem differentiableOn_inner_tail (ψ : H.carrier) (as : List ℝ) (hlen : as.length = u.length)
    (has : ∀ a ∈ as, 0 < a) (d : ℕ → ℝ) {k : ℕ} (hk : k < as.length) :
    DifferentiableOn ℂ (fun z : ℂ =>
      inner ℂ ψ (osSharpB A u (addAt k z.im as) (d + fun j => z.re * tail k j)))
      {z : ℂ | 0 < as[k] + z.im} := by
  set V : ℂ → H.carrier := fun z => osSharpB A u (addAt k z.im as) (d + fun j => z.re * tail k j)
    with hVdef
  have hspan : ∀ φ ∈ Submodule.span ℂ (osSet A),
      DifferentiableOn ℂ (fun z => inner ℂ φ (V z)) {z : ℂ | 0 < as[k] + z.im} := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, as', hlen', has', rfl⟩ := hx
      exact differentiableOn_inner_osVec_tail S v u as' as hlen' hlen has' has d hk
    | zero => simpa using differentiableOn_const (c := (0 : ℂ))
    | add x y _ _ hx hy =>
      simp only [inner_add_left]
      exact hx.add hy
    | smul c x _ hx =>
      simp only [inner_smul_left]
      exact hx.const_mul _
  intro z0 hz0
  have hz0' : 0 < as[k] + z0.im := hz0
  obtain ⟨δ0, hδ0, hle0⟩ := exists_lower_bound as has
  set γ := min δ0 ((as[k] + z0.im) / 2) with hγdef
  have hγ : 0 < γ := lt_min hδ0 (by linarith)
  set U : Set ℂ := {z : ℂ | γ < as[k] + z.im} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.add continuous_im)
  have hz0U : z0 ∈ U := by
    show γ < as[k] + z0.im
    have : γ ≤ (as[k] + z0.im) / 2 := min_le_right _ _
    linarith
  have hUsub : U ⊆ {z : ℂ | 0 < as[k] + z.im} := fun z hz => hγ.trans hz
  obtain ⟨M, hM⟩ := exists_norm_osSharpB_le S u hγ
  have hVb : ∀ z ∈ U, ‖V z‖ ≤ M := fun z hz =>
    hM _ _ (by simpa using hlen)
      (addAt_ge (fun a ha => (min_le_left _ _).trans (hle0 a ha)) (fun _ => le_of_lt hz))
  have hψ : ψ ∈ closure (Submodule.span ℂ (osSet A) : Set H.carrier) := by
    rw [← Submodule.topologicalClosure_coe, topologicalClosure_span_osSet S]
    trivial
  obtain ⟨φ, hφmem, hφlim⟩ := mem_closure_iff_seq_limit.1 hψ
  have hunif : TendstoUniformlyOn (fun n z => inner ℂ (φ n) (V z)) (fun z => inner ℂ ψ (V z))
      atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h0 : Tendsto (fun n => ‖φ n - ψ‖ * (|M| + 1)) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hφlim).mul_const (|M| + 1)
      simpa using this
    filter_upwards [(tendsto_order.1 h0).2 ε hε] with n hn z hz
    rw [dist_eq_norm, ← inner_sub_left]
    calc ‖inner ℂ (ψ - φ n) (V z)‖ ≤ ‖ψ - φ n‖ * ‖V z‖ := norm_inner_le_norm _ _
      _ ≤ ‖φ n - ψ‖ * (|M| + 1) := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left ((hVb z hz).trans ((le_abs_self M).trans
            (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _)
      _ < ε := hn
  have hdiff := hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (hspan _ (hφmem n)).mono hUsub) hU
  exact ((hdiff z0 hz0U).differentiableAt (hU.mem_nhds hz0U)).differentiableWithinAt

end HoloAll

/-! ## E. Identity theorem: from time-zero sharp vectors to all real shifts -/

section Identity

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A) (u : List (T.labels.carrier × TestFunction))

theorem osSharpB_congr (as : List ℝ) {d d' : ℕ → ℝ} (h : ∀ j < u.length, d j = d' j) :
    osSharpB A u as d = osSharpB A u as d' := by
  unfold osSharpB
  congr 1
  funext c
  congr 1
  funext j
  exact h j (by have := j.isLt; simpa [length_scW] using this)

theorem convex_tailDomain (a : ℝ) : Convex ℝ {z : ℂ | 0 < a + z.im} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_setOf_eq, add_im, smul_im, smul_eq_mul] at hx hy ⊢
  have : a = s * a + t * a := by rw [← add_mul, hst, one_mul]
  have key : a + (s * x.im + t * y.im) = s * (a + x.im) + t * (a + y.im) := by
    linear_combination this
  rw [key]
  rcases hs.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg ht hy.le)
  · rw [← h] at hst ⊢
    simp only [zero_add] at hst
    rw [hst]; simpa using hy

include S in
/-- **Induction over tail translations.** -/
theorem inner_osSharpB_tailSum (ψ : H.carrier)
    (h0 : ∀ as : List ℝ, as.length = u.length → (∀ a ∈ as, 0 < a) →
      inner ℂ ψ (osSharp A u as) = 0) :
    ∀ (k : ℕ) (as : List ℝ), as.length = u.length → (∀ a ∈ as, 0 < a) → ∀ t : ℕ → ℝ,
      inner ℂ ψ (osSharpB A u as (fun j => ∑ i ∈ Finset.range k, t i * tail i j)) = 0 := by
  intro k
  induction k with
  | zero =>
    intro as hlen has t
    simp only [Finset.range_zero, Finset.sum_empty]
    exact h0 as hlen has
  | succ k ih =>
    intro as hlen has t
    set D : ℕ → ℝ := fun j => ∑ i ∈ Finset.range k, t i * tail i j with hDdef
    have hsplit : (fun j => ∑ i ∈ Finset.range (k + 1), t i * tail i j) =
        D + fun j => t k * tail k j := by
      funext j; simp [hDdef, Finset.sum_range_succ]
    rw [hsplit]
    by_cases hk : k < as.length
    · set U : Set ℂ := {z : ℂ | 0 < as[k] + z.im} with hUdef
      have hak : 0 < as[k] := has _ (List.getElem_mem hk)
      have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.add continuous_im)
      have hpre : IsPreconnected U := (convex_tailDomain as[k]).isPreconnected
      have hz0 : (0 : ℂ) ∈ U := by show 0 < as[k] + (0 : ℂ).im; simpa using hak
      have hf : AnalyticOnNhd ℂ (fun z : ℂ =>
          inner ℂ ψ (osSharpB A u (addAt k z.im as) (D + fun j => z.re * tail k j))) U :=
        (differentiableOn_inner_tail S u ψ as hlen has D hk).analyticOnNhd hU
      have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
          inner ℂ ψ (osSharpB A u (addAt k z.im as) (D + fun j => z.re * tail k j)) = 0 := by
        have hmap : Tendsto (fun y : ℝ => (y : ℂ) * I) (𝓝[≠] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : Continuous (fun y : ℝ => (y : ℂ) * I) := by fun_prop
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with y hy
            simpa using hy
        refine hmap.frequently (Eventually.frequently ?_)
        have hev : ∀ᶠ y in 𝓝 (0 : ℝ), -as[k] < y := Ioi_mem_nhds (by linarith)
        filter_upwards [nhdsWithin_le_nhds hev] with y hy
        have e1 : ((y : ℂ) * I).im = y := by simp
        have e2 : ((y : ℂ) * I).re = 0 := by simp
        have e3 : (D + fun j => ((y : ℂ) * I).re * tail k j) = D := by
          funext j; simp [e2]
        rw [e1, e3]
        exact ih (addAt k y as) (by simpa using hlen) (addAt_pos has fun _ => by linarith) t
      have heq := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre hz0 hfreq
      have hmem : ((t k : ℝ) : ℂ) ∈ U := by show 0 < as[k] + ((t k : ℝ) : ℂ).im; simpa using hak
      have := heq hmem
      simpa [addAt_zero] using this
    · have hc : (D + fun j => t k * tail k j) = D + fun j => t k * tail k j := rfl
      rw [osSharpB_congr u as (d' := D) fun j hj => by
        have : ¬ k ≤ j := by omega
        simp [tail, this]]
      exact ih as hlen has t

include S in
/-- **Real shifts are reached by analytic continuation.** A vector orthogonal to every
time-zero sharp OS vector is orthogonal to every shifted sharp OS vector. -/
theorem inner_osSharpB_eq_zero (ψ : H.carrier)
    (h0 : ∀ (w : List (T.labels.carrier × TestFunction)) (as : List ℝ), as.length = w.length →
      (∀ a ∈ as, 0 < a) → inner ℂ ψ (osSharp A w as) = 0)
    (as : List ℝ) (hlen : as.length = u.length) (has : ∀ a ∈ as, 0 < a) (d : ℕ → ℝ) :
    inner ℂ ψ (osSharpB A u as d) = 0 := by
  set t : ℕ → ℝ := fun i => d i - if i = 0 then 0 else d (i - 1) with htdef
  have hsum : ∀ n, ∑ i ∈ Finset.range (n + 1), t i = d n := by
    intro n
    induction n with
    | zero => simp [htdef]
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn]
      simp [htdef]
  have htel : ∀ n j, j < n → ∑ i ∈ Finset.range n, t i * tail i j = d j := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ihn =>
      intro j hj
      rw [Finset.sum_range_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · have : ¬ n ≤ j := by omega
        rw [ihn j hj]
        simp [tail, this]
      · have hc : ∀ i ∈ Finset.range j, t i * tail i j = t i := by
          intro i hi
          have : i ≤ j := (Finset.mem_range.1 hi).le
          simp [tail, this]
        rw [Finset.sum_congr rfl hc]
        simp only [tail, le_refl, if_true, mul_one]
        rw [← Finset.sum_range_succ]
        exact hsum j
  rw [osSharpB_congr u as (d' := fun j => ∑ i ∈ Finset.range u.length, t i * tail i j)
    fun j hj => (htel _ j hj).symm]
  exact inner_osSharpB_tailSum S u ψ (h0 u) u.length as hlen has t

end Identity

end MassGapBridge.Euclid
