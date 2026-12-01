import YangMillsMassGap.G5C5_Covariance
import YangMillsMassGap.G5C4_Bridge

/-!
# G5-C5.4.6: decay between time slices, and the strong-coupling spectral ratio

On the cylinder torus `(ℤ/L)^3 × ℤ/N` with the SU(2) Wilson measure and `0 ≤ β ≤ 1/100`:

* **Oscillations of slice observables** (`osc_slice`): for `F` bounded by `C` on the spatial
  configurations, `U ↦ F(V_t)` has coordinate oscillation `≤ 2C` on the spatial links of the
  slice `t` and `0` elsewhere (an inequality, not an equality).
* **Counting** (`card_slice_le`): at most `3 L³` links are spatial links of a given slice (the
  links are the positively oriented ones, `Link = site × direction`, as in G5-A).
* **Covariance between slices** (`cyl_slice_cov_bound`):
  `|Cov(F(V₀), G(V_n))| ≤ 1188 L³ C_F C_G (99/100)^{d_N(0,n)}`.
* **The G5-C4 time extent** (`tdist_cast_ge`, `cylConn_abs_le`): for `N = p + r + 2` and
  `r ≥ p`, `d_N(0, p+1) ≥ p + 1`, hence
  `|cylConn β F G p r| ≤ 1188 L³ C_F C_G (99/100)^{p+1}`.
* **Clustering hypothesis of the spectral bridge** (`strong_coupling_clustering`), and
  **conclusion** (`strong_coupling_uniform_gap`): for every `L`, the transfer operator `T_L` has
  `λ₁(L) ≤ (99/100) λ₀(L)`, i.e. `‖T_L − λ₀⟪e,·⟫e‖ ≤ 0.99 ‖T_L‖`.

**About the volume factor.** The prefactor `1188 L³ C_F C_G` grows with the spatial volume; only
the rate `99/100` is uniform. The bridge `gap_of_torus_clustering` asks exactly for this: for
each fixed `L` and each `F`, *some* constant `K` (allowed to depend on `L` and `F`) and a rate
`q`. It recovers `λ₁/λ₀` from the exponential rate in the time distance at fixed `L` (the limit
`p → ∞`), where the prefactor plays no role. Hence the conclusion `λ₁(L)/λ₀(L) ≤ 0.99` is
uniform in `L`, although no volume-uniform covariance bound is claimed or proved.

Scope and limits: lattice units, strong coupling `β ≤ 1/100` only (far from the continuum regime
`β → ∞`), SU(2) only, gap of the transfer operator on a finite spatial torus; no infinite-volume
limit, no continuum limit, nothing about the Clay problem.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

noncomputable section

namespace YangMillsMassGap.G5C5

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C2 YangMillsMassGap.G5C3
  YangMillsMassGap.G5C4

/-! ## Oscillation of slice observables -/

/-- Oscillation profile of a slice observable: `c` on the spatial links of the slice `t`. -/
def sliceOsc {L N : ℕ} (t : ZMod N) (c : ℝ) (j : Link (CSite L N)) : ℝ :=
  if j.site.1 = t ∧ j.dir ≠ 0 then c else 0

theorem sliceOsc_nonneg {L N : ℕ} (t : ZMod N) {c : ℝ} (hc : 0 ≤ c) (j : Link (CSite L N)) :
    0 ≤ sliceOsc t c j := by
  unfold sliceOsc
  split_ifs
  · exact hc
  · exact le_refl 0

theorem measurable_slice {L N : ℕ} [NeZero L] [NeZero N] {H : SConfig L → ℝ}
    (hH : Measurable H) (t : ZMod N) :
    Measurable fun U : GaugeConfig (CSite L N) => H (cSliceV U t) :=
  hH.comp (measurable_pi_lambda (fun U : GaugeConfig (CSite L N) => cSliceV U t)
    fun _ => measurable_pi_apply _)

/-- **Oscillation of a slice observable**: `δ_j(F(V_t)) ≤ 2C` on the spatial links of slice `t`,
`0` elsewhere. -/
theorem osc_slice {L N : ℕ} {F : SConfig L → ℝ} {C : ℝ} (hC : ∀ V, |F V| ≤ C) (t : ZMod N) :
    OscBound (fun U : GaugeConfig (CSite L N) => F (cSliceV U t)) (sliceOsc t (2 * C)) := by
  intro j U V hUV
  show |F (cSliceV U t) - F (cSliceV V t)| ≤ sliceOsc t (2 * C) j
  unfold sliceOsc
  split_ifs with hj
  · have := abs_sub_le_of (hC (cSliceV U t)) (hC (cSliceV V t))
    linarith
  · have heq : cSliceV U t = cSliceV V t := funext fun e => hUV _ (by
      rintro rfl
      exact hj ⟨rfl, Fin.succ_ne_zero _⟩)
    rw [heq, sub_self, abs_zero]

/-! ## Counting the spatial links of a slice -/

/-- **At most `3 L³` spatial links in a slice.** -/
theorem card_slice_le {L N : ℕ} [NeZero L] [NeZero N] (t : ZMod N) :
    ((Finset.univ : Finset (Link (CSite L N))).filter
      fun j => j.site.1 = t ∧ j.dir ≠ 0).card ≤ 3 * L ^ 3 := by
  have hsub : ((Finset.univ : Finset (Link (CSite L N))).filter
      fun j => j.site.1 = t ∧ j.dir ≠ 0) ⊆
      (Finset.univ : Finset (SLink L)).image
        fun e => (⟨(t, e.1), e.2.succ⟩ : Link (CSite L N)) := by
    intro j hj
    obtain ⟨⟨t', y⟩, μ⟩ := j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨rfl, hμ⟩ := hj
    exact Finset.mem_image.2 ⟨(y, μ.pred hμ), Finset.mem_univ _, by simp⟩
  calc _ ≤ ((Finset.univ : Finset (SLink L)).image
        fun e => (⟨(t, e.1), e.2.succ⟩ : Link (CSite L N))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (SLink L)).card := Finset.card_image_le
    _ = 3 * L ^ 3 := by
        rw [Finset.card_univ]
        simp [Fintype.card_fun, ZMod.card, mul_comm]

/-! ## The weighted sums for slice observables -/

/-- For an observable of the slice `0`: `Σ_j w_j δ_j ≤ c · 3L³` (the weights are `1` there). -/
theorem sum_cw_sliceOsc_zero {L N : ℕ} [NeZero L] [NeZero N] {c : ℝ} (hc : 0 ≤ c) :
    ∑ j : Link (CSite L N), cw j * sliceOsc 0 c j ≤ c * (3 * L ^ 3) := by
  have hpt : ∀ j : Link (CSite L N),
      cw j * sliceOsc 0 c j = if j.site.1 = 0 ∧ j.dir ≠ 0 then c else 0 := fun j => by
    unfold sliceOsc
    split_ifs with hj
    · rw [cw, hj.1]
      simp [tdist]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_comm c]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_slice_le 0) hc

/-- For an observable of the slice `n`: `δ_j ≤ γ w_j` with `γ = c (99/100)^{d_N(0,n)}`. -/
theorem sliceOsc_le_cw {L N : ℕ} {c : ℝ} (hc : 0 ≤ c) (n : ZMod N) (j : Link (CSite L N)) :
    sliceOsc n c j ≤ (c * (99 / 100) ^ tdist n) * cw j := by
  unfold sliceOsc
  split_ifs with hj
  · rw [cw, hj.1, mul_assoc, ← mul_pow]
    norm_num
  · exact mul_nonneg (mul_nonneg hc (pow_nonneg (by norm_num) _)) (cw_nonneg j)

/-! ## Covariance between slices -/

/-- **Covariance between time slices**, for `0 ≤ β ≤ 1/100`:
`|Cov(F(V₀), G(V_n))| ≤ 1188 L³ C_F C_G (99/100)^{d_N(0,n)}`. -/
theorem cyl_slice_cov_bound {L N : ℕ} [NeZero L] [NeZero N] {β : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β ≤ 1 / 100) {F G : SConfig L → ℝ} (hF : Measurable F) {CF : ℝ}
    (hCF : ∀ V, |F V| ≤ CF) (hG : Measurable G) {CG : ℝ} (hCG : ∀ V, |G V| ≤ CG)
    (n : ZMod N) :
    |∫ U, F (cSliceV U 0) * G (cSliceV U n) ∂(ymMeasure (Site := CSite L N) β) -
        (∫ U, F (cSliceV U 0) ∂(ymMeasure (Site := CSite L N) β)) *
          ∫ U, G (cSliceV U n) ∂(ymMeasure (Site := CSite L N) β)| ≤
      1188 * L ^ 3 * CF * CG * (99 / 100) ^ tdist n := by
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF fun _ => 1)
  have hCG0 : 0 ≤ CG := (abs_nonneg _).trans (hCG fun _ => 1)
  have hγ : 0 ≤ 2 * CG * (99 / 100 : ℝ) ^ tdist n :=
    mul_nonneg (by linarith) (pow_nonneg (by norm_num) _)
  have h := cyl_cov_bound hβ hβ1 (measurable_slice hF 0) (fun U => hCF _)
    (measurable_slice hG n) (fun U => hCG _) (sliceOsc_nonneg 0 (by linarith))
    (osc_slice hCF 0) (osc_slice hCG n) hγ (fun j => sliceOsc_le_cw (by linarith) n j)
  have hsum := sum_cw_sliceOsc_zero (L := L) (N := N) (c := 2 * CF) (by linarith)
  calc _ ≤ 99 * (2 * CG * (99 / 100) ^ tdist n) *
        ∑ j : Link (CSite L N), cw j * sliceOsc 0 (2 * CF) j := h
    _ ≤ 99 * (2 * CG * (99 / 100) ^ tdist n) * (2 * CF * (3 * L ^ 3)) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hγ)
    _ = 1188 * L ^ 3 * CF * CG * (99 / 100) ^ tdist n := by ring

/-! ## The time extent of the G5-C4 bridge -/

/-- For `N = p + r + 2` and `r ≥ p`: `d_N(0, p + 1) ≥ p + 1`. -/
theorem tdist_cast_ge {p r : ℕ} (hpr : p ≤ r) :
    p + 1 ≤ tdist (((p + 1 : ℕ) : ZMod (p + r + 1 + 1))) := by
  have h1 : (((p + 1 : ℕ) : ZMod (p + r + 1 + 1))).val = p + 1 := by
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (-(((p + 1 : ℕ) : ZMod (p + r + 1 + 1)))).val = r + 1 := by
    rw [ZMod.neg_val', h1,
      Nat.mod_eq_of_lt (show p + r + 1 + 1 - (p + 1) < p + r + 1 + 1 by omega)]
    omega
  unfold tdist
  rw [h1, h2]
  omega

/-- **Decay of the connected correlation of G5-C4**: for `r ≥ p`,
`|cylConn β F G p r| ≤ 1188 L³ C_F C_G (99/100)^{p+1}`. -/
theorem cylConn_abs_le {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 100)
    {F G : SConfig L → ℝ} (hF : Measurable F) {CF : ℝ} (hCF : ∀ V, |F V| ≤ CF)
    (hG : Measurable G) {CG : ℝ} (hCG : ∀ V, |G V| ≤ CG) {p r : ℕ} (hpr : p ≤ r) :
    |cylConn β F G p r| ≤ 1188 * L ^ 3 * CF * CG * (99 / 100) ^ (p + 1) := by
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF fun _ => 1)
  have hCG0 : 0 ≤ CG := (abs_nonneg _).trans (hCG fun _ => 1)
  have h1 : cylE β F (fun _ => 1) p r =
      ∫ U, F (cSliceV U 0) ∂(ymMeasure (Site := CSite L (p + r + 1 + 1)) β) := by
    unfold cylE
    simp only [mul_one]
  have h2 : cylE β (fun _ => 1) G p r =
      ∫ U, G (cSliceV U ((p + 1 : ℕ) : ZMod (p + r + 1 + 1)))
        ∂(ymMeasure (Site := CSite L (p + r + 1 + 1)) β) := by
    unfold cylE
    simp only [one_mul]
  have h := cyl_slice_cov_bound (N := p + r + 1 + 1) hβ hβ1 hF hCF hG hCG
    ((p + 1 : ℕ) : ZMod (p + r + 1 + 1))
  have hpow : (99 / 100 : ℝ) ^ tdist (((p + 1 : ℕ) : ZMod (p + r + 1 + 1))) ≤
      (99 / 100) ^ (p + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (tdist_cast_ge hpr)
  have hK : 0 ≤ 1188 * (L : ℝ) ^ 3 * CF * CG :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) hCF0)
      hCG0
  unfold cylConn
  rw [h1, h2]
  exact h.trans (mul_le_mul_of_nonneg_left hpow hK)

/-! ## The strong-coupling spectral ratio, uniformly in `L` -/

/-- **The clustering hypothesis of the spectral bridge holds at strong coupling**, with rate
`q = 99/100` independent of `L` (the constant `K = 1188 L³ C²` depends on `L` and `F`, as the
bridge allows). -/
theorem strong_coupling_clustering {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 100) (L : ℕ)
    [NeZero L] (F : SConfig L → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ V, |F V| ≤ C) :
    ∃ K : ℝ, ∀ p : ℕ, ∀ᶠ r in atTop, cylConn β F F p r ≤ K * (99 / 100) ^ (p + 1) :=
  ⟨1188 * L ^ 3 * C * C, fun p => Filter.eventually_atTop.2
    ⟨p, fun _ hr => (le_abs_self _).trans (cylConn_abs_le hβ hβ1 hF hC hF hC hr)⟩⟩

/-- **Strong-coupling spectral ratio, uniformly in the spatial volume**: for `0 ≤ β ≤ 1/100` and
every `L ≥ 1`, the transfer operator `T_L` of the SU(2) Wilson measure has a positive unit ground
state `e` with `‖T_L − λ₀⟪e,·⟫e‖ ≤ (99/100) ‖T_L‖`, i.e. `λ₁(L) ≤ 0.99 λ₀(L)`. -/
theorem strong_coupling_uniform_gap {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 100) (L : ℕ)
    [NeZero L] :
    ∃ e : SliceHilbert L, ‖e‖ = 1 ∧
      transferOp hβ e = (‖transferOp (L := L) hβ‖ : ℂ) • e ∧
      (∀ᵐ V ∂(sHaar (L := L)), 0 < (e V).re ∧ (e V).im = 0) ∧
      ‖deflate hβ e‖ ≤ 99 / 100 * ‖transferOp (L := L) hβ‖ :=
  uniform_gap_of_uniform_torus_clustering hβ (by norm_num)
    (fun L _ F hF C hC => by exact strong_coupling_clustering hβ hβ1 L F hF C hC) L

end YangMillsMassGap.G5C5
