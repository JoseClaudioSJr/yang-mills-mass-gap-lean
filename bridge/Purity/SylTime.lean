import SylKey

/-! # SYL-ONEBOX in Lean, part 2: Lemma "time" for a finite spectrum

For a finite positive spectrum `q` with top element `q i0`, `Pt t = Σ (qᵢᵗ / Σ qⱼᵗ)²` is the
purity at time `t`. If `Pt t₀ > 1/2` then `ρ(Pt(u t₀)) ≤ ρ(Pt t₀)^u` for all `u ≥ 1`
(SYLforge, one-box, Lemma "time"). The proof shows that `log ρ(Pt t) / t` is antitone. -/

open Real Finset Set

noncomputable section

namespace Syl

variable {ι : Type*} [DecidableEq ι]

/-- `Σ qᵢᵗ`. -/
def S1 (s : Finset ι) (q : ι → ℝ) (t : ℝ) : ℝ := ∑ i ∈ s, q i ^ t

/-- The probabilities `qᵢᵗ / Σ qⱼᵗ`. -/
def pt (s : Finset ι) (q : ι → ℝ) (t : ℝ) (i : ι) : ℝ := q i ^ t / S1 s q t

/-- The purity at time `t`. -/
def Pt (s : Finset ι) (q : ι → ℝ) (t : ℝ) : ℝ := ∑ i ∈ s, pt s q t i ^ 2

variable {s : Finset ι} {q : ι → ℝ} {i0 : ι}

theorem S1_pos (hq : ∀ i ∈ s, 0 < q i) (hi0 : i0 ∈ s) (t : ℝ) : 0 < S1 s q t :=
  Finset.sum_pos (fun i hi => Real.rpow_pos_of_pos (hq i hi) t) ⟨i0, hi0⟩

theorem pt_pos (hq : ∀ i ∈ s, 0 < q i) (hi0 : i0 ∈ s) (t : ℝ) {i : ι} (hi : i ∈ s) :
    0 < pt s q t i :=
  div_pos (Real.rpow_pos_of_pos (hq i hi) t) (S1_pos hq hi0 t)

theorem sum_pt (hq : ∀ i ∈ s, 0 < q i) (hi0 : i0 ∈ s) (t : ℝ) : ∑ i ∈ s, pt s q t i = 1 := by
  unfold pt
  rw [← Finset.sum_div]
  exact div_self (S1_pos hq hi0 t).ne'

theorem pt_le_top (hq : ∀ i ∈ s, 0 < q i) (hi0 : i0 ∈ s) (htop : ∀ i ∈ s, q i ≤ q i0)
    {t : ℝ} (ht : 0 ≤ t) {i : ι} (hi : i ∈ s) : pt s q t i ≤ pt s q t i0 := by
  unfold pt
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (hq i hi).le (htop i hi) ht) (S1_pos hq hi0 t).le

theorem hasDerivAt_S1 (hq : ∀ i ∈ s, 0 < q i) (t : ℝ) :
    HasDerivAt (fun t => S1 s q t) (∑ i ∈ s, q i ^ t * log (q i)) t := by
  unfold S1
  exact HasDerivAt.fun_sum fun i hi => (hasStrictDerivAt_const_rpow (hq i hi) t).hasDerivAt

/-- `Pt' = 2 (Σ pᵢ² log qᵢ − Pt Σ pᵢ log qᵢ)`. -/
theorem hasDerivAt_Pt (hq : ∀ i ∈ s, 0 < q i) (hi0 : i0 ∈ s) (t : ℝ) :
    HasDerivAt (fun t => Pt s q t)
      (2 * (∑ i ∈ s, pt s q t i ^ 2 * log (q i)
        - Pt s q t * ∑ i ∈ s, pt s q t i * log (q i))) t := by
  have hS := S1_pos hq hi0 t
  set S' := ∑ i ∈ s, q i ^ t * log (q i) with hS'
  have hterm : ∀ i ∈ s, HasDerivAt (fun t => pt s q t i ^ 2)
      (2 * (pt s q t i ^ 2 * log (q i)) - 2 * (pt s q t i ^ 2 * (S' / S1 s q t))) t := by
    intro i hi
    have h := (((hasStrictDerivAt_const_rpow (hq i hi) t).hasDerivAt).div
      (hasDerivAt_S1 hq t) hS.ne').pow 2
    refine h.congr_deriv ?_
    simp only [Pi.div_apply]
    unfold pt
    rw [← hS']
    have hS0 : S1 s q t ≠ 0 := hS.ne'
    field_simp
    have e : S1 s q t * (S1 s q t)⁻¹ = 1 := mul_inv_cancel₀ hS0
    linear_combination (-(2 * (q i ^ t) ^ 2 * S') + 2 * (q i ^ t) ^ 2 * S1 s q t * log (q i)) * e
  have hsum := HasDerivAt.fun_sum hterm
  unfold Pt
  refine hsum.congr_deriv ?_
  have hX : ∑ i ∈ s, pt s q t i * log (q i) = S' / S1 s q t := by
    rw [hS', Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold pt
    ring
  rw [hX, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- `Pt ≤ 1`, with `Pt < 1` as soon as two indices are present. -/
theorem Pt_lt_one (hq : ∀ i ∈ s, 0 < q i) (hi0 : i0 ∈ s) (hne : ∃ k ∈ s, k ≠ i0) (t : ℝ) :
    Pt s q t < 1 := by
  obtain ⟨k, hk, hki⟩ := hne
  have hsum := sum_pt hq hi0 t
  have hlt : ∀ i ∈ s, pt s q t i < 1 := by
    intro i hi
    by_contra h
    push Not at h
    -- the other index has positive weight
    obtain ⟨j, hj, hji⟩ : ∃ j ∈ s, j ≠ i := by
      by_cases hik : i = k
      · exact ⟨i0, hi0, fun h' => hki (hik ▸ h'.symm)⟩
      · exact ⟨k, hk, fun h' => hik h'.symm⟩
    have h2 : pt s q t i + pt s q t j ≤ ∑ l ∈ s, pt s q t l := by
      rw [← Finset.sum_pair (fun h' => hji h'.symm)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)
        (fun l hl _ => (pt_pos hq hi0 t hl).le)
    have := pt_pos hq hi0 t hj
    linarith
  calc Pt s q t = ∑ i ∈ s, pt s q t i * pt s q t i := by simp only [Pt, sq]
    _ < ∑ i ∈ s, 1 * pt s q t i :=
        Finset.sum_lt_sum_of_nonempty ⟨i0, hi0⟩ fun i hi =>
          mul_lt_mul_of_pos_right (hlt i hi) (pt_pos hq hi0 t hi)
    _ = 1 := by simp [hsum]

theorem Pt_deriv_nonneg (hq : ∀ i ∈ s, 0 < q i) (hi0 : i0 ∈ s) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 2 * (∑ i ∈ s, pt s q t i ^ 2 * log (q i)
        - Pt s q t * ∑ i ∈ s, pt s q t i * log (q i)) := by
  have := cheb_nonneg s (pt s q t) (fun i => log (q i)) (fun i hi => (pt_pos hq hi0 t hi).le)
    (sum_pt hq hi0 t) (by
      intro j hj k hk
      rcases le_total (q j) (q k) with h | h
      · have h1 : pt s q t j ≤ pt s q t k := by
          unfold pt
          exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (hq j hj).le h ht)
            (S1_pos hq hi0 t).le
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (by linarith [Real.log_le_log (hq j hj) h])
      · have h1 : pt s q t k ≤ pt s q t j := by
          unfold pt
          exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (hq k hk).le h ht)
            (S1_pos hq hi0 t).le
        exact mul_nonneg (by linarith) (by linarith [Real.log_le_log (hq k hk) h]))
  unfold Pt
  linarith

/-- The purity is nondecreasing in time on `[0, ∞)`. -/
theorem Pt_mono (hq : ∀ i ∈ s, 0 < q i) (hi0 : i0 ∈ s) :
    MonotoneOn (fun t => Pt s q t) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hasDerivAt_Pt hq hi0 t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_Pt hq hi0 t).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [interior_Ici] at ht
  rw [(hasDerivAt_Pt hq hi0 t).deriv]
  exact Pt_deriv_nonneg hq hi0 (le_of_lt ht)

/-- Derivative of `ρ` on `(1/2, ∞)`. -/
theorem hasDerivAt_rho {P : ℝ} (h1 : 1 / 2 < P) :
    HasDerivAt rho (-2 / (√(2 * P - 1) * (1 + √(2 * P - 1)) ^ 2)) P := by
  have hw : 0 < √(2 * P - 1) := Real.sqrt_pos.2 (by linarith)
  have hlin : HasDerivAt (fun x : ℝ => 2 * x - 1) (2 * 1) P :=
    ((hasDerivAt_id' P).const_mul 2).sub_const 1
  have hsq : HasDerivAt (fun x : ℝ => √(2 * x - 1)) (1 / √(2 * P - 1)) P := by
    have h := (Real.hasDerivAt_sqrt (by linarith : (2 * P - 1) ≠ 0)).comp P hlin
    refine h.congr_deriv ?_
    field_simp
  have h := (hsq.const_sub 1).div (hsq.const_add 1) (by positivity)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- `log ρ(Pt t) / t` has nonpositive derivative where `1/2 < Pt t < 1`, `t > 0`. -/
theorem hasDerivAt_G (hq : ∀ i ∈ s, 0 < q i) (hi0 : i0 ∈ s) (htop : ∀ i ∈ s, q i ≤ q i0)
    (hne : ∃ k ∈ s, k ≠ i0) {t : ℝ} (ht : 0 < t) (hP : 1 / 2 < Pt s q t) :
    ∃ g', HasDerivAt (fun t => log (rho (Pt s q t)) / t) g' t ∧ g' ≤ 0 := by
  set P := Pt s q t with hPdef
  have hP1 : P < 1 := Pt_lt_one hq hi0 hne t
  have hr0 : 0 < rho P := rho_pos hP1
  set D := 2 * (∑ i ∈ s, pt s q t i ^ 2 * log (q i) - P * ∑ i ∈ s, pt s q t i * log (q i))
    with hD
  have hcomp := (hasDerivAt_rho hP).comp t (hasDerivAt_Pt hq hi0 t)
  have hlog := hcomp.log hr0.ne'
  have hG := hlog.div (hasDerivAt_id' t) ht.ne'
  refine ⟨_, hG, ?_⟩
  -- key inequality at time t, in terms of t · D
  have hkey := key_ineq s (pt s q t) i0 hi0 (fun i hi => pt_pos hq hi0 t hi) (sum_pt hq hi0 t)
    (fun i hi => pt_le_top hq hi0 htop ht.le hi) hne hP
  have hlogpt : ∀ i ∈ s, log (pt s q t i) = t * log (q i) - log (S1 s q t) := by
    intro i hi
    unfold pt
    rw [Real.log_div (Real.rpow_pos_of_pos (hq i hi) t).ne' (S1_pos hq hi0 t).ne',
      Real.log_rpow (hq i hi)]
  have hA : ∑ i ∈ s, pt s q t i ^ 2 * log (pt s q t i) =
      t * ∑ i ∈ s, pt s q t i ^ 2 * log (q i) - log (S1 s q t) * P := by
    rw [hPdef, Pt, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hlogpt i hi]
    ring
  have hB : ∑ i ∈ s, pt s q t i * log (pt s q t i) =
      t * ∑ i ∈ s, pt s q t i * log (q i) - log (S1 s q t) := by
    have h1 := sum_pt hq hi0 t
    have : ∑ i ∈ s, pt s q t i * log (pt s q t i) =
        ∑ i ∈ s, (t * (pt s q t i * log (q i)) - log (S1 s q t) * pt s q t i) :=
      Finset.sum_congr rfl fun i hi => by rw [hlogpt i hi]; ring
    rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, mul_one]
  have htD : bin (rho P) ≤ t * D := by
    have : 2 * (∑ i ∈ s, pt s q t i ^ 2 * log (pt s q t i) -
        (∑ i ∈ s, pt s q t i ^ 2) * ∑ i ∈ s, pt s q t i * log (pt s q t i)) = t * D := by
      rw [hA, hB, hD]
      simp only [hPdef, Pt]
      ring
    rw [← this]
    exact hkey
  -- identity: (ρ'/ρ) · bin ρ = log ρ, with ρ'/ρ < 0
  set w := √(2 * P - 1) with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 (by linarith)
  have hw2 : w ^ 2 = 2 * P - 1 := Real.sq_sqrt (by linarith)
  have hw1 : w < 1 := by nlinarith
  have hrw : rho P = (1 - w) / (1 + w) := rfl
  have hbinw : bin (rho P) = (1 - w) * w * (1 + w) / 2 * (-log (rho P)) := by
    unfold bin
    rw [hrw]
    have : 0 < 1 + w := by linarith
    field_simp
    ring
  have hcoef : -2 / (w * (1 + w) ^ 2) / rho P = -2 / (w * (1 + w) * (1 - w)) := by
    rw [hrw]
    have : 0 < 1 - w := by linarith
    field_simp
  have hneg : -2 / (w * (1 + w) * (1 - w)) < 0 := by
    apply div_neg_of_neg_of_pos (by norm_num)
    have : 0 < 1 - w := by linarith
    positivity
  have hid : -2 / (w * (1 + w) * (1 - w)) * bin (rho P) = log (rho P) := by
    rw [hbinw]
    have : 0 < 1 - w := by linarith
    field_simp
  -- the numerator of g' is (ρ'D/ρ) t − log ρ ≤ (ρ'/ρ) bin ρ − log ρ = 0
  have hnum : -2 / (w * (1 + w) ^ 2) * D / rho P * t - log (rho P) * 1 ≤ 0 := by
    have e : -2 / (w * (1 + w) ^ 2) * D / rho P * t =
        (-2 / (w * (1 + w) * (1 - w))) * (t * D) := by
      rw [← hcoef]
      ring
    rw [e, ← hid]
    have := mul_le_mul_of_nonpos_left htD hneg.le
    linarith
  simp only [Function.comp]
  exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)

/-- **Lemma "time"** (finite spectrum): `ρ(Pt(u t₀)) ≤ ρ(Pt t₀)^u` for `u ≥ 1`. -/
theorem time_finite (hq : ∀ i ∈ s, 0 < q i) (hi0 : i0 ∈ s) (htop : ∀ i ∈ s, q i ≤ q i0)
    {t0 u : ℝ} (ht0 : 0 < t0) (hu : 1 ≤ u) (hP : 1 / 2 < Pt s q t0) :
    rho (Pt s q (u * t0)) ≤ rho (Pt s q t0) ^ u := by
  by_cases hne : ∃ k ∈ s, k ≠ i0
  swap
  · -- a single term: purity one at all times
    push Not at hne
    have hs : s = {i0} := Finset.eq_singleton_iff_unique_mem.2 ⟨hi0, hne⟩
    have h1 : ∀ t, Pt s q t = 1 := by
      intro t
      subst hs
      simp only [Pt, pt, S1, Finset.sum_singleton]
      rw [div_self (Real.rpow_pos_of_pos (hq i0 (Finset.mem_singleton_self _)) t).ne']
      norm_num
    rw [h1, h1]
    have : rho 1 = 0 := by norm_num [rho]
    rw [this, Real.zero_rpow (by linarith)]
  -- monotone purity keeps us in (1/2, 1) on [t0, ∞)
  have hmono := Pt_mono hq hi0
  have hPt : ∀ t, t0 ≤ t → 1 / 2 < Pt s q t := fun t ht =>
    lt_of_lt_of_le hP (hmono (mem_Ici.2 ht0.le) (mem_Ici.2 (ht0.le.trans ht)) ht)
  set G := fun t => log (rho (Pt s q t)) / t with hGdef
  have hder : ∀ t, t0 ≤ t → ∃ g', HasDerivAt G g' t ∧ g' ≤ 0 := fun t ht =>
    hasDerivAt_G hq hi0 htop hne (ht0.trans_le ht) (hPt t ht)
  have hanti : AntitoneOn G (Ici t0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t0) ?_ ?_ ?_
    · intro t ht
      obtain ⟨g', hg, -⟩ := hder t ht
      exact hg.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨g', hg, -⟩ := hder t (le_of_lt ht)
      exact hg.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨g', hg, hg0⟩ := hder t (le_of_lt ht)
      rw [hg.deriv]
      exact hg0
  have hut : t0 ≤ u * t0 := by nlinarith
  have hGle : G (u * t0) ≤ G t0 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hut) hut
  simp only [hGdef] at hGle
  have hr1 : 0 < rho (Pt s q (u * t0)) := rho_pos (Pt_lt_one hq hi0 hne _)
  have hr0 : 0 < rho (Pt s q t0) := rho_pos (Pt_lt_one hq hi0 hne _)
  have hut0 : 0 < u * t0 := by positivity
  rw [div_le_div_iff₀ hut0 ht0] at hGle
  -- log r(ut0) ≤ u log r(t0)
  have hlog : log (rho (Pt s q (u * t0))) ≤ u * log (rho (Pt s q t0)) := by
    have : log (rho (Pt s q (u * t0))) * t0 ≤ (u * log (rho (Pt s q t0))) * t0 := by
      nlinarith
    exact le_of_mul_le_mul_right this ht0
  rw [← Real.log_rpow hr0] at hlog
  exact (Real.log_le_log_iff hr1 (Real.rpow_pos_of_pos hr0 u)).1 hlog
