import YangMillsMassGap.G5C5_Oscillation

/-!
# G5-C5.4.4: the averaged update and the weighted `ℓ¹` contraction

* **C5.4.4-A** (`osc_average`): the averaged single-link update
  `P f = m⁻¹ Σ_i π_i f` (`m` = number of links, `π_i = linkExp β i`) maps a coordinate
  oscillation bound `d` of `f` to `Q d`, where
  `(Q d)_j = m⁻¹ ((m − 1) d_j + Σ_i a(i,j) d_i)` and `a(i,j) = c(i,j)` off the diagonal, `0` on it.
* **C5.4.4-B** (`weighted_l1_contract`, purely algebraic): for any finite index set, weights
  `w`, nonnegative `v` and a matrix `a` with `Σ_j a(i,j) w_j ≤ ρ w_i` for every `i`,
  `Σ_j w_j (Q v)_j ≤ (1 − (1 − ρ)/m) Σ_j w_j v_j`.
* **Geometry of the cylinder** (separate from the algebra): every link of a plaquette based at
  time `t` has time `t` or `t + 1` (`time_of_mem_plaq`); the cyclic distance
  `tdist t = min (val t) (val (−t))` to the slice `0` is 1-Lipschitz (`tdist_add_one_le`,
  `tdist_sub_one_le`); hence links sharing a plaquette have `tdist` differing by at most one
  (`tdist_le_of_shared`), and the weights `w_ℓ = (100/99)^{tdist(t(ℓ))}` satisfy
  `w_j ≤ (100/99) w_i` whenever `c(i,j) ≠ 0`.
* **Weighted row bound and contraction on the cylinder** (`cyl_weighted_row`,
  `cyl_weighted_contract`): for `0 ≤ β ≤ 1/100`, `Σ_j a(i,j) w_j ≤ (98/99) w_i`, hence
  `Σ_j w_j (Q v)_j ≤ (1 − 1/(99 m)) Σ_j w_j v_j` for `v ≥ 0` — margin `1/99`, rate
  `e^{−α} = 99/100`, uniformly in `L` and `N`.

Scope: no iteration, no convergence of `Pᵏ f`, no covariance identity yet (C5.4.5–C5.4.6).
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G5C5

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C2 YangMillsMassGap.G5C4

/-! ## C5.4.4-A: the averaged update -/

section Average

variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]

/-- **Averaged single-link update** `P f = m⁻¹ Σ_i π_i f`. -/
def avgExp (β : ℝ) (f : GaugeConfig Site → ℝ) (U : GaugeConfig Site) : ℝ :=
  (Fintype.card (Link Site) : ℝ)⁻¹ * ∑ i, linkExp β i f U

/-- Influence coefficients with the diagonal removed. -/
def offDiag (β : ℝ) (i j : Link Site) : ℝ := if j = i then 0 else infl β i j

/-- The oscillation map `(Q d)_j = m⁻¹ ((m − 1) d_j + Σ_i a(i,j) d_i)`. -/
def Qop (β : ℝ) (d : Link Site → ℝ) (j : Link Site) : ℝ :=
  (Fintype.card (Link Site) : ℝ)⁻¹ *
    (((Fintype.card (Link Site) : ℝ) - 1) * d j + ∑ i, offDiag β i j * d i)

theorem offDiag_nonneg {β : ℝ} (hβ : 0 ≤ β) (i j : Link Site) : 0 ≤ offDiag β i j := by
  unfold offDiag
  split_ifs
  · exact le_refl 0
  · exact infl_nonneg hβ i j

theorem sum_offDiag (β : ℝ) (i : Link Site) :
    ∑ j, offDiag β i j = ∑ j ∈ Finset.univ.erase i, infl β i j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    show offDiag β i i = 0 from if_pos rfl, zero_add]
  exact Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)

theorem measurable_avgExp (β : ℝ) {f : GaugeConfig Site → ℝ} (hf : Measurable f) :
    Measurable (avgExp β f) :=
  Measurable.const_mul (Finset.measurable_sum _ fun i _ => measurable_linkExp β i hf) _

theorem abs_avgExp_le {β : ℝ} (hβ : 0 ≤ β) {f : GaugeConfig Site → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ V, |f V| ≤ C) (U : GaugeConfig Site) : |avgExp β f U| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC U)
  have hm : (0 : ℝ) ≤ (Fintype.card (Link Site) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hs : |∑ i, linkExp β i f U| ≤ (Fintype.card (Link Site) : ℝ) * C := by
    calc |∑ i, linkExp β i f U| ≤ ∑ i, |linkExp β i f U| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Link Site, C := Finset.sum_le_sum fun i _ => abs_linkExp_le hβ i hf hC U
      _ = (Fintype.card (Link Site) : ℝ) * C := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmC : (Fintype.card (Link Site) : ℝ)⁻¹ * ((Fintype.card (Link Site) : ℝ) * C) ≤ C := by
    by_cases h0 : (Fintype.card (Link Site) : ℝ) = 0
    · rw [h0, inv_zero, zero_mul]
      exact hC0
    · rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  unfold avgExp
  rw [abs_mul, abs_of_nonneg hm]
  exact (mul_le_mul_of_nonneg_left hs hm).trans hmC

/-- **C5.4.4-A: oscillation of the averaged update**: `δ(P f) ≤ Q δ(f)`. -/
theorem osc_average {β : ℝ} (hβ : 0 ≤ β) {f : GaugeConfig Site → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ V, |f V| ≤ C) {d : Link Site → ℝ} (hosc : OscBound f d) :
    OscBound (avgExp β f) (Qop β d) := by
  intro j U V hUV
  show |avgExp β f U - avgExp β f V| ≤ Qop β d j
  have hi : ∀ i, |linkExp β i f U - linkExp β i f V| ≤
      (if j = i then 0 else d j + infl β i j * d i) :=
    fun i => osc_linkExp hβ i hf hC hosc j U V hUV
  have hsum : ∑ i, (if j = i then 0 else d j + infl β i j * d i) =
      ((Fintype.card (Link Site) : ℝ) - 1) * d j + ∑ i, offDiag β i j * d i := by
    have hpt : ∀ i, (if j = i then 0 else d j + infl β i j * d i) =
        (d j - if j = i then d j else 0) + offDiag β i j * d i := fun i => by
      by_cases h : j = i
      · subst h
        simp [offDiag]
      · simp [offDiag, h]
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, if_pos (Finset.mem_univ j), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  have hm : (0 : ℝ) ≤ (Fintype.card (Link Site) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  unfold avgExp Qop
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hm, ← hsum]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hi i)) hm

end Average

/-! ## C5.4.4-B: the weighted `ℓ¹` contraction (pure algebra) -/

/-- **Weighted `ℓ¹` contraction**: if `Σ_j a(i,j) w_j ≤ ρ w_i` for every `i` and `v ≥ 0`, then
`Σ_j w_j (Q v)_j ≤ (1 − (1 − ρ)/m) Σ_j w_j v_j`, where
`(Q v)_j = m⁻¹ ((m − 1) v_j + Σ_i a(i,j) v_i)`. -/
theorem weighted_l1_contract {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ι → ℝ)
    (w v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) {ρ : ℝ} (hrow : ∀ i, ∑ j, a i j * w j ≤ ρ * w i) :
    ∑ j, w j * ((Fintype.card ι : ℝ)⁻¹ *
        (((Fintype.card ι : ℝ) - 1) * v j + ∑ i, a i j * v i)) ≤
      (1 - (1 - ρ) / Fintype.card ι) * ∑ j, w j * v j := by
  have hm : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hswap : ∑ j, w j * ∑ i, a i j * v i = ∑ i, v i * ∑ j, a i j * w j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hle : ∑ i, v i * ∑ j, a i j * w j ≤ ∑ i, v i * (ρ * w i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hv i)
  have hS : ∑ i, v i * (ρ * w i) = ρ * ∑ j, w j * v j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hT : ∑ j, w j * ∑ i, a i j * v i ≤ ρ * ∑ j, w j * v j := by
    rw [hswap, ← hS]
    exact hle
  have hL : ∑ j, w j * ((Fintype.card ι : ℝ)⁻¹ *
        (((Fintype.card ι : ℝ) - 1) * v j + ∑ i, a i j * v i)) =
      (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) - 1) * ∑ j, w j * v j +
        (Fintype.card ι : ℝ)⁻¹ * ∑ j, w j * ∑ i, a i j * v i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hmm : (Fintype.card ι : ℝ)⁻¹ * Fintype.card ι = 1 := inv_mul_cancel₀ hm.ne'
  have hR : (1 - (1 - ρ) / Fintype.card ι) * ∑ j, w j * v j =
      (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) - 1) * ∑ j, w j * v j +
        (Fintype.card ι : ℝ)⁻¹ * (ρ * ∑ j, w j * v j) := by
    linear_combination (-∑ j, w j * v j) * hmm
  rw [hL, hR]
  have hinv : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.2 hm.le
  linarith [mul_le_mul_of_nonneg_left hT hinv]

/-! ## Geometry of the cylinder: time coordinates and the cyclic distance -/

/-- Cyclic distance of a time `t ∈ ℤ/N` to the slice `0`. -/
def tdist {N : ℕ} (t : ZMod N) : ℕ := min t.val (-t).val

theorem tdist_neg {N : ℕ} (t : ZMod N) : tdist (-t) = tdist t := by
  unfold tdist
  rw [neg_neg, min_comm]

theorem val_one_le {N : ℕ} : (1 : ZMod N).val ≤ 1 := by
  rw [ZMod.val_one_eq_one_mod]
  exact Nat.mod_le 1 N

theorem tdist_add_one_le {N : ℕ} [NeZero N] (t : ZMod N) : tdist (t + 1) ≤ tdist t + 1 := by
  have h1 : tdist (t + 1) ≤ (t + 1).val := min_le_left _ _
  have h2 : (t + 1).val ≤ t.val + 1 :=
    (ZMod.val_add_le t 1).trans (Nat.add_le_add_left val_one_le _)
  have h3 : tdist (t + 1) ≤ (-t).val + 1 := by
    by_cases hv : (1 : ZMod N).val ≤ (-t).val
    · have hval : (-(t + 1)).val = (-t).val - (1 : ZMod N).val := by
        rw [neg_add, ← sub_eq_add_neg, ZMod.val_sub hv]
      have h4 : tdist (t + 1) ≤ (-(t + 1)).val := min_le_right _ _
      omega
    · have h0 : (-t).val = 0 := by
        have := val_one_le (N := N)
        omega
      have ht : t = 0 := neg_eq_zero.1 ((ZMod.val_eq_zero _).1 h0)
      have htv : t.val = 0 := by rw [ht, ZMod.val_zero]
      omega
  show tdist (t + 1) ≤ min t.val (-t).val + 1
  omega

theorem tdist_sub_one_le {N : ℕ} [NeZero N] (t : ZMod N) : tdist (t - 1) ≤ tdist t + 1 := by
  have h := tdist_add_one_le (-t)
  rw [tdist_neg] at h
  rwa [← tdist_neg (t - 1), neg_sub, sub_eq_neg_add]

/-- Every link of a plaquette based at time `t` has time `t` or `t + 1`. -/
theorem time_of_mem_plaq {L N : ℕ} {p : Plaquette (CSite L N)} {ℓ : Link (CSite L N)}
    (h : ℓ ∈ plaqLinkSet p) : ℓ.site.1 = p.site.1 ∨ ℓ.site.1 = p.site.1 + 1 := by
  have hs : ∀ μ : Fin 4, (Lattice4D.shift p.site μ).1 = p.site.1 ∨
      (Lattice4D.shift p.site μ).1 = p.site.1 + 1 := fun μ => by
    induction μ using Fin.cases with
    | zero => exact Or.inr rfl
    | succ k => exact Or.inl rfl
  simp only [plaqLinkSet, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact hs _
  · exact hs _
  · exact Or.inl rfl

/-- Links sharing a plaquette are at cyclic time distance (to slice `0`) differing by `≤ 1`. -/
theorem tdist_le_of_shared {L N : ℕ} [NeZero L] [NeZero N] {i j : Link (CSite L N)}
    (h : (sharedPlaqs i j).Nonempty) : tdist j.site.1 ≤ tdist i.site.1 + 1 := by
  obtain ⟨p, hp⟩ := h
  simp only [sharedPlaqs, plaqsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rcases time_of_mem_plaq hp.1 with hi | hi <;> rcases time_of_mem_plaq hp.2 with hj | hj
  · rw [hi, hj]
    exact Nat.le_succ _
  · rw [hi, hj]
    exact tdist_add_one_le _
  · rw [hi, hj]
    have := tdist_sub_one_le (p.site.1 + 1)
    rwa [add_sub_cancel_right] at this
  · rw [hi, hj]
    exact Nat.le_succ _

/-! ## Weighted row bound and contraction on the cylinder -/

/-- Weights `w_ℓ = (100/99)^{tdist(t(ℓ))}`. -/
def cw {L N : ℕ} (ℓ : Link (CSite L N)) : ℝ := (100 / 99 : ℝ) ^ tdist ℓ.site.1

theorem cw_nonneg {L N : ℕ} (ℓ : Link (CSite L N)) : 0 ≤ cw ℓ :=
  pow_nonneg (by norm_num) _

theorem cw_le_of_shared {L N : ℕ} [NeZero L] [NeZero N] {i j : Link (CSite L N)}
    (h : (sharedPlaqs i j).Nonempty) : cw j ≤ 100 / 99 * cw i := by
  unfold cw
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (tdist_le_of_shared h)

theorem infl_eq_zero_of_card {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]
    {β : ℝ} {i j : Link Site} (h : (sharedPlaqs i j).card = 0) : infl β i j = 0 := by
  unfold infl
  rw [h]
  simp

/-- **Weighted row bound on the cylinder**: `Σ_j a(i,j) w_j ≤ (98/99) w_i`. -/
theorem cyl_weighted_row {L N : ℕ} [NeZero L] [NeZero N] {β : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β ≤ 1 / 100) (i : Link (CSite L N)) :
    ∑ j, offDiag β i j * cw j ≤ 98 / 99 * cw i := by
  have hpt : ∀ j, offDiag β i j * cw j ≤ offDiag β i j * (100 / 99 * cw i) := fun j => by
    by_cases hc : (sharedPlaqs i j).card = 0
    · have h0 : offDiag β i j = 0 := by
        unfold offDiag
        split_ifs
        · rfl
        · exact infl_eq_zero_of_card hc
      rw [h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (cw_le_of_shared (Finset.card_pos.1 (Nat.pos_of_ne_zero hc)))
        (offDiag_nonneg hβ i j)
  have hsum : ∑ j, offDiag β i j ≤ 98 / 100 := by
    rw [sum_offDiag]
    exact cyl_row_sum_le hβ hβ1 i
  have hci : 0 ≤ 100 / 99 * cw i := mul_nonneg (by norm_num) (cw_nonneg i)
  calc ∑ j, offDiag β i j * cw j ≤ ∑ j, offDiag β i j * (100 / 99 * cw i) :=
        Finset.sum_le_sum fun j _ => hpt j
    _ = (∑ j, offDiag β i j) * (100 / 99 * cw i) := by rw [Finset.sum_mul]
    _ ≤ 98 / 100 * (100 / 99 * cw i) := mul_le_mul_of_nonneg_right hsum hci
    _ = 98 / 99 * cw i := by ring

/-- **Weighted contraction on the cylinder**, uniformly in `L` and `N`: for `0 ≤ β ≤ 1/100` and
`v ≥ 0`, `Σ_j w_j (Q v)_j ≤ (1 − 1/(99 m)) Σ_j w_j v_j`. -/
theorem cyl_weighted_contract {L N : ℕ} [NeZero L] [NeZero N] {β : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β ≤ 1 / 100) (v : Link (CSite L N) → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∑ j, cw j * Qop β v j ≤
      (1 - 1 / (99 * Fintype.card (Link (CSite L N)))) * ∑ j, cw j * v j := by
  haveI : Nonempty (Link (CSite L N)) := ⟨⟨0, 0⟩⟩
  have h := weighted_l1_contract (offDiag β) cw v hv (ρ := 98 / 99)
    (cyl_weighted_row hβ hβ1)
  have he : (1 - (1 - 98 / 99) / (Fintype.card (Link (CSite L N)) : ℝ)) =
      1 - 1 / (99 * Fintype.card (Link (CSite L N))) := by
    ring
  rw [he] at h
  exact h

end YangMillsMassGap.G5C5
