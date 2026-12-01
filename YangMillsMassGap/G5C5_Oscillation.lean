import YangMillsMassGap.G5C5_Influence
import YangMillsMassGap.G5C4_Cylinder

/-!
# G5-C5.4 (parts 1–3): the cylinder torus, the influence matrix with a margin, and the
# oscillation inequality for one conditional update

* **C5.4.1 — geometry of the cylinder** (`instLattice4DInvCyl`, `cyl_card_plaqsAt_le`): the torus
  `CSite L N = ℤ/N × (ℤ/L)^3` of G5-C4 has inverse shifts, so at most 6 plaquettes contain a
  link, for all `L, N ≥ 1`.
* **C5.4.2 — influence matrix** `infl β ℓ ℓ' = (e^{4β m(ℓ,ℓ')} − 1)/2`: nonnegative, **symmetric**
  (`sharedPlaqs_comm`, `infl_symm`), and with an explicit margin: for any lattice with inverse
  shifts and `0 ≤ β ≤ 1/100`, every row sum **and every column sum** over `ℓ' ≠ ℓ` is
  `≤ 98/100` (`inv_row_sum_le`, `inv_col_sum_le`); in particular on `(ℤ/L)^4` and on
  `(ℤ/L)^3 × ℤ/N`, uniformly in `L` and `N` (`cyl_row_sum_le`, `cyl_col_sum_le`).
* **C5.4.3 — one conditional update.** `OscBound f d` says that `d j` bounds the oscillation of
  `f` in the coordinate `j` (`|f U − f V| ≤ d j` whenever `U`, `V` agree off `j`). For the
  single-link conditional expectation `π_i f = linkExp β i f` (G5-C5.1):
  `osc_linkExp`: if `OscBound f d` (with `f` bounded measurable), then
  `OscBound (π_i f) d'` with `d' i = 0` and `d' j = d j + c(i,j) d i` for `j ≠ i`.
  The total-variation step uses the oscillation form `abs_integral_condLaw_sub_le_osc`:
  `|∫φ dγ_U − ∫φ dγ_V| ≤ s (e^{2D} − 1)/2` when `|φ g − φ g'| ≤ s`.

Scope: no averaged operator, no contraction, no covariance bound yet (C5.4.4–C5.4.6).
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G5C5

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C2 YangMillsMassGap.G5C4

/-! ## C5.4.1: inverse shifts on the cylinder torus -/

/-- Backward unit shift on the spatial torus `(ℤ/L)^3`. -/
def sunshift {L : ℕ} (y : SSite L) (k : Fin 3) : SSite L := fun j => y j - if j = k then 1 else 0

/-- Backward unit shifts on `ℤ/N × (ℤ/L)^3`. -/
def cUnshift {L N : ℕ} (x : CSite L N) (μ : Fin 4) : CSite L N :=
  Fin.cases (motive := fun _ => CSite L N) (x.1 - 1, x.2) (fun k => (x.1, sunshift x.2 k)) μ

/-- **The cylinder torus has invertible shifts.** -/
instance instLattice4DInvCyl (L N : ℕ) : Lattice4DInv (CSite L N) where
  toLattice4D := instLattice4DCyl L N
  unshift := cUnshift
  unshift_shift x μ := by
    induction μ using Fin.cases with
    | zero =>
      show (x.1 + 1 - 1, x.2) = x
      exact Prod.ext (add_sub_cancel_right _ _) rfl
    | succ k =>
      show (x.1, sunshift (sshift x.2 k) k) = x
      refine Prod.ext rfl (funext fun j => ?_)
      show x.2 j + (if j = k then 1 else 0) - (if j = k then 1 else 0) = x.2 j
      exact add_sub_cancel_right _ _
  shift_unshift x μ := by
    induction μ using Fin.cases with
    | zero =>
      show (x.1 - 1 + 1, x.2) = x
      exact Prod.ext (sub_add_cancel _ _) rfl
    | succ k =>
      show (x.1, sshift (sunshift x.2 k) k) = x
      refine Prod.ext rfl (funext fun j => ?_)
      show x.2 j - (if j = k then 1 else 0) + (if j = k then 1 else 0) = x.2 j
      exact sub_add_cancel _ _

/-- **At most six plaquettes contain a link of the cylinder torus**, for all `L, N ≥ 1`. -/
theorem cyl_card_plaqsAt_le {L N : ℕ} [NeZero L] [NeZero N] (ℓ : Link (CSite L N)) :
    (plaqsAt ℓ).card ≤ 6 :=
  card_plaqsAt_le ℓ

/-! ## C5.4.2: the influence matrix: symmetry and an explicit margin -/

section Matrix

variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]

/-- **Influence coefficient** `c(ℓ,ℓ') = (e^{4β m(ℓ,ℓ')} − 1)/2`. -/
def infl (β : ℝ) (ℓ ℓ' : Link Site) : ℝ :=
  (Real.exp (4 * β * (sharedPlaqs ℓ ℓ').card) - 1) / 2

theorem sharedPlaqs_comm (ℓ ℓ' : Link Site) : sharedPlaqs ℓ ℓ' = sharedPlaqs ℓ' ℓ := by
  ext p
  simp only [sharedPlaqs, plaqsAt, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

/-- **Symmetry of the influence matrix.** -/
theorem infl_symm (β : ℝ) (ℓ ℓ' : Link Site) : infl β ℓ ℓ' = infl β ℓ' ℓ := by
  rw [infl, infl, sharedPlaqs_comm]

theorem infl_nonneg {β : ℝ} (hβ : 0 ≤ β) (ℓ ℓ' : Link Site) : 0 ≤ infl β ℓ ℓ' := by
  unfold infl
  have h1 := Real.add_one_le_exp (4 * β * (sharedPlaqs ℓ ℓ').card)
  have h2 : 0 ≤ 4 * β * ((sharedPlaqs ℓ ℓ').card : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  linarith

end Matrix

section Margin

variable {Site : Type*} [Lattice4DInv Site] [Fintype Site] [DecidableEq Site]

/-- **Row sums with a margin**: with inverse shifts and `0 ≤ β ≤ 1/100`,
`Σ_{ℓ' ≠ ℓ} c(ℓ,ℓ') ≤ 98/100`. -/
theorem inv_row_sum_le {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 100) (ℓ : Link Site) :
    ∑ ℓ' ∈ Finset.univ.erase ℓ, infl β ℓ ℓ' ≤ 98 / 100 := by
  have hrow : ∑ ℓ' ∈ Finset.univ.erase ℓ, infl β ℓ ℓ' ≤
      6 * β * (plaqsAt ℓ).card * Real.exp (4 * β * (plaqsAt ℓ).card) :=
    influence_row_sum_le hβ ℓ
  have hn : ((plaqsAt ℓ).card : ℝ) ≤ 6 := by exact_mod_cast card_plaqsAt_le ℓ
  have hn0 : (0 : ℝ) ≤ (plaqsAt ℓ).card := Nat.cast_nonneg _
  have he : Real.exp (4 * β * (plaqsAt ℓ).card) ≤ Real.exp 1 :=
    Real.exp_le_exp.2 (by nlinarith)
  have h2 : 6 * β * ((plaqsAt ℓ).card : ℝ) ≤ 36 / 100 := by nlinarith
  have h3 := mul_le_mul h2 he (Real.exp_pos _).le (by norm_num)
  have h4 := Real.exp_one_lt_d9
  nlinarith

/-- **Column sums with a margin** (by symmetry of the influence matrix). -/
theorem inv_col_sum_le {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 100) (ℓ' : Link Site) :
    ∑ ℓ ∈ Finset.univ.erase ℓ', infl β ℓ ℓ' ≤ 98 / 100 := by
  rw [Finset.sum_congr rfl fun ℓ _ => infl_symm β ℓ ℓ']
  exact inv_row_sum_le hβ hβ1 ℓ'

end Margin

/-- Row sums on the cylinder torus `(ℤ/L)^3 × ℤ/N`, uniformly in `L` and `N`. -/
theorem cyl_row_sum_le {L N : ℕ} [NeZero L] [NeZero N] {β : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β ≤ 1 / 100) (ℓ : Link (CSite L N)) :
    ∑ ℓ' ∈ Finset.univ.erase ℓ, infl β ℓ ℓ' ≤ 98 / 100 :=
  inv_row_sum_le hβ hβ1 ℓ

/-- Column sums on the cylinder torus, uniformly in `L` and `N`. -/
theorem cyl_col_sum_le {L N : ℕ} [NeZero L] [NeZero N] {β : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β ≤ 1 / 100) (ℓ' : Link (CSite L N)) :
    ∑ ℓ ∈ Finset.univ.erase ℓ', infl β ℓ ℓ' ≤ 98 / 100 :=
  inv_col_sum_le hβ hβ1 ℓ'

/-! ## C5.4.3: the oscillation inequality for one conditional update -/

section Update

variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]

theorem abs_integral_le_of_abs_le_prob {μ : Measure SU2} [IsProbabilityMeasure μ]
    {h : SU2 → ℝ} {d : ℝ} (hd : ∀ g, |h g| ≤ d) (hint : Integrable h μ) :
    |∫ g, h g ∂μ| ≤ d := by
  calc |∫ g, h g ∂μ| ≤ ∫ g, |h g| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _g, d ∂μ := integral_mono hint.abs (integrable_const d) hd
    _ = d := by simp

theorem integral_condLaw_sub_const {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link Site) (W : GaugeConfig Site)
    {φ : SU2 → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ g, |φ g| ≤ C) (a : ℝ) :
    ∫ g, (φ g - a) ∂condLaw β ℓ W = ∫ g, φ g ∂condLaw β ℓ W - a := by
  haveI := isProbabilityMeasure_condLaw hβ ℓ W
  have hφi : Integrable φ (condLaw β ℓ W) :=
    Integrable.of_bound hφ.aestronglyMeasurable C (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs]
      exact hC g)
  rw [integral_sub hφi (integrable_const _)]
  simp

/-- **Total-variation comparison, oscillation form**: if `|φ g − φ g'| ≤ s` for all `g, g'`,
then `|∫φ dγ_U − ∫φ dγ_V| ≤ s (e^{2D} − 1)/2`. -/
theorem abs_integral_condLaw_sub_le_osc {β : ℝ} (hβ : 0 ≤ β) {ℓ : Link Site}
    {U V : GaugeConfig Site} {D : ℝ} (hD : 0 ≤ D)
    (hH : ∀ g, |localEnergy β ℓ U g - localEnergy β ℓ V g| ≤ D)
    {φ : SU2 → ℝ} (hφ : Measurable φ) {s : ℝ} (hs : ∀ g g', |φ g - φ g'| ≤ s) :
    |∫ g, φ g ∂condLaw β ℓ U - ∫ g, φ g ∂condLaw β ℓ V| ≤ s * ((Real.exp (2 * D) - 1) / 2) := by
  have hφb : ∀ g, |φ g| ≤ |φ 1| + s := fun g => by
    have := abs_sub_abs_le_abs_sub (φ g) (φ 1)
    linarith [hs g 1]
  have hbA : BddAbove (Set.range φ) := ⟨φ 1 + s, by
    rintro _ ⟨g, rfl⟩
    linarith [(abs_le.1 (hs g 1)).2]⟩
  have hbB : BddBelow (Set.range φ) := ⟨φ 1 - s, by
    rintro _ ⟨g, rfl⟩
    linarith [(abs_le.1 (hs g 1)).1]⟩
  have hM : ∀ g, φ g ≤ ⨆ g, φ g := le_ciSup hbA
  have hm : ∀ g, ⨅ g, φ g ≤ φ g := ciInf_le hbB
  have hMm : (⨆ g, φ g) ≤ (⨅ g, φ g) + s := ciSup_le fun g => by
    have : φ g - s ≤ ⨅ g, φ g := le_ciInf fun g' => by linarith [(abs_le.1 (hs g g')).2]
    linarith
  have hψ : ∀ g, |φ g - ((⨆ g, φ g) + (⨅ g, φ g)) / 2| ≤ ((⨆ g, φ g) - (⨅ g, φ g)) / 2 :=
    fun g => by
      rw [abs_le]
      constructor <;> linarith [hM g, hm g]
  have h := abs_integral_condLaw_sub_le hβ hH
    (φ := fun g => φ g - ((⨆ g, φ g) + (⨅ g, φ g)) / 2) (hφ.sub measurable_const) hψ
  rw [integral_condLaw_sub_const hβ ℓ U hφ hφb, integral_condLaw_sub_const hβ ℓ V hφ hφb,
    sub_sub_sub_cancel_right] at h
  have hE : 0 ≤ Real.exp (2 * D) - 1 := by linarith [Real.add_one_le_exp (2 * D)]
  have h2 : ((⨆ g, φ g) - (⨅ g, φ g)) / 2 * (Real.exp (2 * D) - 1) ≤
      s / 2 * (Real.exp (2 * D) - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hE
  calc _ ≤ ((⨆ g, φ g) - (⨅ g, φ g)) / 2 * (Real.exp (2 * D) - 1) := h
    _ ≤ s / 2 * (Real.exp (2 * D) - 1) := h2
    _ = s * ((Real.exp (2 * D) - 1) / 2) := by ring

/-- `d j` bounds the oscillation of `f` in the coordinate `j`. -/
def OscBound (f : GaugeConfig Site → ℝ) (d : Link Site → ℝ) : Prop :=
  ∀ (j : Link Site) (U V : GaugeConfig Site), (∀ k, k ≠ j → U k = V k) → |f U - f V| ≤ d j

/-- The conditional expectation at `ℓ` only depends on the coordinates other than `ℓ`. -/
theorem linkExp_eq_of_agree (β : ℝ) (ℓ : Link Site) (F : GaugeConfig Site → ℝ)
    {U V : GaugeConfig Site} (h : ∀ k, k ≠ ℓ → U k = V k) :
    linkExp β ℓ F U = linkExp β ℓ F V := by
  have hV : V = Function.update U ℓ (V ℓ) := by
    funext k
    by_cases hk : k = ℓ
    · rw [hk, Function.update_self]
    · rw [Function.update_of_ne hk, h k hk]
  rw [hV, linkExp_update]

/-- **Oscillation inequality for one conditional update**:
`δ_i(π_i f) = 0` and `δ_j(π_i f) ≤ δ_j(f) + c(i,j) δ_i(f)` for `j ≠ i`. -/
theorem osc_linkExp {β : ℝ} (hβ : 0 ≤ β) (i : Link Site) {f : GaugeConfig Site → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ V, |f V| ≤ C) {d : Link Site → ℝ}
    (hosc : OscBound f d) :
    OscBound (linkExp β i f) fun j => if j = i then 0 else d j + infl β i j * d i := by
  intro j U V hUV
  show |linkExp β i f U - linkExp β i f V| ≤ if j = i then 0 else d j + infl β i j * d i
  by_cases hji : j = i
  · rw [if_pos hji]
    rw [hji] at hUV
    rw [linkExp_eq_of_agree β i f hUV, sub_self, abs_zero]
  rw [if_neg hji]
  have hint : ∀ W W' : GaugeConfig Site,
      Integrable (fun g => f (Function.update W i g)) (condLaw β i W') := fun W W' => by
    haveI := isProbabilityMeasure_condLaw hβ i W'
    exact Integrable.of_bound (hf.comp (measurable_update (a := i) W)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs]
        exact hC _)
  haveI := isProbabilityMeasure_condLaw hβ i U
  rw [linkExp_eq_integral_condLaw, linkExp_eq_integral_condLaw]
  have hUVg : ∀ g, |f (Function.update U i g) - f (Function.update V i g)| ≤ d j :=
    fun g => hosc j _ _ fun k hk => by
      by_cases hki : k = i
      · rw [hki, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hki, Function.update_of_ne hki]
        exact hUV k hk
  have h1 : |∫ g, f (Function.update U i g) ∂condLaw β i U -
      ∫ g, f (Function.update V i g) ∂condLaw β i U| ≤ d j := by
    rw [← integral_sub (hint U U) (hint V U)]
    exact abs_integral_le_of_abs_le_prob hUVg ((hint U U).sub (hint V U))
  have hD : 0 ≤ 2 * β * ((sharedPlaqs i j).card : ℝ) :=
    mul_nonneg (mul_nonneg zero_le_two hβ) (Nat.cast_nonneg _)
  have h2 := abs_integral_condLaw_sub_le_osc hβ hD (abs_localEnergy_sub_le hβ (ℓ := i) hUV)
    (φ := fun g => f (Function.update V i g)) (hf.comp (measurable_update (a := i) V))
    (s := d i) fun g g' => hosc i _ _ fun k hk => by
      rw [Function.update_of_ne hk, Function.update_of_ne hk]
  have h4 : 2 * (2 * β * ((sharedPlaqs i j).card : ℝ)) = 4 * β * (sharedPlaqs i j).card := by
    ring
  rw [h4] at h2
  have h3 := abs_sub_le (∫ g, f (Function.update U i g) ∂condLaw β i U)
    (∫ g, f (Function.update V i g) ∂condLaw β i U)
    (∫ g, f (Function.update V i g) ∂condLaw β i V)
  have hc : infl β i j * d i = d i * ((Real.exp (4 * β * (sharedPlaqs i j).card) - 1) / 2) := by
    rw [infl, mul_comm]
  rw [hc]
  linarith

end Update

end YangMillsMassGap.G5C5
