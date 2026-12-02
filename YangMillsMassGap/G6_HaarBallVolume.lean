import YangMillsMassGap.G6_ClusterTail
import YangMillsMassGap.G6_BlockConcentration

/-!
# P1: a quantitative lower bound for the Haar measure of small balls in SU(2)

`haarSU2` is the abstract normalized Haar measure (`haarMeasure ⊤`); no identification with the
surface measure of `S³` is available. We do **not** construct that identification. Instead we use
only two facts already proved: every ball `ballAt g ρ = {V : ‖V − g‖²_F < ρ²}` has the same Haar
measure as `linkBall ρ = ballAt 1 ρ` (`haarSU2_ballAt`, left invariance), and `haarSU2` is a
probability measure. A covering of SU(2) by `M(ρ) ≤ 5100/ρ³` sets, each contained in a ball of
radius `ρ`, then gives `1 ≤ M(ρ) · ν₁(B_ρ)`.

1. **Structure of SU(2)** (`su2_entries`): `U = [[a, −b̄], [b, ā]]` with `|a|² + |b|² = 1`;
   hence `‖U − V‖²_F = 2(|a − a'|² + |b − b'|²)` (`fro2_sub_su2`).
2. **Coordinates** (`su2_polar`): `a = cos η · e^{iα}`, `b = sin η · e^{iβ}`, with
   `η = arccos |a| ∈ [0, π/2]`, `α = arg a`, `β = arg b ∈ (−π, π]`; each map
   `(η, α) ↦ cos η e^{iα}` is 1-Lipschitz in each variable (`polar_close`).
3. **Cells** (`cellIdx`): the boxes of side `δ = ρ/4` in `(η, α + π, β + π)`; two matrices in the
   same box are at Frobenius distance `< 4δ = ρ` (`fro2_lt_of_cellIdx_eq`). There are at most
   `(π/(2δ) + 1)(2π/δ + 1)² ≤ 5100/ρ³` boxes for `0 < ρ ≤ 1` (`card_grid_mul_le`).
4. **Result** (`haarSU2_linkBall_ge`): **`ν₁(B_ρ) ≥ ρ³/5100` for `0 < ρ ≤ 1`.**
   The exact asymptotics is `ν₁(B_ρ) ~ ρ³/(3√2 π) ≈ ρ³/13.3`; the constant `1/5100` is a proved
   (not optimal) lower bound.
5. **Explicit coupling** (`log_inv_haar_le`, `peierls_global_explicit`, `cluster_tail_explicit`):
   with `ρ = ε/56` (so that `384ρ² ≤ ε²/8`), `log(1/ν₁(B_ρ)) ≤ 3 log(1/ε) + 21` for `0 < ε ≤ 56`;
   hence `q < 1` (G6.4) as soon as `β ε² > 1536 log(1/ε) + 10752`, and `80 q^{1/5} < 1` (P2) as
   soon as `β ε² > 1536 log(1/ε) + 10952`. In particular `ε² = K log β / β` with `K > 768` is
   admissible for large `β`.

Scope: geometry of SU(2) and numerical constants; no new probabilistic content.
-/

set_option autoImplicit false

open MeasureTheory Real

noncomputable section

open Finset

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.G5C5

/-! ## 1. Structure of SU(2) -/

/-- **Entries of an SU(2) matrix**: `U = [[a, −b̄], [b, ā]]`, `|a|² + |b|² = 1`. -/
theorem su2_entries (U : SU2) :
    (U : M2) 1 1 = starRingEnd ℂ ((U : M2) 0 0) ∧ (U : M2) 0 1 = -starRingEnd ℂ ((U : M2) 1 0) ∧
      Complex.normSq ((U : M2) 0 0) + Complex.normSq ((U : M2) 1 0) = 1 := by
  have hS : star (U : M2) * (U : M2) = 1 := Matrix.mem_unitaryGroup_iff'.1 (SU2_unitary U)
  have hdet : (U : M2).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 U.prop).2
  have h1 : starRingEnd ℂ ((U : M2) 0 0) * (U : M2) 0 0 +
      starRingEnd ℂ ((U : M2) 1 0) * (U : M2) 1 0 = 1 := by
    have E := congrFun (congrFun hS 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] using E
  have h2 : starRingEnd ℂ ((U : M2) 0 0) * (U : M2) 0 1 +
      starRingEnd ℂ ((U : M2) 1 0) * (U : M2) 1 1 = 0 := by
    have E := congrFun (congrFun hS 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] using E
  have h3 : (U : M2) 0 0 * (U : M2) 1 1 - (U : M2) 0 1 * (U : M2) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact hdet
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-(U : M2) 1 1) * h1 + (U : M2) 1 0 * h2 +
      starRingEnd ℂ ((U : M2) 0 0) * h3
  · linear_combination (-(U : M2) 0 1) * h1 + (U : M2) 0 0 * h2 -
      starRingEnd ℂ ((U : M2) 1 0) * h3
  · have h : ((Complex.normSq ((U : M2) 0 0) + Complex.normSq ((U : M2) 1 0) : ℝ) : ℂ) = 1 := by
      push_cast [Complex.normSq_eq_conj_mul_self]
      exact h1
    exact_mod_cast h

/-- **Frobenius distance in SU(2)**: `‖U − V‖²_F = 2(|a − a'|² + |b − b'|²)`. -/
theorem fro2_sub_su2 (U V : SU2) :
    fro2 ((U : M2) - (V : M2)) =
      2 * (Complex.normSq ((U : M2) 0 0 - (V : M2) 0 0) +
        Complex.normSq ((U : M2) 1 0 - (V : M2) 1 0)) := by
  obtain ⟨hU11, hU01, -⟩ := su2_entries U
  obtain ⟨hV11, hV01, -⟩ := su2_entries V
  simp only [fro2, Fin.sum_univ_two, Matrix.sub_apply]
  rw [hU11, hU01, hV11, hV01]
  have e1 : starRingEnd ℂ ((U : M2) 0 0) - starRingEnd ℂ ((V : M2) 0 0) =
      starRingEnd ℂ ((U : M2) 0 0 - (V : M2) 0 0) := (map_sub _ _ _).symm
  have e2 : -starRingEnd ℂ ((U : M2) 1 0) - -starRingEnd ℂ ((V : M2) 1 0) =
      -starRingEnd ℂ ((U : M2) 1 0 - (V : M2) 1 0) := by
    rw [map_sub]
    ring
  rw [e1, e2, Complex.normSq_neg, Complex.normSq_conj, Complex.normSq_conj]
  ring

/-! ## 2. Coordinates -/

/-- `η = arccos |a| ∈ [0, π/2]`. -/
def etaU (U : SU2) : ℝ := Real.arccos ‖(U : M2) 0 0‖

theorem norm_a_le_one (U : SU2) : ‖(U : M2) 0 0‖ ≤ 1 := by
  have h := (su2_entries U).2.2
  rw [← Complex.sq_norm, ← Complex.sq_norm] at h
  nlinarith [norm_nonneg ((U : M2) 0 0), sq_nonneg ‖(U : M2) 1 0‖]

theorem etaU_nonneg (U : SU2) : 0 ≤ etaU U := Real.arccos_nonneg _

theorem etaU_le (U : SU2) : etaU U ≤ π / 2 := Real.arccos_le_pi_div_two.2 (norm_nonneg _)

/-- **Polar coordinates on SU(2)**: `a = cos η e^{i arg a}`, `b = sin η e^{i arg b}`. -/
theorem su2_polar (U : SU2) :
    (U : M2) 0 0 = (Real.cos (etaU U) : ℂ) * Complex.exp (Complex.arg ((U : M2) 0 0) * Complex.I) ∧
      (U : M2) 1 0 =
        (Real.sin (etaU U) : ℂ) * Complex.exp (Complex.arg ((U : M2) 1 0) * Complex.I) := by
  have hn := (su2_entries U).2.2
  rw [← Complex.sq_norm, ← Complex.sq_norm] at hn
  have h1 := norm_a_le_one U
  have hcos : Real.cos (etaU U) = ‖(U : M2) 0 0‖ :=
    Real.cos_arccos (by linarith [norm_nonneg ((U : M2) 0 0)]) h1
  have hsin : Real.sin (etaU U) = ‖(U : M2) 1 0‖ := by
    rw [etaU, Real.sin_arccos, show 1 - ‖(U : M2) 0 0‖ ^ 2 = ‖(U : M2) 1 0‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg _)]
  rw [hcos, hsin]
  exact ⟨(Complex.norm_mul_exp_arg_mul_I _).symm, (Complex.norm_mul_exp_arg_mul_I _).symm⟩

theorem norm_expI_sub (x y : ℝ) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ |x - y| := by
  have h : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      Complex.exp (y * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add,
      show (y : ℂ) * Complex.I + Complex.I * ((x - y : ℝ) : ℂ) = (x : ℂ) * Complex.I by
        push_cast
        ring]
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)
  rwa [Real.norm_eq_abs] at this

/-- `‖r e^{iα} − r' e^{iα'}‖ ≤ |r − r'| + |α − α'|` when `|r'| ≤ 1`. -/
theorem polar_close (r r' α α' : ℝ) (hr' : |r'| ≤ 1) :
    ‖(r : ℂ) * Complex.exp (α * Complex.I) - (r' : ℂ) * Complex.exp (α' * Complex.I)‖ ≤
      |r - r'| + |α - α'| := by
  have e : (r : ℂ) * Complex.exp (α * Complex.I) - (r' : ℂ) * Complex.exp (α' * Complex.I) =
      ((r - r' : ℝ) : ℂ) * Complex.exp (α * Complex.I) +
        (r' : ℂ) * (Complex.exp (α * Complex.I) - Complex.exp (α' * Complex.I)) := by
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 := norm_expI_sub α α'
  have h3 : |r'| * ‖Complex.exp (α * Complex.I) - Complex.exp (α' * Complex.I)‖ ≤ 1 * |α - α'| :=
    mul_le_mul hr' h2 (norm_nonneg _) zero_le_one
  linarith

/-! ## 3. Cells -/

theorem abs_sub_lt_of_floor_eq {x y δ : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊x / δ⌋₊ = ⌊y / δ⌋₊) : |x - y| < δ := by
  have hx1 := Nat.floor_le (div_nonneg hx hδ.le)
  have hx2 := Nat.lt_floor_add_one (x / δ)
  have hy1 := Nat.floor_le (div_nonneg hy hδ.le)
  have hy2 := Nat.lt_floor_add_one (y / δ)
  rw [h] at hx1 hx2
  have : |x / δ - y / δ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  rwa [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at this

/-- The box of `U` in the coordinates `(η, α + π, β + π)`, side `δ`. -/
def cellIdx (δ : ℝ) (U : SU2) : ℕ × ℕ × ℕ :=
  (⌊etaU U / δ⌋₊, ⌊(Complex.arg ((U : M2) 0 0) + π) / δ⌋₊,
    ⌊(Complex.arg ((U : M2) 1 0) + π) / δ⌋₊)

/-- **Two matrices in the same box are at Frobenius distance `< 4δ`.** -/
theorem fro2_lt_of_cellIdx_eq {δ : ℝ} (hδ : 0 < δ) {U V : SU2}
    (h : cellIdx δ U = cellIdx δ V) : fro2 ((U : M2) - (V : M2)) < 16 * δ ^ 2 := by
  simp only [cellIdx, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hη := abs_sub_lt_of_floor_eq hδ (etaU_nonneg U) (etaU_nonneg V) h1
  have hα := abs_sub_lt_of_floor_eq hδ (by linarith [Complex.neg_pi_lt_arg ((U : M2) 0 0)])
    (by linarith [Complex.neg_pi_lt_arg ((V : M2) 0 0)]) h2
  have hβ := abs_sub_lt_of_floor_eq hδ (by linarith [Complex.neg_pi_lt_arg ((U : M2) 1 0)])
    (by linarith [Complex.neg_pi_lt_arg ((V : M2) 1 0)]) h3
  rw [add_sub_add_right_eq_sub] at hα hβ
  obtain ⟨hUa, hUb⟩ := su2_polar U
  obtain ⟨hVa, hVb⟩ := su2_polar V
  have ha : ‖(U : M2) 0 0 - (V : M2) 0 0‖ < 2 * δ := by
    rw [hUa, hVa]
    refine (polar_close _ _ _ _ (Real.abs_cos_le_one _)).trans_lt ?_
    have := Real.abs_cos_sub_cos_le (etaU U) (etaU V)
    linarith
  have hb : ‖(U : M2) 1 0 - (V : M2) 1 0‖ < 2 * δ := by
    rw [hUb, hVb]
    refine (polar_close _ _ _ _ (Real.abs_sin_le_one _)).trans_lt ?_
    have := Real.abs_sin_sub_sin_le (etaU U) (etaU V)
    linarith
  rw [fro2_sub_su2, ← Complex.sq_norm, ← Complex.sq_norm]
  have ha2 : ‖(U : M2) 0 0 - (V : M2) 0 0‖ ^ 2 < (2 * δ) ^ 2 :=
    pow_lt_pow_left₀ ha (norm_nonneg _) (by norm_num)
  have hb2 : ‖(U : M2) 1 0 - (V : M2) 1 0‖ ^ 2 < (2 * δ) ^ 2 :=
    pow_lt_pow_left₀ hb (norm_nonneg _) (by norm_num)
  nlinarith

/-- The finite set of boxes. -/
def grid (δ : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (⌊(π / 2) / δ⌋₊ + 1) ×ˢ
    (Finset.range (⌊(2 * π) / δ⌋₊ + 1) ×ˢ Finset.range (⌊(2 * π) / δ⌋₊ + 1))

theorem cellIdx_mem {δ : ℝ} (hδ : 0 < δ) (U : SU2) : cellIdx δ U ∈ grid δ := by
  have harg : ∀ z : ℂ, (Complex.arg z + π) / δ ≤ (2 * π) / δ := fun z =>
    div_le_div_of_nonneg_right (by linarith [Complex.arg_le_pi z]) hδ.le
  simp only [grid, cellIdx, Finset.mem_product, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (Nat.floor_le_floor
      (div_le_div_of_nonneg_right (etaU_le U) hδ.le)),
    Nat.lt_succ_of_le (Nat.floor_le_floor (harg _)),
    Nat.lt_succ_of_le (Nat.floor_le_floor (harg _))⟩

/-- **Covering**: `1 ≤ #boxes · ν₁(B_ρ)`, boxes of side `ρ/4`. -/
theorem one_le_card_grid_mul {ρ : ℝ} (hρ0 : 0 < ρ) :
    1 ≤ ((grid (ρ / 4)).card : ℝ) * haarSU2.real (linkBall ρ) := by
  have hδ : 0 < ρ / 4 := by positivity
  have hcov : (Set.univ : Set SU2) ⊆ ⋃ i ∈ grid (ρ / 4), {U : SU2 | cellIdx (ρ / 4) U = i} :=
    fun U _ => Set.mem_iUnion₂_of_mem (cellIdx_mem hδ U) rfl
  have hcell : ∀ i, haarSU2.real {U : SU2 | cellIdx (ρ / 4) U = i} ≤ haarSU2.real (linkBall ρ) := by
    intro i
    by_cases hne : ({U : SU2 | cellIdx (ρ / 4) U = i} : Set SU2).Nonempty
    · obtain ⟨g, hg⟩ := hne
      have hg' : cellIdx (ρ / 4) g = i := hg
      have hsub : {U : SU2 | cellIdx (ρ / 4) U = i} ⊆ ballAt g ρ := by
        intro U hU
        have hU' : cellIdx (ρ / 4) U = i := hU
        have h := fro2_lt_of_cellIdx_eq hδ (hU'.trans hg'.symm)
        show fro2 ((U : M2) - (g : M2)) < ρ ^ 2
        calc fro2 ((U : M2) - (g : M2)) < 16 * (ρ / 4) ^ 2 := h
          _ = ρ ^ 2 := by ring
      calc haarSU2.real {U : SU2 | cellIdx (ρ / 4) U = i} ≤ haarSU2.real (ballAt g ρ) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ = haarSU2.real (linkBall ρ) := by rw [measureReal_def, measureReal_def, haarSU2_ballAt]
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, measureReal_empty]
      exact measureReal_nonneg
  calc (1 : ℝ) = haarSU2.real Set.univ := by
        rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    _ ≤ haarSU2.real (⋃ i ∈ grid (ρ / 4), {U : SU2 | cellIdx (ρ / 4) U = i}) :=
        measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ i ∈ grid (ρ / 4), haarSU2.real {U : SU2 | cellIdx (ρ / 4) U = i} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ grid (ρ / 4), haarSU2.real (linkBall ρ) := Finset.sum_le_sum fun i _ => hcell i
    _ = (grid (ρ / 4)).card * haarSU2.real (linkBall ρ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Number of boxes**: `#boxes · ρ³ ≤ 5100` for `0 < ρ ≤ 1`. -/
theorem card_grid_mul_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ((grid (ρ / 4)).card : ℝ) * ρ ^ 3 ≤ 5100 := by
  have hδ : (ρ / 4) ≠ 0 := (div_pos hρ0 (by norm_num)).ne'
  have hc : ((grid (ρ / 4)).card : ℝ) = ((⌊(π / 2) / (ρ / 4)⌋₊ + 1 : ℕ) : ℝ) *
      (((⌊(2 * π) / (ρ / 4)⌋₊ + 1 : ℕ) : ℝ) * ((⌊(2 * π) / (ρ / 4)⌋₊ + 1 : ℕ) : ℝ)) := by
    rw [grid, Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
      Nat.cast_mul, Nat.cast_mul]
  have e1 : (π / 2) / (ρ / 4) * ρ = 2 * π := by
    rw [div_mul_eq_mul_div, div_eq_iff hδ]
    ring
  have e2 : (2 * π) / (ρ / 4) * ρ = 8 * π := by
    rw [div_mul_eq_mul_div, div_eq_iff hδ]
    ring
  have hJ : ((⌊(π / 2) / (ρ / 4)⌋₊ + 1 : ℕ) : ℝ) * ρ ≤ 2 * π + 1 := by
    have := Nat.floor_le (div_nonneg (by positivity : (0 : ℝ) ≤ π / 2)
      (div_nonneg hρ0.le (by norm_num) : (0 : ℝ) ≤ ρ / 4))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right this hρ0.le]
  have hK : ((⌊(2 * π) / (ρ / 4)⌋₊ + 1 : ℕ) : ℝ) * ρ ≤ 8 * π + 1 := by
    have := Nat.floor_le (div_nonneg (by positivity : (0 : ℝ) ≤ 2 * π)
      (div_nonneg hρ0.le (by norm_num) : (0 : ℝ) ≤ ρ / 4))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right this hρ0.le]
  have hJ0 : 0 ≤ ((⌊(π / 2) / (ρ / 4)⌋₊ + 1 : ℕ) : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg _) hρ0.le
  have hK0 : 0 ≤ ((⌊(2 * π) / (ρ / 4)⌋₊ + 1 : ℕ) : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg _) hρ0.le
  have hpi := Real.pi_lt_d2
  have hp1 : 2 * π + 1 ≤ 7.3 := by linarith
  have hp2 : 8 * π + 1 ≤ 26.2 := by linarith
  rw [hc]
  calc ((⌊(π / 2) / (ρ / 4)⌋₊ + 1 : ℕ) : ℝ) *
        (((⌊(2 * π) / (ρ / 4)⌋₊ + 1 : ℕ) : ℝ) * ((⌊(2 * π) / (ρ / 4)⌋₊ + 1 : ℕ) : ℝ)) * ρ ^ 3
      = (((⌊(π / 2) / (ρ / 4)⌋₊ + 1 : ℕ) : ℝ) * ρ) *
          ((((⌊(2 * π) / (ρ / 4)⌋₊ + 1 : ℕ) : ℝ) * ρ) *
            (((⌊(2 * π) / (ρ / 4)⌋₊ + 1 : ℕ) : ℝ) * ρ)) := by ring
    _ ≤ 7.3 * (26.2 * 26.2) :=
        mul_le_mul (hJ.trans hp1) (mul_le_mul (hK.trans hp2) (hK.trans hp2) hK0 (by norm_num))
          (mul_nonneg hK0 hK0) (by norm_num)
    _ ≤ 5100 := by norm_num

/-- **P1: lower bound for the Haar measure of small balls.**
`ν₁(B_ρ) = ν₁{U ∈ SU(2) : ‖U − 1‖²_F < ρ²} ≥ ρ³/5100` for `0 < ρ ≤ 1`. -/
theorem haarSU2_linkBall_ge {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ρ ^ 3 / 5100 ≤ haarSU2.real (linkBall ρ) := by
  have h1 := one_le_card_grid_mul hρ0
  have h2 := card_grid_mul_le hρ0 hρ1
  have hv := (measureReal_nonneg : 0 ≤ haarSU2.real (linkBall ρ))
  rw [div_le_iff₀ (by norm_num)]
  have h3 : ρ ^ 3 * 1 ≤ ρ ^ 3 * (((grid (ρ / 4)).card : ℝ) * haarSU2.real (linkBall ρ)) :=
    mul_le_mul_of_nonneg_left h1 (pow_nonneg hρ0.le 3)
  nlinarith [mul_le_mul_of_nonneg_right h2 hv]

/-! ## 4. Explicit couplings -/

theorem log_const_lt : Real.log (56 ^ 3 * 5100) < 21 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 56 ^ 3 * 5100)]
  have he := Real.exp_one_gt_d9
  have h21 : Real.exp 21 = Real.exp 1 ^ 21 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h21]
  have := pow_lt_pow_left₀ he (by norm_num) (show (21 : ℕ) ≠ 0 by norm_num)
  refine lt_trans ?_ this
  norm_num

/-- **`log(1/ν₁(B_{ε/56})) ≤ 3 log(1/ε) + 21`** for `0 < ε ≤ 56`. -/
theorem log_inv_haar_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 56) :
    Real.log (1 / haarSU2.real (linkBall (ε / 56))) ≤ 3 * Real.log (1 / ε) + 21 := by
  have hρ0 : 0 < ε / 56 := div_pos hε0 (by norm_num)
  have hρ1 : ε / 56 ≤ 1 := by rw [div_le_one (by norm_num : (0 : ℝ) < 56)]; exact hε
  have hv := haarSU2_linkBall_ge hρ0 hρ1
  have hl : 0 < (ε / 56) ^ 3 / 5100 := div_pos (pow_pos hρ0 3) (by norm_num)
  have h1 := Real.log_le_log hl hv
  rw [Real.log_div (pow_pos hρ0 3).ne' (by norm_num : (5100 : ℝ) ≠ 0), Real.log_pow,
    Real.log_div hε0.ne' (by norm_num : (56 : ℝ) ≠ 0)] at h1
  have hc := log_const_lt
  rw [Real.log_mul (by norm_num : (56 : ℝ) ^ 3 ≠ 0) (by norm_num : (5100 : ℝ) ≠ 0),
    Real.log_pow] at hc
  push_cast at h1 hc
  rw [one_div, Real.log_inv, one_div, Real.log_inv]
  linarith

theorem rho_eps_ok (ε : ℝ) : 384 * (ε / 56) ^ 2 ≤ ε ^ 2 / 8 := by
  nlinarith [sq_nonneg ε]

variable {L : ℕ} [NeZero L] {N : ℕ} [NeZero N]

/-- **G6.4 with explicit constants.** For `0 < ε ≤ 56`, `ρ = ε/56` and
`β ε² > 1536 log(1/ε) + 10752`: `q < 1` and `μ_β(all p ∈ S bad)^5 ≤ q^{|S|}` for every finite set
`S` of plaquettes, uniformly in `L`. -/
theorem peierls_global_explicit (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ}
    (hβ : 0 ≤ β) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 56)
    (h : 1536 * Real.log (1 / ε) + 10752 < β * ε ^ 2) (S : Finset (Plaquette (Torus4D L))) :
    qP β ε (ε / 56) < 1 ∧
      (ymMeasure (Site := Torus4D L) β).real (badOf (ε ^ 2 / 4) S) ^ 5 ≤
        qP β ε (ε / 56) ^ S.card := by
  have hρ0 : 0 < ε / 56 := div_pos hε0 (by norm_num)
  have hb : 512 * Real.log (1 / haarSU2.real (linkBall (ε / 56))) < β * ε ^ 2 := by
    have := log_inv_haar_le hε0 hε
    linarith
  exact ⟨qP_lt_one hρ0 hb,
    peierls_global_of_beta hLN hN hN2 hβ hρ0 (rho_eps_ok ε) hb S⟩

theorem log_eighty_lt : Real.log 80 < 5 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 80)]
  have he := Real.exp_one_gt_d9
  have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h5]
  have := pow_lt_pow_left₀ he (by norm_num) (show (5 : ℕ) ≠ 0 by norm_num)
  refine lt_trans ?_ this
  norm_num

/-- **P2 with explicit constants.** For `0 < ε ≤ 56`, `ρ = ε/56` and
`β ε² > 1536 log(1/ε) + 10952`: `80 q^{1/5} < 1` and
`μ_β(|C(p)| ≥ k + 1) ≤ (80 r)^{k+1}/(1 − 80 r)`, `r = q^{1/5}`, uniformly in `L`. -/
theorem cluster_tail_explicit (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ}
    (hβ : 0 ≤ β) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 56)
    (h : 1536 * Real.log (1 / ε) + 10952 < β * ε ^ 2) (p : Plaquette (Torus4D L)) (k : ℕ) :
    80 * rP β ε (ε / 56) < 1 ∧
      (ymMeasure (Site := Torus4D L) β).real {U | k + 1 ≤ (cluster (ε ^ 2 / 4) U p).card} ≤
        (80 * rP β ε (ε / 56)) ^ (k + 1) / (1 - 80 * rP β ε (ε / 56)) := by
  have hρ0 : 0 < ε / 56 := div_pos hε0 (by norm_num)
  have hb : 512 * Real.log (1 / haarSU2.real (linkBall (ε / 56))) + 40 * Real.log 80 <
      β * ε ^ 2 := by
    have h1 := log_inv_haar_le hε0 hε
    have h2 := log_eighty_lt
    linarith
  exact cluster_tail_of_beta hLN hN hN2 hβ hρ0 (rho_eps_ok ε) hb p k

end YangMillsMassGap.G6
