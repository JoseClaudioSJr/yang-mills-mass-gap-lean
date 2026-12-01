import YangMillsMassGap.G6_GaugeFix

/-!
# G6.1d: the Wilson action on a box, its gauge invariance, and its quadratic part in the
# complete axial gauge

Connects G6.1b (linearization) and G6.1c (gauge fixing on the box). Everything is stated for the
box representation `BoxConfig` of `G6_GaugeFix.lean`; the algebra is factored through a generic
lemma on four 2×2 matrices, valid for both `BoxConfig` and `GaugeConfig`.

* `abs_sq_prod4_sub_le` (generic): if `‖X_i − 1‖_F ≤ s` (`i = 1, …, 4`), then
  `|‖X₁X₂X₃X₄ − 1‖² − ‖Σ (X_i − 1)‖²| ≤ 8 s r(s) + r(s)²`, `r(s) = 6s² + 4s³ + s⁴`.
* Box plaquette term `1 − ½ Re tr U_p = ¼‖U_p − 1‖²_F` (`boxPlaqTerm_eq`); it is gauge invariant
  (`boxPlaqTerm_gauge`), hence so is the box action `S_β(U; P) = β Σ_{p∈P} (1 − ½ Re tr U_p)` over
  any finite set `P` of plaquettes (`boxAction_gauge`).
* Linear part on the box `L_p = (U₁−1) + (U₂−1) + (U₃*−1) + (U₄*−1)` (`boxLin`) and the
  per-plaquette estimate (`abs_boxPlaq_quad_le`).
* **Main result** (`box_action_quad_le`): if every plaquette of the box `{0,…,n}^(m+1)` has
  `‖U_p − 1‖_F ≤ ε` and `P` is a finite set of plaquettes of the box, there is a gauge
  transformation `g` with `U^g` in the complete axial gauge and
  `|S_β(U; P) − (β/4) Σ_{p∈P} ‖L_p(U^g)‖²_F| ≤ β |P| (2 s r(s) + r(s)²/4)`, `s = (m+1) n ε`.
  The left side involves the true (gauge invariant) action of `U`; the quadratic form is in the
  gauge-fixed link variables.

Scope: deterministic; open-boundary box; the constant grows with `n`; nothing probabilistic and
nothing uniform across scales.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.Cube
open scoped Matrix

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-! ## Generic estimate for a product of four matrices -/

/-- If `‖X_i − 1‖_F ≤ s`, then `|‖X₁X₂X₃X₄ − 1‖² − ‖Σ (X_i − 1)‖²| ≤ 8 s r(s) + r(s)²`. -/
theorem abs_sq_prod4_sub_le {X₁ X₂ X₃ X₄ : M2} {s : ℝ} (h1 : ‖X₁ - 1‖ ≤ s)
    (h2 : ‖X₂ - 1‖ ≤ s) (h3 : ‖X₃ - 1‖ ≤ s) (h4 : ‖X₄ - 1‖ ≤ s) :
    |‖X₁ * X₂ * X₃ * X₄ - 1‖ ^ 2 - ‖(X₁ - 1) + (X₂ - 1) + (X₃ - 1) + (X₄ - 1)‖ ^ 2| ≤
      8 * s * (6 * s ^ 2 + 4 * s ^ 3 + s ^ 4) + (6 * s ^ 2 + 4 * s ^ 3 + s ^ 4) ^ 2 := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans h1
  have hR := norm_rem4_le h1 h2 h3 h4
  have hL : ‖(X₁ - 1) + (X₂ - 1) + (X₃ - 1) + (X₄ - 1)‖ ≤ 4 * s := by
    have := norm_add_le ((X₁ - 1) + (X₂ - 1) + (X₃ - 1)) (X₄ - 1)
    have := norm_add_le ((X₁ - 1) + (X₂ - 1)) (X₃ - 1)
    have := norm_add_le (X₁ - 1) (X₂ - 1)
    linarith
  have hsq := abs_sq_norm_add_sub_le ((X₁ - 1) + (X₂ - 1) + (X₃ - 1) + (X₄ - 1))
    (rem4 (X₁ - 1) (X₂ - 1) (X₃ - 1) (X₄ - 1))
  rw [← prod4_sub_one] at hsq
  have hLn := norm_nonneg ((X₁ - 1) + (X₂ - 1) + (X₃ - 1) + (X₄ - 1))
  have hRn := norm_nonneg (rem4 (X₁ - 1) (X₂ - 1) (X₃ - 1) (X₄ - 1))
  have hr0 : 0 ≤ 6 * s ^ 2 + 4 * s ^ 3 + s ^ 4 := by
    have := pow_nonneg hs0 2
    have := pow_nonneg hs0 3
    have := pow_nonneg hs0 4
    linarith
  have hm := mul_le_mul hL hR hRn (by linarith)
  have hp := pow_le_pow_left₀ hRn hR 2
  nlinarith

/-! ## The box plaquette term and the box action -/

variable {m : ℕ}

/-- Plaquettes of the box are triples `(w, μ, ν)`. -/
abbrev BoxPlaq (m : ℕ) := Vert m × Fin (m + 1) × Fin (m + 1)

/-- `1 − ½ Re tr U_p` on the box. -/
def boxPlaqTerm (U : BoxConfig m) (q : BoxPlaq m) : ℝ :=
  1 - (Matrix.trace ((boxHol U q.1 q.2.1 q.2.2 : SU2) : M2)).re / 2

/-- Wilson action of the box configuration over a finite set `P` of plaquettes. -/
def boxAction (β : ℝ) (U : BoxConfig m) (P : Finset (BoxPlaq m)) : ℝ :=
  β * ∑ q ∈ P, boxPlaqTerm U q

theorem boxPlaqTerm_eq (U : BoxConfig m) (q : BoxPlaq m) :
    boxPlaqTerm U q = ‖((boxHol U q.1 q.2.1 q.2.2 : SU2) : M2) - 1‖ ^ 2 / 4 := by
  have h := fro2_sub_one_of_unitary (SU2_unitary (boxHol U q.1 q.2.1 q.2.2))
  rw [fro2_eq_norm_sq] at h
  rw [boxPlaqTerm, h]
  ring

/-- The box plaquette term is gauge invariant. -/
theorem boxPlaqTerm_gauge (g : Vert m → SU2) (U : BoxConfig m) (q : BoxPlaq m) :
    boxPlaqTerm (boxGauge g U) q = boxPlaqTerm U q := by
  rw [boxPlaqTerm_eq (boxGauge g U), boxPlaqTerm_eq U, norm_boxHol_gauge]

/-- **The box action is gauge invariant.** -/
theorem boxAction_gauge (β : ℝ) (g : Vert m → SU2) (U : BoxConfig m) (P : Finset (BoxPlaq m)) :
    boxAction β (boxGauge g U) P = boxAction β U P := by
  unfold boxAction
  rw [Finset.sum_congr rfl fun q _ => boxPlaqTerm_gauge g U q]

/-- Linear part of the box plaquette. -/
def boxLin (U : BoxConfig m) (q : BoxPlaq m) : M2 :=
  (((U q.1 q.2.1 : SU2) : M2) - 1) + (((U (shift q.1 q.2.1) q.2.2 : SU2) : M2) - 1) +
    (star ((U (shift q.1 q.2.2) q.2.1 : SU2) : M2) - 1) + (star ((U q.1 q.2.2 : SU2) : M2) - 1)

/-- **Quadratic approximation of one box plaquette**, given the deviations of its four links. -/
theorem abs_boxPlaq_quad_le (U : BoxConfig m) (q : BoxPlaq m) {s : ℝ}
    (h1 : ‖((U q.1 q.2.1 : SU2) : M2) - 1‖ ≤ s)
    (h2 : ‖((U (shift q.1 q.2.1) q.2.2 : SU2) : M2) - 1‖ ≤ s)
    (h3 : ‖((U (shift q.1 q.2.2) q.2.1 : SU2) : M2) - 1‖ ≤ s)
    (h4 : ‖((U q.1 q.2.2 : SU2) : M2) - 1‖ ≤ s) :
    |boxPlaqTerm U q - ‖boxLin U q‖ ^ 2 / 4| ≤
      2 * s * (6 * s ^ 2 + 4 * s ^ 3 + s ^ 4) + (6 * s ^ 2 + 4 * s ^ 3 + s ^ 4) ^ 2 / 4 := by
  have h3' : ‖star ((U (shift q.1 q.2.2) q.2.1 : SU2) : M2) - 1‖ ≤ s := by
    rw [norm_star_sub_one]
    exact h3
  have h4' : ‖star ((U q.1 q.2.2 : SU2) : M2) - 1‖ ≤ s := by
    rw [norm_star_sub_one]
    exact h4
  have h := abs_sq_prod4_sub_le h1 h2 h3' h4'
  have hcoe : ((boxHol U q.1 q.2.1 q.2.2 : SU2) : M2) =
      ((U q.1 q.2.1 : SU2) : M2) * ((U (shift q.1 q.2.1) q.2.2 : SU2) : M2) *
        star ((U (shift q.1 q.2.2) q.2.1 : SU2) : M2) * star ((U q.1 q.2.2 : SU2) : M2) := rfl
  rw [boxPlaqTerm_eq, hcoe, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    div_le_iff₀ (by norm_num)]
  have hL : boxLin U q = (((U q.1 q.2.1 : SU2) : M2) - 1) +
      (((U (shift q.1 q.2.1) q.2.2 : SU2) : M2) - 1) +
      (star ((U (shift q.1 q.2.2) q.2.1 : SU2) : M2) - 1) +
      (star ((U q.1 q.2.2 : SU2) : M2) - 1) := rfl
  rw [hL]
  nlinarith

/-! ## The links of a box plaquette are links of the box -/

theorem isLink_shift {n : ℕ} {w : Vert m} {μ ν : Fin (m + 1)} (hw : InCube n w)
    (hμ : w μ < n) (hν : w ν < n) (hne : ν ≠ μ) : IsLink n (shift w μ) ν := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [shift_apply]
    split_ifs with h
    · subst h
      omega
    · simpa using hw i
  · rw [shift_apply, if_neg hne]
    simpa using hν

/-! ## Main result -/

/-- **Wilson action of a box vs its quadratic part in the complete axial gauge.** -/
theorem box_action_quad_le {n : ℕ} (U : BoxConfig m) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ w μ ν, IsPlaq n w μ ν → ‖((boxHol U w μ ν : SU2) : M2) - 1‖ ≤ ε)
    {β : ℝ} (hβ : 0 ≤ β) (P : Finset (BoxPlaq m)) (hP : ∀ q ∈ P, IsPlaq n q.1 q.2.1 q.2.2) :
    ∃ g : Vert m → SU2, CompleteAxial (boxGauge g U) ∧
      |boxAction β U P - β / 4 * ∑ q ∈ P, ‖boxLin (boxGauge g U) q‖ ^ 2| ≤
        β * P.card * (2 * ((m + 1) * n * ε) *
            (6 * ((m + 1) * n * ε) ^ 2 + 4 * ((m + 1) * n * ε) ^ 3 + ((m + 1) * n * ε) ^ 4) +
          (6 * ((m + 1) * n * ε) ^ 2 + 4 * ((m + 1) * n * ε) ^ 3 + ((m + 1) * n * ε) ^ 4) ^ 2 /
            4) := by
  obtain ⟨g, hg, hlinks⟩ := gauge_fixed_link_dev_le U hε0 hε
  refine ⟨g, hg, ?_⟩
  rw [← boxAction_gauge β g U P]
  have heq : boxAction β (boxGauge g U) P - β / 4 * ∑ q ∈ P, ‖boxLin (boxGauge g U) q‖ ^ 2 =
      β * ∑ q ∈ P, (boxPlaqTerm (boxGauge g U) q - ‖boxLin (boxGauge g U) q‖ ^ 2 / 4) := by
    rw [boxAction, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [heq, abs_mul, abs_of_nonneg hβ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  calc |∑ q ∈ P, (boxPlaqTerm (boxGauge g U) q - ‖boxLin (boxGauge g U) q‖ ^ 2 / 4)|
      ≤ ∑ q ∈ P, |boxPlaqTerm (boxGauge g U) q - ‖boxLin (boxGauge g U) q‖ ^ 2 / 4| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ P, (2 * ((m + 1) * n * ε) *
            (6 * ((m + 1) * n * ε) ^ 2 + 4 * ((m + 1) * n * ε) ^ 3 + ((m + 1) * n * ε) ^ 4) +
          (6 * ((m + 1) * n * ε) ^ 2 + 4 * ((m + 1) * n * ε) ^ 3 + ((m + 1) * n * ε) ^ 4) ^ 2 /
            4) := Finset.sum_le_sum fun q hq => by
        obtain ⟨hlt, hw, hμ, hν⟩ := hP q hq
        exact abs_boxPlaq_quad_le (boxGauge g U) q (hlinks _ _ ⟨hw, hμ⟩)
          (hlinks _ _ (isLink_shift hw hμ hν (ne_of_gt hlt)))
          (hlinks _ _ (isLink_shift hw hν hμ (ne_of_lt hlt))) (hlinks _ _ ⟨hw, hν⟩)
    _ = P.card * (2 * ((m + 1) * n * ε) *
            (6 * ((m + 1) * n * ε) ^ 2 + 4 * ((m + 1) * n * ε) ^ 3 + ((m + 1) * n * ε) ^ 4) +
          (6 * ((m + 1) * n * ε) ^ 2 + 4 * ((m + 1) * n * ε) ^ 3 + ((m + 1) * n * ε) ^ 4) ^ 2 /
            4) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end YangMillsMassGap.G6
