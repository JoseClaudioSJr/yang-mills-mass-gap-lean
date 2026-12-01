import YangMillsMassGap.G6_WeakField

/-!
# G6.1b: linearization of the SU(2) plaquette, with explicit remainders

Norm: the Frobenius norm `‖M‖_F = (Σ_{ij} |M_ij|²)^{1/2}` on 2×2 complex matrices (Mathlib's
`Matrix.frobeniusSeminormedAddCommGroup`, used here as a local instance), which is
submultiplicative (`Matrix.frobenius_norm_mul`) and invariant under `M ↦ Mᴴ`.

**What is exact, what is an estimate, what is a hypothesis.**

* *Exact identity* (`prod4_sub_one`, `holonomy_sub_one`): for any four 2×2 matrices,
  `X₁X₂X₃X₄ − 1 = Σ (X_i − 1) + R`, where `R = rem4(X₁−1, …, X₄−1)` is the explicit sum of the
  eleven products of two, three and four deviations. For a plaquette, `X = U₁, U₂, U₃⁻¹, U₄⁻¹`
  (with `U⁻¹ = U*` in SU(2)) and `L_p = Σ (X_i − 1)` (`plaqLin`) is the linear ("curl") part.
* *Estimates* (no hypothesis beyond the stated norm bounds):
  - `norm_star_sub_one`: `‖U* − 1‖_F = ‖U − 1‖_F`;
  - `norm_rem4_le`: if the four deviations have norm `≤ s`, then
    `‖R‖_F ≤ r(s) := 6s² + 4s³ + s⁴ = (1+s)⁴ − 1 − 4s`;
  - `abs_sq_norm_add_sub_le`: `|‖L+R‖² − ‖L‖²| ≤ 2‖L‖‖R‖ + ‖R‖²` (any normed group);
  - `abs_plaq_quad_le`: if every link of the plaquette has `‖U_ℓ − 1‖_F ≤ s`, then
    `|(1 − ½ Re tr U_p) − ¼‖L_p‖²_F| ≤ 2 s r(s) + r(s)²/4` — the error starts at order `s³`;
  - `abs_wilsonAction_sub_quad_le`: if **every** link has `‖U_ℓ − 1‖_F ≤ s`, then
    `|S_β(U) − (β/4) Σ_p ‖L_p‖²_F| ≤ β |P| (2 s r(s) + r(s)²/4)`, `|P|` = number of plaquettes.
* *Hypothesis, not proved here*: that the links are close to `1`. This is **not** a consequence of
  the Wilson measure: it depends on the gauge (any link can be moved anywhere by a gauge
  transformation without changing the action) and, even after gauge fixing, would only hold with
  high probability at weak coupling. The axial gauge available in the project
  (`AxialGaugeInjective.lean`) is abelian; no non-abelian gauge fixing is used or claimed here.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped Matrix

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-- 2×2 complex matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-! ## The exact identity -/

/-- The nonlinear remainder: the eleven products of two, three and four deviations. -/
def rem4 (a b c d : M2) : M2 :=
  a * b + a * c + a * d + b * c + b * d + c * d +
    a * b * c + a * b * d + a * c * d + b * c * d + a * b * c * d

/-- **Exact expansion** `X₁X₂X₃X₄ − 1 = Σ (X_i − 1) + rem4(X₁−1, …, X₄−1)`. -/
theorem prod4_sub_one (X₁ X₂ X₃ X₄ : M2) :
    X₁ * X₂ * X₃ * X₄ - 1 = (X₁ - 1) + (X₂ - 1) + (X₃ - 1) + (X₄ - 1) +
      rem4 (X₁ - 1) (X₂ - 1) (X₃ - 1) (X₄ - 1) := by
  unfold rem4
  noncomm_ring

/-! ## The Frobenius norm -/

/-- `fro2 M = ‖M‖²_F`. -/
theorem fro2_eq_norm_sq (M : M2) : fro2 M = ‖M‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (norm_nonneg _) _)]
  unfold fro2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two, Complex.normSq_eq_norm_sq]

/-- `‖V* − 1‖_F = ‖V − 1‖_F`. -/
theorem norm_star_sub_one (V : M2) : ‖star V - 1‖ = ‖V - 1‖ := by
  have h : star V - 1 = (V - 1)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.star_eq_conjTranspose]
  rw [h]
  exact Matrix.frobenius_norm_conjTranspose (V - 1)

/-! ## The remainder bound -/

theorem norm_mul2_le {x y : M2} {s : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) : ‖x * y‖ ≤ s ^ 2 := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hx
  calc ‖x * y‖ ≤ ‖x‖ * ‖y‖ := Matrix.frobenius_norm_mul x y
    _ ≤ s * s := mul_le_mul hx hy (norm_nonneg _) hs
    _ = s ^ 2 := by ring

theorem norm_mul3_le {x y z : M2} {s : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) (hz : ‖z‖ ≤ s) :
    ‖x * y * z‖ ≤ s ^ 3 := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hx
  calc ‖x * y * z‖ ≤ ‖x * y‖ * ‖z‖ := Matrix.frobenius_norm_mul (x * y) z
    _ ≤ s ^ 2 * s := mul_le_mul (norm_mul2_le hx hy) hz (norm_nonneg _) (pow_nonneg hs 2)
    _ = s ^ 3 := by ring

theorem norm_mul4_le {x y z u : M2} {s : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) (hz : ‖z‖ ≤ s)
    (hu : ‖u‖ ≤ s) : ‖x * y * z * u‖ ≤ s ^ 4 := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hx
  calc ‖x * y * z * u‖ ≤ ‖x * y * z‖ * ‖u‖ := Matrix.frobenius_norm_mul (x * y * z) u
    _ ≤ s ^ 3 * s := mul_le_mul (norm_mul3_le hx hy hz) hu (norm_nonneg _) (pow_nonneg hs 3)
    _ = s ^ 4 := by ring

/-- **Remainder bound**: deviations of norm `≤ s` give `‖rem4‖_F ≤ 6s² + 4s³ + s⁴`. -/
theorem norm_rem4_le {a b c d : M2} {s : ℝ} (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hc : ‖c‖ ≤ s)
    (hd : ‖d‖ ≤ s) : ‖rem4 a b c d‖ ≤ 6 * s ^ 2 + 4 * s ^ 3 + s ^ 4 := by
  have h1 := norm_mul2_le ha hb
  have h2 := norm_mul2_le ha hc
  have h3 := norm_mul2_le ha hd
  have h4 := norm_mul2_le hb hc
  have h5 := norm_mul2_le hb hd
  have h6 := norm_mul2_le hc hd
  have h7 := norm_mul3_le ha hb hc
  have h8 := norm_mul3_le ha hb hd
  have h9 := norm_mul3_le ha hc hd
  have h10 := norm_mul3_le hb hc hd
  have h11 := norm_mul4_le ha hb hc hd
  have htri : ‖rem4 a b c d‖ ≤ ‖a * b‖ + ‖a * c‖ + ‖a * d‖ + ‖b * c‖ + ‖b * d‖ + ‖c * d‖ +
      ‖a * b * c‖ + ‖a * b * d‖ + ‖a * c * d‖ + ‖b * c * d‖ + ‖a * b * c * d‖ := by
    unfold rem4
    iterate 10 refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact le_rfl
  linarith

/-- `(1 + s)⁴ − 1 − 4s = 6s² + 4s³ + s⁴`. -/
theorem rem_poly_eq (s : ℝ) : (1 + s) ^ 4 - 1 - 4 * s = 6 * s ^ 2 + 4 * s ^ 3 + s ^ 4 := by
  ring

/-! ## The quadratic approximation of one plaquette -/

/-- `|‖L + R‖² − ‖L‖²| ≤ 2‖L‖‖R‖ + ‖R‖²`. -/
theorem abs_sq_norm_add_sub_le (L R : M2) :
    |‖L + R‖ ^ 2 - ‖L‖ ^ 2| ≤ 2 * ‖L‖ * ‖R‖ + ‖R‖ ^ 2 := by
  have h1 := norm_add_le L R
  have h2 : ‖L‖ ≤ ‖L + R‖ + ‖R‖ := by
    have := norm_sub_le (L + R) R
    rwa [add_sub_cancel_right] at this
  have hL := norm_nonneg L
  have hR := norm_nonneg R
  have hLR := norm_nonneg (L + R)
  have h3 := mul_le_mul_of_nonneg_left h2 (add_nonneg hL hLR)
  have h4 := mul_le_mul_of_nonneg_right h1 hR
  rw [abs_le]
  constructor <;> nlinarith

variable {Site : Type*} [Lattice4D Site]

/-- **Linear ("curl") part of the plaquette**:
`L_p = (U₁ − 1) + (U₂ − 1) + (U₃* − 1) + (U₄* − 1)`. -/
def plaqLin (U : GaugeConfig Site) (p : Plaquette Site) : M2 :=
  ((U ⟨p.site, p.dir1⟩ : SU2) - 1 : M2) +
    ((U ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ : SU2) - 1 : M2) +
    (star (U ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ : SU2 ).1 - 1) +
    (star (U ⟨p.site, p.dir2⟩ : SU2).1 - 1)

/-- The nonlinear remainder of the plaquette. -/
def plaqRem (U : GaugeConfig Site) (p : Plaquette Site) : M2 :=
  rem4 (((U ⟨p.site, p.dir1⟩ : SU2) : M2) - 1)
    (((U ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ : SU2) : M2) - 1)
    (star (U ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ : SU2).1 - 1)
    (star (U ⟨p.site, p.dir2⟩ : SU2).1 - 1)

/-- **Exact identity for the plaquette**: `U_p − 1 = L_p + R_p`. -/
theorem holonomy_sub_one (U : GaugeConfig Site) (p : Plaquette Site) :
    ((plaquetteHolonomy U p : SU2) : M2) - 1 = plaqLin U p + plaqRem U p := by
  have hcoe : ((plaquetteHolonomy U p : SU2) : M2) =
      ((U ⟨p.site, p.dir1⟩ : SU2) : M2) *
        ((U ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ : SU2) : M2) *
        star (U ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ : SU2).1 *
        star (U ⟨p.site, p.dir2⟩ : SU2).1 := rfl
  rw [hcoe, prod4_sub_one]
  rfl

/-- **Quadratic approximation of one plaquette**: if every link of the plaquette has
`‖U_ℓ − 1‖_F ≤ s`, then `|(1 − ½ Re tr U_p) − ¼‖L_p‖²_F| ≤ 2 s r(s) + r(s)²/4`,
`r(s) = 6s² + 4s³ + s⁴`. -/
theorem abs_plaq_quad_le (U : GaugeConfig Site) (p : Plaquette Site) {s : ℝ}
    (hs : ∀ ℓ, ‖((U ℓ : SU2) : M2) - 1‖ ≤ s) :
    |plaqTerm U p - ‖plaqLin U p‖ ^ 2 / 4| ≤
      2 * s * (6 * s ^ 2 + 4 * s ^ 3 + s ^ 4) + (6 * s ^ 2 + 4 * s ^ 3 + s ^ 4) ^ 2 / 4 := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs ⟨p.site, p.dir1⟩)
  have h1 := hs ⟨p.site, p.dir1⟩
  have h2 := hs ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩
  have h3 : ‖star (U ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ : SU2).1 - 1‖ ≤ s := by
    rw [norm_star_sub_one]
    exact hs _
  have h4 : ‖star (U ⟨p.site, p.dir2⟩ : SU2).1 - 1‖ ≤ s := by
    rw [norm_star_sub_one]
    exact hs _
  have hR : ‖plaqRem U p‖ ≤ 6 * s ^ 2 + 4 * s ^ 3 + s ^ 4 := norm_rem4_le h1 h2 h3 h4
  have hL : ‖plaqLin U p‖ ≤ 4 * s := by
    unfold plaqLin
    have := norm_add_le (((U ⟨p.site, p.dir1⟩ : SU2) - 1 : M2) +
      ((U ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ : SU2) - 1 : M2) +
      (star (U ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ : SU2).1 - 1))
      (star (U ⟨p.site, p.dir2⟩ : SU2).1 - 1)
    have := norm_add_le (((U ⟨p.site, p.dir1⟩ : SU2) - 1 : M2) +
      ((U ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ : SU2) - 1 : M2))
      (star (U ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ : SU2).1 - 1)
    have := norm_add_le ((U ⟨p.site, p.dir1⟩ : SU2) - 1 : M2)
      ((U ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ : SU2) - 1 : M2)
    linarith
  have hsq := abs_sq_norm_add_sub_le (plaqLin U p) (plaqRem U p)
  rw [← holonomy_sub_one] at hsq
  have hpl : plaqTerm U p = ‖((plaquetteHolonomy U p : SU2) : M2) - 1‖ ^ 2 / 4 := by
    rw [plaqTerm_eq_fro2, fro2_eq_norm_sq]
  have hLn := norm_nonneg (plaqLin U p)
  have hRn := norm_nonneg (plaqRem U p)
  have hb : 2 * ‖plaqLin U p‖ * ‖plaqRem U p‖ + ‖plaqRem U p‖ ^ 2 ≤
      2 * (4 * s) * (6 * s ^ 2 + 4 * s ^ 3 + s ^ 4) + (6 * s ^ 2 + 4 * s ^ 3 + s ^ 4) ^ 2 := by
    have hr0 : 0 ≤ 6 * s ^ 2 + 4 * s ^ 3 + s ^ 4 := by
      have := pow_nonneg hs0 2
      have := pow_nonneg hs0 3
      have := pow_nonneg hs0 4
      linarith
    have := mul_le_mul hL hR hRn (by linarith)
    have := pow_le_pow_left₀ hRn hR 2
    nlinarith
  rw [hpl, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num)]
  nlinarith

/-- **Quadratic approximation of the Wilson action**: if every link has `‖U_ℓ − 1‖_F ≤ s`, then
`|S_β(U) − (β/4) Σ_p ‖L_p‖²_F| ≤ β |P| (2 s r(s) + r(s)²/4)`. -/
theorem abs_wilsonAction_sub_quad_le [Fintype Site] {β : ℝ} (hβ : 0 ≤ β)
    (U : GaugeConfig Site) {s : ℝ} (hs : ∀ ℓ, ‖((U ℓ : SU2) : M2) - 1‖ ≤ s) :
    |wilsonAction β U - β / 4 * ∑ p : Plaquette Site, ‖plaqLin U p‖ ^ 2| ≤
      β * Fintype.card (Plaquette Site) *
        (2 * s * (6 * s ^ 2 + 4 * s ^ 3 + s ^ 4) + (6 * s ^ 2 + 4 * s ^ 3 + s ^ 4) ^ 2 / 4) := by
  have heq : wilsonAction β U - β / 4 * ∑ p : Plaquette Site, ‖plaqLin U p‖ ^ 2 =
      β * ∑ p : Plaquette Site, (plaqTerm U p - ‖plaqLin U p‖ ^ 2 / 4) := by
    rw [wilsonAction, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [heq, abs_mul, abs_of_nonneg hβ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  calc |∑ p : Plaquette Site, (plaqTerm U p - ‖plaqLin U p‖ ^ 2 / 4)|
      ≤ ∑ p : Plaquette Site, |plaqTerm U p - ‖plaqLin U p‖ ^ 2 / 4| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Plaquette Site,
          (2 * s * (6 * s ^ 2 + 4 * s ^ 3 + s ^ 4) + (6 * s ^ 2 + 4 * s ^ 3 + s ^ 4) ^ 2 / 4) :=
        Finset.sum_le_sum fun p _ => abs_plaq_quad_le U p hs
    _ = Fintype.card (Plaquette Site) *
          (2 * s * (6 * s ^ 2 + 4 * s ^ 3 + s ^ 4) + (6 * s ^ 2 + 4 * s ^ 3 + s ^ 4) ^ 2 / 4) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end YangMillsMassGap.G6
