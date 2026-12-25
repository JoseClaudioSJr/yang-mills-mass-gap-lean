import DobGeom

/-!
# NA-03: a lower bound for the non-abelianity of two plaquettes, SU(2) Wilson theory

On the torus `RTorus T S` (all sides `≥ 3`), at a site `x`, let `U_p`, `U_q` be the holonomies of the
plaquettes `p = (x; 0,1)` and `q = (x; 2,3)`, and `Q = 1 − ½ Re tr(U_p U_q U_p⁻¹ U_q⁻¹)`. Then

  `E_{β,Λ}[Q] ≥ 3 / (3β + 2)²`  for every `β ≥ 0`   (`na03`).

**Unconditional**: no hypothesis other than `β ≥ 0` and the sides. All ingredients are separate
theorems, none is a structure field or an assumption:

* geometry: `plaqTerm_slant` (the trace of a plaquette is linear in each of its links, because its
  four links are distinct), `Dob.Geom.card_plaq_mem_le` (at most 6 plaquettes contain a link);
* exact one-link law: `one_link_law` (density `exp(p·s)/∫exp(p·s)` on `S³`, with `|p| ≤ 6β`);
* the inequality that replaces the Bessel-function one: `one_link_lower`,
  `∫ (w·s)² e^{p·s} ≥ |w|²/(κ+4) ∫ e^{p·s}` when `p·s ≤ κ`. For `w ⊥ p` the ratio of the two sides
  is `I₂(κ)/(κ I₁(κ)) ≥ 1/(κ+4)`. Mathlib (rev `81a5d25`) has no modified Bessel functions `I_ν`;
  here the inequality is proved directly from the invariance of Haar measure, so none is needed;
* conditional independence: `kernel_indep` and `no_common_plaquette`. The proof of `na03` does not
  use them: it resamples the links `(x,0)` and `(x,2)` one after the other.

Scope: one finite lattice and one coupling. Nothing about the seed or about a mass gap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Function
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace LocalLemmas.NA03

open Dob Dob.Wilson Dob.Geom

/-- The gauge group SU(2). -/
abbrev SU2 : Type := UGroup.su2.carrier

/-! ## 1. Coordinates: SU(2) as the unit sphere of `ℝ⁴` -/

def c0 (g : SU2) : ℝ := (g.1 0 0).re
def c1 (g : SU2) : ℝ := (g.1 0 0).im
def c2 (g : SU2) : ℝ := (g.1 0 1).re
def c3 (g : SU2) : ℝ := (g.1 0 1).im

theorem entries (g : SU2) : g.1 1 0 = -star (g.1 0 1) ∧ g.1 1 1 = star (g.1 0 0) := by
  have h := Matrix.mem_specialUnitaryGroup_iff.1
    (show g.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ from g.2)
  have h1 : star g.1 * g.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 h.1
  have h2 : star g.1 = g.1.adjugate := by
    calc star g.1 = star g.1 * (g.1 * g.1.adjugate) := by
          rw [Matrix.mul_adjugate, h.2, one_smul, mul_one]
      _ = g.1.adjugate := by rw [← mul_assoc, h1, one_mul]
  rw [Matrix.adjugate_fin_two] at h2
  have a : star (g.1 0 1) = -(g.1 1 0) := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using
      congrFun (congrFun h2 1) 0
  have b : star (g.1 0 0) = g.1 1 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using
      congrFun (congrFun h2 0) 0
  exact ⟨by rw [a, neg_neg], b.symm⟩

theorem norm_c (g : SU2) : c0 g ^ 2 + c1 g ^ 2 + c2 g ^ 2 + c3 g ^ 2 = 1 := by
  have h := (Matrix.mem_specialUnitaryGroup_iff.1
    (show g.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ from g.2)).2
  rw [Matrix.det_fin_two, (entries g).1, (entries g).2] at h
  have h' := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.one_re] at h'
  unfold c0 c1 c2 c3
  linarith

theorem mul00 (g h : SU2) : (g * h).1 0 0 = g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0 := by
  show (g.1 * h.1) 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem mul01 (g h : SU2) : (g * h).1 0 1 = g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1 := by
  show (g.1 * h.1) 0 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem c0_mul (g h : SU2) :
    c0 (g * h) = c0 g * c0 h - c1 g * c1 h - c2 g * c2 h - c3 g * c3 h := by
  unfold c0 c1 c2 c3
  rw [mul00, (entries h).1]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

theorem c1_mul (g h : SU2) :
    c1 (g * h) = c0 g * c1 h + c1 g * c0 h - c3 g * c2 h + c2 g * c3 h := by
  unfold c0 c1 c2 c3
  rw [mul00, (entries h).1]
  simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

theorem c2_mul (g h : SU2) :
    c2 (g * h) = c0 g * c2 h - c1 g * c3 h + c2 g * c0 h + c3 g * c1 h := by
  unfold c0 c1 c2 c3
  rw [mul01, (entries h).2]
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem c3_mul (g h : SU2) :
    c3 (g * h) = c0 g * c3 h + c1 g * c2 h + c3 g * c0 h - c2 g * c1 h := by
  unfold c0 c1 c2 c3
  rw [mul01, (entries h).2]
  simp only [Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem inv00 (g : SU2) : (g⁻¹).1 0 0 = star (g.1 0 0) := rfl

theorem inv01 (g : SU2) : (g⁻¹).1 0 1 = -(g.1 0 1) := by
  show star (g.1 1 0) = _
  rw [(entries g).1, star_neg, star_star]

theorem c0_inv (g : SU2) : c0 g⁻¹ = c0 g := by
  unfold c0; rw [inv00]; simp
theorem c1_inv (g : SU2) : c1 g⁻¹ = -c1 g := by
  unfold c1; rw [inv00]; simp
theorem c2_inv (g : SU2) : c2 g⁻¹ = -c2 g := by
  unfold c2; rw [inv01]; simp
theorem c3_inv (g : SU2) : c3 g⁻¹ = -c3 g := by
  unfold c3; rw [inv01]; simp

theorem c0_comm (g h : SU2) : c0 (g * h) = c0 (h * g) := by
  rw [c0_mul, c0_mul]; ring

/-- The point `(a, b, c, d)` of the unit sphere as an element of SU(2). -/
def mk (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) : SU2 :=
  ⟨!![⟨a, b⟩, ⟨c, d⟩; ⟨-c, d⟩, ⟨a, -b⟩], by
    show _ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply] <;> linarith
    · rw [Matrix.det_fin_two]
      apply Complex.ext <;> simp <;> linarith⟩

section mk
variable {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
theorem c0_mk : c0 (mk a b c d h) = a := rfl
theorem c1_mk : c1 (mk a b c d h) = b := rfl
theorem c2_mk : c2 (mk a b c d h) = c := rfl
theorem c3_mk : c3 (mk a b c d h) = d := rfl
end mk

theorem cont0 : Continuous c0 := Complex.continuous_re.comp (continuous_coe_SU2.matrix_elem 0 0)
theorem cont1 : Continuous c1 := Complex.continuous_im.comp (continuous_coe_SU2.matrix_elem 0 0)
theorem cont2 : Continuous c2 := Complex.continuous_re.comp (continuous_coe_SU2.matrix_elem 0 1)
theorem cont3 : Continuous c3 := Complex.continuous_im.comp (continuous_coe_SU2.matrix_elem 0 1)

/-- The linear form `w · s`. -/
def dot (w : Fin 4 → ℝ) (s : SU2) : ℝ := w 0 * c0 s + w 1 * c1 s + w 2 * c2 s + w 3 * c3 s

/-- Euclidean product and squared norm on `ℝ⁴`. -/
def ip (w p : Fin 4 → ℝ) : ℝ := w 0 * p 0 + w 1 * p 1 + w 2 * p 2 + w 3 * p 3
def sq (w : Fin 4 → ℝ) : ℝ := w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2

theorem sq_nonneg' (w : Fin 4 → ℝ) : 0 ≤ sq w := by unfold sq; positivity

theorem cont_dot (w : Fin 4 → ℝ) : Continuous (dot w) :=
  (((continuous_const.mul cont0).add (continuous_const.mul cont1)).add
    (continuous_const.mul cont2)).add (continuous_const.mul cont3)

/-- Normalised Haar measure on SU(2). -/
abbrev haar : Measure SU2 := haarG UGroup.su2

theorem integ {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC x (Set.mem_univ x))

/-! ## 2. The one-link inequality -/

section Stein

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [OpensMeasurableSpace S]

/-- Integral of a derivative along a one-parameter rotation that preserves the measure. -/
theorem stein (μ : Measure S) [IsProbabilityMeasure μ] {a b c d : S → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) (K : ℝ)
    (hI : ∀ t : ℝ, ∫ s, (Real.cos t * a s + Real.sin t * b s) *
      (Real.cos t * b s - Real.sin t * a s) *
        Real.exp (Real.cos t * c s + Real.sin t * d s) ∂μ = K) :
    ∫ s, (b s ^ 2 - a s ^ 2 + a s * b s * d s) * Real.exp (c s) ∂μ = 0 := by
  have hder : ∀ (s : S) (t : ℝ), HasDerivAt
      (fun t => (Real.cos t * a s + Real.sin t * b s) * (Real.cos t * b s - Real.sin t * a s) *
        Real.exp (Real.cos t * c s + Real.sin t * d s))
      (((Real.cos t * b s - Real.sin t * a s) ^ 2 - (Real.cos t * a s + Real.sin t * b s) ^ 2
        + (Real.cos t * a s + Real.sin t * b s) * (Real.cos t * b s - Real.sin t * a s) *
          (Real.cos t * d s - Real.sin t * c s)) *
        Real.exp (Real.cos t * c s + Real.sin t * d s)) t := by
    intro s t
    have lin : ∀ u v : ℝ, HasDerivAt (fun t => Real.cos t * u + Real.sin t * v)
        (Real.cos t * v - Real.sin t * u) t := fun u v =>
      (((Real.hasDerivAt_cos t).mul_const u).add ((Real.hasDerivAt_sin t).mul_const v)).congr_deriv
        (by ring)
    have hB : HasDerivAt (fun t => Real.cos t * b s - Real.sin t * a s)
        (-(Real.cos t * a s + Real.sin t * b s)) t :=
      (((Real.hasDerivAt_cos t).mul_const (b s)).sub
        ((Real.hasDerivAt_sin t).mul_const (a s))).congr_deriv (by ring)
    refine (((lin (a s) (b s)).mul hB).mul (lin (c s) (d s)).exp).congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  have hF' : Continuous (fun q : ℝ × S =>
      ((Real.cos q.1 * b q.2 - Real.sin q.1 * a q.2) ^ 2
        - (Real.cos q.1 * a q.2 + Real.sin q.1 * b q.2) ^ 2
        + (Real.cos q.1 * a q.2 + Real.sin q.1 * b q.2) *
          (Real.cos q.1 * b q.2 - Real.sin q.1 * a q.2) *
          (Real.cos q.1 * d q.2 - Real.sin q.1 * c q.2)) *
        Real.exp (Real.cos q.1 * c q.2 + Real.sin q.1 * d q.2)) := by fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := S))).exists_bound_of_continuousOn hF'.continuousOn
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (s := Set.Icc (-1 : ℝ) 1) (bound := fun _ => C)
    (F := fun t s => (Real.cos t * a s + Real.sin t * b s) *
      (Real.cos t * b s - Real.sin t * a s) *
        Real.exp (Real.cos t * c s + Real.sin t * d s))
    (F' := fun t s =>
      ((Real.cos t * b s - Real.sin t * a s) ^ 2 - (Real.cos t * a s + Real.sin t * b s) ^ 2
        + (Real.cos t * a s + Real.sin t * b s) * (Real.cos t * b s - Real.sin t * a s) *
          (Real.cos t * d s - Real.sin t * c s)) *
        Real.exp (Real.cos t * c s + Real.sin t * d s))
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun t => Continuous.aestronglyMeasurable (by fun_prop))
    (integ (by fun_prop))
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun s t ht => hC (t, s) ⟨ht, Set.mem_univ s⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun s t _ => hder s t)
  have h2 := key.2
  simp only [hI] at h2
  have h3 := h2.unique (hasDerivAt_const (0 : ℝ) K)
  simpa only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, sub_zero] using h3

end Stein

/-- Integration by parts along the left rotation generated by the imaginary unit `(n₁,n₂,n₃)`. -/
theorem ibp (w p : Fin 4 → ℝ) (n1 n2 n3 : ℝ) (hn : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1)
    (hE : (0 : ℝ) ^ 2 + n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) :
    ∫ s, (dot w (mk 0 n1 n2 n3 hE * s) ^ 2 - dot w s ^ 2
      + dot w s * dot w (mk 0 n1 n2 n3 hE * s) * dot p (mk 0 n1 n2 n3 hE * s))
        * Real.exp (dot p s) ∂haar = 0 := by
  have hE' : Continuous fun s : SU2 => mk 0 n1 n2 n3 hE * s := continuous_const.mul continuous_id
  refine stein haar (cont_dot w) ((cont_dot w).comp hE') (cont_dot p) ((cont_dot p).comp hE')
    (∫ s, dot w s * dot w (mk 0 n1 n2 n3 hE * s) * Real.exp (dot p s) ∂haar) fun t => ?_
  have hr : Real.cos t ^ 2 + (Real.sin t * n1) ^ 2 + (Real.sin t * n2) ^ 2
      + (Real.sin t * n3) ^ 2 = 1 := by
    linear_combination Real.sin t ^ 2 * hn + Real.sin_sq_add_cos_sq t
  rw [← integral_mul_left_eq_self (fun s : SU2 => dot w s * dot w (mk 0 n1 n2 n3 hE * s)
    * Real.exp (dot p s)) (mk (Real.cos t) (Real.sin t * n1) (Real.sin t * n2)
      (Real.sin t * n3) hr)]
  congr 1
  funext s
  have e1 : ∀ q : Fin 4 → ℝ, dot q (mk (Real.cos t) (Real.sin t * n1) (Real.sin t * n2)
      (Real.sin t * n3) hr * s)
      = Real.cos t * dot q s + Real.sin t * dot q (mk 0 n1 n2 n3 hE * s) := by
    intro q
    simp only [dot, c0_mul, c1_mul, c2_mul, c3_mul, c0_mk, c1_mk, c2_mk, c3_mk]
    ring
  have e2 : dot w (mk 0 n1 n2 n3 hE * (mk (Real.cos t) (Real.sin t * n1) (Real.sin t * n2)
      (Real.sin t * n3) hr * s))
      = Real.cos t * dot w (mk 0 n1 n2 n3 hE * s) - Real.sin t * dot w s := by
    simp only [dot, c0_mul, c1_mul, c2_mul, c3_mul, c0_mk, c1_mk, c2_mk, c3_mk]
    linear_combination (-(Real.sin t) * (w 0 * c0 s + w 1 * c1 s + w 2 * c2 s + w 3 * c3 s)) * hn
  simp only [e1, e2]

/-- Sum of the three integrations by parts. -/
theorem ibp_sum (w p : Fin 4 → ℝ) :
    ∫ s, (sq w - 4 * dot w s ^ 2 + dot w s * ip w p - dot w s ^ 2 * dot p s)
      * Real.exp (dot p s) ∂haar = 0 := by
  have h1 := ibp w p 1 0 0 (by norm_num) (by norm_num)
  have h2 := ibp w p 0 1 0 (by norm_num) (by norm_num)
  have h3 := ibp w p 0 0 1 (by norm_num) (by norm_num)
  have ct : ∀ E : SU2, Continuous fun s : SU2 => (dot w (E * s) ^ 2 - dot w s ^ 2
      + dot w s * dot w (E * s) * dot p (E * s)) * Real.exp (dot p s) := by
    intro E
    have hE : Continuous fun s : SU2 => E * s := continuous_const.mul continuous_id
    have a1 := (cont_dot w).comp hE
    have a2 := (cont_dot p).comp hE
    have a3 := cont_dot w
    have a4 := cont_dot p
    exact ((((a1.pow 2).sub (a3.pow 2)).add ((a3.mul a1).mul a2))).mul a4.rexp
  have i12 : ∀ E E' : SU2, Integrable (fun s : SU2 =>
      (dot w (E * s) ^ 2 - dot w s ^ 2 + dot w s * dot w (E * s) * dot p (E * s))
        * Real.exp (dot p s)
      + (dot w (E' * s) ^ 2 - dot w s ^ 2 + dot w s * dot w (E' * s) * dot p (E' * s))
        * Real.exp (dot p s)) haar := fun E E' => (integ (ct E)).add (integ (ct E'))
  have hs := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3
  beta_reduce at hs
  rw [← integral_add (integ (ct _)) (integ (ct _)),
    ← integral_add (i12 _ _) (integ (ct _))] at hs
  rw [add_zero, add_zero] at hs
  rw [← hs]
  congr 1
  funext s
  have hN := norm_c s
  simp only [dot, ip, sq, c0_mul, c1_mul, c2_mul, c3_mul, c0_mk, c1_mk, c2_mk, c3_mk,
    Pi.add_apply]
  rw [← add_mul, ← add_mul]
  congr 1
  linear_combination (-(w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2)
    - (w 0 * c0 s + w 1 * c1 s + w 2 * c2 s + w 3 * c3 s)
      * (w 0 * p 0 + w 1 * p 1 + w 2 * p 2 + w 3 * p 3)) * hN

/-- Reflection symmetry: `E[(n·s)] (n·p) ≥ 0` for a unit vector `n`. -/
theorem refl_nonneg (n p : Fin 4 → ℝ) (hn : sq n = 1) :
    0 ≤ ∫ s, dot n s * ip n p * Real.exp (dot p s) ∂haar := by
  have hm : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2 = 1 := hn
  have hm' : (-n 0) ^ 2 + (-n 1) ^ 2 + (-n 2) ^ 2 + (-n 3) ^ 2 = 1 := by
    linear_combination hm
  set m : SU2 := mk (n 0) (n 1) (n 2) (n 3) hm with hmdef
  set m' : SU2 := mk (-n 0) (-n 1) (-n 2) (-n 3) hm' with hmdef'
  have inv : ∀ φ : SU2 → ℝ, ∫ s, φ (m' * s⁻¹ * m) ∂haar = ∫ s, φ s ∂haar := by
    intro φ
    rw [integral_inv_eq_self (fun s : SU2 => φ (m' * s * m)) haar,
      integral_mul_left_eq_self (fun s : SU2 => φ (s * m)) m',
      integral_mul_right_eq_self φ m]
  have e : ∀ (q : Fin 4 → ℝ) (s : SU2),
      dot q (m' * s⁻¹ * m) = dot q s - 2 * dot n s * ip n q := by
    intro q s
    simp only [hmdef, hmdef', dot, ip, c0_mul, c1_mul, c2_mul, c3_mul, c0_mk, c1_mk, c2_mk,
      c3_mk, c0_inv, c1_inv, c2_inv, c3_inv]
    linear_combination (q 0 * c0 s + q 1 * c1 s + q 2 * c2 s + q 3 * c3 s) * hm
  have hnn : ip n n = 1 := by unfold ip; linear_combination hm
  have h1 := inv fun s => dot n s * ip n p * Real.exp (dot p s)
  simp only [e, hnn] at h1
  have cn := cont_dot n
  have cp := cont_dot p
  have i1 : Integrable (fun s => dot n s * ip n p * Real.exp (dot p s)) haar :=
    integ (by fun_prop)
  have i2 : Integrable (fun s => (dot n s - 2 * dot n s * 1) * ip n p
      * Real.exp (dot p s - 2 * dot n s * ip n p)) haar := integ (by fun_prop)
  have h2 : 0 ≤ ∫ s, (dot n s * ip n p * Real.exp (dot p s) + (dot n s - 2 * dot n s * 1) * ip n p
      * Real.exp (dot p s - 2 * dot n s * ip n p)) ∂haar := by
    refine integral_nonneg fun s => ?_
    have r : dot n s * ip n p * Real.exp (dot p s) + (dot n s - 2 * dot n s * 1) * ip n p
        * Real.exp (dot p s - 2 * dot n s * ip n p)
        = (dot n s * ip n p) * (Real.exp (dot p s)
          - Real.exp (dot p s - 2 * dot n s * ip n p)) := by ring
    show 0 ≤ _
    rw [r]
    rcases le_total 0 (dot n s * ip n p) with h | h
    · exact mul_nonneg h (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 (Real.exp_le_exp.2 (by linarith)))
  rw [integral_add i1 i2, h1] at h2
  linarith

/-- The same for any vector `w`. -/
theorem corr_nonneg (w p : Fin 4 → ℝ) :
    0 ≤ ∫ s, dot w s * ip w p * Real.exp (dot p s) ∂haar := by
  rcases (sq_nonneg' w).eq_or_lt with h | h
  · have hw : ∀ s, dot w s = 0 := by
      have h' : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 0 := h.symm
      have w0 : w 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]) (sq_nonneg _))
      have w1 : w 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 2), sq_nonneg (w 3)]) (sq_nonneg _))
      have w2 : w 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 3)]) (sq_nonneg _))
      have w3 : w 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]) (sq_nonneg _))
      intro s; simp [dot, w0, w1, w2, w3]
    simp [hw]
  · set r := Real.sqrt (sq w) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 h
    have hr2 : r ^ 2 = sq w := Real.sq_sqrt h.le
    have hu : sq (fun i => w i / r) = 1 := by
      have : sq (fun i => w i / r) = sq w / r ^ 2 := by unfold sq; field_simp
      rw [this, hr2, div_self h.ne']
    have key := refl_nonneg (fun i => w i / r) p hu
    have e : ∀ s, dot w s * ip w p * Real.exp (dot p s)
        = r ^ 2 * (dot (fun i => w i / r) s * ip (fun i => w i / r) p * Real.exp (dot p s)) := by
      intro s
      unfold dot ip
      field_simp
    simp only [e]
    rw [integral_const_mul]
    positivity

/-- **One-link inequality** (replaces the Bessel-function bound `I₂(κ)/(κ I₁(κ)) ≥ 1/(κ+4)`).
If `p·s ≤ κ` on the sphere, then `|w|² ∫ e^{p·s} ≤ (κ+4) ∫ (w·s)² e^{p·s}`. -/
theorem one_link_lower (w p : Fin 4 → ℝ) {κ : ℝ} (hp : ∀ s, dot p s ≤ κ) :
    sq w * ∫ s, Real.exp (dot p s) ∂haar
      ≤ (κ + 4) * ∫ s, dot w s ^ 2 * Real.exp (dot p s) ∂haar := by
  have cw := cont_dot w
  have cp := cont_dot p
  have h0 := ibp_sum w p
  have h1 := corr_nonneg w p
  have i1 : Integrable (fun s => (sq w - 4 * dot w s ^ 2 + dot w s * ip w p
      - dot w s ^ 2 * dot p s) * Real.exp (dot p s)) haar := integ (by fun_prop)
  have i2 : Integrable (fun s => dot w s * ip w p * Real.exp (dot p s)) haar :=
    integ (by fun_prop)
  have i3 : Integrable (fun s => sq w * Real.exp (dot p s)) haar := integ (by fun_prop)
  have i4 : Integrable (fun s => (κ + 4) * (dot w s ^ 2 * Real.exp (dot p s))) haar :=
    integ (by fun_prop)
  have hm : ∫ s, (sq w * Real.exp (dot p s) - (κ + 4) * (dot w s ^ 2 * Real.exp (dot p s))) ∂haar
      ≤ ∫ s, ((sq w - 4 * dot w s ^ 2 + dot w s * ip w p - dot w s ^ 2 * dot p s)
        * Real.exp (dot p s) - dot w s * ip w p * Real.exp (dot p s)) ∂haar := by
    refine integral_mono (i3.sub i4) (i1.sub i2) fun s => ?_
    have a : 0 ≤ (κ - dot p s) * dot w s ^ 2 * Real.exp (dot p s) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 (hp s)) (sq_nonneg _)) (Real.exp_pos _).le
    show sq w * Real.exp (dot p s) - (κ + 4) * (dot w s ^ 2 * Real.exp (dot p s)) ≤ _
    linarith
  rw [integral_sub i3 i4, integral_sub i1 i2, h0, integral_const_mul, integral_const_mul] at hm
  linarith

/-! ## 3. Geometry: a plaquette is linear in each of its links -/

theorem lin_mul (A B : SU2) : ∃ v : Fin 4 → ℝ, ∀ s, c0 (A * s * B) = dot v s := by
  refine ⟨![c0 (B * A), -c1 (B * A), -c2 (B * A), -c3 (B * A)], fun s => ?_⟩
  rw [mul_assoc, c0_comm, mul_assoc, c0_mul]
  simp [dot]
  ring

theorem lin_inv (A B : SU2) : ∃ v : Fin 4 → ℝ, ∀ s, c0 (A * s⁻¹ * B) = dot v s := by
  refine ⟨![c0 (B * A), c1 (B * A), c2 (B * A), c3 (B * A)], fun s => ?_⟩
  rw [mul_assoc, c0_comm, mul_assoc, c0_mul, c0_inv, c1_inv, c2_inv, c3_inv]
  simp [dot]
  ring

theorem half_trace (g : SU2) : (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / (2 : ℕ) = c0 g := by
  have h : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star (g.1 0 0) := (entries g).2
  rw [Matrix.trace_fin_two, h]
  simp [c0]

section Lattice

variable {X : Type*} [Lattice4D X] [Fintype X] [DecidableEq X]

theorem holonomy_eq (U : GaugeConfig UGroup.su2 X) (p : Plaquette X) :
    plaquetteHolonomy U p = U ⟨p.site, p.dir1⟩ * U ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ *
      (U ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩)⁻¹ * (U ⟨p.site, p.dir2⟩)⁻¹ := rfl

/-- If the four links of the plaquette are distinct, its term is affine in each of them. -/
theorem plaqTerm_slant (hne : ∀ (y : X) μ, Lattice4D.shift y μ ≠ y) (p : Plaquette X) (ℓ : Link X)
    (h : ℓ ∈ plaqSupp p) (U : GaugeConfig UGroup.su2 X) :
    ∃ v : Fin 4 → ℝ, ∀ s, plaqTerm (update U ℓ s) p = 1 - dot v s := by
  have hd : p.dir1 ≠ p.dir2 := p.h_lt.ne
  have h12 : (⟨p.site, p.dir1⟩ : Link X) ≠ ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ :=
    fun h => hd (congrArg Link.dir h)
  have h13 : (⟨p.site, p.dir1⟩ : Link X) ≠ ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ :=
    fun h => hne _ _ (congrArg Link.site h).symm
  have h14 : (⟨p.site, p.dir1⟩ : Link X) ≠ ⟨p.site, p.dir2⟩ :=
    fun h => hd (congrArg Link.dir h)
  have h23 : (⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ : Link X)
      ≠ ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ := fun h => hd (congrArg Link.dir h).symm
  have h24 : (⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ : Link X) ≠ ⟨p.site, p.dir2⟩ :=
    fun h => hne _ _ (congrArg Link.site h)
  have h34 : (⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ : Link X) ≠ ⟨p.site, p.dir2⟩ :=
    fun h => hd (congrArg Link.dir h)
  have red : ∀ V : GaugeConfig UGroup.su2 X, plaqTerm V p = 1 - c0 (plaquetteHolonomy V p) :=
    fun V => by unfold plaqTerm; rw [half_trace]
  simp only [red, holonomy_eq]
  rw [mem_plaqSupp] at h
  rcases h with h | h | h | h <;> subst h
  · obtain ⟨v, hv⟩ := lin_mul 1 (U ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ *
      (U ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩)⁻¹ * (U ⟨p.site, p.dir2⟩)⁻¹)
    refine ⟨v, fun s => ?_⟩
    rw [← hv s, update_self, update_of_ne h12.symm, update_of_ne h13.symm, update_of_ne h14.symm]
    simp only [one_mul, mul_assoc]
  · obtain ⟨v, hv⟩ := lin_mul (U ⟨p.site, p.dir1⟩)
      ((U ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩)⁻¹ * (U ⟨p.site, p.dir2⟩)⁻¹)
    refine ⟨v, fun s => ?_⟩
    rw [← hv s, update_self, update_of_ne h12, update_of_ne h23.symm, update_of_ne h24.symm]
    simp only [mul_assoc]
  · obtain ⟨v, hv⟩ := lin_inv (U ⟨p.site, p.dir1⟩ * U ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩)
      (U ⟨p.site, p.dir2⟩)⁻¹
    refine ⟨v, fun s => ?_⟩
    rw [← hv s, update_self, update_of_ne h13, update_of_ne h23, update_of_ne h34.symm]
  · obtain ⟨v, hv⟩ := lin_inv (U ⟨p.site, p.dir1⟩ * U ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ *
      (U ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩)⁻¹) 1
    refine ⟨v, fun s => ?_⟩
    rw [← hv s, update_self, update_of_ne h14, update_of_ne h24, update_of_ne h34, mul_one]

theorem dot_sum {ι : Type*} (T : Finset ι) (v : ι → Fin 4 → ℝ) (β : ℝ) (s : SU2) :
    dot (fun i => β * ∑ p ∈ T, v p i) s = β * ∑ p ∈ T, dot (v p) s := by
  simp only [dot, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **Conditional independence of links without a common plaquette**: the conditional law of the
link `e` does not depend on the link `f`. -/
theorem kernel_indep (β : ℝ) {e f : Link X} (hef : e ≠ f)
    (h : ∀ p : Plaquette X, ¬ (e ∈ plaqSupp p ∧ f ∈ plaqSupp p))
    (U : GaugeConfig UGroup.su2 X) (t : SU2) :
    wilsonK β e (update U f t) = wilsonK β e U := by
  have hl : ∀ s, locV β e (update (update U f t) e s) = locV β e (update U e s) := by
    intro s
    unfold locV
    refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => ?_)
    rw [update_comm hef.symm]
    exact plaqTerm_update_of_not_mem p _ f t fun hf => h p ⟨(Finset.mem_filter.1 hp).2, hf⟩
  rw [wilsonK_eq_local, wilsonK_eq_local]
  funext s
  simp only [condK, condZ, hl]

end Lattice

/-! ## 4. The exact one-link law on the torus -/

section Torus

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- **Exact law of one link** given all the others: density `exp(p·s)/∫exp(p·s)` with respect to
Haar measure on `S³`, with `p·s ≤ 6β` (that is, `|p| ≤ 6β`, see `norm_of_le`). -/
theorem one_link_law (hT : 2 ≤ T) (hS : ∀ k, 2 ≤ S k) {β : ℝ} (hβ : 0 ≤ β)
    (ℓ : Link (RTorus T S)) (U : GaugeConfig UGroup.su2 (RTorus T S)) :
    ∃ p : Fin 4 → ℝ, (∀ s, dot p s ≤ 6 * β) ∧
      ∀ s, wilsonK β ℓ U s = Real.exp (dot p s) / ∫ r, Real.exp (dot p r) ∂haar := by
  have hne : ∀ (y : RTorus T S) μ, Lattice4D.shift y μ ≠ y :=
    fun y μ => rt_shift_ne (by omega) (fun k => by have := hS k; omega) y μ
  have hex : ∀ p : Plaquette (RTorus T S), ∃ v : Fin 4 → ℝ, ℓ ∈ plaqSupp p →
      ∀ s, plaqTerm (update U ℓ s) p = 1 - dot v s := by
    intro p
    by_cases h : ℓ ∈ plaqSupp p
    · obtain ⟨v, hv⟩ := plaqTerm_slant hne p ℓ h U
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose v hv using hex
  set A := Finset.univ.filter fun p : Plaquette (RTorus T S) => ℓ ∈ plaqSupp p with hA
  have hv' : ∀ p ∈ A, ∀ s, plaqTerm (update U ℓ s) p = 1 - dot (v p) s :=
    fun p hp => hv p (Finset.mem_filter.1 hp).2
  have hcard : (A.card : ℝ) ≤ 6 := by exact_mod_cast card_plaq_mem_le ℓ
  refine ⟨fun i => β * ∑ p ∈ A, v p i, fun s => ?_, fun s => ?_⟩
  · rw [dot_sum]
    have : ∑ p ∈ A, dot (v p) s ≤ ∑ _p ∈ A, (1 : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h1 := hv' p hp s
      have h2 := plaqTerm_nonneg (update U ℓ s) p
      linarith
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    calc β * ∑ p ∈ A, dot (v p) s ≤ β * 6 := mul_le_mul_of_nonneg_left (this.trans hcard) hβ
      _ = 6 * β := by ring
  · have hl : ∀ r, Real.exp (-locV β ℓ (update U ℓ r)) = Real.exp (-(β * A.card)) *
        Real.exp (dot (fun i => β * ∑ p ∈ A, v p i) r) := by
      intro r
      rw [← Real.exp_add, dot_sum]
      congr 1
      unfold locV
      rw [← hA, Finset.sum_congr rfl fun p hp => hv' p hp r, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    rw [wilsonK_eq_local]
    simp only [condK, condZ, hl]
    rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- `p·s ≤ κ` on the whole sphere means `|p| ≤ κ`. -/
theorem norm_of_le {p : Fin 4 → ℝ} {κ : ℝ} (h : ∀ s, dot p s ≤ κ) :
    sq p ≤ κ ^ 2 := by
  rcases (sq_nonneg' p).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · set r := Real.sqrt (sq p) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 h0
    have hr2 : r ^ 2 = sq p := Real.sq_sqrt h0.le
    have hu : (p 0 / r) ^ 2 + (p 1 / r) ^ 2 + (p 2 / r) ^ 2 + (p 3 / r) ^ 2 = 1 := by
      have : (p 0 / r) ^ 2 + (p 1 / r) ^ 2 + (p 2 / r) ^ 2 + (p 3 / r) ^ 2 = sq p / r ^ 2 := by
        unfold sq; field_simp
      rw [this, hr2, div_self h0.ne']
    have h1 := h (mk (p 0 / r) (p 1 / r) (p 2 / r) (p 3 / r) hu)
    have h2 : dot p (mk (p 0 / r) (p 1 / r) (p 2 / r) (p 3 / r) hu) = r := by
      have : dot p (mk (p 0 / r) (p 1 / r) (p 2 / r) (p 3 / r) hu) = sq p / r := by
        simp only [dot, c0_mk, c1_mk, c2_mk, c3_mk, sq]; field_simp
      rw [this, ← hr2]; field_simp
    rw [h2] at h1
    rw [← hr2]
    exact pow_le_pow_left₀ hr0.le h1 2

/-- Conditional second moments are bounded below: `E[(w·U_ℓ)² | rest] ≥ |w|²/(6β+4)`. -/
theorem kernel_lower (hT : 2 ≤ T) (hS : ∀ k, 2 ≤ S k) {β : ℝ} (hβ : 0 ≤ β)
    (ℓ : Link (RTorus T S)) (U : GaugeConfig UGroup.su2 (RTorus T S)) (w : Fin 4 → ℝ) :
    sq w / (6 * β + 4) ≤ ∫ s, dot w s ^ 2 * wilsonK β ℓ U s ∂haar := by
  obtain ⟨p, hp, hK⟩ := one_link_law hT hS hβ ℓ U
  have hJ : 0 < ∫ r, Real.exp (dot p r) ∂haar :=
    integral_exp_pos (integ (cont_dot p).rexp)
  simp only [hK, ← mul_div_assoc]
  rw [integral_div, div_le_div_iff₀ (by linarith) hJ]
  have := one_link_lower w p hp
  linarith

theorem continuous_kernel (β : ℝ) (ℓ : Link (RTorus T S))
    (U : GaugeConfig UGroup.su2 (RTorus T S)) : Continuous (wilsonK β ℓ U) := by
  have h : Continuous (Function.uncurry (condK (haarG UGroup.su2)
      (wilsonAction (G := UGroup.su2) (Site := RTorus T S) β) ℓ)) :=
    continuous_condK (haarG UGroup.su2) (continuous_wilsonAction' β) ℓ
  have h2 : Continuous fun s : SU2 => Function.uncurry (condK (haarG UGroup.su2)
      (wilsonAction (G := UGroup.su2) (Site := RTorus T S) β) ℓ) (U, s) :=
    h.comp (continuous_const.prodMk continuous_id)
  unfold wilsonK
  exact h2

/-- Links `(x,0)` and `(x+e₂,3)` have no common plaquette: an example, one link in each of the two
plaquettes of `na03`, where `kernel_indep` applies. -/
theorem no_common_plaquette (hS : ∀ k, 2 ≤ S k) (x : RTorus T S) (p : Plaquette (RTorus T S)) :
    ¬ ((⟨x, 0⟩ : Link (RTorus T S)) ∈ plaqSupp p ∧
      (⟨Lattice4D.shift x 2, 3⟩ : Link (RTorus T S)) ∈ plaqSupp p) := by
  haveI : Fact (1 < S 1) := ⟨by have := hS 1; omega⟩
  have s0 : ∀ y : RTorus T S, (Lattice4D.shift y 0).2 1 = y.2 1 := fun y => rfl
  have s2 : ∀ y : RTorus T S, (Lattice4D.shift y 2).2 1 = y.2 1 + 1 := fun y => by
    show (Lattice4D.shift y (Fin.succ (1 : Fin 3))).2 1 = _
    rw [rt_shift_succ]; simp [sshift]
  have s3 : ∀ y : RTorus T S, (Lattice4D.shift y 3).2 1 = y.2 1 := fun y => by
    show (Lattice4D.shift y (Fin.succ (2 : Fin 3))).2 1 = _
    rw [rt_shift_succ]; simp [sshift]
  rintro ⟨h1, h2⟩
  obtain ⟨y, μ, ν, hlt⟩ := p
  rw [mem_plaqSupp] at h1 h2
  simp only [Link.mk.injEq] at h1 h2
  have hd : μ = 0 ∧ ν = 3 := by
    rcases h1 with h | h | h | h <;> rcases h2 with h' | h' | h' | h' <;>
      · have a := h.2; have b := h'.2; subst_vars; revert hlt; first | decide | simp_all
  obtain ⟨rfl, rfl⟩ := hd
  have hx : x.2 1 = y.2 1 := by
    rcases h1 with h | h | h | h
    · rw [h.1]
    · exact absurd h.2 (by decide)
    · rw [h.1, s3]
    · exact absurd h.2 (by decide)
  have hx' : x.2 1 + 1 = y.2 1 := by
    rw [← s2]
    rcases h2 with h | h | h | h
    · exact absurd h.2 (by decide)
    · rw [h.1, s0]
    · exact absurd h.2 (by decide)
    · rw [h.1]
  rw [hx] at hx'
  simp at hx'

/-! ## 5. The commutator observable -/

/-- The plaquettes `(x; 0,1)` and `(x; 2,3)`. -/
def p01 (x : RTorus T S) : Plaquette (RTorus T S) := ⟨x, 0, 1, by decide⟩
def p23 (x : RTorus T S) : Plaquette (RTorus T S) := ⟨x, 2, 3, by decide⟩

/-- `Q = 1 − ½ Re tr(U_p U_q U_p⁻¹ U_q⁻¹)`, for `p = (x;0,1)` and `q = (x;2,3)`. -/
def Qpq (x : RTorus T S) (U : GaugeConfig UGroup.su2 (RTorus T S)) : ℝ :=
  1 - (Matrix.trace ((plaquetteHolonomy U (p01 x) * plaquetteHolonomy U (p23 x) *
    (plaquetteHolonomy U (p01 x))⁻¹ * (plaquetteHolonomy U (p23 x))⁻¹ : SU2) :
      Matrix (Fin 2) (Fin 2) ℂ)).re / 2

/-- Squared length of the imaginary (Lie-algebra) part. -/
def im2 (g : SU2) : ℝ := c1 g ^ 2 + c2 g ^ 2 + c3 g ^ 2

/-- The rows of the cross product with the imaginary part of `V`. -/
def W1 (V : SU2) : Fin 4 → ℝ := ![0, 0, c3 V, -c2 V]
def W2 (V : SU2) : Fin 4 → ℝ := ![0, -c3 V, 0, c1 V]
def W3 (V : SU2) : Fin 4 → ℝ := ![0, c2 V, -c1 V, 0]

theorem sq_W (V : SU2) : sq (W1 V) + sq (W2 V) + sq (W3 V) = 2 * im2 V := by
  simp [sq, W1, W2, W3, im2]; ring

/-- `1 − ½ Re tr(U V U⁻¹ V⁻¹) = 2 |u × v|²`. -/
theorem commutator_eq (U V : SU2) : 1 - c0 (U * V * U⁻¹ * V⁻¹)
    = 2 * (dot (W1 V) U ^ 2 + dot (W2 V) U ^ 2 + dot (W3 V) U ^ 2) := by
  have hU := norm_c U
  have hV := norm_c V
  simp only [c0_mul, c1_mul, c2_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv]
  simp [dot, W1, W2, W3]
  linear_combination (-(c0 V ^ 2 + c1 V ^ 2 + c2 V ^ 2 + c3 V ^ 2)) * hU - hV

theorem Q_eq (x : RTorus T S) (U : GaugeConfig UGroup.su2 (RTorus T S)) :
    Qpq x U = 2 * (dot (W1 (plaquetteHolonomy U (p23 x))) (plaquetteHolonomy U (p01 x)) ^ 2
      + dot (W2 (plaquetteHolonomy U (p23 x))) (plaquetteHolonomy U (p01 x)) ^ 2
      + dot (W3 (plaquetteHolonomy U (p23 x))) (plaquetteHolonomy U (p01 x)) ^ 2) := by
  rw [← commutator_eq, ← half_trace]
  unfold Qpq
  norm_num

/-- Right multiplication is an isometry of `ℝ⁴`. -/
theorem dot_mul_right (w : Fin 4 → ℝ) (R : SU2) :
    ∃ w' : Fin 4 → ℝ, (∀ s, dot w (s * R) = dot w' s) ∧ sq w' = sq w := by
  have hR := norm_c R
  refine ⟨![w 0 * c0 R + w 1 * c1 R + w 2 * c2 R + w 3 * c3 R,
    -(w 0 * c1 R) + w 1 * c0 R - w 2 * c3 R + w 3 * c2 R,
    -(w 0 * c2 R) + w 1 * c3 R + w 2 * c0 R - w 3 * c1 R,
    -(w 0 * c3 R) - w 1 * c2 R + w 2 * c1 R + w 3 * c0 R], fun s => ?_, ?_⟩
  · simp only [dot, c0_mul, c1_mul, c2_mul, c3_mul]
    simp
    ring
  · simp [sq]
    linear_combination (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) * hR

theorem kernel_lower_right (hT : 2 ≤ T) (hS : ∀ k, 2 ≤ S k) {β : ℝ} (hβ : 0 ≤ β)
    (ℓ : Link (RTorus T S)) (U : GaugeConfig UGroup.su2 (RTorus T S)) (w : Fin 4 → ℝ) (R : SU2) :
    sq w / (6 * β + 4) ≤ ∫ s, dot w (s * R) ^ 2 * wilsonK β ℓ U s ∂haar := by
  obtain ⟨w', h1, h2⟩ := dot_mul_right w R
  simp only [h1]
  rw [← h2]
  exact kernel_lower hT hS hβ ℓ U w'

theorem integrable_term (β : ℝ) (ℓ : Link (RTorus T S)) (U : GaugeConfig UGroup.su2 (RTorus T S))
    (w : Fin 4 → ℝ) (R : SU2) :
    Integrable (fun s => dot w (s * R) ^ 2 * wilsonK β ℓ U s) haar :=
  integ ((((cont_dot w).comp (continuous_id.mul continuous_const)).pow 2).mul
    (continuous_kernel β ℓ U))

/-- Three conditional second moments at once. -/
theorem three_lower (hT : 2 ≤ T) (hS : ∀ k, 2 ≤ S k) {β : ℝ} (hβ : 0 ≤ β)
    (ℓ : Link (RTorus T S)) (U : GaugeConfig UGroup.su2 (RTorus T S)) (a b c : Fin 4 → ℝ)
    (R : SU2) :
    (sq a + sq b + sq c) / (6 * β + 4) ≤
      ∫ s, (dot a (s * R) ^ 2 + dot b (s * R) ^ 2 + dot c (s * R) ^ 2) * wilsonK β ℓ U s ∂haar := by
  have h1 := kernel_lower_right hT hS hβ ℓ U a R
  have h2 := kernel_lower_right hT hS hβ ℓ U b R
  have h3 := kernel_lower_right hT hS hβ ℓ U c R
  have i1 := integrable_term β ℓ U a R
  have i2 := integrable_term β ℓ U b R
  have i3 := integrable_term β ℓ U c R
  have e : ∀ s, (dot a (s * R) ^ 2 + dot b (s * R) ^ 2 + dot c (s * R) ^ 2) * wilsonK β ℓ U s
      = dot a (s * R) ^ 2 * wilsonK β ℓ U s + dot b (s * R) ^ 2 * wilsonK β ℓ U s
        + dot c (s * R) ^ 2 * wilsonK β ℓ U s := fun s => by ring
  simp only [e]
  have i12 : Integrable (fun s => dot a (s * R) ^ 2 * wilsonK β ℓ U s
      + dot b (s * R) ^ 2 * wilsonK β ℓ U s) haar := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, add_div, add_div]
  linarith

/-- Changing the first link of a plaquette multiplies its holonomy on the left. -/
theorem holonomy_update (hT : 2 ≤ T) (hS : ∀ k, 2 ≤ S k) (p : Plaquette (RTorus T S))
    (U : GaugeConfig UGroup.su2 (RTorus T S)) :
    ∃ R : SU2, ∀ s, plaquetteHolonomy (update U ⟨p.site, p.dir1⟩ s) p = s * R := by
  have hne : ∀ (y : RTorus T S) μ, Lattice4D.shift y μ ≠ y :=
    fun y μ => rt_shift_ne (by omega) (fun k => by have := hS k; omega) y μ
  have hd : p.dir1 ≠ p.dir2 := p.h_lt.ne
  have h12 : (⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ : Link (RTorus T S)) ≠ ⟨p.site, p.dir1⟩ :=
    fun h => hd (congrArg Link.dir h).symm
  have h13 : (⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ : Link (RTorus T S)) ≠ ⟨p.site, p.dir1⟩ :=
    fun h => hne _ _ (congrArg Link.site h)
  have h14 : (⟨p.site, p.dir2⟩ : Link (RTorus T S)) ≠ ⟨p.site, p.dir1⟩ :=
    fun h => hd (congrArg Link.dir h).symm
  refine ⟨U ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ *
      (U ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩)⁻¹ * (U ⟨p.site, p.dir2⟩)⁻¹, fun s => ?_⟩
  rw [holonomy_eq, update_self, update_of_ne h12, update_of_ne h13, update_of_ne h14]
  simp only [mul_assoc]

/-- The link `(x,0)` is not in the plaquette `(x;2,3)`. -/
theorem holonomy_q_update (x : RTorus T S) (U : GaugeConfig UGroup.su2 (RTorus T S)) (s : SU2) :
    plaquetteHolonomy (update U ⟨x, 0⟩ s) (p23 x) = plaquetteHolonomy U (p23 x) := by
  have h : ∀ (y : RTorus T S) (μ : Fin 4), μ ≠ 0 → (⟨y, μ⟩ : Link (RTorus T S)) ≠ ⟨x, 0⟩ :=
    fun y μ hμ h => hμ (congrArg Link.dir h)
  rw [holonomy_eq, holonomy_eq]
  show update U ⟨x, 0⟩ s ⟨x, 2⟩ * update U ⟨x, 0⟩ s ⟨Lattice4D.shift x 2, 3⟩ *
    (update U ⟨x, 0⟩ s ⟨Lattice4D.shift x 3, 2⟩)⁻¹ * (update U ⟨x, 0⟩ s ⟨x, 3⟩)⁻¹ = _
  rw [update_of_ne (h _ 2 (by decide)), update_of_ne (h _ 3 (by decide)),
    update_of_ne (h _ 2 (by decide)), update_of_ne (h _ 3 (by decide))]
  rfl

theorem cont_im2 : Continuous im2 := ((cont1.pow 2).add (cont2.pow 2)).add (cont3.pow 2)

theorem cont_Q (x : RTorus T S) :
    Continuous fun U : GaugeConfig UGroup.su2 (RTorus T S) => Qpq x U := by
  have hp := continuous_holonomy (G := UGroup.su2) (p01 x)
  have hq := continuous_holonomy (G := UGroup.su2) (p23 x)
  have e : (fun U : GaugeConfig UGroup.su2 (RTorus T S) => Qpq x U) = fun U =>
      1 - c0 (plaquetteHolonomy U (p01 x) * plaquetteHolonomy U (p23 x) *
        (plaquetteHolonomy U (p01 x))⁻¹ * (plaquetteHolonomy U (p23 x))⁻¹) := by
    funext U; rw [commutator_eq, Q_eq]
  rw [e]
  exact continuous_const.sub (cont0.comp (((hp.mul hq).mul hp.inv).mul hq.inv))

/-- First resampling: `E[Q | all links but (x,0)] ≥ 4 |v|²/(6β+4)`. -/
theorem step_Q (hT : 2 ≤ T) (hS : ∀ k, 2 ≤ S k) {β : ℝ} (hβ : 0 ≤ β) (x : RTorus T S)
    (U : GaugeConfig UGroup.su2 (RTorus T S)) :
    4 / (6 * β + 4) * im2 (plaquetteHolonomy U (p23 x))
      ≤ Kop haar (wilsonK β ⟨x, 0⟩) ⟨x, 0⟩ (Qpq x) U := by
  obtain ⟨R, hR⟩ := holonomy_update hT hS (p01 x) U
  have hR' : ∀ s, plaquetteHolonomy (update U ⟨x, 0⟩ s) (p01 x) = s * R := hR
  have h := three_lower hT hS hβ ⟨x, 0⟩ U (W1 (plaquetteHolonomy U (p23 x)))
    (W2 (plaquetteHolonomy U (p23 x))) (W3 (plaquetteHolonomy U (p23 x))) R
  rw [sq_W] at h
  unfold Kop
  simp only [Q_eq, holonomy_q_update, hR', mul_assoc (2 : ℝ)]
  rw [integral_const_mul]
  calc 4 / (6 * β + 4) * im2 (plaquetteHolonomy U (p23 x))
      = 2 * (2 * im2 (plaquetteHolonomy U (p23 x)) / (6 * β + 4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

/-- Second resampling: `E[|v|² | all links but (x,2)] ≥ 3/(6β+4)`. -/
theorem step_im (hT : 2 ≤ T) (hS : ∀ k, 2 ≤ S k) {β : ℝ} (hβ : 0 ≤ β) (x : RTorus T S)
    (U : GaugeConfig UGroup.su2 (RTorus T S)) :
    3 / (6 * β + 4) ≤ Kop haar (wilsonK β ⟨x, 2⟩) ⟨x, 2⟩
      (fun U => im2 (plaquetteHolonomy U (p23 x))) U := by
  obtain ⟨R, hR⟩ := holonomy_update hT hS (p23 x) U
  have hR' : ∀ s, plaquetteHolonomy (update U ⟨x, 2⟩ s) (p23 x) = s * R := hR
  have h := three_lower hT hS hβ ⟨x, 2⟩ U ![0, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] R
  have e1 : sq ![0, 1, 0, 0] + sq ![0, 0, 1, 0] + sq ![0, 0, 0, 1] = 3 := by
    simp [sq]; norm_num
  have e2 : ∀ g : SU2, dot ![0, 1, 0, 0] g ^ 2 + dot ![0, 0, 1, 0] g ^ 2
      + dot ![0, 0, 0, 1] g ^ 2 = im2 g := fun g => by simp [dot, im2]
  rw [e1] at h
  simp only [e2] at h
  unfold Kop
  simp only [hR']
  exact h

/-- NA-03 with sides `≥ 2` (the proof needs no more than that the shifts have no fixed point). -/
theorem na03_of_two_le (hT : 2 ≤ T) (hS : ∀ k, 2 ≤ S k) {β : ℝ} (hβ : 0 ≤ β) (x : RTorus T S) :
    3 / (3 * β + 2) ^ 2 ≤ ∫ U, Qpq x U ∂(ymMeasureG UGroup.su2 (Site := RTorus T S) β) := by
  haveI := isProbabilityMeasure_ymMeasure (G := UGroup.su2) (Site := RTorus T S) hβ
  have cQ := cont_Q x
  have cI : Continuous fun U : GaugeConfig UGroup.su2 (RTorus T S) =>
      im2 (plaquetteHolonomy U (p23 x)) := cont_im2.comp (continuous_holonomy (p23 x))
  have hV := continuous_wilsonAction' (G := UGroup.su2) (Site := RTorus T S) β
  have k1 : Continuous (Kop haar (wilsonK β ⟨x, 0⟩) ⟨x, 0⟩ (Qpq x)) :=
    continuous_Kop' haar (continuous_condK haar hV _) _ cQ
  have k2 : Continuous (Kop haar (wilsonK β ⟨x, 2⟩) ⟨x, 2⟩
      (fun U => im2 (plaquetteHolonomy U (p23 x)))) :=
    continuous_Kop' haar (continuous_condK haar hV _) _ cI
  have hpos : (0 : ℝ) < 6 * β + 4 := by linarith
  have h2 : 3 / (6 * β + 4) ≤ ∫ U, im2 (plaquetteHolonomy U (p23 x))
      ∂(ymMeasureG UGroup.su2 (Site := RTorus T S) β) := by
    rw [← ym_invariant (β := β) ⟨x, 2⟩ cI]
    calc 3 / (6 * β + 4) = ∫ _U, 3 / (6 * β + 4)
          ∂(ymMeasureG UGroup.su2 (Site := RTorus T S) β) := by simp
      _ ≤ _ := integral_mono (integrable_const _) (integ k2) fun U => step_im hT hS hβ x U
  calc 3 / (3 * β + 2) ^ 2 = 4 / (6 * β + 4) * (3 / (6 * β + 4)) := by
        have : (3 * β + 2 : ℝ) ≠ 0 := by positivity
        have h' : (6 * β + 4 : ℝ) = 2 * (3 * β + 2) := by ring
        rw [h']; field_simp; norm_num
    _ ≤ 4 / (6 * β + 4) * ∫ U, im2 (plaquetteHolonomy U (p23 x))
          ∂(ymMeasureG UGroup.su2 (Site := RTorus T S) β) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ∫ U, 4 / (6 * β + 4) * im2 (plaquetteHolonomy U (p23 x))
          ∂(ymMeasureG UGroup.su2 (Site := RTorus T S) β) := (integral_const_mul _ _).symm
    _ ≤ ∫ U, Kop haar (wilsonK β ⟨x, 0⟩) ⟨x, 0⟩ (Qpq x) U
          ∂(ymMeasureG UGroup.su2 (Site := RTorus T S) β) :=
        integral_mono (integ (continuous_const.mul cI)) (integ k1) fun U => step_Q hT hS hβ x U
    _ = _ := ym_invariant ⟨x, 0⟩ cQ

/-- **NA-03.** SU(2) Wilson theory on a torus with all sides `≥ 3`, `β ≥ 0`: the plaquettes
`p = (x;0,1)` and `q = (x;2,3)` satisfy `E_{β,Λ}[1 − ½ Re tr(U_pU_qU_p⁻¹U_q⁻¹)] ≥ 3/(3β+2)²`. -/
theorem na03 (hT : 3 ≤ T) (hS : ∀ k, 3 ≤ S k) {β : ℝ} (hβ : 0 ≤ β) (x : RTorus T S) :
    3 / (3 * β + 2) ^ 2 ≤ ∫ U, Qpq x U ∂(ymMeasureG UGroup.su2 (Site := RTorus T S) β) :=
  na03_of_two_le (by omega) (fun k => (by norm_num : 2 ≤ 3).trans (hS k)) hβ x

end Torus

end LocalLemmas.NA03

end
