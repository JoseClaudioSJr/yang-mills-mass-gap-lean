import YangMillsMassGap.G5C_Locality

/-!
# G5-C2 (first part): the time slice and the transfer kernel of SU(2) lattice gauge theory

Torus `(ZMod L)^4` with time = coordinate `0`. A **time slice** carries:

* spatial sites `SSite L = (ZMod L)^3`, spatial links `SLink L = SSite L × Fin 3`
  (direction `k` of `Fin 3` stands for the spatial direction `k + 1`);
* a slice configuration `V : SConfig L = SLink L → SU(2)`, with the product Haar measure
  `sHaar` (a probability measure); the slice Hilbert space is `L²(sHaar)` (`SliceHilbert`);
* the temporal links leaving the slice, `W : TConfig L = SSite L → SU(2)`, with `tHaar`.

**Transfer kernel** between consecutive slices `V` (time `t`) and `V'` (time `t + 1`):

  `K_β(V, V') = e^{−β/2 · S_s(V)} · e^{−β/2 · S_s(V')} · ∫ e^{−β S_t(V, V', W)} dW`,

where `S_s(V) = Σ_{spatial plaquettes} (1 − (1/d) Re tr V_q)` and
`S_t(V, V', W) = Σ_{(y,k)} (1 − (1/d) Re tr(W_y V'_{y,k} W_{y+k}⁻¹ V_{y,k}⁻¹))`, the temporal
plaquettes between the two slices with the orientation of the 4D holonomy
`U_{x,0} U_{x+e₀,k} U_{x+e_k,0}⁻¹ U_{x,k}⁻¹`. The spatial action is split half and half
between neighbouring slices, and the temporal links are integrated inside the kernel (no
gauge fixing).

Proved here, **independently of reflection positivity**:

* `kernel_symm`: `K_β(V, V') = K_β(V', V)`. Proof: the substitution `W ↦ W⁻¹` preserves
  `tHaar` (Haar is inversion invariant), and it turns each temporal term of `(V, V')` into
  the corresponding term of `(V', V)` (`tTerm_inv`: `Re tr X⁻¹ = Re tr X` and cyclicity);
* `kernel_pos`, `kernel_le_one`: `0 < K_β ≤ 1` for `β ≥ 0` (all plaquette terms lie in
  `[0, 2]`); hence `K_β` is a bounded symmetric kernel on a probability space.

Later parts (not assumed here): positivity `T ≥ 0`, which uses the reflection-positivity
argument of C1-E (`G5C2_Positivity.lean`); `T` as a bounded self-adjoint operator on
`L²(sHaar)` (`G5C2_Operator.lean`); the identity `Z_β = ∫ Π_t K_β(V_t, V_{t+1}) Π_t dV_t`
(`G5C2_Partition.lean`); compactness and the finite-volume gap (`G5C2_Compact.lean`,
`G5C2_Gap.lean`).
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C

noncomputable section

namespace YangMillsMassGap.G5C2

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "haarSU2" => YangMillsMassGap.G5B.haarG G


/-! ## The time slice -/

/-- Spatial sites `(ZMod L)^3`. -/
abbrev SSite (L : ℕ) := Fin 3 → ZMod L

/-- Spatial links `(y, k)`, from `y` to `y + e_k`. -/
abbrev SLink (L : ℕ) := SSite L × Fin 3

variable (G) in
/-- A slice configuration. -/
abbrev SConfigG (L : ℕ) := SLink L → SU2

local notation "SConfig" => SConfigG G

variable (G) in
/-- The temporal links leaving a slice, one per spatial site. -/
abbrev TConfigG (L : ℕ) := SSite L → SU2

local notation "TConfig" => TConfigG G

/-- Spatial plaquettes: a site and two directions `k < l`. -/
abbrev SPlaq (L : ℕ) := SSite L × {d : Fin 3 × Fin 3 // d.1 < d.2}

variable {L : ℕ} [NeZero L]

/-- Unit spatial shift. -/
def sshift (y : SSite L) (k : Fin 3) : SSite L := fun j => y j + if j = k then 1 else 0

variable (G) in
/-- `Re tr u`. -/
def reTrG (u : SU2) : ℝ := (Matrix.trace (u : Matrix (Fin d) (Fin d) ℂ)).re

local notation "reTr" => reTrG G

theorem continuous_reTr : Continuous reTr :=
  Complex.continuous_re.comp (continuous_subtype_val.matrix_trace)

/-- Holonomy of a spatial plaquette. -/
def sHol (V : SConfig L) (q : SPlaq L) : SU2 :=
  V (q.1, q.2.1.1) * V (sshift q.1 q.2.1.1, q.2.1.2) * (V (sshift q.1 q.2.1.2, q.2.1.1))⁻¹ *
    (V (q.1, q.2.1.2))⁻¹

/-- Spatial action of a slice, `Σ_q (1 − (1/d) Re tr V_q)`. -/
def sAction (V : SConfig L) : ℝ := ∑ q : SPlaq L, (1 - reTr (sHol V q) / (d : ℝ))

/-- Temporal plaquette `(y, k)` between `V` (time `t`) and `V'` (time `t + 1`), temporal
links `W`: `1 − (1/d) Re tr(W_y V'_{y,k} W_{y+k}⁻¹ V_{y,k}⁻¹)`. -/
def tTerm (V V' : SConfig L) (W : TConfig L) (e : SLink L) : ℝ :=
  1 - reTr (W e.1 * V' e * (W (sshift e.1 e.2))⁻¹ * (V e)⁻¹) / (d : ℝ)

/-- Temporal action between two slices. -/
def tAction (V V' : SConfig L) (W : TConfig L) : ℝ := ∑ e : SLink L, tTerm V V' W e

variable (G) in
/-- Haar measure on the temporal links of a slice. -/
def tHaarG : Measure (TConfig L) := Measure.pi fun _ => haarSU2

local notation "tHaar" => tHaarG G

variable (G) in
/-- Haar measure on a slice configuration. -/
def sHaarG : Measure (SConfig L) := Measure.pi fun _ => haarSU2

local notation "sHaar" => sHaarG G

instance : IsProbabilityMeasure ((tHaarG G (L := L))) := by
  unfold tHaarG
  infer_instance

instance : IsProbabilityMeasure ((sHaarG G (L := L))) := by
  unfold sHaarG
  infer_instance

variable (G) in
/-- The Hilbert space of a time slice. -/
abbrev SliceHilbertG (L : ℕ) [NeZero L] := Lp ℂ 2 ((sHaarG G (L := L)))

local notation "SliceHilbert" => SliceHilbertG G

/-! ## Bounds on the plaquette terms -/

omit [NeZero L] in
theorem tTerm_nonneg (V V' : SConfig L) (W : TConfig L) (e : SLink L) : 0 ≤ tTerm V V' W e := by
  have := (abs_le.1 (abs_re_trace_div_le (W e.1 * V' e * (W (sshift e.1 e.2))⁻¹ * (V e)⁻¹))).2
  unfold tTerm reTrG
  linarith

omit [NeZero L] in
theorem tTerm_le_two (V V' : SConfig L) (W : TConfig L) (e : SLink L) : tTerm V V' W e ≤ 2 := by
  have := (abs_le.1 (abs_re_trace_div_le (W e.1 * V' e * (W (sshift e.1 e.2))⁻¹ * (V e)⁻¹))).1
  unfold tTerm reTrG
  linarith

theorem tAction_nonneg (V V' : SConfig L) (W : TConfig L) : 0 ≤ tAction V V' W :=
  Finset.sum_nonneg fun e _ => tTerm_nonneg V V' W e

theorem tAction_le (V V' : SConfig L) (W : TConfig L) :
    tAction V V' W ≤ 2 * Fintype.card (SLink L) := by
  have h : tAction V V' W ≤ ∑ _e : SLink L, (2 : ℝ) :=
    Finset.sum_le_sum fun e _ => tTerm_le_two V V' W e
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

theorem sAction_nonneg (V : SConfig L) : 0 ≤ sAction V :=
  Finset.sum_nonneg fun q _ => by
    have := (abs_le.1 (abs_re_trace_div_le (sHol V q))).2
    unfold reTrG
    linarith

omit [NeZero L] in
theorem continuous_tTerm (V V' : SConfig L) (e : SLink L) :
    Continuous fun W : TConfig L => tTerm V V' W e := by
  unfold tTerm
  have h : Continuous fun W : TConfig L => W e.1 * V' e * (W (sshift e.1 e.2))⁻¹ * (V e)⁻¹ := by
    fun_prop
  exact continuous_const.sub ((continuous_reTr.comp h).div_const (d : ℝ))

theorem continuous_tAction (V V' : SConfig L) : Continuous fun W : TConfig L => tAction V V' W :=
  continuous_finsetSum _ fun e _ => continuous_tTerm V V' e

/-! ## Symmetry of the temporal part -/

omit [NeZero L] in
/-- `W ↦ W⁻¹` exchanges the roles of the two slices in a temporal term. -/
theorem tTerm_inv (V V' : SConfig L) (W : TConfig L) (e : SLink L) :
    tTerm V V' (fun y => (W y)⁻¹) e = tTerm V' V W e := by
  unfold tTerm reTrG
  have h1 : (W e.1)⁻¹ * V' e * ((W (sshift e.1 e.2))⁻¹)⁻¹ * (V e)⁻¹ =
      (V e * (W (sshift e.1 e.2))⁻¹ * (V' e)⁻¹ * W e.1)⁻¹ := by group
  have h2 : Matrix.trace (((V e * (W (sshift e.1 e.2))⁻¹ * (V' e)⁻¹ * W e.1 : SU2)) :
        Matrix (Fin d) (Fin d) ℂ) =
      Matrix.trace (((W e.1 * V e * (W (sshift e.1 e.2))⁻¹ * (V' e)⁻¹ : SU2)) :
        Matrix (Fin d) (Fin d) ℂ) := by
    simp only [Submonoid.coe_mul]
    exact (Matrix.trace_mul_comm _ _).trans (by simp only [Matrix.mul_assoc])
  rw [h1, re_trace_inv, h2]

theorem tHaar_map_inv : ((tHaarG G (L := L))).map (fun W y => (W y)⁻¹) = tHaar := by
  have hf : ∀ y : SSite L, AEMeasurable (fun u : SU2 => u⁻¹) haarSU2 :=
    fun _ => measurable_inv.aemeasurable
  have hact : (fun W y => (W y)⁻¹ : TConfig L → TConfig L) =
      fun W y => (fun u : SU2 => u⁻¹) (W y) := rfl
  unfold tHaarG
  rw [hact, Measure.pi_map_pi hf]
  congr 1
  funext y
  exact Measure.map_inv_eq_self haarSU2

/-! ## The transfer kernel -/

/-- **Transfer kernel** `K_β(V, V')`. -/
def kernel (β : ℝ) (V V' : SConfig L) : ℝ :=
  Real.exp (-(β / 2) * sAction V) * Real.exp (-(β / 2) * sAction V') *
    ∫ W, Real.exp (-β * tAction V V' W) ∂tHaar

theorem integral_temporal_symm (β : ℝ) (V V' : SConfig L) :
    ∫ W, Real.exp (-β * tAction V V' W) ∂((tHaarG G (L := L))) =
      ∫ W, Real.exp (-β * tAction V' V W) ∂((tHaarG G (L := L))) := by
  have hm : Measurable (fun W y => (W y)⁻¹ : TConfig L → TConfig L) :=
    measurable_pi_lambda _ fun y => (measurable_pi_apply y).inv
  have hc : Continuous fun W : TConfig L => Real.exp (-β * tAction V V' W) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_tAction V V'))
  have h := integral_map (μ := (tHaarG G (L := L))) hm.aemeasurable hc.aestronglyMeasurable
  beta_reduce at h
  rw [tHaar_map_inv] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  simp only [tAction, tTerm_inv]

/-- **The transfer kernel is symmetric.** -/
theorem kernel_symm (β : ℝ) (V V' : SConfig L) : kernel β V V' = kernel β V' V := by
  unfold kernel
  rw [integral_temporal_symm]
  ring

theorem integrable_temporal {β : ℝ} (hβ : 0 ≤ β) (V V' : SConfig L) :
    Integrable (fun W => Real.exp (-β * tAction V V' W)) ((tHaarG G (L := L))) :=
  Integrable.of_bound
    (Real.continuous_exp.comp (continuous_const.mul (continuous_tAction V V'))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun W => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith [tAction_nonneg V V' W]))

theorem integral_temporal_bounds {β : ℝ} (hβ : 0 ≤ β) (V V' : SConfig L) :
    Real.exp (-(β * (2 * Fintype.card (SLink L)))) ≤
        ∫ W, Real.exp (-β * tAction V V' W) ∂((tHaarG G (L := L))) ∧
      ∫ W, Real.exp (-β * tAction V V' W) ∂((tHaarG G (L := L))) ≤ 1 := by
  constructor
  · calc Real.exp (-(β * (2 * Fintype.card (SLink L))))
        = ∫ _W, Real.exp (-(β * (2 * Fintype.card (SLink L)))) ∂((tHaarG G (L := L))) := by simp
      _ ≤ ∫ W, Real.exp (-β * tAction V V' W) ∂((tHaarG G (L := L))) :=
        integral_mono (integrable_const _) (integrable_temporal hβ V V') fun W =>
          Real.exp_le_exp.2 (by nlinarith [tAction_le V V' W])
  · calc ∫ W, Real.exp (-β * tAction V V' W) ∂((tHaarG G (L := L)))
        ≤ ∫ _W, (1 : ℝ) ∂((tHaarG G (L := L))) :=
          integral_mono (integrable_temporal hβ V V') (integrable_const _) fun W =>
            Real.exp_le_one_iff.2 (by nlinarith [tAction_nonneg V V' W])
      _ = 1 := by simp

/-- **`K_β > 0`** for `β ≥ 0`. -/
theorem kernel_pos {β : ℝ} (hβ : 0 ≤ β) (V V' : SConfig L) : 0 < kernel β V V' := by
  unfold kernel
  have hI := (Real.exp_pos _).trans_le (integral_temporal_bounds hβ V V').1
  positivity

/-- **`K_β ≤ 1`** for `β ≥ 0`. -/
theorem kernel_le_one {β : ℝ} (hβ : 0 ≤ β) (V V' : SConfig L) : kernel β V V' ≤ 1 := by
  unfold kernel
  have ha : Real.exp (-(β / 2) * sAction V) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sAction_nonneg V])
  have hb : Real.exp (-(β / 2) * sAction V') ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sAction_nonneg V'])
  have hc := (integral_temporal_bounds hβ V V').2
  have hc0 := (Real.exp_pos _).le.trans (integral_temporal_bounds hβ V V').1
  have ha0 := (Real.exp_pos (-(β / 2) * sAction V)).le
  have hb0 := (Real.exp_pos (-(β / 2) * sAction V')).le
  have hab : Real.exp (-(β / 2) * sAction V) * Real.exp (-(β / 2) * sAction V') ≤ 1 := by
    nlinarith
  nlinarith [mul_nonneg ha0 hb0]

end YangMillsMassGap.G5C2
