import YangMillsMassGap.G5C_Locality

/-!
**R5 copy** (rectangular spatial slice `(ℤ/S₀) × (ℤ/S₁) × (ℤ/S₂)`), generated from
`G5C2_Transfer.lean` by replacing the cubic side `L` with a side vector `S`; proofs unchanged
unless noted. In the text below, `L` refers to the spatial sides `S`.

# G5-C2 (first part): the time slice and the transfer kernel of SU(2) lattice gauge theory

Torus `(ZMod L)^4` with time = coordinate `0`. A **time slice** carries:

* spatial sites `SSite S = (ZMod L)^3`, spatial links `SLink S = SSite S × Fin 3`
  (direction `k` of `Fin 3` stands for the spatial direction `k + 1`);
* a slice configuration `V : SConfig S = SLink S → SU(2)`, with the product Haar measure
  `sHaar` (a probability measure); the slice Hilbert space is `L²(sHaar)` (`SliceHilbert`);
* the temporal links leaving the slice, `W : TConfig S = SSite S → SU(2)`, with `tHaar`.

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

namespace YangMillsMassGap.R5

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "haarSU2" => YangMillsMassGap.G5B.haarG G


/-! ## The time slice -/

/-- Spatial sites `(ZMod L)^3`. -/
abbrev SSite (S : Fin 3 → ℕ) := (k : Fin 3) → ZMod (S k)

/-- Spatial links `(y, k)`, from `y` to `y + e_k`. -/
abbrev SLink (S : Fin 3 → ℕ) := SSite S × Fin 3

variable (G) in
/-- A slice configuration. -/
abbrev SConfigG (S : Fin 3 → ℕ) := SLink S → SU2

local notation "SConfig" => SConfigG G

variable (G) in
/-- The temporal links leaving a slice, one per spatial site. -/
abbrev TConfigG (S : Fin 3 → ℕ) := SSite S → SU2

local notation "TConfig" => TConfigG G

/-- Spatial plaquettes: a site and two directions `k < l`. -/
abbrev SPlaq (S : Fin 3 → ℕ) := SSite S × {d : Fin 3 × Fin 3 // d.1 < d.2}

variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- Unit spatial shift. -/
def sshift (y : SSite S) (k : Fin 3) : SSite S := fun j => y j + if j = k then 1 else 0

variable (G) in
/-- `Re tr u`. -/
def reTrG (u : SU2) : ℝ := (Matrix.trace (u : Matrix (Fin d) (Fin d) ℂ)).re

local notation "reTr" => reTrG G

theorem continuous_reTr : Continuous reTr :=
  Complex.continuous_re.comp (continuous_subtype_val.matrix_trace)

/-- Holonomy of a spatial plaquette. -/
def sHol (V : SConfig S) (q : SPlaq S) : SU2 :=
  V (q.1, q.2.1.1) * V (sshift q.1 q.2.1.1, q.2.1.2) * (V (sshift q.1 q.2.1.2, q.2.1.1))⁻¹ *
    (V (q.1, q.2.1.2))⁻¹

variable (G) in
/-- Spatial action of a slice, `Σ_q (1 − (1/d) Re tr V_q)`. -/
def sActionG (V : SConfig S) : ℝ := ∑ q : SPlaq S, (1 - reTr (sHol V q) / (d : ℝ))

local notation "sAction" => sActionG G

/-- Temporal plaquette `(y, k)` between `V` (time `t`) and `V'` (time `t + 1`), temporal
links `W`: `1 − (1/d) Re tr(W_y V'_{y,k} W_{y+k}⁻¹ V_{y,k}⁻¹)`. -/
def tTerm (V V' : SConfig S) (W : TConfig S) (e : SLink S) : ℝ :=
  1 - reTr (W e.1 * V' e * (W (sshift e.1 e.2))⁻¹ * (V e)⁻¹) / (d : ℝ)

/-- Temporal action between two slices. -/
def tAction (V V' : SConfig S) (W : TConfig S) : ℝ := ∑ e : SLink S, tTerm V V' W e

variable (G) in
/-- Haar measure on the temporal links of a slice. -/
def tHaarG : Measure (TConfig S) := Measure.pi fun _ => haarSU2

local notation "tHaar" => tHaarG G

variable (G) in
/-- Haar measure on a slice configuration. -/
def sHaarG : Measure (SConfig S) := Measure.pi fun _ => haarSU2

local notation "sHaar" => sHaarG G

instance : IsProbabilityMeasure ((tHaarG G (S := S))) := by
  unfold tHaarG
  infer_instance

instance : IsProbabilityMeasure ((sHaarG G (S := S))) := by
  unfold sHaarG
  infer_instance

variable (G) in
/-- The Hilbert space of a time slice. -/
abbrev SliceHilbertG (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] := Lp ℂ 2 ((sHaarG G (S := S)))

local notation "SliceHilbert" => SliceHilbertG G

/-! ## Bounds on the plaquette terms -/

omit [∀ k, NeZero (S k)] in
theorem tTerm_nonneg (V V' : SConfig S) (W : TConfig S) (e : SLink S) : 0 ≤ tTerm V V' W e := by
  have := (abs_le.1 (abs_re_trace_div_le (W e.1 * V' e * (W (sshift e.1 e.2))⁻¹ * (V e)⁻¹))).2
  unfold tTerm reTrG
  linarith

omit [∀ k, NeZero (S k)] in
theorem tTerm_le_two (V V' : SConfig S) (W : TConfig S) (e : SLink S) : tTerm V V' W e ≤ 2 := by
  have := (abs_le.1 (abs_re_trace_div_le (W e.1 * V' e * (W (sshift e.1 e.2))⁻¹ * (V e)⁻¹))).1
  unfold tTerm reTrG
  linarith

theorem tAction_nonneg (V V' : SConfig S) (W : TConfig S) : 0 ≤ tAction V V' W :=
  Finset.sum_nonneg fun e _ => tTerm_nonneg V V' W e

theorem tAction_le (V V' : SConfig S) (W : TConfig S) :
    tAction V V' W ≤ 2 * Fintype.card (SLink S) := by
  have h : tAction V V' W ≤ ∑ _e : SLink S, (2 : ℝ) :=
    Finset.sum_le_sum fun e _ => tTerm_le_two V V' W e
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

theorem sAction_nonneg (V : SConfig S) : 0 ≤ sAction V :=
  Finset.sum_nonneg fun q _ => by
    have := (abs_le.1 (abs_re_trace_div_le (sHol V q))).2
    unfold reTrG
    linarith

omit [∀ k, NeZero (S k)] in
theorem continuous_tTerm (V V' : SConfig S) (e : SLink S) :
    Continuous fun W : TConfig S => tTerm V V' W e := by
  unfold tTerm
  have h : Continuous fun W : TConfig S => W e.1 * V' e * (W (sshift e.1 e.2))⁻¹ * (V e)⁻¹ := by
    fun_prop
  exact continuous_const.sub ((continuous_reTr.comp h).div_const (d : ℝ))

theorem continuous_tAction (V V' : SConfig S) : Continuous fun W : TConfig S => tAction V V' W :=
  continuous_finsetSum _ fun e _ => continuous_tTerm V V' e

/-! ## Symmetry of the temporal part -/

omit [∀ k, NeZero (S k)] in
/-- `W ↦ W⁻¹` exchanges the roles of the two slices in a temporal term. -/
theorem tTerm_inv (V V' : SConfig S) (W : TConfig S) (e : SLink S) :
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

theorem tHaar_map_inv : ((tHaarG G (S := S))).map (fun W y => (W y)⁻¹) = tHaar := by
  have hf : ∀ y : SSite S, AEMeasurable (fun u : SU2 => u⁻¹) haarSU2 :=
    fun _ => measurable_inv.aemeasurable
  have hact : (fun W y => (W y)⁻¹ : TConfig S → TConfig S) =
      fun W y => (fun u : SU2 => u⁻¹) (W y) := rfl
  unfold tHaarG
  rw [hact, Measure.pi_map_pi hf]
  congr 1
  funext y
  exact Measure.map_inv_eq_self haarSU2

/-! ## The transfer kernel -/

/-- **Transfer kernel** `K_β(V, V')`. -/
def kernel (β : ℝ) (V V' : SConfig S) : ℝ :=
  Real.exp (-(β / 2) * sAction V) * Real.exp (-(β / 2) * sAction V') *
    ∫ W, Real.exp (-β * tAction V V' W) ∂tHaar

theorem integral_temporal_symm (β : ℝ) (V V' : SConfig S) :
    ∫ W, Real.exp (-β * tAction V V' W) ∂((tHaarG G (S := S))) =
      ∫ W, Real.exp (-β * tAction V' V W) ∂((tHaarG G (S := S))) := by
  have hm : Measurable (fun W y => (W y)⁻¹ : TConfig S → TConfig S) :=
    measurable_pi_lambda _ fun y => (measurable_pi_apply y).inv
  have hc : Continuous fun W : TConfig S => Real.exp (-β * tAction V V' W) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_tAction V V'))
  have h := integral_map (μ := (tHaarG G (S := S))) hm.aemeasurable hc.aestronglyMeasurable
  beta_reduce at h
  rw [tHaar_map_inv] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  simp only [tAction, tTerm_inv]

/-- **The transfer kernel is symmetric.** -/
theorem kernel_symm (β : ℝ) (V V' : SConfig S) : kernel β V V' = kernel β V' V := by
  unfold kernel
  rw [integral_temporal_symm]
  ring

theorem integrable_temporal {β : ℝ} (hβ : 0 ≤ β) (V V' : SConfig S) :
    Integrable (fun W => Real.exp (-β * tAction V V' W)) ((tHaarG G (S := S))) :=
  Integrable.of_bound
    (Real.continuous_exp.comp (continuous_const.mul (continuous_tAction V V'))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun W => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith [tAction_nonneg V V' W]))

theorem integral_temporal_bounds {β : ℝ} (hβ : 0 ≤ β) (V V' : SConfig S) :
    Real.exp (-(β * (2 * Fintype.card (SLink S)))) ≤
        ∫ W, Real.exp (-β * tAction V V' W) ∂((tHaarG G (S := S))) ∧
      ∫ W, Real.exp (-β * tAction V V' W) ∂((tHaarG G (S := S))) ≤ 1 := by
  constructor
  · calc Real.exp (-(β * (2 * Fintype.card (SLink S))))
        = ∫ _W, Real.exp (-(β * (2 * Fintype.card (SLink S)))) ∂((tHaarG G (S := S))) := by simp
      _ ≤ ∫ W, Real.exp (-β * tAction V V' W) ∂((tHaarG G (S := S))) :=
        integral_mono (integrable_const _) (integrable_temporal hβ V V') fun W =>
          Real.exp_le_exp.2 (by nlinarith [tAction_le V V' W])
  · calc ∫ W, Real.exp (-β * tAction V V' W) ∂((tHaarG G (S := S)))
        ≤ ∫ _W, (1 : ℝ) ∂((tHaarG G (S := S))) :=
          integral_mono (integrable_temporal hβ V V') (integrable_const _) fun W =>
            Real.exp_le_one_iff.2 (by nlinarith [tAction_nonneg V V' W])
      _ = 1 := by simp

/-- **`K_β > 0`** for `β ≥ 0`. -/
theorem kernel_pos {β : ℝ} (hβ : 0 ≤ β) (V V' : SConfig S) : 0 < kernel β V V' := by
  unfold kernel
  have hI := (Real.exp_pos _).trans_le (integral_temporal_bounds hβ V V').1
  positivity

/-- **`K_β ≤ 1`** for `β ≥ 0`. -/
theorem kernel_le_one {β : ℝ} (hβ : 0 ≤ β) (V V' : SConfig S) : kernel β V V' ≤ 1 := by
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

end YangMillsMassGap.R5
