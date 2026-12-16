import YangMillsMassGap.G5C2_Mul

/-!
# G5-C2 (part 9): gauge invariance of the ground state of the transfer operator

A time-independent spatial gauge transformation is `g : SSite L → SU2`. It acts on a slice and on
the temporal links leaving it by

  `(V^g)_{y,k} = g_y V_{y,k} g_{y+e_k}⁻¹`   (`sGauge`),   `(W^g)_y = g_y W_y g_y⁻¹`   (`tGauge`).

**Theorems.**
* `sAction_gauge`, `tAction_gauge`: the spatial and temporal actions are invariant (each plaquette
  holonomy is conjugated by `g` at its base point; `sshift_comm`, `reTr_conj`);
* `sHaar_map_gauge`, `tHaar_map_gauge`: the slice and temporal Haar measures are invariant
  (`u ↦ a u b` preserves Haar on SU(2));
* `kernel_gauge`: `K_β(V^g, V'^g) = K_β(V, V')` (change of variables `W ↦ W^g`);
* `gaugeOp`: `(U_g f)(V) = f(V^g)`, a linear isometry of `L²(sHaar; ℂ)` (composition with a
  measure-preserving map), with inverse `U_{g⁻¹}` (`gaugeOp_inv_left`, `gaugeOp_inv_right`), so it
  is unitary and preserves inner products (`gaugeOp_inner`);
* `transferOp_gauge`: `U_g T = T U_g`;
* `ground_state_gauge_invariant`: the positive normalized eigenvector `e` of `λ₀ = ‖T‖` satisfies
  `U_g e = e` for every `g`. Proof: `U_g e` is an eigenvector of `λ₀`, so `U_g e = c e` by
  simplicity of `λ₀` (`eigen_eq_smul_ground`); `U_g e` and `e` are real and positive, so `c > 0`;
  `‖U_g e‖ = ‖e‖ = 1`, so `c = 1`.

Limitations: finite lattice, fixed `β ≥ 0`, time-independent spatial gauge transformations of one
slice; nothing about the infinite-volume limit.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open scoped ComplexConjugate

noncomputable section

namespace YangMillsMassGap.G5C2

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "haarSU2" => YangMillsMassGap.G5B.haarG G

local notation "SConfig" => YangMillsMassGap.G5C2.SConfigG G

local notation "TConfig" => YangMillsMassGap.G5C2.TConfigG G

local notation "reTr" => YangMillsMassGap.G5C2.reTrG G

local notation "sHaar" => YangMillsMassGap.G5C2.sHaarG G

local notation "tHaar" => YangMillsMassGap.G5C2.tHaarG G

local notation "applyFun" => YangMillsMassGap.G5C2.applyFunG G

local notation "transferOp" => YangMillsMassGap.G5C2.transferOpG G

local notation "SliceHilbert" => YangMillsMassGap.G5C2.SliceHilbertG G

local notation "slices" => YangMillsMassGap.G5C2.slicesG G


variable (G) in
/-- A time-independent spatial gauge transformation. -/
abbrev SGaugeG (L : ℕ) := SSite L → SU2

local notation "SGauge" => SGaugeG G

variable {L : ℕ} [NeZero L]

/-! ## The action on slices and temporal links -/

variable (G) in
/-- `(V^g)_{y,k} = g_y V_{y,k} g_{y+e_k}⁻¹`. -/
def sGaugeG (g : SGauge L) (V : SConfig L) : SConfig L :=
  fun e => g e.1 * V e * (g (sshift e.1 e.2))⁻¹

local notation "sGauge" => sGaugeG G

variable (G) in
/-- `(W^g)_y = g_y W_y g_y⁻¹`. -/
def tGaugeG (g : SGauge L) (W : TConfig L) : TConfig L :=
  fun y => g y * W y * (g y)⁻¹

local notation "tGauge" => tGaugeG G

theorem reTr_conj (g u : SU2) : reTr (g * u * g⁻¹) = reTr u := by
  unfold reTrG
  simp only [Submonoid.coe_mul]
  rw [Matrix.trace_mul_cycle]
  have h_inv : ((g⁻¹ : SU2) : Matrix (Fin d) (Fin d) ℂ) * (g : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel]
    rfl
  rw [h_inv, Matrix.one_mul]

omit [NeZero L] in
theorem sshift_comm (y : SSite L) (k l : Fin 3) :
    sshift (sshift y k) l = sshift (sshift y l) k := by
  funext j
  simp only [sshift]
  ring

omit [NeZero L] in
theorem sHol_gauge (g : SGauge L) (V : SConfig L) (q : SPlaq L) :
    sHol (sGauge g V) q = g q.1 * sHol V q * (g q.1)⁻¹ := by
  simp only [sHol, sGaugeG]
  rw [sshift_comm q.1 q.2.1.1 q.2.1.2]
  group

theorem sAction_gauge (g : SGauge L) (V : SConfig L) : sAction (sGauge g V) = sAction V := by
  unfold sAction
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sHol_gauge, reTr_conj]

omit [NeZero L] in
theorem tTerm_gauge (g : SGauge L) (V V' : SConfig L) (W : TConfig L) (e : SLink L) :
    tTerm (sGauge g V) (sGauge g V') (tGauge g W) e = tTerm V V' W e := by
  unfold tTerm
  have h : tGauge g W e.1 * sGauge g V' e * (tGauge g W (sshift e.1 e.2))⁻¹ * (sGauge g V e)⁻¹ =
      g e.1 * (W e.1 * V' e * (W (sshift e.1 e.2))⁻¹ * (V e)⁻¹) * (g e.1)⁻¹ := by
    simp only [tGaugeG, sGaugeG]
    group
  rw [h, reTr_conj]

theorem tAction_gauge (g : SGauge L) (V V' : SConfig L) (W : TConfig L) :
    tAction (sGauge g V) (sGauge g V') (tGauge g W) = tAction V V' W := by
  unfold tAction
  exact Finset.sum_congr rfl fun e _ => tTerm_gauge g V V' W e

/-! ## Invariance of the Haar measures -/

omit [NeZero L] in
theorem measurable_sGauge (g : SGauge L) : Measurable (sGauge g) :=
  measurable_pi_lambda _ fun e =>
    ((continuous_const.mul continuous_id).mul continuous_const).measurable.comp
      (measurable_pi_apply e)

omit [NeZero L] in
theorem measurable_tGauge (g : SGauge L) : Measurable (tGauge g) :=
  measurable_pi_lambda _ fun y =>
    ((continuous_const.mul continuous_id).mul continuous_const).measurable.comp
      (measurable_pi_apply y)

theorem sHaar_map_gauge (g : SGauge L) : ((YangMillsMassGap.G5C2.sHaarG G (L := L))).map (sGauge g) = sHaar := by
  have hf : ∀ e : SLink L,
      AEMeasurable (fun u : SU2 => g e.1 * u * (g (sshift e.1 e.2))⁻¹) haarSU2 :=
    fun e => ((continuous_const.mul continuous_id).mul continuous_const).measurable.aemeasurable
  have hact : (sGauge g : SConfig L → SConfig L) =
      fun V e => (fun u : SU2 => g e.1 * u * (g (sshift e.1 e.2))⁻¹) (V e) := rfl
  unfold sHaarG
  rw [hact, Measure.pi_map_pi hf]
  congr 1
  funext e
  exact haarSU2_map_mul_mul _ _

theorem tHaar_map_gauge (g : SGauge L) : ((YangMillsMassGap.G5C2.tHaarG G (L := L))).map (tGauge g) = tHaar := by
  have hf : ∀ y : SSite L, AEMeasurable (fun u : SU2 => g y * u * (g y)⁻¹) haarSU2 :=
    fun y => ((continuous_const.mul continuous_id).mul continuous_const).measurable.aemeasurable
  have hact : (tGauge g : TConfig L → TConfig L) =
      fun W y => (fun u : SU2 => g y * u * (g y)⁻¹) (W y) := rfl
  unfold tHaarG
  rw [hact, Measure.pi_map_pi hf]
  congr 1
  funext y
  exact haarSU2_map_mul_mul _ _

theorem mp_sGauge (g : SGauge L) : MeasurePreserving (sGauge g) ((YangMillsMassGap.G5C2.sHaarG G (L := L))) sHaar :=
  ⟨measurable_sGauge g, sHaar_map_gauge g⟩

/-! ## Invariance of the transfer kernel -/

theorem integral_temporal_gauge (β : ℝ) (g : SGauge L) (V V' : SConfig L) :
    ∫ W, Real.exp (-β * tAction (sGauge g V) (sGauge g V') W) ∂((YangMillsMassGap.G5C2.tHaarG G (L := L))) =
      ∫ W, Real.exp (-β * tAction V V' W) ∂((YangMillsMassGap.G5C2.tHaarG G (L := L))) := by
  have hc : Continuous fun W : TConfig L => Real.exp (-β * tAction (sGauge g V) (sGauge g V') W) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_tAction _ _))
  have h := integral_map (μ := (YangMillsMassGap.G5C2.tHaarG G (L := L))) (measurable_tGauge g).aemeasurable
    hc.aestronglyMeasurable
  rw [tHaar_map_gauge] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  show Real.exp (-β * tAction (sGauge g V) (sGauge g V') (tGauge g W)) =
    Real.exp (-β * tAction V V' W)
  rw [tAction_gauge]

/-- **`K_β(V^g, V'^g) = K_β(V, V')`.** -/
theorem kernel_gauge (β : ℝ) (g : SGauge L) (V V' : SConfig L) :
    kernel β (sGauge g V) (sGauge g V') = kernel β V V' := by
  unfold kernel
  rw [sAction_gauge, sAction_gauge, integral_temporal_gauge]

/-! ## The unitary action on `L²` -/

/-- `(U_g f)(V) = f(V^g)`. -/
def gaugeOp (g : SGauge L) : SliceHilbert L →ₗᵢ[ℂ] SliceHilbert L :=
  Lp.compMeasurePreservingₗᵢ ℂ (sGauge g) (mp_sGauge g)

theorem coeFn_gaugeOp (g : SGauge L) (f : SliceHilbert L) :
    ⇑(gaugeOp g f) =ᵐ[(YangMillsMassGap.G5C2.sHaarG G (L := L))] ⇑f ∘ sGauge g :=
  Lp.coeFn_compMeasurePreserving f (mp_sGauge g)

theorem gaugeOp_inner (g : SGauge L) (f f' : SliceHilbert L) :
    inner ℂ (gaugeOp g f) (gaugeOp g f') = inner ℂ f f' :=
  LinearIsometry.inner_map_map _ _ _

omit [NeZero L] in
theorem sGauge_inv_left (g : SGauge L) (V : SConfig L) :
    sGauge g (sGauge (fun y => (g y)⁻¹) V) = V := by
  funext e
  simp only [sGaugeG]
  group

omit [NeZero L] in
theorem sGauge_inv_right (g : SGauge L) (V : SConfig L) :
    sGauge (fun y => (g y)⁻¹) (sGauge g V) = V := by
  funext e
  simp only [sGaugeG]
  group

/-- `U_{g⁻¹} U_g = 1`. -/
theorem gaugeOp_inv_left (g : SGauge L) (f : SliceHilbert L) :
    gaugeOp (fun y => (g y)⁻¹) (gaugeOp g f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_gaugeOp (fun y => (g y)⁻¹) (gaugeOp g f),
    (mp_sGauge (fun y => (g y)⁻¹)).quasiMeasurePreserving.ae_eq (coeFn_gaugeOp g f)]
    with V e1 e2
  rw [e1, e2]
  simp only [Function.comp_apply, sGauge_inv_left]

/-- `U_g U_{g⁻¹} = 1`. -/
theorem gaugeOp_inv_right (g : SGauge L) (f : SliceHilbert L) :
    gaugeOp g (gaugeOp (fun y => (g y)⁻¹) f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_gaugeOp g (gaugeOp (fun y => (g y)⁻¹) f),
    (mp_sGauge g).quasiMeasurePreserving.ae_eq (coeFn_gaugeOp (fun y => (g y)⁻¹) f)]
    with V e1 e2
  rw [e1, e2]
  simp only [Function.comp_apply, sGauge_inv_right]

/-! ## `T` commutes with the gauge action -/

/-- **`U_g T = T U_g`.** -/
theorem transferOp_gauge {β : ℝ} (hβ : 0 ≤ β) (g : SGauge L) (f : SliceHilbert L) :
    gaugeOp g (transferOp hβ f) = transferOp hβ (gaugeOp g f) := by
  refine Lp.ext ?_
  have h1 : ⇑(gaugeOp g (transferOp hβ f)) =ᵐ[(YangMillsMassGap.G5C2.sHaarG G (L := L))]
      fun V => applyFun β f (sGauge g V) := by
    filter_upwards [coeFn_gaugeOp g (transferOp hβ f),
      (mp_sGauge g).quasiMeasurePreserving.ae_eq (coeFn_transferOp hβ f)] with V e1 e2
    rw [e1]
    exact e2
  have h2 : ∀ V, applyFun β f (sGauge g V) = applyFun β (gaugeOp g f) V := by
    intro V
    have hφ : AEStronglyMeasurable (fun V' => (kernel β (sGauge g V) V' : ℂ) * f V')
        (((YangMillsMassGap.G5C2.sHaarG G (L := L))).map (sGauge g)) := by
      rw [sHaar_map_gauge]
      exact (integrable_kernel_mul hβ (sGauge g V) f).aestronglyMeasurable
    have hm := integral_map (measurable_sGauge g).aemeasurable hφ
    rw [sHaar_map_gauge] at hm
    show ∫ V', (kernel β (sGauge g V) V' : ℂ) * f V' ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) =
      ∫ V', (kernel β V V' : ℂ) * (gaugeOp g f) V' ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))
    rw [hm]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gaugeOp g f] with V' hV'
    rw [hV', kernel_gauge, Function.comp_apply]
  filter_upwards [h1, coeFn_transferOp hβ (gaugeOp g f)] with V e1 e2
  rw [e1, e2, h2]

/-! ## The ground state is gauge invariant -/

/-- **Simplicity of `λ₀`, for a given ground state**: every eigenvector of `λ₀` is a multiple of
`e`, if `e` is a unit eigenvector of `λ₀` with a gap bound on `e^⊥`. -/
theorem eigen_eq_smul_ground {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert L} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • e) {lam1 : ℝ}
    (hlt : lam1 < ‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖)
    (hbd : ∀ f : SliceHilbert L, inner ℂ e f = 0 →
      RCLike.re (inner ℂ (transferOp hβ f) f) ≤ lam1 * ‖f‖ ^ 2)
    (f : SliceHilbert L) (hf : transferOp hβ f = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • f) :
    f = inner ℂ e f • e := by
  obtain ⟨g, hg⟩ : ∃ g : SliceHilbert L, g = f - inner ℂ e f • e := ⟨_, rfl⟩
  have hTg : transferOp hβ g = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • g := by
    rw [hg, map_sub, map_smul, hf, he, smul_sub, smul_comm (inner ℂ e f)]
  have heg : inner ℂ e g = 0 := by
    rw [hg, inner_sub_right, inner_smul_right, inner_self_one he1, mul_one, sub_self]
  have h1 := hbd g heg
  rw [hTg, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq] at h1
  have hg0 : ‖g‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖g‖]) (sq_nonneg _)
  have hgz : g = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hg0)
  rw [hg, sub_eq_zero] at hgz
  exact hgz

/-- **Gauge invariance of the ground state**: the unit eigenvector `e` of `λ₀ = ‖T‖`, real and
strictly positive almost everywhere, satisfies `U_g e = e`, i.e. `e(V^g) = e(V)` for a.e. `V`, for
every time-independent spatial gauge transformation `g`. -/
theorem ground_state_gauge_invariant {β : ℝ} (hβ : 0 ≤ β) :
    ∃ e : SliceHilbert L, ‖e‖ = 1 ∧
      transferOp hβ e = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • e ∧
      (∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), 0 < (e V).re ∧ (e V).im = 0) ∧
      ∀ g : SGauge L, gaugeOp g e = e := by
  obtain ⟨-, e, he1, he, hepos, lam1, -, hlt, hbd⟩ := transferOp_spectral_gap (L := L) hβ
  refine ⟨e, he1, he, hepos, fun g => ?_⟩
  have hUe : transferOp hβ (gaugeOp g e) = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • gaugeOp g e := by
    rw [← transferOp_gauge hβ g e, he, map_smul]
  obtain ⟨c, hcs⟩ : ∃ c : ℂ, gaugeOp g e = c • e :=
    ⟨_, eigen_eq_smul_ground hβ he1 he hlt hbd _ hUe⟩
  have hnorm : ‖c‖ = 1 := by
    have h := congrArg norm hcs
    rw [LinearIsometry.norm_map, norm_smul, he1, mul_one] at h
    exact h.symm
  have hpos' : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), 0 < (e (sGauge g V)).re ∧ (e (sGauge g V)).im = 0 :=
    (mp_sGauge g).quasiMeasurePreserving.ae hepos
  have hae : ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), e (sGauge g V) = c * e V ∧
      (0 < (e V).re ∧ (e V).im = 0) ∧ (0 < (e (sGauge g V)).re ∧ (e (sGauge g V)).im = 0) := by
    filter_upwards [coeFn_gaugeOp g e, Lp.coeFn_smul c e, hepos, hpos'] with V e1 e2 e3 e4
    refine ⟨?_, e3, e4⟩
    have h := e1.symm.trans
      ((congrArg (fun h : SliceHilbert L => (h : SConfig L → ℂ) V) hcs).trans e2)
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h
  obtain ⟨V, hV, ⟨ha, hai⟩, ⟨hb, hbi⟩⟩ := hae.exists
  have hre := congrArg Complex.re hV
  have him := congrArg Complex.im hV
  rw [Complex.mul_re, hai] at hre
  rw [Complex.mul_im, hai, hbi] at him
  have hcim : c.im = 0 := by
    have h : c.im * (e V).re = 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_right ha.ne'
  have hcre : 0 < c.re := by nlinarith
  have hc : c = (c.re : ℂ) := Complex.ext rfl (by simp [hcim])
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcre] at hnorm
  have hc1 : c = 1 := Complex.ext (by simpa using hnorm) (by simp [hcim])
  rw [hcs, hc1, one_smul]

/-- The ground state is gauge invariant pointwise: `e(V^g) = e(V)` for a.e. `V`. -/
theorem ground_state_gauge_invariant_ae {β : ℝ} (hβ : 0 ≤ β) :
    ∃ e : SliceHilbert L, ‖e‖ = 1 ∧
      transferOp hβ e = (‖(YangMillsMassGap.G5C2.transferOpG G (L := L)) hβ‖ : ℂ) • e ∧
      (∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), 0 < (e V).re ∧ (e V).im = 0) ∧
      ∀ g : SGauge L, ∀ᵐ V ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))), e (sGauge g V) = e V := by
  obtain ⟨e, he1, he, hepos, hinv⟩ := ground_state_gauge_invariant (L := L) hβ
  refine ⟨e, he1, he, hepos, fun g => ?_⟩
  filter_upwards [coeFn_gaugeOp g e] with V hV
  rw [hinv g] at hV
  exact hV.symm

end YangMillsMassGap.G5C2
