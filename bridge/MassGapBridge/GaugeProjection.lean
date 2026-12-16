import MassGapBridge.TransferKernel

/-!
# MassGapBridge.GaugeProjection — Phase 2.1b (gauge projection of the transfer operator)

For the **rectangular** (`R5`) Wilson transfer operator used by `TransferKernel.lean`:

* §1 (port of the cubic `G5C2_Gauge` to `R5`, same proofs): time-independent spatial gauge
  transformations `h : SSite S → G`, `V^h_{y,k} = h_y V_{y,k} h_{y+e_k}⁻¹` (`sGauge`); the spatial
  action is invariant (`sAction_gauge`); the slice Haar measure is invariant (`mp_sGauge`);
  the unitary action `U_h f = f ∘ sGauge h` on `L²` (`gaugeOp`) with `U_k U_h = U_{h k}`.
* §2 **Unilateral invariance of the kernel** (new; commutation is *not* used):
  the temporal plaquette satisfies `tTerm V (V'^h) W = tTerm V V' (W·h)` (`tTerm_gauge_right`),
  and `W ↦ W·h` preserves the temporal Haar measure, so `K(V, V'^h) = K(V, V')`
  (`kernel_gauge_right`); by symmetry of the kernel, `K(V^h, V') = K(V, V')`
  (`kernel_gauge_left`).
* §3 **The gauge projector** `P_G` (`gaugeProj`): the orthogonal projection onto the closed
  subspace `phys` of gauge-invariant vectors. It is self-adjoint, idempotent, a contraction, with
  range exactly `phys`. **Haar-average formula** (`inner_gaugeProj`): for all `f, x`,
  `⟪P_G f, x⟫ = ∫ ⟪U_h f, x⟫ dH(h)` (`H` = product Haar measure on gauge transformations),
  i.e. `P_G f = ∫ U_h f dH(h)` as a weak integral, which is the formula
  `(P_G f)(V) = ∫ f(V^h) dH(h)` tested against every `x ∈ L²`. Measurability in `h` is proved by
  Fubini (the action map `(h, V) ↦ V^h` is measure-preserving from `H ⊗ sHaar` to `sHaar`);
  the averaged vector is obtained by the Riesz representation theorem.
* §4 **Operator identities**: `P_G T = T`, `T P_G = T`, `T = P_G T P_G` (`T` symmetric,
  `P_G` symmetric, and range `T ⊆ phys` by `kernel_gauge_left`); the same for any real multiple
  of `T`, in particular for `K = ‖T‖⁻¹ T`. Every eigenvector of nonzero eigenvalue is gauge
  invariant; `T` vanishes on `physᗮ`; in any eigenbasis the diagonal entries of positive powers
  of `T` vanish at non-invariant basis vectors.
* §5 The concrete operators `transferAt`/`kernelAt` of `TransferKernel.lean`, and the combination
  with `transferKernel_of_seed` (the gauge statements use no seed hypothesis).

Lattice statement only; nothing about infinite volume or the continuum.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace MassGapBridge.Gauge

open YangMillsMassGap

variable {d : ℕ} {G : G5A.UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

local notation "SU" => G.carrier
local notation "SConfig" => R5.SConfigG G
local notation "TConfig" => R5.TConfigG G
local notation "haarSU" => G5B.haarG G
local notation "SliceHilbert" => R5.SliceHilbertG G

/-! ## 1. Gauge transformations of a rectangular slice -/

variable (G S) in
/-- A time-independent spatial gauge transformation. -/
abbrev SGauge := R5.SSite S → G.carrier

/-- `(V^h)_{y,k} = h_y V_{y,k} h_{y+e_k}⁻¹`. -/
def sGauge (h : SGauge G S) (V : SConfig S) : SConfig S :=
  fun e => h e.1 * V e * (h (R5.sshift e.1 e.2))⁻¹

theorem reTr_conj (g u : SU) : R5.reTrG G (g * u * g⁻¹) = R5.reTrG G u := by
  unfold R5.reTrG
  simp only [Submonoid.coe_mul]
  rw [Matrix.trace_mul_cycle]
  have h_inv : ((g⁻¹ : SU) : Matrix (Fin d) (Fin d) ℂ) * (g : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel]
    rfl
  rw [h_inv, Matrix.one_mul]

theorem sHol_gauge (h : SGauge G S) (V : SConfig S) (q : R5.SPlaq S) :
    R5.sHol (sGauge h V) q = h q.1 * R5.sHol V q * (h q.1)⁻¹ := by
  simp only [R5.sHol, sGauge]
  rw [R5.sshift_comm' q.1 q.2.1.1 q.2.1.2]
  group

theorem sAction_gauge (h : SGauge G S) (V : SConfig S) :
    R5.sActionG G (sGauge h V) = R5.sActionG G V := by
  unfold R5.sActionG
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sHol_gauge, reTr_conj]

omit [∀ k, NeZero (S k)] in
theorem measurable_sGauge (h : SGauge G S) : Measurable (sGauge h) :=
  measurable_pi_lambda _ fun e =>
    ((continuous_const.mul continuous_id).mul continuous_const).measurable.comp
      (measurable_pi_apply e)

theorem sHaar_map_gauge (h : SGauge G S) :
    (R5.sHaarG G (S := S)).map (sGauge h) = R5.sHaarG G (S := S) := by
  have hf : ∀ e : R5.SLink S,
      AEMeasurable (fun u : SU => h e.1 * u * (h (R5.sshift e.1 e.2))⁻¹) haarSU :=
    fun e => ((continuous_const.mul continuous_id).mul continuous_const).measurable.aemeasurable
  have hact : (sGauge h : SConfig S → SConfig S) =
      fun V e => (fun u : SU => h e.1 * u * (h (R5.sshift e.1 e.2))⁻¹) (V e) := rfl
  unfold R5.sHaarG
  rw [hact, Measure.pi_map_pi hf]
  congr 1
  funext e
  exact G5B.haarSU2_map_mul_mul _ _

theorem mp_sGauge (h : SGauge G S) :
    MeasurePreserving (sGauge h) (R5.sHaarG G (S := S)) (R5.sHaarG G (S := S)) :=
  ⟨measurable_sGauge h, sHaar_map_gauge h⟩

omit [∀ k, NeZero (S k)] in
theorem sGauge_mul (h k : SGauge G S) (V : SConfig S) :
    sGauge h (sGauge k V) = sGauge (h * k) V := by
  funext e
  simp only [sGauge, Pi.mul_apply]
  group

omit [∀ k, NeZero (S k)] in
theorem sGauge_one (V : SConfig S) : sGauge (1 : SGauge G S) V = V := by
  funext e
  simp [sGauge]

/-- `(U_h f)(V) = f(V^h)`, a linear isometry of `L²(sHaar)`. -/
def gaugeOp (h : SGauge G S) : SliceHilbert S →ₗᵢ[ℂ] SliceHilbert S :=
  Lp.compMeasurePreservingₗᵢ ℂ (sGauge h) (mp_sGauge h)

theorem coeFn_gaugeOp (h : SGauge G S) (f : SliceHilbert S) :
    ⇑(gaugeOp h f) =ᵐ[R5.sHaarG G (S := S)] ⇑f ∘ sGauge h :=
  Lp.coeFn_compMeasurePreserving f (mp_sGauge h)

theorem gaugeOp_gaugeOp (h k : SGauge G S) (f : SliceHilbert S) :
    gaugeOp k (gaugeOp h f) = gaugeOp (h * k) f := by
  apply Lp.ext
  have h1 := coeFn_gaugeOp k (gaugeOp h f)
  have h2 := (mp_sGauge k).quasiMeasurePreserving.ae_eq_comp (coeFn_gaugeOp h f)
  have h3 := coeFn_gaugeOp (h * k) f
  filter_upwards [h1, h2, h3] with V e1 e2 e3
  rw [e1, e2, e3]
  simp only [Function.comp_apply, sGauge_mul]

theorem gaugeOp_one (f : SliceHilbert S) : gaugeOp (1 : SGauge G S) f = f := by
  apply Lp.ext
  filter_upwards [coeFn_gaugeOp (1 : SGauge G S) f] with V e
  rw [e]
  simp only [Function.comp_apply, sGauge_one]

theorem gaugeOp_inv_cancel (k : SGauge G S) (x : SliceHilbert S) :
    gaugeOp k (gaugeOp k⁻¹ x) = x := by
  rw [gaugeOp_gaugeOp, inv_mul_cancel, gaugeOp_one]

theorem gaugeOp_inner (h : SGauge G S) (f x : SliceHilbert S) :
    ⟪gaugeOp h f, gaugeOp h x⟫_ℂ = ⟪f, x⟫_ℂ :=
  (gaugeOp h).inner_map_map f x

/-! ## 2. Unilateral gauge invariance of the R5 transfer kernel -/

omit [∀ k, NeZero (S k)] in
/-- The temporal plaquette: `W_y (V'^h)_{y,k} W_{y+k}⁻¹ V_{y,k}⁻¹
= (W_y h_y) V'_{y,k} (W_{y+k} h_{y+k})⁻¹ V_{y,k}⁻¹`. -/
theorem tTerm_gauge_right (h : SGauge G S) (V V' : SConfig S) (W : TConfig S)
    (e : R5.SLink S) :
    R5.tTerm V (sGauge h V') W e = R5.tTerm V V' (fun y => W y * h y) e := by
  unfold R5.tTerm
  have hm : W e.1 * sGauge h V' e * (W (R5.sshift e.1 e.2))⁻¹ * (V e)⁻¹ =
      W e.1 * h e.1 * V' e * (W (R5.sshift e.1 e.2) * h (R5.sshift e.1 e.2))⁻¹ * (V e)⁻¹ := by
    simp only [sGauge]
    group
  rw [hm]

/-- Right translation `W ↦ W·h` preserves the temporal Haar measure. -/
theorem tHaar_map_right (h : SGauge G S) :
    (R5.tHaarG G (S := S)).map (fun W y => W y * h y) = R5.tHaarG G (S := S) := by
  have hf : ∀ y : R5.SSite S, AEMeasurable (fun u : SU => u * h y) haarSU :=
    fun y => (continuous_mul_const (h y)).measurable.aemeasurable
  have hact : (fun W y => W y * h y : TConfig S → TConfig S) =
      fun W y => (fun u : SU => u * h y) (W y) := rfl
  unfold R5.tHaarG
  rw [hact, Measure.pi_map_pi hf]
  congr 1
  funext y
  exact G5B.haarSU2_map_mul_right _

theorem integral_temporal_right (β : ℝ) (h : SGauge G S) (V V' : SConfig S) :
    ∫ W, Real.exp (-β * R5.tAction V (sGauge h V') W) ∂(R5.tHaarG G (S := S)) =
      ∫ W, Real.exp (-β * R5.tAction V V' W) ∂(R5.tHaarG G (S := S)) := by
  have hm : Measurable (fun W y => W y * h y : TConfig S → TConfig S) :=
    measurable_pi_lambda _ fun y =>
      (continuous_mul_const (h y)).measurable.comp (measurable_pi_apply y)
  have hc : Continuous fun W : TConfig S => Real.exp (-β * R5.tAction V V' W) :=
    Real.continuous_exp.comp (continuous_const.mul (R5.continuous_tAction V V'))
  have hI := integral_map (μ := R5.tHaarG G (S := S)) hm.aemeasurable hc.aestronglyMeasurable
  rw [tHaar_map_right] at hI
  rw [hI]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  simp only [R5.tAction, tTerm_gauge_right]

/-- **`K_β(V, V'^h) = K_β(V, V')`** (gauge transformation of one argument only). -/
theorem kernel_gauge_right (β : ℝ) (h : SGauge G S) (V V' : SConfig S) :
    R5.kernel (G := G) β V (sGauge h V') = R5.kernel β V V' := by
  unfold R5.kernel
  rw [sAction_gauge, integral_temporal_right]

/-- **`K_β(V^h, V') = K_β(V, V')`**, from the symmetry of the kernel. -/
theorem kernel_gauge_left (β : ℝ) (h : SGauge G S) (V V' : SConfig S) :
    R5.kernel (G := G) β (sGauge h V) V' = R5.kernel β V V' := by
  rw [R5.kernel_symm, kernel_gauge_right, R5.kernel_symm]

/-! ## 3. The gauge projector -/

variable (G S) in
/-- The closed subspace of gauge-invariant vectors. -/
def phys : Submodule ℂ (SliceHilbert S) :=
  ⨅ h : SGauge G S, LinearMap.ker ((gaugeOp h).toLinearMap - LinearMap.id)

theorem mem_phys {f : SliceHilbert S} : f ∈ phys G S ↔ ∀ h : SGauge G S, gaugeOp h f = f := by
  simp [phys, Submodule.mem_iInf, sub_eq_zero]

theorem isClosed_phys : IsClosed (phys G S : Set (SliceHilbert S)) := by
  have hs : (phys G S : Set (SliceHilbert S)) =
      ⋂ h : SGauge G S, {f | gaugeOp h f = f} := by
    ext f
    simp only [SetLike.mem_coe, mem_phys, Set.mem_iInter, Set.mem_setOf_eq]
  rw [hs]
  exact isClosed_iInter fun h => isClosed_eq (gaugeOp h).continuous continuous_id

instance : CompleteSpace (phys G S) := isClosed_phys.completeSpace_coe

variable (G S) in
/-- **The gauge projector** `P_G`: orthogonal projection onto the gauge-invariant subspace. -/
def gaugeProj : SliceHilbert S →L[ℂ] SliceHilbert S := (phys G S).starProjection

theorem gaugeProj_mem (f : SliceHilbert S) : gaugeProj G S f ∈ phys G S :=
  Submodule.coe_mem _

theorem gaugeProj_eq_self_iff {f : SliceHilbert S} : gaugeProj G S f = f ↔ f ∈ phys G S :=
  Submodule.starProjection_eq_self_iff

/-- `P_G` is self-adjoint. -/
theorem gaugeProj_isSymmetric : (gaugeProj G S).IsSymmetric :=
  Submodule.starProjection_isSymmetric _

/-- `P_G² = P_G`. -/
theorem gaugeProj_idem (f : SliceHilbert S) : gaugeProj G S (gaugeProj G S f) = gaugeProj G S f :=
  gaugeProj_eq_self_iff.2 (gaugeProj_mem f)

/-- `‖P_G‖ ≤ 1`. -/
theorem gaugeProj_norm_le : ‖gaugeProj G S‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

/-- The range of `P_G` is exactly the gauge-invariant subspace. -/
theorem range_gaugeProj : Set.range (gaugeProj G S) = (phys G S : Set (SliceHilbert S)) := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩; exact gaugeProj_mem g
  · intro hf; exact ⟨f, gaugeProj_eq_self_iff.2 hf⟩

/-! ### The Haar-average formula -/

variable (G S) in
/-- Product Haar measure on gauge transformations. -/
def gHaar : Measure (SGauge G S) := Measure.pi fun _ : R5.SSite S => haarSU

instance : IsProbabilityMeasure (gHaar G S) := by
  unfold gHaar; infer_instance

theorem gHaar_map_mul_right (k : SGauge G S) :
    (gHaar G S).map (fun h => h * k) = gHaar G S := by
  have hf : ∀ y : R5.SSite S, AEMeasurable (fun u : SU => u * k y) haarSU :=
    fun y => (continuous_mul_const (k y)).measurable.aemeasurable
  have hact : (fun h => h * k : SGauge G S → SGauge G S) =
      fun h y => (fun u : SU => u * k y) (h y) := rfl
  unfold gHaar
  rw [hact, Measure.pi_map_pi hf]
  congr 1
  funext y
  exact G5B.haarSU2_map_mul_right _

theorem measurable_gaugeAct :
    Measurable (fun p : SGauge G S × SConfig S => sGauge p.1 p.2) := by
  refine measurable_pi_lambda _ fun e => ?_
  have hc : Continuous (fun p : SGauge G S × SConfig S =>
      p.1 e.1 * p.2 e * (p.1 (R5.sshift e.1 e.2))⁻¹) := by fun_prop
  exact hc.measurable

/-- The action map `(h, V) ↦ V^h` is measure-preserving from `H ⊗ sHaar` to `sHaar`. -/
theorem mp_gaugeAct :
    MeasurePreserving (fun p : SGauge G S × SConfig S => sGauge p.1 p.2)
      ((gHaar G S).prod (R5.sHaarG G (S := S))) (R5.sHaarG G (S := S)) := by
  refine ⟨measurable_gaugeAct, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_gaugeAct hs, Measure.prod_apply (measurable_gaugeAct hs)]
  have hpre : ∀ h : SGauge G S,
      (R5.sHaarG G (S := S)) (Prod.mk h ⁻¹' ((fun p : SGauge G S × SConfig S =>
        sGauge p.1 p.2) ⁻¹' s)) = (R5.sHaarG G (S := S)) s := fun h =>
    (mp_sGauge h).measure_preimage hs.nullMeasurableSet
  simp only [hpre, lintegral_const, measure_univ, mul_one]

/-- `h ↦ ⟪U_h f, x⟫` is a.e. strongly measurable (Fubini). -/
theorem aestronglyMeasurable_inner_gaugeOp (f x : SliceHilbert S) :
    AEStronglyMeasurable (fun h : SGauge G S => ⟪gaugeOp h f, x⟫_ℂ) (gHaar G S) := by
  have hf : AEStronglyMeasurable
      (fun p : SGauge G S × SConfig S => (f : SConfig S → ℂ) (sGauge p.1 p.2))
      ((gHaar G S).prod (R5.sHaarG G (S := S))) :=
    (Lp.aestronglyMeasurable f).comp_measurePreserving mp_gaugeAct
  have hx : AEStronglyMeasurable (fun p : SGauge G S × SConfig S => (x : SConfig S → ℂ) p.2)
      ((gHaar G S).prod (R5.sHaarG G (S := S))) :=
    (Lp.aestronglyMeasurable x).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hF0 : AEStronglyMeasurable
      (fun p : SGauge G S × SConfig S => ⟪(f : SConfig S → ℂ) (sGauge p.1 p.2), (x : SConfig S → ℂ) p.2⟫_ℂ)
      ((gHaar G S).prod (R5.sHaarG G (S := S))) := hf.inner hx
  have hF := hF0.integral_prod_right'
  refine hF.congr (Filter.Eventually.of_forall fun h => ?_)
  simp only
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gaugeOp h f] with V hV
  rw [hV, Function.comp_apply]

theorem norm_inner_gaugeOp_le (h : SGauge G S) (f x : SliceHilbert S) :
    ‖⟪gaugeOp h f, x⟫_ℂ‖ ≤ ‖f‖ * ‖x‖ := by
  have := norm_inner_le_norm (𝕜 := ℂ) (gaugeOp h f) x
  rwa [LinearIsometry.norm_map] at this

theorem integrable_inner_gaugeOp (f x : SliceHilbert S) :
    Integrable (fun h : SGauge G S => ⟪gaugeOp h f, x⟫_ℂ) (gHaar G S) :=
  Integrable.of_bound (aestronglyMeasurable_inner_gaugeOp f x) (‖f‖ * ‖x‖)
    (Filter.Eventually.of_forall fun h => norm_inner_gaugeOp_le h f x)

/-- The bounded linear functional `x ↦ ∫ ⟪U_h f, x⟫ dH(h)`. -/
def avgFunctional (f : SliceHilbert S) : StrongDual ℂ (SliceHilbert S) :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ h, ⟪gaugeOp h f, x⟫_ℂ ∂(gHaar G S)
      map_add' := fun x y => by
        simp only [inner_add_right]
        exact integral_add (integrable_inner_gaugeOp f x) (integrable_inner_gaugeOp f y)
      map_smul' := fun c x => by
        simp only [inner_smul_right, RingHom.id_apply, smul_eq_mul]
        exact integral_const_mul c _ }
    (‖f‖) fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h := norm_integral_le_of_norm_le_const (μ := gHaar G S)
        (Filter.Eventually.of_forall fun h => norm_inner_gaugeOp_le h f x)
      simpa [measure_univ] using h

/-- The Haar average of `f`, as a vector (Riesz representative of `avgFunctional f`). -/
def avg (f : SliceHilbert S) : SliceHilbert S :=
  (InnerProductSpace.toDual ℂ (SliceHilbert S)).symm (avgFunctional f)

theorem inner_avg (f x : SliceHilbert S) :
    ⟪avg f, x⟫_ℂ = ∫ h, ⟪gaugeOp h f, x⟫_ℂ ∂(gHaar G S) := by
  rw [avg, InnerProductSpace.toDual_symm_apply]
  rfl

theorem avg_mem_phys (f : SliceHilbert S) : avg f ∈ phys G S := by
  refine mem_phys.2 fun k => ?_
  refine ext_inner_right ℂ fun x => ?_
  have h1 : ⟪gaugeOp k (avg f), x⟫_ℂ = ⟪avg f, gaugeOp k⁻¹ x⟫_ℂ := by
    conv_lhs => rw [← gaugeOp_inv_cancel k x]
    exact gaugeOp_inner k _ _
  have h2 : ∀ h : SGauge G S, ⟪gaugeOp h f, gaugeOp k⁻¹ x⟫_ℂ = ⟪gaugeOp (h * k) f, x⟫_ℂ := by
    intro h
    rw [← gaugeOp_inner k, gaugeOp_gaugeOp, gaugeOp_inv_cancel]
  have hm : Measurable (fun h : SGauge G S => h * k) := measurable_mul_const k
  have h3 : ∫ h, ⟪gaugeOp (h * k) f, x⟫_ℂ ∂(gHaar G S) = ∫ h, ⟪gaugeOp h f, x⟫_ℂ ∂(gHaar G S) := by
    have hI := integral_map (μ := gHaar G S) hm.aemeasurable
      (f := fun h : SGauge G S => ⟪gaugeOp h f, x⟫_ℂ)
      (by rw [gHaar_map_mul_right]; exact aestronglyMeasurable_inner_gaugeOp f x)
    rw [gHaar_map_mul_right] at hI
    exact hI.symm
  rw [h1, inner_avg, inner_avg]
  simp only [h2]
  exact h3

theorem inner_sub_avg_eq_zero (f w : SliceHilbert S) (hw : w ∈ phys G S) :
    ⟪f - avg f, w⟫_ℂ = 0 := by
  have hconst : ∀ h : SGauge G S, ⟪gaugeOp h f, w⟫_ℂ = ⟪f, w⟫_ℂ := by
    intro h
    conv_lhs => rw [← mem_phys.1 hw h]
    exact gaugeOp_inner h f w
  rw [inner_sub_left, inner_avg]
  simp only [hconst, integral_const, one_smul, probReal_univ, sub_self]

/-- **`P_G` is the Haar average of the gauge action.** -/
theorem gaugeProj_eq_avg (f : SliceHilbert S) : gaugeProj G S f = avg f :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero (avg_mem_phys f)
    (inner_sub_avg_eq_zero f)

/-- **Haar-average formula**: `⟪P_G f, x⟫ = ∫ ⟪U_h f, x⟫ dH(h)` for all `f, x ∈ L²`,
i.e. `P_G f = ∫ f(·^h) dH(h)` as a weak integral. -/
theorem inner_gaugeProj (f x : SliceHilbert S) :
    ⟪gaugeProj G S f, x⟫_ℂ = ∫ h, ⟪gaugeOp h f, x⟫_ℂ ∂(gHaar G S) := by
  rw [gaugeProj_eq_avg, inner_avg]

/-! ## 4. Operator identities for the transfer operator -/

local notation "T" => R5.transferOpG G (S := S)

/-- `U_h T = T`: the range of `T` is gauge invariant (unilateral invariance in the first
argument of the kernel). -/
theorem gaugeOp_transferOp {β : ℝ} (hβ : 0 ≤ β) (h : SGauge G S) (f : SliceHilbert S) :
    gaugeOp h (T hβ f) = T hβ f := by
  apply Lp.ext
  have h1 := coeFn_gaugeOp h (T hβ f)
  have h2 := (mp_sGauge h).quasiMeasurePreserving.ae_eq_comp (R5.coeFn_transferOp hβ f)
  have h3 := R5.coeFn_transferOp hβ f
  filter_upwards [h1, h2, h3] with V e1 e2 e3
  rw [e1, e2, e3]
  simp only [Function.comp_apply, R5.applyFunG, kernel_gauge_left]

theorem transferOp_mem_phys {β : ℝ} (hβ : 0 ≤ β) (f : SliceHilbert S) : T hβ f ∈ phys G S :=
  mem_phys.2 fun h => gaugeOp_transferOp hβ h f

/-- **`P_G T = T`.** -/
theorem gaugeProj_comp_transferOp {β : ℝ} (hβ : 0 ≤ β) : (gaugeProj G S).comp (T hβ) = T hβ :=
  ContinuousLinearMap.ext fun f => gaugeProj_eq_self_iff.2 (transferOp_mem_phys hβ f)

/-- **`T P_G = T`** (adjoint of `P_G T = T`; both operators are symmetric). -/
theorem transferOp_comp_gaugeProj {β : ℝ} (hβ : 0 ≤ β) : (T hβ).comp (gaugeProj G S) = T hβ := by
  refine ContinuousLinearMap.ext fun f => ext_inner_left ℂ fun v => ?_
  have hT := R5.transferOp_isSymmetric (G := G) (S := S) hβ
  have hP := gaugeProj_isSymmetric (G := G) (S := S)
  rw [ContinuousLinearMap.comp_apply]
  calc ⟪v, T hβ (gaugeProj G S f)⟫_ℂ = ⟪T hβ v, gaugeProj G S f⟫_ℂ := (hT v _).symm
    _ = ⟪gaugeProj G S (T hβ v), f⟫_ℂ := (hP _ _).symm
    _ = ⟪T hβ v, f⟫_ℂ := by rw [gaugeProj_eq_self_iff.2 (transferOp_mem_phys hβ v)]
    _ = ⟪v, T hβ f⟫_ℂ := hT v f

/-- **`T = P_G T P_G`.** -/
theorem transferOp_eq_sandwich {β : ℝ} (hβ : 0 ≤ β) :
    T hβ = ((gaugeProj G S).comp (T hβ)).comp (gaugeProj G S) := by
  rw [gaugeProj_comp_transferOp, transferOp_comp_gaugeProj]

/-- `T` vanishes on the orthogonal complement of the gauge-invariant subspace. -/
theorem transferOp_orth_eq_zero {β : ℝ} (hβ : 0 ≤ β) {v : SliceHilbert S}
    (hv : v ∈ (phys G S)ᗮ) : T hβ v = 0 := by
  have h0 : gaugeProj G S v = 0 := (Submodule.starProjection_apply_eq_zero_iff _).2 hv
  have := congrArg (fun A : SliceHilbert S →L[ℂ] SliceHilbert S => A v)
    (transferOp_comp_gaugeProj (G := G) (S := S) hβ)
  simp only [ContinuousLinearMap.comp_apply, h0, map_zero] at this
  exact this.symm

/-- Every eigenvector of `T` with nonzero eigenvalue is gauge invariant. -/
theorem eigen_mem_phys {β : ℝ} (hβ : 0 ≤ β) {v : SliceHilbert S} {c : ℂ}
    (hv : T hβ v = c • v) (hc : c ≠ 0) : v ∈ phys G S := by
  have : v = c⁻¹ • T hβ v := by rw [hv, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [this]
  exact (phys G S).smul_mem _ (transferOp_mem_phys hβ v)

/-- Identities for a real multiple `c T` (in particular the normalized `K = ‖T‖⁻¹ T`). -/
theorem smul_identities {β : ℝ} (hβ : 0 ≤ β) (c : ℂ) :
    (gaugeProj G S).comp (c • T hβ) = c • T hβ ∧ (c • T hβ).comp (gaugeProj G S) = c • T hβ ∧
      c • T hβ = ((gaugeProj G S).comp (c • T hβ)).comp (gaugeProj G S) := by
  have h1 : (gaugeProj G S).comp (c • T hβ) = c • T hβ := by
    rw [ContinuousLinearMap.comp_smul, gaugeProj_comp_transferOp]
  have h2 : (c • T hβ).comp (gaugeProj G S) = c • T hβ := by
    rw [ContinuousLinearMap.smul_comp, transferOp_comp_gaugeProj]
  exact ⟨h1, h2, by rw [h1, h2]⟩

/-- In any eigenbasis of `T`, a basis vector that is **not** gauge invariant has eigenvalue
`0`, so it contributes nothing to the trace of `Tᵗ`, `t ≥ 1`. -/
theorem trace_term_eq_zero_of_not_mem {β : ℝ} (hβ : 0 ≤ β) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) (μ : ι → ℝ)
    (hb : ∀ i, T hβ (b i) = (μ i : ℂ) • b i) {i : ι} (hi : b i ∉ phys G S) {t : ℕ}
    (ht : 1 ≤ t) : ⟪b i, ((T hβ) ^ t) (b i)⟫_ℂ = 0 := by
  have hμ : (μ i : ℂ) = 0 := by
    by_contra hne
    exact hi (eigen_mem_phys hβ (hb i) hne)
  rw [EigenBasis.pow_apply_eigen _ (hb i), hμ, zero_pow (by omega), zero_smul, inner_zero_right]

open Classical in
/-- The trace of `Tᵗ` (`t ≥ 1`) in any eigenbasis runs only over gauge-invariant basis
vectors. -/
theorem trace_eq_phys_trace {β : ℝ} (hβ : 0 ≤ β) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) (μ : ι → ℝ)
    (hb : ∀ i, T hβ (b i) = (μ i : ℂ) • b i) {t : ℕ} (ht : 1 ≤ t) :
    (fun i => ⟪b i, ((T hβ) ^ t) (b i)⟫_ℂ) =
      fun i => if b i ∈ phys G S then ⟪b i, ((T hβ) ^ t) (b i)⟫_ℂ else 0 := by
  funext i
  by_cases hi : b i ∈ phys G S
  · simp only [hi, if_true]
  · simp only [hi, if_false]
    exact trace_term_eq_zero_of_not_mem hβ b μ hb hi ht

/-! ## 5. The concrete operators of `TransferKernel.lean` -/

section Concrete

open YangMills YangMills.Wilson TransferKernel YangMillsMassGap.PublicBridge

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

/-- **Gauge package at `(N, p)`** for `T = transferAt hT N p`, `K = kernelAt hT N p`,
`P_G = gaugeProj` of the slice `(ℤ/n)³`, `n = side C N p`. -/
def GaugePackage (hT : WilsonTrajectory B C) (N p : ℕ) : Prop :=
  (gaugeProj (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p, SeedPublic.side C N p]).comp (transferAt hT N p) = transferAt hT N p ∧
    (transferAt hT N p).comp (gaugeProj (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p, SeedPublic.side C N p]) = transferAt hT N p ∧
    transferAt hT N p = ((gaugeProj (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p, SeedPublic.side C N p]).comp (transferAt hT N p)).comp (gaugeProj (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p, SeedPublic.side C N p]) ∧
    (gaugeProj (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p, SeedPublic.side C N p]).comp (kernelAt hT N p) = kernelAt hT N p ∧
    (kernelAt hT N p).comp (gaugeProj (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p, SeedPublic.side C N p]) = kernelAt hT N p ∧
    kernelAt hT N p = ((gaugeProj (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p, SeedPublic.side C N p]).comp (kernelAt hT N p)).comp (gaugeProj (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p, SeedPublic.side C N p]) ∧
    (∀ v, v ∈ (phys (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p,
        SeedPublic.side C N p])ᗮ → transferAt hT N p v = 0) ∧
    (∀ v (c : ℂ), transferAt hT N p v = c • v → c ≠ 0 →
      v ∈ phys (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p,
        SeedPublic.side C N p]) ∧
    (∀ v, kernelAt hT N p v = v →
      v ∈ phys (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p,
        SeedPublic.side C N p])

/-- The gauge package holds for **every** `(N, p)`; no seed hypothesis is used. -/
theorem gaugePackage (hT : WilsonTrajectory B C) (N p : ℕ) : GaugePackage hT N p := by
  have hβ := (SeedPublic.beta_pos hT N p).le
  have hK := kernelAt_eq hT N p
  have hTdef : transferAt hT N p =
      R5.transferOpG (toUGroup g) (S := ![SeedPublic.side C N p, SeedPublic.side C N p,
        SeedPublic.side C N p]) hβ := rfl
  obtain ⟨k1, k2, k3⟩ := smul_identities (G := toUGroup g)
    (S := ![SeedPublic.side C N p, SeedPublic.side C N p, SeedPublic.side C N p]) hβ
    ((‖transferAt hT N p‖⁻¹ : ℝ) : ℂ)
  rw [← hTdef, ← hK] at k1 k2 k3
  refine ⟨?_, ?_, ?_, k1, k2, k3, fun v hv => ?_, fun v c hv hc => ?_, fun v hv => ?_⟩
  · rw [hTdef]; exact gaugeProj_comp_transferOp hβ
  · rw [hTdef]; exact transferOp_comp_gaugeProj hβ
  · rw [hTdef]; exact transferOp_eq_sandwich hβ
  · rw [hTdef]; exact transferOp_orth_eq_zero hβ hv
  · rw [hTdef] at hv; exact eigen_mem_phys hβ hv hc
  · rw [← hv, hK, smul_apply]
    exact Submodule.smul_mem _ _ (transferOp_mem_phys (G := toUGroup g) hβ v)

/-- **Phase 2.1 package + gauge package**, along the contract quantifiers. In particular the
top eigenvector `Ω` of `KernelPackage` (`K Ω = Ω`) is gauge invariant. -/
theorem transferKernel_phys_of_seed (hT : WilsonTrajectory B C) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : RectangularSeedAt C ℓ) :
    ∀ᶠ p in Filter.atTop, 2 * ℓ ≤ (C.period p).val → ∀ᶠ N in Filter.atTop,
      KernelPackage hT ℓ N p ∧ GaugePackage hT N p := by
  filter_upwards [transferKernel_of_seed hT hℓ h] with p hp hper
  filter_upwards [hp hper] with N hN
  exact ⟨hN, gaugePackage hT N p⟩

end Concrete

end MassGapBridge.Gauge
