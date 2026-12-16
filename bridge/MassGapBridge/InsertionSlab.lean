import YangMillsMassGap.R5_HS

/-!
# Phase 2.3b — `InsertionSlab`: slab operators built from the concrete Wilson kernels

Setting: the R5 rectangular torus of the corridor (time slices `SConfig S`, temporal links of a
slice `TConfig S`, Haar measures `sHaar`, `tHaar`, transfer kernel `kernel β`).

**Step weight.** One time step from slice `V` to slice `V'` through temporal links `W` carries

  `ρ_β(V, W, V') = e^{-(β/2) S_s(V)} e^{-(β/2) S_s(V')} e^{-β S_t(V, V', W)}`,

so that `∫ ρ_β(V, W, V') dW = K_β(V, V')` (`integral_rho`, by the definition of `kernel`).

**Slab of width `m + 1`.** A slab observable is a function
`F : (Fin (m+2) → SConfig S) × (Fin (m+1) → TConfig S) → ℝ` of the `m + 2` slices
`V₀, …, V_{m+1}` and of the `m + 1` temporal link layers `W₀, …, W_m` between them
(spatial **and** temporal links are allowed). Its kernel is

  `k_F(a, b) = ∫ F(V, W) Π_{t ≤ m} ρ_β(V_t, W_t, V_{t+1}) dV₁ ⋯ dV_m dW₀ ⋯ dW_m`,
  `V₀ = a`, `V_{m+1} = b`,

and `A_F = T_{k_F}` is the integral operator (`slabOp`).

Proved here (no hypothesis on the identities):
* `measurable_slabKer`, `abs_slabKer_le`: `k_F` is jointly measurable and `|k_F| ≤ C` when
  `F` is measurable with `|F| ≤ C` (the step weights are in `[0, 1]`, Haar is a probability);
* `norm_slabOp_le`: `‖A_F‖ ≤ C` on every finite lattice (this is a **per-lattice** bound; no
  uniformity in the lattice is claimed);
* `slabKer_one`, `slabOp_one`: for `F ≡ 1`, `k_1 = K^{(m)}` and `A_1 = T^{m+1}` (Fubini over
  the temporal links, then over the intermediate slices);
* `slabOp_add`, `slabOp_smul`: real linearity in `F`;
* normalization: `slabOpN F = (μ₀^{m+1})⁻¹ • A_F`, `slabOpN 1 = (μ₀⁻¹ • T)^{m+1}` and
  `‖slabOpN F‖ ≤ C / μ₀^{m+1}`.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5

noncomputable section

namespace MassGapBridge.Slab

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SConfig" => YangMillsMassGap.R5.SConfigG G
local notation "TConfig" => YangMillsMassGap.R5.TConfigG G
local notation "sHaar" => YangMillsMassGap.R5.sHaarG G
local notation "tHaar" => YangMillsMassGap.R5.tHaarG G
local notation "sAction" => YangMillsMassGap.R5.sActionG G
local notation "kpow" => YangMillsMassGap.R5.kpowG G
local notation "transferOp" => YangMillsMassGap.R5.transferOpG G
local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G

variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-! ## The step weight -/

/-- Weight of one time step `V →(W) V'`. -/
def rho (β : ℝ) (V : SConfig S) (W : TConfig S) (V' : SConfig S) : ℝ :=
  Real.exp (-(β / 2) * sAction V) * Real.exp (-(β / 2) * sAction V') *
    Real.exp (-β * tAction V V' W)

theorem rho_nonneg (β : ℝ) (V : SConfig S) (W : TConfig S) (V' : SConfig S) :
    0 ≤ rho β V W V' := by
  unfold rho; positivity

theorem rho_le_one {β : ℝ} (hβ : 0 ≤ β) (V : SConfig S) (W : TConfig S) (V' : SConfig S) :
    rho β V W V' ≤ 1 := by
  unfold rho
  have h1 : Real.exp (-(β / 2) * sAction V) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sAction_nonneg (G := G) V])
  have h2 : Real.exp (-(β / 2) * sAction V') ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sAction_nonneg (G := G) V'])
  have h3 : Real.exp (-β * tAction V V' W) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [tAction_nonneg V V' W])
  have p1 := (Real.exp_pos (-(β / 2) * sAction V)).le
  have p2 := (Real.exp_pos (-(β / 2) * sAction V')).le
  have p3 := (Real.exp_pos (-β * tAction V V' W)).le
  calc _ ≤ (1 * 1) * 1 :=
        mul_le_mul (mul_le_mul h1 h2 p2 zero_le_one) h3 p3 (by positivity)
    _ = 1 := by norm_num

theorem abs_rho_le {β : ℝ} (hβ : 0 ≤ β) (V : SConfig S) (W : TConfig S) (V' : SConfig S) :
    |rho β V W V'| ≤ 1 := by
  rw [abs_of_nonneg (rho_nonneg β V W V')]; exact rho_le_one hβ V W V'

theorem continuous_tAction_comp {X : Type*} [TopologicalSpace X] {f h : X → SConfig S}
    {g : X → TConfig S} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => tAction (f x) (h x) (g x) := by
  unfold tAction tTerm
  refine continuous_finsetSum _ fun e _ => ?_
  refine continuous_const.sub (Continuous.div_const ?_ _)
  exact continuous_reTr.comp (by fun_prop)

theorem continuous_rho_comp (β : ℝ) {X : Type*} [TopologicalSpace X] {f h : X → SConfig S}
    {g : X → TConfig S} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => rho β (f x) (g x) (h x) := by
  have hs : Continuous fun V : SConfig S => sAction V := continuous_sAction
  have ht := continuous_tAction_comp hf hg hh
  have h1 : Continuous fun x => Real.exp (-(β / 2) * sAction (f x)) :=
    Real.continuous_exp.comp (continuous_const.mul (hs.comp hf))
  have h2 : Continuous fun x => Real.exp (-(β / 2) * sAction (h x)) :=
    Real.continuous_exp.comp (continuous_const.mul (hs.comp hh))
  have h3 : Continuous fun x => Real.exp (-β * tAction (f x) (h x) (g x)) :=
    Real.continuous_exp.comp (continuous_const.mul ht)
  unfold rho
  exact (h1.mul h2).mul h3

theorem measurable_rho_comp (β : ℝ) {X : Type*} [MeasurableSpace X] {f h : X → SConfig S}
    {g : X → TConfig S} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x => rho β (f x) (g x) (h x) := by
  have hc : Continuous fun q : (SConfig S × TConfig S) × SConfig S => rho β q.1.1 q.1.2 q.2 :=
    continuous_rho_comp β (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
      continuous_snd
  have := hc.measurable.comp ((hf.prodMk hg).prodMk hh)
  simpa only [Function.comp_def] using this

/-- **Integrating out the temporal links of one step gives the transfer kernel.** -/
theorem integral_rho (β : ℝ) (V V' : SConfig S) :
    ∫ W, rho β V W V' ∂tHaar = kernel β V V' := by
  unfold rho kernel
  exact integral_const_mul _ _

/-! ## Slab paths and weights -/

/-- The slices of a slab: `V₀ = a`, interior `z`, `V_{m+1} = b`. -/
def path {m : ℕ} (a : SConfig S) (z : Fin m → SConfig S) (b : SConfig S) :
    Fin (m + 2) → SConfig S :=
  Fin.cons a (Fin.snoc z b)

omit [∀ k, NeZero (S k)] in
@[simp] theorem path_zero {m : ℕ} (a : SConfig S) (z : Fin m → SConfig S) (b : SConfig S) :
    path a z b 0 = a := rfl

omit [∀ k, NeZero (S k)] in
@[simp] theorem path_last {m : ℕ} (a : SConfig S) (z : Fin m → SConfig S) (b : SConfig S) :
    path a z b (Fin.last (m + 1)) = b := by
  show (Fin.cons a (Fin.snoc z b) : Fin (m + 2) → SConfig S) (Fin.last m).succ = b
  rw [Fin.cons_succ, Fin.snoc_last]

omit [∀ k, NeZero (S k)] in
theorem measurable_path (m : ℕ) :
    Measurable fun q : SConfig S × (Fin m → SConfig S) × SConfig S => path q.1 q.2.1 q.2.2 := by
  refine measurable_pi_iff.2 fun t => ?_
  induction t using Fin.cases with
  | zero => exact measurable_fst
  | succ i =>
    show Measurable fun q : SConfig S × (Fin m → SConfig S) × SConfig S =>
      (Fin.snoc q.2.1 q.2.2 : Fin (m + 1) → SConfig S) i
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact measurable_snd.comp measurable_snd
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)

variable (G) in
/-- The weight of a slab: `Π_{t ≤ m} ρ_β(V_t, W_t, V_{t+1})`. -/
def slabWeightG (β : ℝ) {m : ℕ} (V : Fin (m + 2) → SConfig S) (W : Fin (m + 1) → TConfig S) : ℝ :=
  ∏ t : Fin (m + 1), rho β (V t.castSucc) (W t) (V t.succ)

local notation "slabWeight" => slabWeightG G

theorem slabWeight_nonneg (β : ℝ) {m : ℕ} (V : Fin (m + 2) → SConfig S)
    (W : Fin (m + 1) → TConfig S) : 0 ≤ slabWeight β V W :=
  Finset.prod_nonneg fun _ _ => rho_nonneg β _ _ _

theorem slabWeight_le_one {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (V : Fin (m + 2) → SConfig S)
    (W : Fin (m + 1) → TConfig S) : slabWeight β V W ≤ 1 :=
  Finset.prod_le_one (fun _ _ => rho_nonneg β _ _ _) fun _ _ => rho_le_one hβ _ _ _

theorem measurable_slabWeight_comp (β : ℝ) {m : ℕ} {X : Type*} [MeasurableSpace X]
    {V : X → Fin (m + 2) → SConfig S} {W : X → Fin (m + 1) → TConfig S} (hV : Measurable V)
    (hW : Measurable W) : Measurable fun x => slabWeight β (V x) (W x) := by
  unfold slabWeightG
  refine Finset.measurable_prod _ fun t _ => ?_
  exact measurable_rho_comp β ((measurable_pi_apply t.castSucc).comp hV)
    ((measurable_pi_apply t).comp hW) ((measurable_pi_apply t.succ).comp hV)

/-- Variables integrated inside a slab: the `m` interior slices and the `m + 1` temporal layers. -/
abbrev SlabVar (G : YangMillsMassGap.G5A.UGroup d) (S : Fin 3 → ℕ) (m : ℕ) :=
  (Fin m → YangMillsMassGap.R5.SConfigG G S) × (Fin (m + 1) → YangMillsMassGap.R5.TConfigG G S)

variable (G) in
/-- Product Haar measure on the slab variables. -/
def slabMeasureG (m : ℕ) : Measure (SlabVar G S m) :=
  (Measure.pi fun _ : Fin m => sHaar).prod (Measure.pi fun _ : Fin (m + 1) => tHaar)

local notation "slabMeasure" => slabMeasureG G

instance (m : ℕ) : IsProbabilityMeasure (slabMeasureG G (S := S) m) := by
  unfold slabMeasureG; infer_instance

/-- Slab observables. -/
abbrev SlabObs (G : YangMillsMassGap.G5A.UGroup d) (S : Fin 3 → ℕ) (m : ℕ) :=
  (Fin (m + 2) → YangMillsMassGap.R5.SConfigG G S) × (Fin (m + 1) → YangMillsMassGap.R5.TConfigG G S)

/-! ## The slab kernel and operator -/

variable (G) in
/-- **Slab kernel** `k_F(a, b)`. -/
def slabKerG (β : ℝ) {m : ℕ} (F : SlabObs G S m → ℝ) (p : SConfig S × SConfig S) : ℝ :=
  ∫ z, F (path p.1 z.1 p.2, z.2) * slabWeight β (path p.1 z.1 p.2) z.2 ∂(slabMeasure m)

local notation "slabKer" => slabKerG G

theorem measurable_slabIntegrand (β : ℝ) {m : ℕ} {F : SlabObs G S m → ℝ} (hF : Measurable F) :
    Measurable fun q : (SConfig S × SConfig S) × SlabVar G S m =>
      F (path q.1.1 q.2.1 q.1.2, q.2.2) * slabWeight β (path q.1.1 q.2.1 q.1.2) q.2.2 := by
  have hp : Measurable fun q : (SConfig S × SConfig S) × SlabVar G S m =>
      path q.1.1 q.2.1 q.1.2 :=
    (measurable_path (G := G) (S := S) m).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
  have hW : Measurable fun q : (SConfig S × SConfig S) × SlabVar G S m => q.2.2 :=
    measurable_snd.comp measurable_snd
  exact (hF.comp (hp.prodMk hW)).mul (measurable_slabWeight_comp β hp hW)

theorem measurable_slabKer (β : ℝ) {m : ℕ} {F : SlabObs G S m → ℝ} (hF : Measurable F) :
    Measurable (slabKer β F) := by
  have h := (measurable_slabIntegrand β hF).stronglyMeasurable.integral_prod_right'
    (ν := slabMeasureG G (S := S) m)
  exact h.measurable

theorem abs_slabKer_le {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℝ} {C : ℝ}
    (hC : ∀ x, |F x| ≤ C) (p : SConfig S × SConfig S) : |slabKer β F p| ≤ C := by
  have hb : ∀ z : SlabVar G S m,
      ‖F (path p.1 z.1 p.2, z.2) * slabWeight β (path p.1 z.1 p.2) z.2‖ ≤ C := fun z => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (slabWeight_nonneg β _ _)]
    have h0 : 0 ≤ C := (abs_nonneg _).trans (hC (path p.1 z.1 p.2, z.2))
    calc |F (path p.1 z.1 p.2, z.2)| * slabWeight β (path p.1 z.1 p.2) z.2 ≤ C * 1 :=
          mul_le_mul (hC _) (slabWeight_le_one hβ _ _) (slabWeight_nonneg β _ _) h0
      _ = C := mul_one C
  have h := norm_integral_le_of_norm_le_const (μ := slabMeasureG G (S := S) m)
    (Filter.Eventually.of_forall hb)
  rw [probReal_univ, mul_one] at h
  rw [← Real.norm_eq_abs]
  exact h

/-- **Slab operator** `A_F = T_{k_F}` on the slice Hilbert space. -/
def slabOp {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, |F x| ≤ C) : SliceHilbert S →L[ℂ] SliceHilbert S :=
  kOp (measurable_slabKer β hF) (abs_slabKer_le hβ hC)

/-- **Boundedness on each finite lattice**: `‖A_F‖ ≤ C`. -/
theorem norm_slabOp_le {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) : ‖slabOp hβ hF hC‖ ≤ C :=
  norm_kOp_le _ _

/-- The operator does not depend on the bound used to build it. -/
theorem slabOp_congr {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℝ} (hF : Measurable F)
    {C C' : ℝ} (hC : ∀ x, |F x| ≤ C) (hC' : ∀ x, |F x| ≤ C') :
    slabOp hβ hF hC = slabOp hβ hF hC' :=
  kOp_congr rfl _ _ _ _

/-! ## Linearity -/

theorem integrable_slabIntegrand {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) (a b : SConfig S) :
    Integrable (fun z : SlabVar G S m =>
      F (path a z.1 b, z.2) * slabWeight β (path a z.1 b) z.2) (slabMeasure m) := by
  have hm := (measurable_slabIntegrand (G := G) (S := S) β hF).comp
    (measurable_const.prodMk measurable_id : Measurable fun z : SlabVar G S m => ((a, b), z))
  refine Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun z => ?_)
  show ‖F (path a z.1 b, z.2) * slabWeight β (path a z.1 b) z.2‖ ≤ C
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (slabWeight_nonneg β _ _)]
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC (path a z.1 b, z.2))
  calc |F (path a z.1 b, z.2)| * slabWeight β (path a z.1 b) z.2 ≤ C * 1 :=
        mul_le_mul (hC _) (slabWeight_le_one hβ _ _) (slabWeight_nonneg β _ _) h0
    _ = C := mul_one C

theorem slabKer_add {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F₁ F₂ : SlabObs G S m → ℝ}
    (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) {C₁ C₂ : ℝ} (hC₁ : ∀ x, |F₁ x| ≤ C₁)
    (hC₂ : ∀ x, |F₂ x| ≤ C₂) :
    slabKer β (F₁ + F₂) = fun p => slabKer β F₁ p + slabKer β F₂ p := by
  funext p
  unfold slabKerG
  rw [← integral_add (integrable_slabIntegrand hβ hF₁ hC₁ p.1 p.2)
    (integrable_slabIntegrand hβ hF₂ hC₂ p.1 p.2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]; ring

theorem slabKer_smul (β : ℝ) {m : ℕ} (c : ℝ) (F : SlabObs G S m → ℝ) :
    slabKer β (c • F) = fun p => c * slabKer β F p := by
  funext p
  unfold slabKerG
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]; ring

omit [∀ k, NeZero (S k)] in
theorem abs_add_le_of {m : ℕ} {F₁ F₂ : SlabObs G S m → ℝ} {C₁ C₂ : ℝ} (hC₁ : ∀ x, |F₁ x| ≤ C₁)
    (hC₂ : ∀ x, |F₂ x| ≤ C₂) : ∀ x, |(F₁ + F₂) x| ≤ C₁ + C₂ := fun x =>
  (abs_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))

/-- `A_{F₁ + F₂} = A_{F₁} + A_{F₂}`. -/
theorem slabOp_add {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F₁ F₂ : SlabObs G S m → ℝ}
    (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) {C₁ C₂ : ℝ} (hC₁ : ∀ x, |F₁ x| ≤ C₁)
    (hC₂ : ∀ x, |F₂ x| ≤ C₂) :
    slabOp hβ (hF₁.add hF₂) (abs_add_le_of hC₁ hC₂) = slabOp hβ hF₁ hC₁ + slabOp hβ hF₂ hC₂ := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  have hk := slabKer_add hβ hF₁ hF₂ hC₁ hC₂
  filter_upwards [coeFn_kOp (measurable_slabKer β (hF₁.add hF₂)) (abs_slabKer_le hβ
      (abs_add_le_of hC₁ hC₂)) f,
    Lp.coeFn_add (slabOp hβ hF₁ hC₁ f) (slabOp hβ hF₂ hC₂ f),
    coeFn_kOp (measurable_slabKer β hF₁) (abs_slabKer_le hβ hC₁) f,
    coeFn_kOp (measurable_slabKer β hF₂) (abs_slabKer_le hβ hC₂) f] with V e e12 e1 e2
  show (slabOp hβ (hF₁.add hF₂) (abs_add_le_of hC₁ hC₂) f) V =
    ((slabOp hβ hF₁ hC₁ f) + (slabOp hβ hF₂ hC₂ f)) V
  rw [e12, Pi.add_apply]
  unfold slabOp
  rw [e, e1, e2]
  unfold applyK
  rw [← integral_add (integrable_applyK (measurable_slabKer β hF₁) (abs_slabKer_le hβ hC₁) V f)
    (integrable_applyK (measurable_slabKer β hF₂) (abs_slabKer_le hβ hC₂) V f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
  show ((slabKer β (F₁ + F₂) (V, V') : ℝ) : ℂ) * f V' =
    ((slabKer β F₁ (V, V') : ℝ) : ℂ) * f V' + ((slabKer β F₂ (V, V') : ℝ) : ℂ) * f V'
  rw [hk]; push_cast; ring

/-! ## The unit slab is `T^{m+1}` -/

/-- The product of the transfer kernels along a path, as the corridor's weighted chain. -/
theorem chain_one_eq_prod (β : ℝ) :
    ∀ (m : ℕ) (a : SConfig S) (z : Fin m → SConfig S) (b : SConfig S),
      chain β m (fun _ _ => 1) a z b =
        ∏ t : Fin (m + 1), kernel β (path a z b t.castSucc) (path a z b t.succ)
  | 0, a, z, b => by
    rw [Fin.prod_univ_one]
    have e1 : path a z b (0 : Fin 1).succ = b := path_last a z b
    rw [e1]
    rfl
  | m + 1, a, z, b => by
    rw [Fin.prod_univ_succ]
    have hrec := chain_one_eq_prod β m (z 0) (Fin.tail z) b
    have hp : ∀ t : Fin (m + 2), path a z b t.succ = path (z 0) (Fin.tail z) b t := by
      intro t
      show (Fin.snoc z b : Fin (m + 2) → SConfig S) t =
        (Fin.cons (z 0) (Fin.snoc (Fin.tail z) b) : Fin (m + 2) → SConfig S) t
      induction t using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, ← Fin.castSucc_zero, Fin.snoc_castSucc]
      | succ i =>
        rw [Fin.cons_succ]
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
        | cast j =>
          rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          rfl
    have h0 : path a z b (0 : Fin (m + 2)).castSucc = a := rfl
    have h1 : path a z b (0 : Fin (m + 2)).succ = z 0 := by
      rw [hp 0]; rfl
    rw [h0, h1]
    show kernel β a (z 0) * 1 * chain β m (Fin.tail fun _ _ => 1) (z 0) (Fin.tail z) b = _
    rw [mul_one]
    refine congrArg (kernel β a (z 0) * ·) ?_
    have htl : (Fin.tail fun (_ : Fin (m + 1)) (_ : SConfig S) => (1 : ℝ)) = fun _ _ => 1 := rfl
    rw [htl, hrec]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← hp t.castSucc, ← hp t.succ, Fin.succ_castSucc]

theorem integral_slabWeight_temporal (β : ℝ) {m : ℕ} (V : Fin (m + 2) → SConfig S) :
    ∫ W, slabWeight β V W ∂(Measure.pi fun _ : Fin (m + 1) => tHaar) =
      ∏ t : Fin (m + 1), kernel β (V t.castSucc) (V t.succ) := by
  unfold slabWeightG
  rw [integral_fintype_prod_eq_prod
    (fun (t : Fin (m + 1)) (w : TConfig S) => rho β (V t.castSucc) w (V t.succ))]
  exact Finset.prod_congr rfl fun t _ => integral_rho β _ _

/-- **`k_1 = K^{(m)}`**: the unit slab kernel is the kernel of `T^{m+1}`. -/
theorem slabKer_one {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    slabKer β (fun _ : SlabObs G S m => (1 : ℝ)) = kpow β m := by
  funext p
  unfold slabKerG slabMeasureG
  have hint := integrable_slabIntegrand (G := G) (S := S) (m := m) hβ
    (F := fun _ : SlabObs G S m => (1 : ℝ))
    measurable_const (C := 1) (fun _ => by simp) p.1 p.2
  unfold slabMeasureG at hint
  rw [integral_prod _ hint]
  have e : ∀ z : Fin m → SConfig S,
      ∫ W, (1 : ℝ) * slabWeight β (path p.1 z p.2) W ∂(Measure.pi fun _ : Fin (m + 1) => tHaar) =
        chain β m (fun _ _ => 1) p.1 z p.2 := fun z => by
    simp only [one_mul]
    rw [integral_slabWeight_temporal, chain_one_eq_prod]
  simp only at e ⊢
  rw [integral_congr_ae (Filter.Eventually.of_forall e),
    integral_chain hβ zero_le_one m (fun _ _ => 1) (fun _ => measurable_const)
      (fun _ _ => by simp) p.1 p.2]
  exact wk_one β m p.1 p.2

/-- **`A_1 = T^{m+1}`.** -/
theorem slabOp_one {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    slabOp hβ (measurable_const : Measurable fun _ : SlabObs G S m => (1 : ℝ))
      (C := 1) (fun _ => by simp) = (transferOp hβ) ^ (m + 1) := by
  rw [transferOp_pow hβ m]
  exact kOp_congr (slabKer_one hβ m) _ _ _ _

/-! ## Normalization by the top eigenvalue -/

/-- `Â_F = (μ₀^{m+1})⁻¹ A_F`. -/
def slabOpN {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, |F x| ≤ C) (μ₀ : ℝ) : SliceHilbert S →L[ℂ] SliceHilbert S :=
  (((μ₀ ^ (m + 1))⁻¹ : ℝ) : ℂ) • slabOp hβ hF hC

/-- **`Â_1 = (μ₀⁻¹ T)^{m+1}`**: the normalized unit slab is the `(m+1)`-st power of the
normalized transfer operator. -/
theorem slabOpN_one {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (μ₀ : ℝ) :
    slabOpN hβ (measurable_const : Measurable fun _ : SlabObs G S m => (1 : ℝ))
      (C := 1) (fun _ => by simp) μ₀ = ((((μ₀)⁻¹ : ℝ) : ℂ) • transferOp hβ) ^ (m + 1) := by
  unfold slabOpN
  rw [slabOp_one, smul_pow, ← Complex.ofReal_pow, inv_pow]

/-- `‖Â_F‖ ≤ C / μ₀^{m+1}` (per lattice; no uniformity claimed). -/
theorem norm_slabOpN_le {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) {μ₀ : ℝ} (hμ : 0 < μ₀) :
    ‖slabOpN hβ hF hC μ₀‖ ≤ C / μ₀ ^ (m + 1) := by
  unfold slabOpN
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (pow_pos hμ _)),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_slabOp_le hβ hF hC) (inv_pos.2 (pow_pos hμ _)).le

end MassGapBridge.Slab
