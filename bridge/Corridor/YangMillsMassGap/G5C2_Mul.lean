import YangMillsMassGap.G5C2_Trace

/-!
# G5-C2 (part 7): operators with insertions

For a bounded measurable real function `h` of a slice, `M_h` (`mulOp`) is multiplication by `h` on
`L²(sHaar; ℂ)`, with `‖M_h‖ ≤ sup |h|`.

**Theorem** (`opW_eq_kOp`). For `β ≥ 0` and bounded measurable weights `g_0, …, g_{m−1}`, the
operator product

  `T M_{g_0} T M_{g_1} ⋯ M_{g_{m−1}} T`   (`opW`)

is the integral operator whose kernel is the weighted iterated kernel `W^{(m)}_g` of part 6c
(`wk`): `W^{(0)} = K_β`, `W^{(m+1)}_g(a, b) = ∫ K_β(a, c) g_0(c) W^{(m)}_{g_1,…}(c, b) dc`.
Proof: `T_k ∘ M_h = T_{k(V,V') h(V')}` (`kOp_comp_mulOp`), then `T_{k₁} ∘ T_{k₂} = T_{k₁ ⋆ k₂}`
(`kOp_comp`, part 6b), by induction on `m`.

With part 6c (`ym_integral_prod_slices_trace`) this gives, on the torus with time extent `n + 1`,
`E_β[Π_t F_t(V_t)] = Z_β⁻¹ ∫ F_0(a) W(a, a) da`, where `W` is the kernel of the operator
`T M_{F_1} T ⋯ M_{F_n} T`.

Limitations: kernels are bounded and measurable (continuity of `W` is not proved); the diagonal
integral is not identified with an operator trace (trace class is not formalized); finite lattice,
fixed `β ≥ 0`.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C

noncomputable section

namespace YangMillsMassGap.G5C2

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "SConfig" => YangMillsMassGap.G5C2.SConfigG G

local notation "sHaar" => YangMillsMassGap.G5C2.sHaarG G

local notation "transferOp" => YangMillsMassGap.G5C2.transferOpG G

local notation "SliceHilbert" => YangMillsMassGap.G5C2.SliceHilbertG G


variable {L : ℕ} [NeZero L]

/-! ## Multiplication operators -/

theorem memLp_mul {h : SConfig L → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ V, |h V| ≤ C)
    (f : SliceHilbert L) : MemLp (fun V => (h V : ℂ) * f V) 2 ((YangMillsMassGap.G5C2.sHaarG G (L := L))) :=
  MemLp.of_le_mul (Lp.memLp f)
    ((Complex.measurable_ofReal.comp hh).stronglyMeasurable.mul
      (Lp.stronglyMeasurable f)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun V => by
      show ‖(h V : ℂ) * f V‖ ≤ C * ‖f V‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC V) (norm_nonneg _))

/-- `M_h` as a linear map. -/
def mulLin {h : SConfig L → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ V, |h V| ≤ C) :
    SliceHilbert L →ₗ[ℂ] SliceHilbert L where
  toFun f := (memLp_mul hh hC f).toLp (fun V => (h V : ℂ) * f V)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (by
      filter_upwards [Lp.coeFn_add f g] with V hV
      simp only [hV, Pi.add_apply]
      ring)
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (by
      filter_upwards [Lp.coeFn_smul c f] with V hV
      simp only [hV, Pi.smul_apply, smul_eq_mul]
      ring)

/-- **The multiplication operator** `M_h`, with `‖M_h‖ ≤ C` when `|h| ≤ C`. -/
def mulOp {h : SConfig L → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ V, |h V| ≤ C) :
    SliceHilbert L →L[ℂ] SliceHilbert L :=
  (mulLin hh hC).mkContinuous C fun f => by
    show ‖(memLp_mul hh hC f).toLp (fun V => (h V : ℂ) * f V)‖ ≤ C * ‖f‖
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_mul hh hC f).coeFn_toLp] with V hV
    rw [hV, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC V) (norm_nonneg _)

theorem coeFn_mulOp {h : SConfig L → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ V, |h V| ≤ C)
    (f : SliceHilbert L) : ⇑(mulOp hh hC f) =ᵐ[(YangMillsMassGap.G5C2.sHaarG G (L := L))] fun V => (h V : ℂ) * f V :=
  (memLp_mul hh hC f).coeFn_toLp

/-! ## `T_k ∘ M_h` -/

omit [NeZero L] in
theorem measurable_kmul {k : SConfig L × SConfig L → ℝ} (hk : Measurable k)
    {h : SConfig L → ℝ} (hh : Measurable h) :
    Measurable fun p : SConfig L × SConfig L => k p * h p.2 :=
  hk.mul (hh.comp measurable_snd)

omit [NeZero L] in
theorem abs_kmul_le {k : SConfig L × SConfig L → ℝ} {C : ℝ} (hC : ∀ p, |k p| ≤ C)
    {h : SConfig L → ℝ} {D : ℝ} (hD : ∀ V, |h V| ≤ D) (p : SConfig L × SConfig L) :
    |k p * h p.2| ≤ C * D := by
  rw [abs_mul]
  exact mul_le_mul (hC p) (hD p.2) (abs_nonneg _) (const_nonneg_of_bound hC)

/-- **`T_k ∘ M_h = T_{k(V, V') h(V')}`.** -/
theorem kOp_comp_mulOp {k : SConfig L × SConfig L → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) {h : SConfig L → ℝ} (hh : Measurable h) {D : ℝ}
    (hD : ∀ V, |h V| ≤ D) :
    (kOp hk hC).comp (mulOp hh hD) = kOp (measurable_kmul hk hh) (abs_kmul_le hC hD) := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_kOp hk hC (mulOp hh hD f),
    coeFn_kOp (measurable_kmul hk hh) (abs_kmul_le hC hD) f] with V e1 e2
  show (kOp hk hC (mulOp hh hD f)) V = (kOp (measurable_kmul hk hh) (abs_kmul_le hC hD) f) V
  rw [e1, e2]
  show ∫ V', (k (V, V') : ℂ) * (mulOp hh hD f) V' ∂((YangMillsMassGap.G5C2.sHaarG G (L := L))) =
    ∫ V', ((k (V, V') * h V' : ℝ) : ℂ) * f V' ∂((YangMillsMassGap.G5C2.sHaarG G (L := L)))
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOp hh hD f] with V' hV'
  show (k (V, V') : ℂ) * (mulOp hh hD f) V' = ((k (V, V') * h V' : ℝ) : ℂ) * f V'
  rw [hV']
  push_cast
  ring

/-! ## The operator `T M_{g₀} T ⋯ M_{g_{m−1}} T` and its kernel -/

/-- `T M_{g₀} T M_{g₁} ⋯ M_{g_{m−1}} T`. -/
def opW {β : ℝ} (hβ : 0 ≤ β) {C : ℝ} :
    (m : ℕ) → (g : Fin m → SConfig L → ℝ) → (∀ i, Measurable (g i)) → (∀ i V, |g i V| ≤ C) →
      SliceHilbert L →L[ℂ] SliceHilbert L
  | 0, _, _, _ => transferOp hβ
  | m + 1, g, hg, hC =>
    (transferOp hβ).comp ((mulOp (hg 0) (hC 0)).comp
      (opW hβ m (Fin.tail g) (fun i => hg i.succ) (fun i V => hC i.succ V)))

/-- The weighted iterated kernel as a function of pairs. -/
def wkP (β : ℝ) (m : ℕ) (g : Fin m → SConfig L → ℝ) (p : SConfig L × SConfig L) : ℝ :=
  wk β m g p.1 p.2

theorem measurable_wkP (β : ℝ) : ∀ (m : ℕ) (g : Fin m → SConfig L → ℝ),
    (∀ i, Measurable (g i)) → Measurable (wkP (L := L) β m g)
  | 0, _, _ => measurable_kernel β
  | m + 1, g, hg =>
    measurable_kcomp (measurable_kmul (measurable_kernel β) (hg 0))
      (measurable_wkP β m (Fin.tail g) fun i => hg i.succ)

theorem abs_wkP_le {β : ℝ} (hβ : 0 ≤ β) {C : ℝ} : ∀ (m : ℕ) (g : Fin m → SConfig L → ℝ),
    (∀ i V, |g i V| ≤ C) → ∀ p, |wkP β m g p| ≤ C ^ m
  | 0, _, _, p => (abs_kernel_le hβ p.1 p.2).trans_eq (pow_zero C).symm
  | m + 1, g, hC, p =>
    (abs_kcomp_le (abs_kmul_le (fun q : SConfig L × SConfig L => abs_kernel_le hβ q.1 q.2)
      (hC 0)) (abs_wkP_le hβ m (Fin.tail g) (fun i V => hC i.succ V)) p).trans_eq
      (by ring)

/-- **`T M_{g₀} T ⋯ M_{g_{m−1}} T` is the integral operator with kernel `W^{(m)}_g`.** -/
theorem opW_eq_kOp {β : ℝ} (hβ : 0 ≤ β) {C : ℝ} :
    ∀ (m : ℕ) (g : Fin m → SConfig L → ℝ) (hg : ∀ i, Measurable (g i))
      (hC : ∀ i V, |g i V| ≤ C),
      opW hβ m g hg hC = kOp (measurable_wkP β m g hg) (abs_wkP_le hβ m g hC)
  | 0, _, _, _ => (transferOp_eq_kOp hβ).trans (kOp_congr rfl _ _ _ _)
  | m + 1, g, hg, hC => by
    have ih := opW_eq_kOp hβ m (Fin.tail g) (fun i => hg i.succ) (fun i V => hC i.succ V)
    show (transferOp hβ).comp ((mulOp (hg 0) (hC 0)).comp
      (opW hβ m (Fin.tail g) (fun i => hg i.succ) (fun i V => hC i.succ V))) = _
    rw [ih, ← ContinuousLinearMap.comp_assoc, transferOp_eq_kOp hβ, kOp_comp_mulOp, kOp_comp]
    exact kOp_congr rfl _ _ _ _

/-- `(T M_{g₀} T ⋯ M_{g_{m−1}} T f)(V) = ∫ W^{(m)}_g(V, V') f(V') dV'` almost everywhere. -/
theorem coeFn_opW {β : ℝ} (hβ : 0 ≤ β) {C : ℝ} (m : ℕ) (g : Fin m → SConfig L → ℝ)
    (hg : ∀ i, Measurable (g i)) (hC : ∀ i V, |g i V| ≤ C) (f : SliceHilbert L) :
    ⇑(opW hβ m g hg hC f) =ᵐ[(YangMillsMassGap.G5C2.sHaarG G (L := L))] applyK (wkP β m g) f := by
  rw [opW_eq_kOp hβ m g hg hC]
  exact coeFn_kOp _ _ f

end YangMillsMassGap.G5C2
