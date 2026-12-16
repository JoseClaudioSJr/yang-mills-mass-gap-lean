import YangMillsMassGap.R5_Partition

/-!
**R5 copy** (rectangular spatial slice `(ℤ/S₀) × (ℤ/S₁) × (ℤ/S₂)`), generated from
`G5C2_Compact.lean` by replacing the cubic side `L` with a side vector `S`; proofs unchanged
unless noted. In the text below, `L` refers to the spatial sides `S`.

# G5-C2 (part 5a): the transfer operator is compact

**Theorem** (`transferOp_isCompactOperator`). For `β ≥ 0`, the transfer operator `T` on
`L²(sHaar; ℂ)` is a compact operator.

Proof:

* integral operators `T_k f(V) = ∫ k(V, V') f(V') dV'` are built for every bounded measurable
  kernel `k` (`kOp`), with `‖T_k‖ ≤ sup |k|` and `‖T_{k₁} − T_{k₂}‖ ≤ sup |k₁ − k₂|`
  (`norm_kOp_sub_le`); `T = T_{K_β}` (`transferOp_eq_kOp`);
* a separable kernel `a(V) b(V')` gives the rank-one operator `f ↦ ⟪b, f⟫ a`, which is compact;
  hence `T_k` is compact for every `k` in the span of separable continuous kernels, which is a
  subalgebra of `C(X × X, ℝ)` separating points (`sepAlg`, Urysohn);
* `K_β` is continuous on the compact space `X × X` (`continuous_kernel`, dominated convergence),
  so by **Stone–Weierstrass** it is a uniform limit of kernels in `sepAlg`; the corresponding
  operators converge to `T` in operator norm, and limits of compact operators are compact.

The finite-volume spectral gap `λ₀ > λ₁` built on this is in `G5C2_Gap.lean` (part 5b). Still open
here: any bound on the gap uniform in `L`, and the infinite-volume and continuum limits.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open scoped ComplexConjugate Topology

noncomputable section

namespace YangMillsMassGap.R5

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "transferOp" => YangMillsMassGap.R5.transferOpG G

local notation "SConfig" => YangMillsMassGap.R5.SConfigG G

local notation "sAction" => YangMillsMassGap.R5.sActionG G

local notation "tHaar" => YangMillsMassGap.R5.tHaarG G

local notation "sHaar" => YangMillsMassGap.R5.sHaarG G

local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G


variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-! ## Integral operators with bounded measurable kernels -/

theorem norm_slice_le_of_ae_bound (g : SliceHilbert S) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ V ∂((YangMillsMassGap.R5.sHaarG G (S := S))), ‖g V‖ ≤ c) : ‖g‖ ≤ c := by
  have h' := Lp.norm_le_of_ae_bound hc h
  have hu : measureUnivNNReal ((YangMillsMassGap.R5.sHaarG G (S := S))) = 1 := by simp [measureUnivNNReal]
  rw [hu] at h'
  simpa using h'

omit [∀ k, NeZero (S k)] in
theorem const_nonneg_of_bound {k : SConfig S × SConfig S → ℝ} {C : ℝ} (hC : ∀ p, |k p| ≤ C) :
    0 ≤ C :=
  (abs_nonneg _).trans (hC (fun _ => 1, fun _ => 1))

/-- `(T_k f)(V) = ∫ k(V, V') f(V') dV'`, as a function. -/
def applyK (k : SConfig S × SConfig S → ℝ) (f : SliceHilbert S) (V : SConfig S) : ℂ :=
  ∫ V', (k (V, V') : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))

theorem integrable_applyK {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (V : SConfig S) (f : SliceHilbert S) :
    Integrable (fun V' => (k (V, V') : ℂ) * f V') ((YangMillsMassGap.R5.sHaarG G (S := S))) := by
  have hK : Measurable fun V' : SConfig S => k (V, V') := by
    have h := hk.comp
      (measurable_prodMk_left : Measurable (Prod.mk V : SConfig S → SConfig S × SConfig S))
    exact h
  have hm : AEStronglyMeasurable (fun V' => (k (V, V') : ℂ) * f V') ((YangMillsMassGap.R5.sHaarG G (S := S))) :=
    ((Complex.measurable_ofReal.comp hK).stronglyMeasurable.mul
      (Lp.stronglyMeasurable f)).aestronglyMeasurable
  refine Integrable.mono' ((integrable_slice f).norm.const_mul C) hm
    (Filter.Eventually.of_forall fun V' => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

theorem stronglyMeasurable_applyK {k : SConfig S × SConfig S → ℝ} (hk : Measurable k)
    (f : SliceHilbert S) : StronglyMeasurable (applyK k f) := by
  have hF : StronglyMeasurable fun p : SConfig S × SConfig S => (k p : ℂ) * f p.2 :=
    (Complex.measurable_ofReal.comp hk).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)
  exact hF.integral_prod_right'

theorem norm_applyK_le {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (f : SliceHilbert S) (V : SConfig S) :
    ‖applyK k f V‖ ≤ C * ‖f‖ := by
  show ‖∫ V', (k (V, V') : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))‖ ≤ C * ‖f‖
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ V', ‖(k (V, V') : ℂ) * f V'‖ ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
      ≤ ∫ V', C * ‖f V'‖ ∂((YangMillsMassGap.R5.sHaarG G (S := S))) :=
        integral_mono (integrable_applyK hk hC V f).norm ((integrable_slice f).norm.const_mul C)
          fun V' => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    _ = C * ∫ V', ‖f V'‖ ∂((YangMillsMassGap.R5.sHaarG G (S := S))) := integral_const_mul _ _
    _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_left (integral_norm_le_norm f) (const_nonneg_of_bound hC)

theorem memLp_applyK {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (f : SliceHilbert S) : MemLp (applyK k f) 2 ((YangMillsMassGap.R5.sHaarG G (S := S))) :=
  MemLp.of_bound (stronglyMeasurable_applyK hk f).aestronglyMeasurable (C * ‖f‖)
    (Filter.Eventually.of_forall (norm_applyK_le hk hC f))

theorem applyK_add_fun {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (f g : SliceHilbert S) :
    applyK k (f + g) = applyK k f + applyK k g := by
  funext V
  show ∫ V', (k (V, V') : ℂ) * (f + g) V' ∂((YangMillsMassGap.R5.sHaarG G (S := S))) =
    (∫ V', (k (V, V') : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))) +
      ∫ V', (k (V, V') : ℂ) * g V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
  rw [← integral_add (integrable_applyK hk hC V f) (integrable_applyK hk hC V g)]
  refine integral_congr_ae ((Lp.coeFn_add f g).mono fun V' h => ?_)
  dsimp only
  rw [h, Pi.add_apply, mul_add]

theorem applyK_smul_fun (k : SConfig S × SConfig S → ℝ) (c : ℂ) (f : SliceHilbert S) :
    applyK k (c • f) = c • applyK k f := by
  funext V
  show ∫ V', (k (V, V') : ℂ) * (c • f) V' ∂((YangMillsMassGap.R5.sHaarG G (S := S))) =
    c • ∫ V', (k (V, V') : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
  rw [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ((Lp.coeFn_smul c f).mono fun V' h => ?_)
  dsimp only
  rw [h, Pi.smul_apply, smul_eq_mul]
  ring

/-- `T_k` as a linear map on `L²(sHaar)`. -/
def kLin {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ} (hC : ∀ p, |k p| ≤ C) :
    SliceHilbert S →ₗ[ℂ] SliceHilbert S where
  toFun f := (memLp_applyK hk hC f).toLp (applyK k f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _
      (Filter.Eventually.of_forall fun V => by rw [applyK_add_fun hk hC f g])
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun V => by rw [applyK_smul_fun k c f])

/-- **The integral operator** `T_k`, with `‖T_k‖ ≤ C` when `|k| ≤ C`. -/
def kOp {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ} (hC : ∀ p, |k p| ≤ C) :
    SliceHilbert S →L[ℂ] SliceHilbert S :=
  (kLin hk hC).mkContinuous C fun f => by
    show ‖(memLp_applyK hk hC f).toLp (applyK k f)‖ ≤ C * ‖f‖
    refine norm_slice_le_of_ae_bound _
      (mul_nonneg (const_nonneg_of_bound hC) (norm_nonneg f)) ?_
    exact (memLp_applyK hk hC f).coeFn_toLp.mono fun V hV => by
      rw [hV]
      exact norm_applyK_le hk hC f V

theorem coeFn_kOp {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (f : SliceHilbert S) :
    ⇑(kOp hk hC f) =ᵐ[(YangMillsMassGap.R5.sHaarG G (S := S))] applyK k f :=
  (memLp_applyK hk hC f).coeFn_toLp

/-- `‖T_{k₁} − T_{k₂}‖ ≤ ε` when `|k₁ − k₂| ≤ ε`. -/
theorem norm_kOp_sub_le {k₁ k₂ : SConfig S × SConfig S → ℝ} (hk₁ : Measurable k₁)
    (hk₂ : Measurable k₂) {C₁ C₂ : ℝ} (hC₁ : ∀ p, |k₁ p| ≤ C₁) (hC₂ : ∀ p, |k₂ p| ≤ C₂)
    {ε : ℝ} (h : ∀ p, |k₁ p - k₂ p| ≤ ε) : ‖kOp hk₁ hC₁ - kOp hk₂ hC₂‖ ≤ ε := by
  have hε : 0 ≤ ε := const_nonneg_of_bound h
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun f => ?_
  change ‖kOp hk₁ hC₁ f - kOp hk₂ hC₂ f‖ ≤ ε * ‖f‖
  refine norm_slice_le_of_ae_bound _ (mul_nonneg hε (norm_nonneg f)) ?_
  filter_upwards [Lp.coeFn_sub (kOp hk₁ hC₁ f) (kOp hk₂ hC₂ f), coeFn_kOp hk₁ hC₁ f,
    coeFn_kOp hk₂ hC₂ f] with V hs h1 h2
  rw [hs, Pi.sub_apply, h1, h2]
  have hsub : applyK k₁ f V - applyK k₂ f V = applyK (fun p => k₁ p - k₂ p) f V := by
    show (∫ V', (k₁ (V, V') : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))) -
        ∫ V', (k₂ (V, V') : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S))) =
      ∫ V', ((k₁ (V, V') - k₂ (V, V') : ℝ) : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
    rw [← integral_sub (integrable_applyK hk₁ hC₁ V f) (integrable_applyK hk₂ hC₂ V f)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
    dsimp only
    push_cast
    ring
  rw [hsub]
  exact norm_applyK_le (hk₁.sub hk₂) h f V

/-- The transfer operator is the integral operator of the transfer kernel. -/
theorem transferOp_eq_kOp {β : ℝ} (hβ : 0 ≤ β) :
    (YangMillsMassGap.R5.transferOpG G (S := S)) hβ =
      kOp (measurable_kernel β) (fun p : SConfig S × SConfig S => abs_kernel_le hβ p.1 p.2) := by
  ext f : 1
  exact MemLp.toLp_congr (memLp_applyFun hβ f)
    (memLp_applyK (measurable_kernel β) (fun p : SConfig S × SConfig S => abs_kernel_le hβ p.1 p.2) f)
    (Filter.Eventually.of_forall fun V => rfl)

/-! ## Separable kernels give compact operators -/

/-- A continuous function on a slice, as an element of `L²`. -/
def toL2 (a : C(SConfig S, ℝ)) : SliceHilbert S :=
  (MemLp.of_bound (Complex.continuous_ofReal.comp a.continuous).aestronglyMeasurable ‖a‖
    (Filter.Eventually.of_forall fun V => by
      rw [Complex.norm_real]
      exact a.norm_coe_le_norm V) : MemLp (fun V => (a V : ℂ)) 2 ((YangMillsMassGap.R5.sHaarG G (S := S)))).toLp _

theorem coeFn_toL2 (a : C(SConfig S, ℝ)) :
    ⇑(toL2 a) =ᵐ[(YangMillsMassGap.R5.sHaarG G (S := S))] fun V => (a V : ℂ) :=
  MemLp.coeFn_toLp _

/-- The kernel `a(V) b(V')`. -/
def sepKer (a b : C(SConfig S, ℝ)) : C(SConfig S × SConfig S, ℝ) :=
  a.comp ContinuousMap.fst * b.comp ContinuousMap.snd

/-- The integral operator of a continuous kernel. -/
def kOpC (k : C(SConfig S × SConfig S, ℝ)) : SliceHilbert S →L[ℂ] SliceHilbert S :=
  kOp k.continuous.measurable (C := ‖k‖) fun p => by
    rw [← Real.norm_eq_abs]
    exact k.norm_coe_le_norm p

theorem kOpC_sepKer (a b : C(SConfig S, ℝ)) :
    kOpC (sepKer a b) = (innerSL ℂ (toL2 b)).smulRight (toL2 a) := by
  ext f : 1
  refine Lp.ext ?_
  have hinner : inner ℂ (toL2 b) f = ∫ V', (b V' : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S))) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ((coeFn_toL2 b).mono fun V' h => ?_)
    dsimp only
    rw [RCLike.inner_apply', h, Complex.conj_ofReal]
  have hb : ∀ p, |sepKer a b p| ≤ ‖sepKer a b‖ := fun p => by
    rw [← Real.norm_eq_abs]
    exact (sepKer a b).norm_coe_le_norm p
  filter_upwards [coeFn_kOp (sepKer a b).continuous.measurable hb f,
    Lp.coeFn_smul (inner ℂ (toL2 b) f) (toL2 a), coeFn_toL2 a] with V h1 h2 h3
  have h1' : (kOpC (sepKer a b) f) V = applyK (⇑(sepKer a b)) f V := h1
  rw [h1']
  change _ = (inner ℂ (toL2 b) f • toL2 a) V
  rw [h2, Pi.smul_apply, h3, hinner]
  show ∫ V', ((a V * b V' : ℝ) : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S))) = _
  rw [smul_eq_mul, mul_comm, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
  dsimp only
  push_cast
  ring

theorem isCompactOperator_kOpC_sepKer (a b : C(SConfig S, ℝ)) :
    IsCompactOperator (kOpC (sepKer a b)) := by
  rw [kOpC_sepKer]
  have hφ := isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (toL2 (S := S) b))
  have hg : Continuous fun c : ℂ => c • toL2 a := continuous_id.smul continuous_const
  exact hφ.continuous_comp hg

/-! ## The algebra of finite sums of separable kernels -/

/-- Separable continuous kernels. -/
def sepSet : Set C(SConfig S × SConfig S, ℝ) := {k | ∃ a b : C(SConfig S, ℝ), k = sepKer a b}

omit [∀ k, NeZero (S k)] in
theorem one_mem_sepSet : (1 : C(SConfig S × SConfig S, ℝ)) ∈ sepSet (S := S) :=
  ⟨1, 1, by
    ext p
    show (1 : ℝ) = 1 * 1
    ring⟩

omit [∀ k, NeZero (S k)] in
theorem mul_mem_sepSet {x y : C(SConfig S × SConfig S, ℝ)} (hx : x ∈ sepSet (S := S))
    (hy : y ∈ sepSet (S := S)) : x * y ∈ sepSet (S := S) := by
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨a', b', rfl⟩ := hy
  exact ⟨a * a', b * b', by
    ext p
    show a p.1 * b p.2 * (a' p.1 * b' p.2) = a p.1 * a' p.1 * (b p.2 * b' p.2)
    ring⟩

omit [∀ k, NeZero (S k)] in
theorem mul_mem_span_sepSet {x y : C(SConfig S × SConfig S, ℝ)}
    (hx : x ∈ Submodule.span ℝ (sepSet (S := S))) (hy : y ∈ Submodule.span ℝ (sepSet (S := S))) :
    x * y ∈ Submodule.span ℝ (sepSet (S := S)) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (mul_mem_sepSet hx hy)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [add_mul]
      exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c ha
  | zero => simp
  | add a b _ _ ha hb =>
    rw [mul_add]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c ha

variable (G) in
/-- Finite sums of separable continuous kernels, a subalgebra of `C(X × X, ℝ)`. -/
def sepAlgG : Subalgebra ℝ C(SConfig S × SConfig S, ℝ) :=
  { Submodule.span ℝ (sepSet (S := S)) with
    mul_mem' := fun hx hy => mul_mem_span_sepSet hx hy
    one_mem' := Submodule.subset_span one_mem_sepSet
    algebraMap_mem' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.subset_span one_mem_sepSet) }

local notation "sepAlg" => sepAlgG G

theorem sepAlg_separatesPoints : ((sepAlgG G (S := S))).SeparatesPoints := by
  intro p q hpq
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
    obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := p.2)) (isClosed_singleton (x := q.2))
      (Set.disjoint_singleton.2 h2)
    refine ⟨⇑(sepKer 1 u), ⟨sepKer 1 u, Submodule.subset_span ⟨1, u, rfl⟩, rfl⟩, ?_⟩
    have e0 : u p.2 = 0 := hu0 (Set.mem_singleton _)
    have e1 : u q.2 = 1 := hu1 (Set.mem_singleton _)
    show (1 : ℝ) * u p.2 ≠ 1 * u q.2
    rw [e0, e1]
    norm_num
  · obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := p.1)) (isClosed_singleton (x := q.1))
      (Set.disjoint_singleton.2 h1)
    refine ⟨⇑(sepKer u 1), ⟨sepKer u 1, Submodule.subset_span ⟨u, 1, rfl⟩, rfl⟩, ?_⟩
    have e0 : u p.1 = 0 := hu0 (Set.mem_singleton _)
    have e1 : u q.1 = 1 := hu1 (Set.mem_singleton _)
    show u p.1 * (1 : ℝ) ≠ u q.1 * 1
    rw [e0, e1]
    norm_num

theorem norm_kOp_le {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) : ‖kOp hk hC‖ ≤ C := by
  unfold kOp
  exact LinearMap.mkContinuous_norm_le _ (const_nonneg_of_bound hC) _

theorem norm_kOpC_le (k : C(SConfig S × SConfig S, ℝ)) : ‖kOpC k‖ ≤ ‖k‖ :=
  norm_kOp_le _ _

theorem kOpC_zero : kOpC (0 : C(SConfig S × SConfig S, ℝ)) = 0 :=
  norm_le_zero_iff.1 ((norm_kOpC_le 0).trans_eq norm_zero)

theorem kOpC_add (k₁ k₂ : C(SConfig S × SConfig S, ℝ)) :
    kOpC (k₁ + k₂) = kOpC k₁ + kOpC k₂ := by
  ext f : 1
  change kOpC (k₁ + k₂) f = kOpC k₁ f + kOpC k₂ f
  refine Lp.ext ?_
  have hb : ∀ k : C(SConfig S × SConfig S, ℝ), ∀ p, |k p| ≤ ‖k‖ := fun k p => by
    rw [← Real.norm_eq_abs]
    exact k.norm_coe_le_norm p
  filter_upwards [coeFn_kOp (k₁ + k₂).continuous.measurable (hb (k₁ + k₂)) f,
    Lp.coeFn_add (kOpC k₁ f) (kOpC k₂ f), coeFn_kOp k₁.continuous.measurable (hb k₁) f,
    coeFn_kOp k₂.continuous.measurable (hb k₂) f] with V h h' h1 h2
  have e : (kOpC (k₁ + k₂) f) V = applyK (⇑(k₁ + k₂)) f V := h
  have e1 : (kOpC k₁ f) V = applyK (⇑k₁) f V := h1
  have e2 : (kOpC k₂ f) V = applyK (⇑k₂) f V := h2
  rw [e, h', Pi.add_apply, e1, e2]
  show ∫ V', ((k₁ (V, V') + k₂ (V, V') : ℝ) : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S))) =
    (∫ V', (k₁ (V, V') : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))) +
      ∫ V', (k₂ (V, V') : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
  rw [← integral_add (integrable_applyK k₁.continuous.measurable (hb k₁) V f)
    (integrable_applyK k₂.continuous.measurable (hb k₂) V f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
  dsimp only
  push_cast
  ring

theorem kOpC_smul (c : ℝ) (k : C(SConfig S × SConfig S, ℝ)) :
    kOpC (c • k) = (c : ℂ) • kOpC k := by
  ext f : 1
  change kOpC (c • k) f = (c : ℂ) • kOpC k f
  refine Lp.ext ?_
  have hb : ∀ k : C(SConfig S × SConfig S, ℝ), ∀ p, |k p| ≤ ‖k‖ := fun k p => by
    rw [← Real.norm_eq_abs]
    exact k.norm_coe_le_norm p
  filter_upwards [coeFn_kOp (c • k).continuous.measurable (hb (c • k)) f,
    Lp.coeFn_smul (c : ℂ) (kOpC k f), coeFn_kOp k.continuous.measurable (hb k) f] with V h h' h1
  have e : (kOpC (c • k) f) V = applyK (⇑(c • k)) f V := h
  have e1 : (kOpC k f) V = applyK (⇑k) f V := h1
  rw [e, h', Pi.smul_apply, e1, smul_eq_mul]
  show ∫ V', ((c * k (V, V') : ℝ) : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S))) =
    (c : ℂ) * ∫ V', (k (V, V') : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
  dsimp only
  push_cast
  ring

/-- **Every kernel in `sepAlg` gives a compact operator.** -/
theorem isCompactOperator_kOpC_of_mem {k : C(SConfig S × SConfig S, ℝ)}
    (hk : k ∈ (sepAlgG G (S := S))) : IsCompactOperator (kOpC k) := by
  change k ∈ Submodule.span ℝ (sepSet (S := S)) at hk
  induction hk using Submodule.span_induction with
  | mem k hk =>
    obtain ⟨a, b, rfl⟩ := hk
    exact isCompactOperator_kOpC_sepKer a b
  | zero =>
    rw [kOpC_zero]
    exact isCompactOperator_zero
  | add x y _ _ hx hy =>
    rw [kOpC_add, FunLike.coe_add]
    exact hx.add hy
  | smul c x _ hx =>
    rw [kOpC_smul, FunLike.coe_smul]
    exact hx.smul (c : ℂ)

/-! ## Continuity of the transfer kernel and compactness of `T` -/

/-- **The transfer kernel is jointly continuous.** -/
theorem continuous_kernel {β : ℝ} (hβ : 0 ≤ β) :
    Continuous fun p : SConfig S × SConfig S => kernel β p.1 p.2 := by
  have hI : Continuous fun p : SConfig S × SConfig S =>
      ∫ W, Real.exp (-β * tAction p.1 p.2 W) ∂((YangMillsMassGap.R5.tHaarG G (S := S))) := by
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) (fun p => ?_) (fun p => ?_)
      (integrable_const _) (Filter.Eventually.of_forall fun W => ?_)
    · exact (Real.continuous_exp.comp
        (continuous_const.mul (continuous_tAction p.1 p.2))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun W => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith [tAction_nonneg p.1 p.2 W])
    · have hT : Continuous fun p : SConfig S × SConfig S => tAction p.1 p.2 W := by
        have h := continuous_tAction_full.comp
          ((continuous_id : Continuous fun p : SConfig S × SConfig S => p).prodMk
            (continuous_const : Continuous fun _ : SConfig S × SConfig S => W))
        exact h
      exact Real.continuous_exp.comp (continuous_const.mul hT)
  have h1 : Continuous fun p : SConfig S × SConfig S => Real.exp (-(β / 2) * sAction p.1) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_sAction.comp continuous_fst))
  have h2 : Continuous fun p : SConfig S × SConfig S => Real.exp (-(β / 2) * sAction p.2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_sAction.comp continuous_snd))
  exact (h1.mul h2).mul hI

/-- **The transfer operator is compact.** -/
theorem transferOp_isCompactOperator {β : ℝ} (hβ : 0 ≤ β) :
    IsCompactOperator ((YangMillsMassGap.R5.transferOpG G (S := S)) hβ) := by
  have happrox : ∀ n : ℕ, ∃ g : (sepAlgG G (S := S)), ∀ p,
      ‖(g : SConfig S × SConfig S → ℝ) p - kernel β p.1 p.2‖ < 1 / ((n : ℝ) + 1) := fun n =>
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints sepAlg
      sepAlg_separatesPoints _ (continuous_kernel hβ) _ (by positivity)
  choose g hg using happrox
  rw [transferOp_eq_kOp hβ]
  refine isCompactOperator_of_tendsto (l := Filter.atTop)
    (F := fun n => kOpC (g n : C(SConfig S × SConfig S, ℝ)))
    ?_ (Filter.Eventually.of_forall fun n => isCompactOperator_kOpC_of_mem (g n).2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖kOpC (g n : C(SConfig S × SConfig S, ℝ)) -
      kOp (measurable_kernel β) (fun p : SConfig S × SConfig S => abs_kernel_le hβ p.1 p.2)‖ ≤
        1 / ((n : ℝ) + 1) :=
    norm_kOp_sub_le _ _ _ _ fun p => by
      rw [← Real.norm_eq_abs]
      exact (hg n p).le
  have hmono : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by have := (Nat.cast_le (α := ℝ)).2 hn; linarith)
  exact lt_of_le_of_lt (hle.trans hmono) hN

end YangMillsMassGap.R5
