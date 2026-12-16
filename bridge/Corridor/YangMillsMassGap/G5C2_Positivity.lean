import YangMillsMassGap.G5C2_Transfer
import YangMillsMassGap.G5C_RP

/-!
# G5-C2 (part 2): the transfer kernel is positive (`T ≥ 0` as a quadratic form)

For `β ≥ 0` and every bounded measurable real function `f` of a slice configuration,

  `∫∫ f(V) K_β(V, V') f(V') dV dV' ≥ 0`     (`kernel_form_nonneg`),

where `dV` is the product Haar measure of the slice (`sHaar`). This is positivity of the transfer
operator `(Tf)(V) = ∫ K_β(V, V') f(V') dV'` as a quadratic form on bounded functions.

Proof (the C1-E argument at the level of one time step):

* **doubling of the temporal links**: if `a, b` are independent Haar configurations of the
  temporal links, `W = a b⁻¹` (site by site) is Haar (`tHaar_doubling`);
* **factorization**: with `W = a b⁻¹`, every temporal plaquette satisfies
  `Re tr(W_y V'_{y,k} W_{y+k}⁻¹ V_{y,k}⁻¹) = Re tr(X_{y,k}(V, a) X_{y,k}(V', b)ᴴ)`,
  `X_{y,k}(V, a) = a_{y+k}⁻¹ V_{y,k}⁻¹ a_y` (`tTerm_doubled`, from `bdry_identity`);
* hence `f(V) K_β(V, V') f(V')` integrates to
  `e^{−β|E|} ∫∫ G(V, a) G(V', b) exp((β/d) Σ_e Re tr(X_e(V, a) X_e(V', b)ᴴ))`,
  `G(V, a) = f(V) e^{−β/2 · S_s(V)}`, which is `≥ 0` by `integral_exp_frob_nonneg` with
  `ν = sHaar ⊗ tHaar`.

Here only the quadratic form on bounded measurable real `f`. Later parts: `T` as a bounded
positive operator on complex `L²(sHaar)` (`G5C2_Operator.lean`), the kernel form of `Z_β`
(`G5C2_Partition.lean`), and the finite-volume spectral gap (`G5C2_Gap.lean`).
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C

noncomputable section

namespace YangMillsMassGap.G5C2

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "haarSU2" => YangMillsMassGap.G5B.haarG G

local notation "doubled" => YangMillsMassGap.G5C.doubledG G

local notation "SConfig" => YangMillsMassGap.G5C2.SConfigG G

local notation "TConfig" => YangMillsMassGap.G5C2.TConfigG G

local notation "reTr" => YangMillsMassGap.G5C2.reTrG G

local notation "sHaar" => YangMillsMassGap.G5C2.sHaarG G

local notation "tHaar" => YangMillsMassGap.G5C2.tHaarG G


/-! ## Rearranging a product of four factors -/

/-- `((x, a), (x', b)) ↦ ((x, x'), (a, b))`. -/
def shuffle {α β : Type*} (z : (α × β) × (α × β)) : (α × α) × (β × β) :=
  ((z.1.1, z.2.1), (z.1.2, z.2.2))

theorem measurePreserving_shuffle {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] :
    MeasurePreserving (shuffle : (α × β) × (α × β) → (α × α) × (β × β))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) := by
  have h1 := measurePreserving_prodAssoc μ ν (μ.prod ν)
  have h2 := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ν μ ν).symm
  have h3 := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id ν))
  have h4 := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc μ ν ν)
  have h5 := (measurePreserving_prodAssoc μ μ (ν.prod ν)).symm
  convert h5.comp (h4.comp (h3.comp (h2.comp h1))) using 1
  funext z
  rfl

/-! ## Doubling of the temporal links -/

variable {L : ℕ} [NeZero L]

variable (G) in
/-- `W = a b⁻¹`, site by site. -/
def tdoubleG (ab : TConfig L × TConfig L) : TConfig L := fun y => ab.1 y * (ab.2 y)⁻¹

local notation "tdouble" => tdoubleG G

omit [NeZero L] in
theorem continuous_tdouble : Continuous ((tdoubleG G (L := L))) := by
  unfold tdoubleG
  fun_prop

/-- **`a b⁻¹` is Haar** when `a, b` are independent Haar configurations of the temporal links. -/
theorem tHaar_doubling : (((YangMillsMassGap.G5C2.tHaarG G (L := L))).prod tHaar).map tdouble = tHaar := by
  have he := (measurePreserving_arrowProdEquivProdArrow SU2 SU2 (SSite L)
    (fun _ => haarSU2) (fun _ => haarSU2)).map_eq
  have hφ : Measurable (fun p : SU2 × SU2 => p.1 * p.2⁻¹) :=
    (continuous_fst.mul continuous_snd.inv).measurable
  unfold tHaarG
  rw [← he, Measure.map_map continuous_tdouble.measurable (MeasurableEquiv.measurable _)]
  have hcomp : tdouble ∘ (MeasurableEquiv.arrowProdEquivProdArrow SU2 SU2 (SSite L)) =
      fun w y => (fun p : SU2 × SU2 => p.1 * p.2⁻¹) (w y) := by
    funext w y
    rfl
  rw [hcomp, Measure.pi_map_pi (fun _ => hφ.aemeasurable)]
  congr 1
  funext y
  exact haarSU2_doubling

/-! ## Factorization of the temporal plaquettes -/

/-- `X_e(V, a) = a_{y+k}⁻¹ V_e⁻¹ a_y` for the spatial link `e = (y, k)`. -/
def slX (e : SLink L) (V : SConfig L) (a : TConfig L) : SU2 :=
  (a (sshift e.1 e.2))⁻¹ * (V e)⁻¹ * a e.1

omit [NeZero L] in
/-- **Temporal plaquette with doubled temporal links**:
`1 − (1/d) Re tr(W_y V'_e W_{y+k}⁻¹ V_e⁻¹) = 1 − (1/d) Re tr(X_e(V, a) X_e(V', b)ᴴ)` for `W = a b⁻¹`. -/
theorem tTerm_doubled (V V' : SConfig L) (a b : TConfig L) (e : SLink L) :
    tTerm V V' (tdouble (a, b)) e =
      1 - frob (slX e V a : Matrix (Fin d) (Fin d) ℂ) (slX e V' b) / (d : ℝ) := by
  show 1 - reTr ((a e.1 * (b e.1)⁻¹) * V' e * (a (sshift e.1 e.2) * (b (sshift e.1 e.2))⁻¹)⁻¹ *
    (V e)⁻¹) / (d : ℝ) = _
  unfold reTrG slX
  rw [bdry_identity]

/-- `S_t(V, V', a b⁻¹) = |E| − (1/d) Σ_e Re tr(X_e(V, a) X_e(V', b)ᴴ)`. -/
theorem tAction_doubled (p q : SConfig L × TConfig L) :
    tAction p.1 q.1 (tdouble (p.2, q.2)) =
      (Fintype.card (SLink L) : ℝ) -
        (∑ e : SLink L, frob (slX e p.1 p.2 : Matrix (Fin d) (Fin d) ℂ) (slX e q.1 q.2)) / (d : ℝ) := by
  unfold tAction
  rw [Finset.sum_congr rfl fun e _ => tTerm_doubled p.1 q.1 p.2 q.2 e, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_div]

/-! ## Positivity of the transfer kernel -/

theorem continuous_sAction : Continuous (sAction (G := G) (L := L)) := by
  unfold sAction
  refine continuous_finsetSum _ fun q _ => ?_
  have h : Continuous fun V : SConfig L => sHol V q := by
    unfold sHol
    fun_prop
  exact continuous_const.sub ((continuous_reTr.comp h).div_const (d : ℝ))

/-- The integrand of `∫∫ f K f`, with the temporal links doubled. -/
def qIntegrand (β : ℝ) (f : SConfig L → ℝ)
    (q : (SConfig L × SConfig L) × (TConfig L × TConfig L)) : ℝ :=
  f q.1.1 * f q.1.2 *
    Real.exp (-(β / 2) * sAction q.1.1 + -(β / 2) * sAction q.1.2 +
      -β * tAction q.1.1 q.1.2 (tdouble q.2))

theorem continuous_tAction_joint :
    Continuous fun q : (SConfig L × SConfig L) × (TConfig L × TConfig L) =>
      tAction q.1.1 q.1.2 (tdouble q.2) := by
  unfold tAction
  refine continuous_finsetSum _ fun e _ => ?_
  have h : Continuous fun q : (SConfig L × SConfig L) × (TConfig L × TConfig L) =>
      tdouble q.2 e.1 * q.1.2 e * (tdouble q.2 (sshift e.1 e.2))⁻¹ * (q.1.1 e)⁻¹ := by
    unfold tdoubleG
    fun_prop
  exact continuous_const.sub ((continuous_reTr.comp h).div_const (d : ℝ))

theorem exp_rearr (β s₁ s₂ n X : ℝ) :
    Real.exp (-(β / 2) * s₁ + -(β / 2) * s₂ + -β * (n - X / (d : ℝ))) =
      Real.exp (-(β * n)) *
        (Real.exp (-(β / 2) * s₁) * Real.exp (-(β / 2) * s₂) * Real.exp (β / (d : ℝ) * X)) := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The temporal integral of the kernel, through the doubling `W = a b⁻¹`. -/
theorem integral_temporal_doubled (β : ℝ) (V V' : SConfig L) :
    ∫ W, Real.exp (-β * tAction V V' W) ∂((YangMillsMassGap.G5C2.tHaarG G (L := L))) =
      ∫ ab, Real.exp (-β * tAction V V' (tdouble ab)) ∂(((YangMillsMassGap.G5C2.tHaarG G (L := L))).prod tHaar) := by
  have hc : Continuous fun W : TConfig L => Real.exp (-β * tAction V V' W) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_tAction V V'))
  have h := integral_map (μ := ((YangMillsMassGap.G5C2.tHaarG G (L := L))).prod tHaar)
    continuous_tdouble.measurable.aemeasurable hc.aestronglyMeasurable
  rw [tHaar_doubling] at h
  exact h

/-- `f(V) K_β(V, V') f(V') = ∫ (doubled integrand) d(a, b)`. -/
theorem kernel_mul_eq (β : ℝ) (f : SConfig L → ℝ) (p : SConfig L × SConfig L) :
    f p.1 * kernel β p.1 p.2 * f p.2 =
      ∫ ab, qIntegrand β f (p, ab) ∂(((YangMillsMassGap.G5C2.tHaarG G (L := L))).prod tHaar) := by
  rw [kernel, integral_temporal_doubled]
  simp only [qIntegrand, Real.exp_add]
  rw [integral_const_mul, integral_const_mul]
  ring

theorem integrable_qIntegrand {β : ℝ} (hβ : 0 ≤ β) (f : SConfig L → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ V, |f V| ≤ C) :
    Integrable (qIntegrand (L := L) β f)
      ((((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod sHaar).prod (((YangMillsMassGap.G5C2.tHaarG G (L := L))).prod tHaar)) := by
  have hmeas : Measurable (qIntegrand (L := L) β f) := by
    unfold qIntegrand
    refine ((hf.comp measurable_fst.fst).mul (hf.comp measurable_fst.snd)).mul ?_
    exact (Real.continuous_exp.comp
      (((continuous_const.mul (continuous_sAction.comp continuous_fst.fst)).add
        (continuous_const.mul (continuous_sAction.comp continuous_fst.snd))).add
          (continuous_const.mul continuous_tAction_joint))).measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C * C)
    (Filter.Eventually.of_forall fun q => ?_)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC q.1.1)
  have he : Real.exp (-(β / 2) * sAction q.1.1 + -(β / 2) * sAction q.1.2 +
      -β * tAction q.1.1 q.1.2 (tdouble q.2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by
      nlinarith [sAction_nonneg q.1.1, sAction_nonneg q.1.2,
        tAction_nonneg q.1.1 q.1.2 (tdouble q.2)])
  unfold qIntegrand
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |f q.1.1| * |f q.1.2| * Real.exp _ ≤ C * C * 1 :=
        mul_le_mul (mul_le_mul (hC _) (hC _) (abs_nonneg _) hC0) he
          (Real.exp_pos _).le (mul_nonneg hC0 hC0)
    _ = C * C := mul_one _

/-- `G(V, a) = f(V) e^{−β/2 · S_s(V)}`. -/
def gWeight (β : ℝ) (f : SConfig L → ℝ) (p : SConfig L × TConfig L) : ℝ :=
  f p.1 * Real.exp (-(β / 2) * sAction p.1)

/-- The doubled integrand, rearranged, is a kernel of the form of C1-E. -/
theorem qIntegrand_shuffle (β : ℝ) (f : SConfig L → ℝ)
    (z : (SConfig L × TConfig L) × (SConfig L × TConfig L)) :
    qIntegrand β f (shuffle z) =
      Real.exp (-(β * Fintype.card (SLink L))) *
        (gWeight β f z.1 * gWeight β f z.2 * Real.exp (β / (d : ℝ) * ∑ e : SLink L,
          frob (slX e z.1.1 z.1.2 : Matrix (Fin d) (Fin d) ℂ) (slX e z.2.1 z.2.2))) := by
  simp only [qIntegrand, shuffle, gWeight]
  rw [tAction_doubled z.1 z.2, exp_rearr]
  ring

/-- `∫∫ f K_β f = e^{−β|E|} ∫∫ G(V, a) G(V', b) exp((β/d) Σ_e Re tr(X_e(V, a) X_e(V', b)ᴴ))`. -/
theorem kernel_form_eq {β : ℝ} (f : SConfig L → ℝ)
    (hint : Integrable (qIntegrand (L := L) β f)
      ((((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod sHaar).prod (((YangMillsMassGap.G5C2.tHaarG G (L := L))).prod tHaar))) :
    ∫ p, f p.1 * kernel β p.1 p.2 * f p.2 ∂(((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod sHaar) =
      Real.exp (-(β * Fintype.card (SLink L))) *
        ∫ z, gWeight β f z.1 * gWeight β f z.2 * Real.exp (β / (d : ℝ) * ∑ e : SLink L,
          frob (slX e z.1.1 z.1.2 : Matrix (Fin d) (Fin d) ℂ) (slX e z.2.1 z.2.2))
          ∂((((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod tHaar).prod (((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod tHaar)) := by
  have hsh := measurePreserving_shuffle ((YangMillsMassGap.G5C2.sHaarG G (L := L))) ((YangMillsMassGap.G5C2.tHaarG G (L := L)))
  have h1 : ∫ p, f p.1 * kernel β p.1 p.2 * f p.2 ∂(((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod sHaar) =
      ∫ q, qIntegrand β f q
        ∂((((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod sHaar).prod (((YangMillsMassGap.G5C2.tHaarG G (L := L))).prod tHaar)) := by
    rw [integral_prod _ hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => kernel_mul_eq β f p)
  have hm : AEStronglyMeasurable (qIntegrand (L := L) β f)
      (((((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod tHaar).prod (((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod tHaar)).map shuffle) := by
    rw [hsh.map_eq]
    exact hint.aestronglyMeasurable
  have h2 := integral_map hsh.measurable.aemeasurable hm
  rw [hsh.map_eq] at h2
  rw [h1, h2, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (qIntegrand_shuffle β f))

theorem doubled_form_nonneg {β : ℝ} (hβ : 0 ≤ β) (f : SConfig L → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ V, |f V| ≤ C) :
    0 ≤ ∫ z, gWeight β f z.1 * gWeight β f z.2 * Real.exp (β / (d : ℝ) * ∑ e : SLink L,
          frob (slX e z.1.1 z.1.2 : Matrix (Fin d) (Fin d) ℂ) (slX e z.2.1 z.2.2))
          ∂((((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod tHaar).prod (((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod tHaar)) := by
  have hGm : Measurable (gWeight (L := L) β f) := by
    show Measurable fun p : SConfig L × TConfig L => f p.1 * Real.exp (-(β / 2) * sAction p.1)
    exact (hf.comp measurable_fst).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_sAction.comp continuous_fst))).measurable
  have hGC : ∀ p, |gWeight (L := L) β f p| ≤ C := by
    intro p
    have he : Real.exp (-(β / 2) * sAction p.1) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sAction_nonneg p.1])
    unfold gWeight
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |f p.1| * Real.exp (-(β / 2) * sAction p.1) ≤ |f p.1| * 1 :=
          mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ = |f p.1| := mul_one _
      _ ≤ C := hC _
  have hX : ∀ e : SLink L, Measurable fun p : SConfig L × TConfig L => slX e p.1 p.2 := by
    intro e
    have h : Continuous fun p : SConfig L × TConfig L => slX e p.1 p.2 := by
      unfold slX
      fun_prop
    exact h.measurable
  have key := integral_exp_frob_nonneg (((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod tHaar) Finset.univ
    (fun e p => slX e p.1 p.2) hX (div_nonneg hβ (Nat.cast_nonneg d)) (gWeight β f) hGm hGC
  exact key

/-- **Positivity of the transfer kernel**: for `β ≥ 0` and every bounded measurable real `f`,
`∫∫ f(V) K_β(V, V') f(V') dV dV' ≥ 0`. -/
theorem kernel_form_nonneg {β : ℝ} (hβ : 0 ≤ β) (f : SConfig L → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ V, |f V| ≤ C) :
    0 ≤ ∫ p, f p.1 * kernel β p.1 p.2 * f p.2 ∂(((YangMillsMassGap.G5C2.sHaarG G (L := L))).prod sHaar) := by
  rw [kernel_form_eq f (integrable_qIntegrand hβ f hf hC)]
  exact mul_nonneg (Real.exp_pos _).le (doubled_form_nonneg hβ f hf hC)

end YangMillsMassGap.G5C2
