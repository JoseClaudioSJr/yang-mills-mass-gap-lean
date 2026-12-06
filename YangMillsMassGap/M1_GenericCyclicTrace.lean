import YangMillsMassGap.M1_GenericKernelTrace
import YangMillsMassGap.G5C2_Trace

/-! M1.6-B1: cyclic products equal diagonal kernel integrals for arbitrary
probability spaces. Adapted from G5C2_Trace, without assuming a cubic lattice.
The weighted identity is retained for later insertion/correlation estimates. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace YangMillsMassGap.M1.GenericKernel
variable {X : Type*} [MeasureSpace X] [IsProbabilityMeasure (volume : Measure X)] [Nonempty X]
abbrev pairKernel (k : X × X → ℝ) (a b : X) : ℝ := k (a,b)

/-- Splitting off the first coordinate of a product of copies of the probability measure. -/
theorem integral_fin_cons {n : ℕ} (g : (Fin (n + 1) → X) → ℝ) :
    ∫ w, g w ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure X)) =
      ∫ p, g (Fin.cons p.1 p.2) ∂(((volume : Measure X)).prod
        (Measure.pi fun _ : Fin n => (volume : Measure X))) := by
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure X)) 0).symm).integral_comp']
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero',
    Equiv.coe_fn_mk]

/-- The weighted path `K(a, w₀) g₀(w₀) K(w₀, w₁) g₁(w₁) ⋯ K(w_{m−1}, b)`. -/
def chain (k : X × X → ℝ) : (m : ℕ) → (Fin m → X → ℝ) → X → (Fin m → X) →
    X → ℝ
  | 0, _, a, _, b => pairKernel k a b
  | m + 1, g, a, w, b => pairKernel k a (w 0) * g 0 (w 0) * chain k m (Fin.tail g) (w 0) (Fin.tail w) b

/-- The weighted iterated kernel. The operator identification with insertions is separate. -/
def wk (k : X × X → ℝ) : (m : ℕ) → (Fin m → X → ℝ) → X → X → ℝ
  | 0, _, a, b => pairKernel k a b
  | m + 1, g, a, b => ∫ c, pairKernel k a c * g 0 c * wk k m (Fin.tail g) c b ∂((volume : Measure X))

theorem measurable_chain {k : X × X → ℝ} (hk : Measurable k) : ∀ (m : ℕ) (g : Fin m → X → ℝ), (∀ i, Measurable (g i)) →
    Measurable fun q : X × (Fin m → X) × X => chain k m g q.1 q.2.1 q.2.2
  | 0, g, _ => by
    have hp : Measurable fun q : X × (Fin 0 → X) × X => (q.1, q.2.2) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have h := hk.comp hp
    exact h
  | m + 1, g, hg => by
    have h0 : Measurable fun q : X × (Fin (m + 1) → X) × X => q.2.1 0 :=
      (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
    have htail : Measurable fun w : Fin (m + 1) → X => Fin.tail w :=
      measurable_pi_lambda (fun w : Fin (m + 1) → X => fun j : Fin m => w j.succ)
        fun j => measurable_pi_apply j.succ
    have ht : Measurable fun q : X × (Fin (m + 1) → X) × X =>
        Fin.tail q.2.1 :=
      htail.comp (measurable_fst.comp measurable_snd)
    have hK : Measurable fun q : X × (Fin (m + 1) → X) × X =>
        pairKernel k q.1 (q.2.1 0) := by
      have hp : Measurable fun q : X × (Fin (m + 1) → X) × X =>
          (q.1, q.2.1 0) := measurable_fst.prodMk h0
      have h := hk.comp hp
      exact h
    have hG : Measurable fun q : X × (Fin (m + 1) → X) × X =>
        g 0 (q.2.1 0) := (hg 0).comp h0
    have hC : Measurable fun q : X × (Fin (m + 1) → X) × X =>
        chain k m (Fin.tail g) (q.2.1 0) (Fin.tail q.2.1) q.2.2 := by
      have hp : Measurable fun q : X × (Fin (m + 1) → X) × X =>
          (q.2.1 0, Fin.tail q.2.1, q.2.2) :=
        h0.prodMk (ht.prodMk (measurable_snd.comp measurable_snd))
      have h := (measurable_chain hk m (Fin.tail g) fun i => hg i.succ).comp hp
      exact h
    exact (hK.mul hG).mul hC

theorem abs_chain_le {k : X × X → ℝ} (hb : ∀ p, |k p| ≤ 1) {C : ℝ} (hC0 : 0 ≤ C) :
    ∀ (m : ℕ) (g : Fin m → X → ℝ), (∀ i V, |g i V| ≤ C) →
      ∀ (a : X) (w : Fin m → X) (b : X), |chain k m g a w b| ≤ C ^ m
  | 0, g, _, a, w, b => by
    rw [pow_zero]
    exact hb (a,b)
  | m + 1, g, hg, a, w, b => by
    have ih := abs_chain_le hb hC0 m (Fin.tail g) (fun i V => hg i.succ V) (w 0) (Fin.tail w) b
    have hk := hb (a,w 0)
    have h0 := hg 0 (w 0)
    show |pairKernel k a (w 0) * g 0 (w 0) * chain k m (Fin.tail g) (w 0) (Fin.tail w) b| ≤
      C ^ (m + 1)
    rw [abs_mul, abs_mul, pow_succ']
    calc |pairKernel k a (w 0)| * |g 0 (w 0)| * |chain k m (Fin.tail g) (w 0) (Fin.tail w) b|
        ≤ 1 * C * C ^ m := by gcongr
      _ = C * C ^ m := by ring

/-- **Integrating out the intermediate slices of a weighted path.** -/
theorem integral_chain {k : X × X → ℝ} (hk : Measurable k) (hb : ∀ p, |k p| ≤ 1) {C : ℝ} (hC0 : 0 ≤ C) :
    ∀ (m : ℕ) (g : Fin m → X → ℝ), (∀ i, Measurable (g i)) → (∀ i V, |g i V| ≤ C) →
      ∀ a b : X,
        ∫ w, chain k m g a w b ∂(Measure.pi fun _ : Fin m => (volume : Measure X)) = wk k m g a b
  | 0, g, _, _, a, b => by
    show ∫ _w, pairKernel k a b ∂(Measure.pi fun _ : Fin 0 => (volume : Measure X)) = pairKernel k a b
    simp
  | m + 1, g, hgm, hg, a, b => by
    rw [integral_fin_cons]
    have hpt : ∀ p : X × (Fin m → X),
        chain k (m + 1) g a (Fin.cons p.1 p.2 : Fin (m + 1) → X) b =
          pairKernel k a p.1 * g 0 p.1 * chain k m (Fin.tail g) p.1 p.2 b := fun p => by
      simp only [chain, Fin.cons_zero, Fin.tail_cons]
    have h1 : Measurable fun p : X × (Fin m → X) => pairKernel k a p.1 := by
      have hp : Measurable fun p : X × (Fin m → X) => (a, p.1) :=
        measurable_const.prodMk measurable_fst
      have h := hk.comp hp
      exact h
    have h2 : Measurable fun p : X × (Fin m → X) => g 0 p.1 :=
      (hgm 0).comp measurable_fst
    have h3 : Measurable fun p : X × (Fin m → X) =>
        chain k m (Fin.tail g) p.1 p.2 b := by
      have hp : Measurable fun p : X × (Fin m → X) => (p.1, p.2, b) :=
        measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
      have h := (measurable_chain hk m (Fin.tail g) fun i => hgm i.succ).comp hp
      exact h
    have hint : Integrable (fun p : X × (Fin m → X) =>
        pairKernel k a p.1 * g 0 p.1 * chain k m (Fin.tail g) p.1 p.2 b)
        (((volume : Measure X)).prod (Measure.pi fun _ : Fin m => (volume : Measure X))) := by
      refine Integrable.of_bound ((h1.mul h2).mul h3).aestronglyMeasurable (C * C ^ m)
        (Filter.Eventually.of_forall fun p => ?_)
      have hk := hb (a,p.1)
      have h0 := hg 0 p.1
      have hc := abs_chain_le hb hC0 m (Fin.tail g) (fun i V => hg i.succ V) p.1 p.2 b
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |pairKernel k a p.1| * |g 0 p.1| * |chain k m (Fin.tail g) p.1 p.2 b|
          ≤ 1 * C * C ^ m := by gcongr
        _ = C * C ^ m := by ring
    refine (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans ?_
    rw [integral_prod _ hint]
    show _ = ∫ c, pairKernel k a c * g 0 c * wk k m (Fin.tail g) c b ∂((volume : Measure X))
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    show ∫ w, pairKernel k a c * g 0 c * chain k m (Fin.tail g) c w b
        ∂(Measure.pi fun _ : Fin m => (volume : Measure X)) =
      pairKernel k a c * g 0 c * wk k m (Fin.tail g) c b
    rw [integral_const_mul,
      integral_chain hk hb hC0 m (Fin.tail g) (fun i => hgm i.succ) (fun i V => hg i.succ V) c b]

/-- An open path of `m + 1` slices, with weights, ending in `K(v_m, b)`. -/
theorem chain_open_eq (k : X × X → ℝ) :
    ∀ (m : ℕ) (F : Fin (m + 1) → X → ℝ) (v : Fin (m + 1) → X) (b : X),
      (∏ i : Fin m, (F i.castSucc (v i.castSucc) * pairKernel k (v i.castSucc) (v i.succ))) *
          (F (Fin.last m) (v (Fin.last m)) * pairKernel k (v (Fin.last m)) b) =
        F 0 (v 0) * chain k m (Fin.tail F) (v 0) (Fin.tail v) b
  | 0, F, v, b => by
    rw [Fin.prod_univ_zero, one_mul]
    rfl
  | m + 1, F, v, b => by
    have ih := chain_open_eq k m (Fin.tail F) (Fin.tail v) b
    have e1 : ∀ i : Fin m,
        F i.succ.castSucc (v i.succ.castSucc) * pairKernel k (v i.succ.castSucc) (v i.succ.succ) =
          Fin.tail F i.castSucc (Fin.tail v i.castSucc) *
            pairKernel k (Fin.tail v i.castSucc) (Fin.tail v i.succ) := fun i => by
      simp only [Fin.tail, Fin.succ_castSucc]
    have e2 : F (Fin.last (m + 1)) (v (Fin.last (m + 1))) * pairKernel k (v (Fin.last (m + 1))) b =
        Fin.tail F (Fin.last m) (Fin.tail v (Fin.last m)) *
          pairKernel k (Fin.tail v (Fin.last m)) b := by
      simp only [Fin.tail, Fin.succ_last]
    rw [Fin.prod_univ_succ, Finset.prod_congr rfl fun i _ => e1 i, e2]
    show F 0 (v 0) * pairKernel k (v 0) (Fin.tail v 0) *
          (∏ i : Fin m, (Fin.tail F i.castSucc (Fin.tail v i.castSucc) *
            pairKernel k (Fin.tail v i.castSucc) (Fin.tail v i.succ))) *
          (Fin.tail F (Fin.last m) (Fin.tail v (Fin.last m)) *
            pairKernel k (Fin.tail v (Fin.last m)) b) =
        F 0 (v 0) * (pairKernel k (v 0) (Fin.tail v 0) * Fin.tail F 0 (Fin.tail v 0) *
          chain k m (Fin.tail (Fin.tail F)) (Fin.tail v 0) (Fin.tail (Fin.tail v)) b)
    rw [mul_assoc (F 0 (v 0) * pairKernel k (v 0) (Fin.tail v 0)), ih]
    ring

/-- The cyclic product over `ℤ/(n+1)` as a weighted path from `V₀` back to `V₀`. -/
theorem cyclic_prod_eq (k : X × X → ℝ) (n : ℕ) (F : Fin (n + 1) → X → ℝ)
    (V : Fin (n + 1) → X) :
    ∏ t : Fin (n + 1), (F t (V t) * pairKernel k (V t) (V (t + 1))) =
      F 0 (V 0) * chain k n (Fin.tail F) (V 0) (Fin.tail V) (V 0) := by
  have h1 : ∏ i : Fin n, (F i.castSucc (V i.castSucc) * pairKernel k (V i.castSucc) (V (i.castSucc + 1))) =
      ∏ i : Fin n, (F i.castSucc (V i.castSucc) * pairKernel k (V i.castSucc) (V i.succ)) :=
    Finset.prod_congr rfl fun i _ => by rw [Fin.coeSucc_eq_succ]
  have h2 : F (Fin.last n) (V (Fin.last n)) * pairKernel k (V (Fin.last n)) (V (Fin.last n + 1)) =
      F (Fin.last n) (V (Fin.last n)) * pairKernel k (V (Fin.last n)) (V 0) := by
    rw [Fin.last_add_one]
  rw [Fin.prod_univ_castSucc, h1, h2]
  exact chain_open_eq k n F V (V 0)

/-- **The cyclic integral with insertions as a diagonal integral.** -/
theorem integral_cyclic_fin {k : X × X → ℝ} (hk : Measurable k) (hb : ∀ p, |k p| ≤ 1) (n : ℕ) (F : Fin (n + 1) → X → ℝ)
    (hF : ∀ t, Measurable (F t)) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t V, |F t V| ≤ C) :
    ∫ V, ∏ t : Fin (n + 1), (F t (V t) * pairKernel k (V t) (V (t + 1)))
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure X)) =
      ∫ a, F 0 a * wk k n (Fin.tail F) a a ∂((volume : Measure X)) := by
  refine (integral_congr_ae (Filter.Eventually.of_forall fun V => cyclic_prod_eq k n F V)).trans ?_
  rw [integral_fin_cons]
  have hpt : ∀ p : X × (Fin n → X),
      F 0 ((Fin.cons p.1 p.2 : Fin (n + 1) → X) 0) *
          chain k n (Fin.tail F) ((Fin.cons p.1 p.2 : Fin (n + 1) → X) 0)
            (Fin.tail (Fin.cons p.1 p.2 : Fin (n + 1) → X))
            ((Fin.cons p.1 p.2 : Fin (n + 1) → X) 0) =
        F 0 p.1 * chain k n (Fin.tail F) p.1 p.2 p.1 := fun p => by
    simp only [Fin.cons_zero, Fin.tail_cons]
  have h1 : Measurable fun p : X × (Fin n → X) => F 0 p.1 :=
    (hF 0).comp measurable_fst
  have h2 : Measurable fun p : X × (Fin n → X) =>
      chain k n (Fin.tail F) p.1 p.2 p.1 := by
    have hp : Measurable fun p : X × (Fin n → X) => (p.1, p.2, p.1) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_fst)
    have h := (measurable_chain hk n (Fin.tail F) fun i => hF i.succ).comp hp
    exact h
  have hint : Integrable (fun p : X × (Fin n → X) =>
      F 0 p.1 * chain k n (Fin.tail F) p.1 p.2 p.1)
      (((volume : Measure X)).prod (Measure.pi fun _ : Fin n => (volume : Measure X))) := by
    refine Integrable.of_bound (h1.mul h2).aestronglyMeasurable (C * C ^ n)
      (Filter.Eventually.of_forall fun p => ?_)
    have h0 := hC 0 p.1
    have hc := abs_chain_le hb hC0 n (Fin.tail F) (fun i V => hC i.succ V) p.1 p.2 p.1
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h0 hc (abs_nonneg _) hC0
  refine (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  show ∫ w, F 0 a * chain k n (Fin.tail F) a w a ∂(Measure.pi fun _ : Fin n => (volume : Measure X)) =
    F 0 a * wk k n (Fin.tail F) a a
  rw [integral_const_mul,
    integral_chain hk hb hC0 n (Fin.tail F) (fun i => hF i.succ) (fun i V => hC i.succ V) a a]

/-- With all weights `1`, the weighted iterated kernel is `K^{(m)}`, the kernel of `T^{m+1}`. -/
theorem wk_one (k : X × X → ℝ) : ∀ (m : ℕ) (a b : X), wk k m (fun _ _ => 1) a b = kpow k m (a, b)
  | 0, _, _ => rfl
  | m + 1, a, b => by
    show ∫ c, pairKernel k a c * 1 * wk k m (fun _ _ => 1) c b ∂((volume : Measure X)) =
      ∫ c, pairKernel k a c * kpow k m (c, b) ∂((volume : Measure X))
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    show pairKernel k a c * 1 * wk k m (fun _ _ => 1) c b = pairKernel k a c * kpow k m (c, b)
    rw [mul_one, wk_one k m c b]


/-- Unweighted cyclic integral equals the diagonal of the iterated kernel. -/
theorem cycle_eq_diagonal {k : X × X → ℝ} (hk : Measurable k)
    (hb : ∀ p, |k p| ≤ 1) (n : ℕ) :
    (∫ V, ∏ t : Fin (n+1), k (V t, V (t+1))
      ∂(Measure.pi fun _ : Fin (n+1) => (volume : Measure X))) =
    ∫ a, kpow k n (a,a) ∂(volume : Measure X) := by
  have h := integral_cyclic_fin hk hb n (fun _ _ => (1 : ℝ))
    (fun _ => measurable_const) zero_le_one (fun _ _ => by simp)
  simp only [one_mul] at h
  refine h.trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun a => wk_one k n a a)

/-- Complete generic cycle-to-basis-trace identity for temporal lengths ≥ 2. -/
theorem hasSum_trace_cycle {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (H X)) {k : X × X → ℝ}
    (hk : Measurable k) (hb : ∀ p, |k p| ≤ 1)
    (hsym : ∀ x y, k (x,y) = k (y,x)) (hop : (kOp hk hb).IsSymmetric)
    (m : ℕ) :
    HasSum (fun i => inner ℂ (b i) (((kOp hk hb) ^ (m+2)) (b i)))
      ((∫ V, ∏ t : Fin (m+2), k (V t,V (t+1))
        ∂(Measure.pi fun _ : Fin (m+2) => (volume : Measure X)) : ℝ) : ℂ) := by
  rw [cycle_eq_diagonal hk hb (m+1)]
  exact hasSum_trace_diagonal b hk hb hsym hop m

end YangMillsMassGap.M1.GenericKernel
#print axioms YangMillsMassGap.M1.GenericKernel.hasSum_trace_cycle
