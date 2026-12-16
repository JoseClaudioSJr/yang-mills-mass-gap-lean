import YangMillsMassGap.R5_Power

/-!
**R5 copy** (rectangular spatial slice `(ℤ/S₀) × (ℤ/S₁) × (ℤ/S₂)`), generated from
`G5C2_Trace.lean` by replacing the cubic side `L` with a side vector `S`; proofs unchanged
unless noted. In the text below, `L` refers to the spatial sides `S`.

# G5-C2 (part 6c): correlations as diagonal integrals of weighted iterated kernels

On the torus with time extent `n + 1`, write `F_t` for bounded measurable observables of the
time slices. The weighted iterated kernel (`wk`)

  `W^{(0)}(a, b) = K_β(a, b)`,
  `W^{(m+1)}_g(a, b) = ∫ K_β(a, c) g_0(c) W^{(m)}_{g_1, …}(c, b) dc`

is a bounded measurable integral kernel; part 7 (`G5C2_Mul.lean`, `opW_eq_kOp`) proves that it is the
kernel of the operator `T M_{g_0} T M_{g_1} ⋯ M_{g_{m−1}} T` (`M_g` = multiplication by `g`).

**Theorems.**
* `integral_chain`: integrating a weighted path `K(a, w_0) g_0(w_0) K(w_0, w_1) ⋯ K(w_{m−1}, b)`
  over the intermediate slices gives `W^{(m)}_g(a, b)` (Fubini, by induction on `m`);
* `integral_cyclic_fin`: `∫ Π_{t ∈ ℤ/(n+1)} F_t(V_t) K_β(V_t, V_{t+1}) dV = ∫ F_0(a) W^{(n)}(a, a) da`
  with weights `F_1, …, F_n`;
* (`ym_integral_prod_slices_trace` is not copied to R5.)
  `E_β[Π_t F_t(V_t)] = Z_β⁻¹ ∫ F_0(a) W^{(n)}_{F_1…F_n}(a, a) da`,
  `F_0` times the diagonal of `W^{(n)}_{F_1…F_n}`, integrated (by part 7, `W` is the kernel of
  `T M_{F_1} T ⋯ M_{F_n} T`);
* `partition_eq_trace`: `Z_β = ∫ K^{(n)}(a, a) da`, the diagonal integral of the kernel of
  `T^{n+1}` (`wk_one`: with all weights `1`, `W^{(n)} = K^{(n)}`).

Limitations: "trace" here means the integral of the diagonal of a bounded measurable kernel
(continuity of `K^{(n)}` and `W` is not proved); the operator trace (trace class, Lidskii) is not
formalized. Finite lattice, fixed `β ≥ 0`.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C

noncomputable section

namespace YangMillsMassGap.R5

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "partition" => YangMillsMassGap.G5B.partitionG G

local notation "slices" => YangMillsMassGap.R5.slicesG G

local notation "kpow" => YangMillsMassGap.R5.kpowG G

local notation "SConfig" => YangMillsMassGap.R5.SConfigG G

local notation "sHaar" => YangMillsMassGap.R5.sHaarG G


variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- Splitting off the first coordinate of a product of copies of `sHaar`. -/
theorem integral_fin_cons {n : ℕ} (g : (Fin (n + 1) → SConfig S) → ℝ) :
    ∫ w, g w ∂(Measure.pi fun _ : Fin (n + 1) => (YangMillsMassGap.R5.sHaarG G (S := S))) =
      ∫ p, g (Fin.cons p.1 p.2) ∂(((YangMillsMassGap.R5.sHaarG G (S := S))).prod
        (Measure.pi fun _ : Fin n => (YangMillsMassGap.R5.sHaarG G (S := S)))) := by
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (YangMillsMassGap.R5.sHaarG G (S := S))) 0).symm).integral_comp']
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero',
    Equiv.coe_fn_mk]

/-- The weighted path `K(a, w₀) g₀(w₀) K(w₀, w₁) g₁(w₁) ⋯ K(w_{m−1}, b)`. -/
def chain (β : ℝ) : (m : ℕ) → (Fin m → SConfig S → ℝ) → SConfig S → (Fin m → SConfig S) →
    SConfig S → ℝ
  | 0, _, a, _, b => kernel β a b
  | m + 1, g, a, w, b => kernel β a (w 0) * g 0 (w 0) * chain β m (Fin.tail g) (w 0) (Fin.tail w) b

/-- The weighted iterated kernel (bounded and measurable); `opW_eq_kOp` (part 7) identifies it with
the kernel of `T M_{g₀} T ⋯ M_{g_{m−1}} T`. -/
def wk (β : ℝ) : (m : ℕ) → (Fin m → SConfig S → ℝ) → SConfig S → SConfig S → ℝ
  | 0, _, a, b => kernel β a b
  | m + 1, g, a, b => ∫ c, kernel β a c * g 0 c * wk β m (Fin.tail g) c b ∂((YangMillsMassGap.R5.sHaarG G (S := S)))

theorem measurable_chain (β : ℝ) : ∀ (m : ℕ) (g : Fin m → SConfig S → ℝ), (∀ i, Measurable (g i)) →
    Measurable fun q : SConfig S × (Fin m → SConfig S) × SConfig S => chain β m g q.1 q.2.1 q.2.2
  | 0, g, _ => by
    have hp : Measurable fun q : SConfig S × (Fin 0 → SConfig S) × SConfig S => (q.1, q.2.2) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have h := (measurable_kernel (S := S) β).comp hp
    exact h
  | m + 1, g, hg => by
    have h0 : Measurable fun q : SConfig S × (Fin (m + 1) → SConfig S) × SConfig S => q.2.1 0 :=
      (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
    have htail : Measurable fun w : Fin (m + 1) → SConfig S => Fin.tail w :=
      measurable_pi_lambda (fun w : Fin (m + 1) → SConfig S => fun j : Fin m => w j.succ)
        fun j => measurable_pi_apply j.succ
    have ht : Measurable fun q : SConfig S × (Fin (m + 1) → SConfig S) × SConfig S =>
        Fin.tail q.2.1 :=
      htail.comp (measurable_fst.comp measurable_snd)
    have hK : Measurable fun q : SConfig S × (Fin (m + 1) → SConfig S) × SConfig S =>
        kernel β q.1 (q.2.1 0) := by
      have hp : Measurable fun q : SConfig S × (Fin (m + 1) → SConfig S) × SConfig S =>
          (q.1, q.2.1 0) := measurable_fst.prodMk h0
      have h := (measurable_kernel (S := S) β).comp hp
      exact h
    have hG : Measurable fun q : SConfig S × (Fin (m + 1) → SConfig S) × SConfig S =>
        g 0 (q.2.1 0) := (hg 0).comp h0
    have hC : Measurable fun q : SConfig S × (Fin (m + 1) → SConfig S) × SConfig S =>
        chain β m (Fin.tail g) (q.2.1 0) (Fin.tail q.2.1) q.2.2 := by
      have hp : Measurable fun q : SConfig S × (Fin (m + 1) → SConfig S) × SConfig S =>
          (q.2.1 0, Fin.tail q.2.1, q.2.2) :=
        h0.prodMk (ht.prodMk (measurable_snd.comp measurable_snd))
      have h := (measurable_chain β m (Fin.tail g) fun i => hg i.succ).comp hp
      exact h
    exact (hK.mul hG).mul hC

theorem abs_chain_le {β : ℝ} (hβ : 0 ≤ β) {C : ℝ} (hC0 : 0 ≤ C) :
    ∀ (m : ℕ) (g : Fin m → SConfig S → ℝ), (∀ i V, |g i V| ≤ C) →
      ∀ (a : SConfig S) (w : Fin m → SConfig S) (b : SConfig S), |chain β m g a w b| ≤ C ^ m
  | 0, g, _, a, w, b => by
    rw [pow_zero]
    exact abs_kernel_le hβ a b
  | m + 1, g, hg, a, w, b => by
    have ih := abs_chain_le hβ hC0 m (Fin.tail g) (fun i V => hg i.succ V) (w 0) (Fin.tail w) b
    have hk := abs_kernel_le hβ a (w 0)
    have h0 := hg 0 (w 0)
    show |kernel β a (w 0) * g 0 (w 0) * chain β m (Fin.tail g) (w 0) (Fin.tail w) b| ≤
      C ^ (m + 1)
    rw [abs_mul, abs_mul, pow_succ']
    calc |kernel β a (w 0)| * |g 0 (w 0)| * |chain β m (Fin.tail g) (w 0) (Fin.tail w) b|
        ≤ 1 * C * C ^ m := by gcongr
      _ = C * C ^ m := by ring

/-- **Integrating out the intermediate slices of a weighted path.** -/
theorem integral_chain {β : ℝ} (hβ : 0 ≤ β) {C : ℝ} (hC0 : 0 ≤ C) :
    ∀ (m : ℕ) (g : Fin m → SConfig S → ℝ), (∀ i, Measurable (g i)) → (∀ i V, |g i V| ≤ C) →
      ∀ a b : SConfig S,
        ∫ w, chain β m g a w b ∂(Measure.pi fun _ : Fin m => (YangMillsMassGap.R5.sHaarG G (S := S))) = wk β m g a b
  | 0, g, _, _, a, b => by
    show ∫ _w, kernel β a b ∂(Measure.pi fun _ : Fin 0 => (YangMillsMassGap.R5.sHaarG G (S := S))) = kernel β a b
    simp
  | m + 1, g, hgm, hg, a, b => by
    rw [integral_fin_cons]
    have hpt : ∀ p : SConfig S × (Fin m → SConfig S),
        chain β (m + 1) g a (Fin.cons p.1 p.2 : Fin (m + 1) → SConfig S) b =
          kernel β a p.1 * g 0 p.1 * chain β m (Fin.tail g) p.1 p.2 b := fun p => by
      simp only [chain, Fin.cons_zero, Fin.tail_cons]
    have h1 : Measurable fun p : SConfig S × (Fin m → SConfig S) => kernel β a p.1 := by
      have hp : Measurable fun p : SConfig S × (Fin m → SConfig S) => (a, p.1) :=
        measurable_const.prodMk measurable_fst
      have h := (measurable_kernel (S := S) β).comp hp
      exact h
    have h2 : Measurable fun p : SConfig S × (Fin m → SConfig S) => g 0 p.1 :=
      (hgm 0).comp measurable_fst
    have h3 : Measurable fun p : SConfig S × (Fin m → SConfig S) =>
        chain β m (Fin.tail g) p.1 p.2 b := by
      have hp : Measurable fun p : SConfig S × (Fin m → SConfig S) => (p.1, p.2, b) :=
        measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
      have h := (measurable_chain β m (Fin.tail g) fun i => hgm i.succ).comp hp
      exact h
    have hint : Integrable (fun p : SConfig S × (Fin m → SConfig S) =>
        kernel β a p.1 * g 0 p.1 * chain β m (Fin.tail g) p.1 p.2 b)
        (((YangMillsMassGap.R5.sHaarG G (S := S))).prod (Measure.pi fun _ : Fin m => (YangMillsMassGap.R5.sHaarG G (S := S)))) := by
      refine Integrable.of_bound ((h1.mul h2).mul h3).aestronglyMeasurable (C * C ^ m)
        (Filter.Eventually.of_forall fun p => ?_)
      have hk := abs_kernel_le hβ a p.1
      have h0 := hg 0 p.1
      have hc := abs_chain_le hβ hC0 m (Fin.tail g) (fun i V => hg i.succ V) p.1 p.2 b
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |kernel β a p.1| * |g 0 p.1| * |chain β m (Fin.tail g) p.1 p.2 b|
          ≤ 1 * C * C ^ m := by gcongr
        _ = C * C ^ m := by ring
    refine (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans ?_
    rw [integral_prod _ hint]
    show _ = ∫ c, kernel β a c * g 0 c * wk β m (Fin.tail g) c b ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    show ∫ w, kernel β a c * g 0 c * chain β m (Fin.tail g) c w b
        ∂(Measure.pi fun _ : Fin m => (YangMillsMassGap.R5.sHaarG G (S := S))) =
      kernel β a c * g 0 c * wk β m (Fin.tail g) c b
    rw [integral_const_mul,
      integral_chain hβ hC0 m (Fin.tail g) (fun i => hgm i.succ) (fun i V => hg i.succ V) c b]

/-- An open path of `m + 1` slices, with weights, ending in `K(v_m, b)`. -/
theorem chain_open_eq (β : ℝ) :
    ∀ (m : ℕ) (F : Fin (m + 1) → SConfig S → ℝ) (v : Fin (m + 1) → SConfig S) (b : SConfig S),
      (∏ i : Fin m, (F i.castSucc (v i.castSucc) * kernel β (v i.castSucc) (v i.succ))) *
          (F (Fin.last m) (v (Fin.last m)) * kernel β (v (Fin.last m)) b) =
        F 0 (v 0) * chain β m (Fin.tail F) (v 0) (Fin.tail v) b
  | 0, F, v, b => by
    rw [Fin.prod_univ_zero, one_mul]
    rfl
  | m + 1, F, v, b => by
    have ih := chain_open_eq β m (Fin.tail F) (Fin.tail v) b
    have e1 : ∀ i : Fin m,
        F i.succ.castSucc (v i.succ.castSucc) * kernel β (v i.succ.castSucc) (v i.succ.succ) =
          Fin.tail F i.castSucc (Fin.tail v i.castSucc) *
            kernel β (Fin.tail v i.castSucc) (Fin.tail v i.succ) := fun i => by
      simp only [Fin.tail, Fin.succ_castSucc]
    have e2 : F (Fin.last (m + 1)) (v (Fin.last (m + 1))) * kernel β (v (Fin.last (m + 1))) b =
        Fin.tail F (Fin.last m) (Fin.tail v (Fin.last m)) *
          kernel β (Fin.tail v (Fin.last m)) b := by
      simp only [Fin.tail, Fin.succ_last]
    rw [Fin.prod_univ_succ, Finset.prod_congr rfl fun i _ => e1 i, e2]
    show F 0 (v 0) * kernel β (v 0) (Fin.tail v 0) *
          (∏ i : Fin m, (Fin.tail F i.castSucc (Fin.tail v i.castSucc) *
            kernel β (Fin.tail v i.castSucc) (Fin.tail v i.succ))) *
          (Fin.tail F (Fin.last m) (Fin.tail v (Fin.last m)) *
            kernel β (Fin.tail v (Fin.last m)) b) =
        F 0 (v 0) * (kernel β (v 0) (Fin.tail v 0) * Fin.tail F 0 (Fin.tail v 0) *
          chain β m (Fin.tail (Fin.tail F)) (Fin.tail v 0) (Fin.tail (Fin.tail v)) b)
    rw [mul_assoc (F 0 (v 0) * kernel β (v 0) (Fin.tail v 0)), ih]
    ring

/-- The cyclic product over `ℤ/(n+1)` as a weighted path from `V₀` back to `V₀`. -/
theorem cyclic_prod_eq (β : ℝ) (n : ℕ) (F : Fin (n + 1) → SConfig S → ℝ)
    (V : Fin (n + 1) → SConfig S) :
    ∏ t : Fin (n + 1), (F t (V t) * kernel β (V t) (V (t + 1))) =
      F 0 (V 0) * chain β n (Fin.tail F) (V 0) (Fin.tail V) (V 0) := by
  have h1 : ∏ i : Fin n, (F i.castSucc (V i.castSucc) * kernel β (V i.castSucc) (V (i.castSucc + 1))) =
      ∏ i : Fin n, (F i.castSucc (V i.castSucc) * kernel β (V i.castSucc) (V i.succ)) :=
    Finset.prod_congr rfl fun i _ => by rw [Fin.coeSucc_eq_succ]
  have h2 : F (Fin.last n) (V (Fin.last n)) * kernel β (V (Fin.last n)) (V (Fin.last n + 1)) =
      F (Fin.last n) (V (Fin.last n)) * kernel β (V (Fin.last n)) (V 0) := by
    rw [Fin.last_add_one]
  rw [Fin.prod_univ_castSucc, h1, h2]
  exact chain_open_eq β n F V (V 0)

/-- **The cyclic integral with insertions as a diagonal integral.** -/
theorem integral_cyclic_fin {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (F : Fin (n + 1) → SConfig S → ℝ)
    (hF : ∀ t, Measurable (F t)) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t V, |F t V| ≤ C) :
    ∫ V, ∏ t : Fin (n + 1), (F t (V t) * kernel β (V t) (V (t + 1)))
        ∂(Measure.pi fun _ : Fin (n + 1) => (YangMillsMassGap.R5.sHaarG G (S := S))) =
      ∫ a, F 0 a * wk β n (Fin.tail F) a a ∂((YangMillsMassGap.R5.sHaarG G (S := S))) := by
  refine (integral_congr_ae (Filter.Eventually.of_forall fun V => cyclic_prod_eq β n F V)).trans ?_
  rw [integral_fin_cons]
  have hpt : ∀ p : SConfig S × (Fin n → SConfig S),
      F 0 ((Fin.cons p.1 p.2 : Fin (n + 1) → SConfig S) 0) *
          chain β n (Fin.tail F) ((Fin.cons p.1 p.2 : Fin (n + 1) → SConfig S) 0)
            (Fin.tail (Fin.cons p.1 p.2 : Fin (n + 1) → SConfig S))
            ((Fin.cons p.1 p.2 : Fin (n + 1) → SConfig S) 0) =
        F 0 p.1 * chain β n (Fin.tail F) p.1 p.2 p.1 := fun p => by
    simp only [Fin.cons_zero, Fin.tail_cons]
  have h1 : Measurable fun p : SConfig S × (Fin n → SConfig S) => F 0 p.1 :=
    (hF 0).comp measurable_fst
  have h2 : Measurable fun p : SConfig S × (Fin n → SConfig S) =>
      chain β n (Fin.tail F) p.1 p.2 p.1 := by
    have hp : Measurable fun p : SConfig S × (Fin n → SConfig S) => (p.1, p.2, p.1) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_fst)
    have h := (measurable_chain β n (Fin.tail F) fun i => hF i.succ).comp hp
    exact h
  have hint : Integrable (fun p : SConfig S × (Fin n → SConfig S) =>
      F 0 p.1 * chain β n (Fin.tail F) p.1 p.2 p.1)
      (((YangMillsMassGap.R5.sHaarG G (S := S))).prod (Measure.pi fun _ : Fin n => (YangMillsMassGap.R5.sHaarG G (S := S)))) := by
    refine Integrable.of_bound (h1.mul h2).aestronglyMeasurable (C * C ^ n)
      (Filter.Eventually.of_forall fun p => ?_)
    have h0 := hC 0 p.1
    have hc := abs_chain_le hβ hC0 n (Fin.tail F) (fun i V => hC i.succ V) p.1 p.2 p.1
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h0 hc (abs_nonneg _) hC0
  refine (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  show ∫ w, F 0 a * chain β n (Fin.tail F) a w a ∂(Measure.pi fun _ : Fin n => (YangMillsMassGap.R5.sHaarG G (S := S))) =
    F 0 a * wk β n (Fin.tail F) a a
  rw [integral_const_mul,
    integral_chain hβ hC0 n (Fin.tail F) (fun i => hF i.succ) (fun i V => hC i.succ V) a a]

/-- With all weights `1`, the weighted iterated kernel is `K^{(m)}`, the kernel of `T^{m+1}`. -/
theorem wk_one (β : ℝ) : ∀ (m : ℕ) (a b : SConfig S), wk β m (fun _ _ => 1) a b = kpow β m (a, b)
  | 0, _, _ => rfl
  | m + 1, a, b => by
    show ∫ c, kernel β a c * 1 * wk β m (fun _ _ => 1) c b ∂((YangMillsMassGap.R5.sHaarG G (S := S))) =
      ∫ c, kernel β a c * kpow β m (c, b) ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    show kernel β a c * 1 * wk β m (fun _ _ => 1) c b = kernel β a c * kpow β m (c, b)
    rw [mul_one, wk_one β m c b]

/-- **`Z_β` is the diagonal integral of the kernel of `T^{n+1}`** on the rectangular torus with
time extent `n + 1` and spatial sides `S`. -/
theorem partition_eq_trace {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    (YangMillsMassGap.G5B.partitionG G (Site := RTorus (n + 1) S)) β = ∫ a, kpow β n (a, a) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) := by
  rw [partition_eq_cyclic hβ]
  have h1 := integral_cyclic_fin (G := G) (S := S) hβ n (fun _ _ => (1 : ℝ))
    (fun _ => measurable_const) zero_le_one (fun _ _ => by simp)
  simp only [one_mul] at h1
  refine h1.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  exact wk_one β n a a

end YangMillsMassGap.R5
