import YangMillsMassGap.R5_Trace

/-!
**R5 copy** (rectangular spatial slice `(ℤ/S₀) × (ℤ/S₁) × (ℤ/S₂)`), generated from
`G5C2_HS.lean` by replacing the cubic side `L` with a side vector `S`; proofs unchanged
unless noted. In the text below, `L` refers to the spatial sides `S`.

# G5-C2 (part 8): Hilbert–Schmidt property and the trace of `T^m`, `m ≥ 2`

For bounded measurable real kernels `k`, `s` on slice configurations and **any** Hilbert basis
`(b_i)` of `L²(sHaar; ℂ)` (its index set is automatically countable, `countable_of_hilbertBasis`,
since `L²` is separable):

* **8b** (`hasSum_inner_kOp`): `Σ_i ⟪T_k b_i, T_s b_i⟫ = ∫∫ k(x, y) s(x, y) dx dy`, the sum
  converging unconditionally. This is the trace of `T_k^* T_s` for these Hilbert–Schmidt
  integral operators. Proof: `(T_k f)(x) = ⟪k_x, f⟫` with the row `k_x = k(x, ·) ∈ L²` (`krow`);
  Parseval `Σ_i ⟪s_x, b_i⟫⟪b_i, k_x⟫ = ⟪s_x, k_x⟫` for each `x`; dominated convergence, with the
  bound `(|⟪b_i, s_x⟫|² + |⟪b_i, k_x⟫|²)/2` whose sum is `(‖s_x‖² + ‖k_x‖²)/2`.
* **8a** (`transferOp_hilbertSchmidt`): `Σ_i ‖T b_i‖² = ∫∫ K_β² ≤ 1`, so `T` is Hilbert–Schmidt.
* **8c** (`hasSum_trace_transferOp_pow`): for `m ≥ 0`,
  `Σ_i ⟪b_i, T^{m+2} b_i⟫ = ∫ K^{(m+1)}(a, a) da`, for every Hilbert basis: the sum converges
  (absolutely, `summable_norm_trace_transferOp_pow`) and its value does not depend on the basis.
  Proof: `⟪b, T^{m+2} b⟫ = ⟪T b, T^{m+1} b⟫`, 8b with `k = K_β`, `s = K^{(m)}`, then Fubini and
  `K_β(x, y) = K_β(y, x)`.
* **8d** (`partition_eq_opTrace`): with `opTrace A = Σ_i ⟪b_i, A b_i⟫` for a fixed Hilbert basis,
  `Z_β = opTrace (T^L)` on the torus `(ℤ/L)^4` with `L ≥ 2`.

Limitations: no general theory of trace-class operators — `opTrace` is a basis sum, shown to be
basis independent and absolutely convergent only for the operators treated here (`T^m`, `m ≥ 2`);
`m = 1` (`tr T`) is not treated; finite lattice, fixed `β ≥ 0`.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open scoped ComplexConjugate

noncomputable section

namespace YangMillsMassGap.R5

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "partition" => YangMillsMassGap.G5B.partitionG G

local notation "transferOp" => YangMillsMassGap.R5.transferOpG G

local notation "kpow" => YangMillsMassGap.R5.kpowG G

local notation "SConfig" => YangMillsMassGap.R5.SConfigG G

local notation "sHaar" => YangMillsMassGap.R5.sHaarG G

local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G


variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-! ## Hilbert bases of `L²(sHaar)` are countable -/

/-- The index set of a Hilbert basis of the (separable) slice Hilbert space is countable. -/
theorem countable_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    Countable ι := by
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  haveI : TopologicalSpace.SeparableSpace (SliceHilbert S) := inferInstance
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 2)) ?_
    (fun _ => Metric.isOpen_ball) (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  show Disjoint (Metric.ball (b i) (1 / 2)) (Metric.ball (b j) (1 / 2))
  refine Set.disjoint_left.2 fun x hxi hxj => ?_
  have h2 : ‖b i - b j‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
    norm_num
  have hd : 1 ≤ dist (b i) (b j) := by
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i - b j)]
  have ht := dist_triangle (b i) x (b j)
  rw [Metric.mem_ball] at hxi hxj
  rw [dist_comm] at hxi
  linarith

/-! ## Rows of a kernel -/

theorem memLp_krow {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (x : SConfig S) :
    MemLp (fun y => (k (x, y) : ℂ)) 2 ((YangMillsMassGap.R5.sHaarG G (S := S))) := by
  have hK : Measurable fun y : SConfig S => k (x, y) := by
    have h := hk.comp
      (measurable_prodMk_left : Measurable (Prod.mk x : SConfig S → SConfig S × SConfig S))
    exact h
  exact MemLp.of_bound (Complex.measurable_ofReal.comp hK).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun y => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hC _)

/-- The row `k_x = k(x, ·)` as an element of `L²`. -/
def krow {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ} (hC : ∀ p, |k p| ≤ C)
    (x : SConfig S) : SliceHilbert S :=
  (memLp_krow hk hC x).toLp (fun y => (k (x, y) : ℂ))

theorem coeFn_krow {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (x : SConfig S) :
    ⇑(krow hk hC x) =ᵐ[(YangMillsMassGap.R5.sHaarG G (S := S))] fun y => (k (x, y) : ℂ) :=
  (memLp_krow hk hC x).coeFn_toLp

/-- `(T_k f)(x) = ⟪k_x, f⟫`. -/
theorem applyK_eq_inner {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (f : SliceHilbert S) (x : SConfig S) :
    applyK k f x = inner ℂ (krow hk hC x) f := by
  rw [MeasureTheory.L2.inner_def]
  show ∫ y, (k (x, y) : ℂ) * f y ∂((YangMillsMassGap.R5.sHaarG G (S := S))) = _
  refine integral_congr_ae ?_
  filter_upwards [coeFn_krow hk hC x] with y hy
  show (k (x, y) : ℂ) * f y = inner ℂ ((krow hk hC x) y) (f y)
  rw [hy, RCLike.inner_apply', Complex.conj_ofReal]

theorem norm_krow_sq {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (x : SConfig S) :
    ‖krow hk hC x‖ ^ 2 = ∫ y, k (x, y) ^ 2 ∂((YangMillsMassGap.R5.sHaarG G (S := S))) := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (krow hk hC x)
  rw [← h, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_krow hk hC x] with y hy
  show RCLike.re (inner ℂ ((krow hk hC x) y) ((krow hk hC x) y)) = k (x, y) ^ 2
  rw [hy, RCLike.inner_apply', Complex.conj_ofReal, RCLike.re_to_complex, ← Complex.ofReal_mul,
    Complex.ofReal_re, sq]

theorem norm_krow_le {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (x : SConfig S) : ‖krow hk hC x‖ ≤ C :=
  norm_slice_le_of_ae_bound _ (const_nonneg_of_bound hC)
    ((coeFn_krow hk hC x).mono fun y hy => by
      rw [hy, Complex.norm_real, Real.norm_eq_abs]
      exact hC _)

theorem measurable_rowSq {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) :
    Measurable fun x : SConfig S => ∫ y, k (x, y) ^ 2 ∂((YangMillsMassGap.R5.sHaarG G (S := S))) := by
  have h := (hk.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := (YangMillsMassGap.R5.sHaarG G (S := S)))
  exact h.measurable

/-- `⟪s_x, k_x⟫ = ∫ k(x, y) s(x, y) dy`. -/
theorem inner_krow {k s : SConfig S × SConfig S → ℝ} (hk : Measurable k) (hs : Measurable s)
    {C D : ℝ} (hC : ∀ p, |k p| ≤ C) (hD : ∀ p, |s p| ≤ D) (x : SConfig S) :
    inner ℂ (krow hs hD x) (krow hk hC x) =
      ((∫ y, k (x, y) * s (x, y) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_krow hs hD x, coeFn_krow hk hC x] with y e1 e2
  show inner ℂ ((krow hs hD x) y) ((krow hk hC x) y) = ((k (x, y) * s (x, y) : ℝ) : ℂ)
  rw [e1, e2, RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]

/-- Parseval: `Σ_i |⟪b_i, u⟫|² = ‖u‖²`. -/
theorem hasSum_norm_inner_sq {ι : Type*} (b : HilbertBasis ι ℂ (SliceHilbert S))
    (u : SliceHilbert S) : HasSum (fun i => ‖inner ℂ (b i) u‖ ^ 2) (‖u‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner u u)
  have e1 : ∀ i, Complex.reCLM (inner ℂ u (b i) * inner ℂ (b i) u) =
      ‖inner ℂ (b i) u‖ ^ 2 := fun i => by
    rw [Complex.reCLM_apply, ← inner_conj_symm u (b i), Complex.mul_re, Complex.conj_re,
      Complex.conj_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have e2 : Complex.reCLM (inner ℂ u u) = ‖u‖ ^ 2 := by
    rw [Complex.reCLM_apply, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  simp only [e1, e2] at h
  exact h

/-! ## 8b: `Σ_i ⟪T_k b_i, T_s b_i⟫ = ∫∫ k s` -/

/-- **The trace of `T_k^* T_s`** for bounded measurable real kernels, in any Hilbert basis. -/
theorem hasSum_inner_kOp {ι : Type*} (b : HilbertBasis ι ℂ (SliceHilbert S))
    {k s : SConfig S × SConfig S → ℝ} (hk : Measurable k) (hs : Measurable s) {C D : ℝ}
    (hC : ∀ p, |k p| ≤ C) (hD : ∀ p, |s p| ≤ D) :
    HasSum (fun i => inner ℂ (kOp hk hC (b i)) (kOp hs hD (b i)))
      ((∫ x, ∫ y, k (x, y) * s (x, y) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) : ℝ) : ℂ) := by
  haveI := countable_of_hilbertBasis b
  have hterm : ∀ i, inner ℂ (kOp hk hC (b i)) (kOp hs hD (b i)) =
      ∫ x, applyK s (b i) x * conj (applyK k (b i) x) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) := fun i => by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_kOp hk hC (b i), coeFn_kOp hs hD (b i)] with x e1 e2
    show inner ℂ ((kOp hk hC (b i)) x) ((kOp hs hD (b i)) x) =
      applyK s (b i) x * conj (applyK k (b i) x)
    rw [e1, e2, RCLike.inner_apply', mul_comm]
  have hFm : ∀ i, AEStronglyMeasurable
      (fun x => applyK s (b i) x * conj (applyK k (b i) x)) ((YangMillsMassGap.R5.sHaarG G (S := S))) := fun i =>
    ((stronglyMeasurable_applyK hs (b i)).mul
      (Complex.continuous_conj.comp_stronglyMeasurable
        (stronglyMeasurable_applyK hk (b i)))).aestronglyMeasurable
  have hbound : ∀ i, ∀ᵐ x ∂((YangMillsMassGap.R5.sHaarG G (S := S))),
      ‖applyK s (b i) x * conj (applyK k (b i) x)‖ ≤
        (‖inner ℂ (b i) (krow hs hD x)‖ ^ 2 + ‖inner ℂ (b i) (krow hk hC x)‖ ^ 2) / 2 :=
    fun i => Filter.Eventually.of_forall fun x => by
      rw [norm_mul, RCLike.norm_conj, applyK_eq_inner hs hD, applyK_eq_inner hk hC,
        norm_inner_symm (krow hs hD x), norm_inner_symm (krow hk hC x)]
      nlinarith [sq_nonneg (‖inner ℂ (b i) (krow hs hD x)‖ - ‖inner ℂ (b i) (krow hk hC x)‖)]
  have hsum : ∀ x, HasSum (fun i =>
      (‖inner ℂ (b i) (krow hs hD x)‖ ^ 2 + ‖inner ℂ (b i) (krow hk hC x)‖ ^ 2) / 2)
      ((‖krow hs hD x‖ ^ 2 + ‖krow hk hC x‖ ^ 2) / 2) := fun x =>
    ((hasSum_norm_inner_sq b _).add (hasSum_norm_inner_sq b _)).div_const 2
  have hgm : Measurable fun x : SConfig S => (‖krow hs hD x‖ ^ 2 + ‖krow hk hC x‖ ^ 2) / 2 := by
    have e : (fun x : SConfig S => (‖krow hs hD x‖ ^ 2 + ‖krow hk hC x‖ ^ 2) / 2) =
        fun x => ((∫ y, s (x, y) ^ 2 ∂((YangMillsMassGap.R5.sHaarG G (S := S)))) + ∫ y, k (x, y) ^ 2 ∂((YangMillsMassGap.R5.sHaarG G (S := S)))) / 2 := by
      funext x
      rw [norm_krow_sq, norm_krow_sq]
    rw [e]
    exact ((measurable_rowSq hs).add (measurable_rowSq hk)).div_const 2
  have hgi : Integrable (fun x : SConfig S => (‖krow hs hD x‖ ^ 2 + ‖krow hk hC x‖ ^ 2) / 2)
      ((YangMillsMassGap.R5.sHaarG G (S := S))) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable ((D ^ 2 + C ^ 2) / 2)
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 := norm_krow_le hs hD x
    have h2 := norm_krow_le hk hC x
    have n1 := norm_nonneg (krow hs hD x)
    have n2 := norm_nonneg (krow hk hC x)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg n1 (sub_nonneg.2 h1), mul_nonneg n2 (sub_nonneg.2 h2)]
  have hbi : Integrable (fun x : SConfig S => ∑' i,
      (‖inner ℂ (b i) (krow hs hD x)‖ ^ 2 + ‖inner ℂ (b i) (krow hk hC x)‖ ^ 2) / 2)
      ((YangMillsMassGap.R5.sHaarG G (S := S))) :=
    hgi.congr (Filter.Eventually.of_forall fun x => (hsum x).tsum_eq.symm)
  have hlim : ∀ x, HasSum (fun i => applyK s (b i) x * conj (applyK k (b i) x))
      (inner ℂ (krow hs hD x) (krow hk hC x)) := fun x => by
    have h := b.hasSum_inner_mul_inner (krow hs hD x) (krow hk hC x)
    have e : (fun i => applyK s (b i) x * conj (applyK k (b i) x)) =
        fun i => inner ℂ (krow hs hD x) (b i) * inner ℂ (b i) (krow hk hC x) := funext fun i => by
      rw [applyK_eq_inner hs hD, applyK_eq_inner hk hC, inner_conj_symm]
    rw [e]
    exact h
  have hmain := hasSum_integral_of_dominated_convergence
    (F := fun i x => applyK s (b i) x * conj (applyK k (b i) x))
    (f := fun x => inner ℂ (krow hs hD x) (krow hk hC x))
    (fun i x => (‖inner ℂ (b i) (krow hs hD x)‖ ^ 2 + ‖inner ℂ (b i) (krow hk hC x)‖ ^ 2) / 2)
    hFm hbound (Filter.Eventually.of_forall fun x => (hsum x).summable) hbi
    (Filter.Eventually.of_forall hlim)
  have hval : ∫ x, inner ℂ (krow hs hD x) (krow hk hC x) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) =
      ((∫ x, ∫ y, k (x, y) * s (x, y) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => inner_krow hk hs hC hD x)
  rw [hval] at hmain
  have hfun : (fun i => inner ℂ (kOp hk hC (b i)) (kOp hs hD (b i))) =
      fun i => ∫ x, applyK s (b i) x * conj (applyK k (b i) x) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) :=
    funext hterm
  rw [hfun]
  exact hmain

/-! ## 8a: `T` is Hilbert–Schmidt -/

/-- **`T` is Hilbert–Schmidt**: `Σ_i ‖T b_i‖² = ∫∫ K_β² dx dy` in any Hilbert basis. -/
theorem transferOp_hilbertSchmidt {β : ℝ} (hβ : 0 ≤ β) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => ‖transferOp hβ (b i)‖ ^ 2)
      (∫ x, ∫ y, kernel β x y ^ 2 ∂((YangMillsMassGap.R5.sHaarG G (S := S))) ∂((YangMillsMassGap.R5.sHaarG G (S := S)))) := by
  have h := Complex.reCLM.hasSum (hasSum_inner_kOp b (measurable_kernel β) (measurable_kernel β)
    (fun p : SConfig S × SConfig S => abs_kernel_le hβ p.1 p.2)
    (fun p : SConfig S × SConfig S => abs_kernel_le hβ p.1 p.2))
  rw [← transferOp_eq_kOp hβ] at h
  have e1 : ∀ i, Complex.reCLM (inner ℂ (transferOp hβ (b i)) (transferOp hβ (b i))) =
      ‖transferOp hβ (b i)‖ ^ 2 := fun i => by
    rw [Complex.reCLM_apply, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  have e2 : ∀ r : ℝ, Complex.reCLM (r : ℂ) = r := fun r => by
    rw [Complex.reCLM_apply, Complex.ofReal_re]
  simp only [e1, e2] at h
  simpa only [sq] using h

theorem integral_kernel_sq_le_one {β : ℝ} (hβ : 0 ≤ β) :
    ∫ x, ∫ y, kernel β x y ^ 2 ∂((YangMillsMassGap.R5.sHaarG G (S := S))) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) ≤ 1 := by
  have hin : ∀ x : SConfig S, ∫ y, kernel β x y ^ 2 ∂((YangMillsMassGap.R5.sHaarG G (S := S))) ≤ 1 := fun x => by
    have hb : ∀ y, kernel β x y ^ 2 ≤ 1 := fun y => by
      have h0 := (kernel_pos hβ x y).le
      have h1 := kernel_le_one hβ x y
      nlinarith
    calc ∫ y, kernel β x y ^ 2 ∂((YangMillsMassGap.R5.sHaarG G (S := S))) ≤ ∫ _y, (1 : ℝ) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall hb)
      _ = 1 := by simp
  calc ∫ x, ∫ y, kernel β x y ^ 2 ∂((YangMillsMassGap.R5.sHaarG G (S := S))) ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
      ≤ ∫ _x, (1 : ℝ) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun x => integral_nonneg fun y => sq_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hin)
    _ = 1 := by simp

/-! ## 8c: `Tr T^{m+2} = ∫ K^{(m+1)}(a, a) da` -/

theorem integral_kernel_mul_kpow {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    ∫ x, ∫ y, kernel β x y * kpow β m (x, y) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) =
      ∫ a, kpow β (m + 1) (a, a) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) := by
  have hint : Integrable (Function.uncurry fun a c : SConfig S => kernel β a c * kpow β m (c, a))
      (((YangMillsMassGap.R5.sHaarG G (S := S))).prod ((YangMillsMassGap.R5.sHaarG G (S := S)))) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p => ?_)
    · exact ((measurable_kernel β).mul ((measurable_kpow β m).comp measurable_swap)).aestronglyMeasurable
    · show ‖kernel β p.1 p.2 * kpow β m (p.2, p.1)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_mul]
      calc |kernel β p.1 p.2| * |kpow β m (p.2, p.1)| ≤ 1 * 1 :=
            mul_le_mul (abs_kernel_le hβ _ _) (abs_kpow_le hβ m _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have h := integral_integral_swap hint
  calc ∫ x, ∫ y, kernel β x y * kpow β m (x, y) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
      = ∫ c, ∫ a, kernel β a c * kpow β m (c, a) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) :=
        integral_congr_ae (Filter.Eventually.of_forall fun c =>
          integral_congr_ae (Filter.Eventually.of_forall fun a => by
            show kernel β c a * kpow β m (c, a) = kernel β a c * kpow β m (c, a)
            rw [kernel_symm β c a]))
    _ = ∫ a, ∫ c, kernel β a c * kpow β m (c, a) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) := h.symm
    _ = ∫ a, kpow β (m + 1) (a, a) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) := rfl

/-- **`Σ_i ⟪b_i, T^{m+2} b_i⟫ = ∫ K^{(m+1)}(a, a) da`** in any Hilbert basis. -/
theorem hasSum_trace_transferOp_pow {β : ℝ} (hβ : 0 ≤ β) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) (m : ℕ) :
    HasSum (fun i => inner ℂ (b i) (((transferOp hβ) ^ (m + 2)) (b i)))
      ((∫ a, kpow β (m + 1) (a, a) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) : ℝ) : ℂ) := by
  have hs := hasSum_inner_kOp b (measurable_kernel β) (measurable_kpow β m)
    (fun p : SConfig S × SConfig S => abs_kernel_le hβ p.1 p.2) (abs_kpow_le hβ m)
  have hs' : HasSum (fun i => inner ℂ (kOp (measurable_kernel β)
      (fun p : SConfig S × SConfig S => abs_kernel_le hβ p.1 p.2) (b i))
      (kOp (measurable_kpow β m) (abs_kpow_le hβ m) (b i)))
      ((∫ a, kpow β (m + 1) (a, a) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) : ℝ) : ℂ) := by
    rw [← integral_kernel_mul_kpow hβ m]
    exact hs
  have e : ((YangMillsMassGap.R5.transferOpG G (S := S)) hβ) ^ (m + 2) = transferOp hβ * (transferOp hβ) ^ (m + 1) :=
    pow_succ' _ _
  have hf : (fun i => inner ℂ (b i) (((transferOp hβ) ^ (m + 2)) (b i))) =
      fun i => inner ℂ (kOp (measurable_kernel β)
        (fun p : SConfig S × SConfig S => abs_kernel_le hβ p.1 p.2) (b i))
        (kOp (measurable_kpow β m) (abs_kpow_le hβ m) (b i)) := funext fun i => by
    rw [← transferOp_eq_kOp hβ, ← transferOp_pow hβ m, e]
    show inner ℂ (b i) (transferOp hβ (((transferOp hβ) ^ (m + 1)) (b i))) = _
    exact (transferOp_isSymmetric hβ (b i) _).symm
  rw [hf]
  exact hs'

/-- The trace sum of `T^{m+2}` converges absolutely, in any Hilbert basis. -/
theorem summable_norm_trace_transferOp_pow {β : ℝ} (hβ : 0 ≤ β) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) (m : ℕ) :
    Summable fun i => ‖inner ℂ (b i) (((transferOp hβ) ^ (m + 2)) (b i))‖ :=
  summable_norm_iff.2 (hasSum_trace_transferOp_pow hβ b m).summable

/-! ## 8d: `Z_β = Tr T^L` -/

variable (G) in
/-- A fixed Hilbert basis of the slice Hilbert space. -/
def sliceBasisSetG (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] : Set (SliceHilbert S) :=
  (exists_hilbertBasis ℂ (SliceHilbert S)).choose

local notation "sliceBasisSet" => sliceBasisSetG G

/-- A fixed Hilbert basis of the slice Hilbert space. -/
def sliceBasis (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] : HilbertBasis (sliceBasisSet S) ℂ (SliceHilbert S) :=
  (exists_hilbertBasis ℂ (SliceHilbert S)).choose_spec.choose

/-- `opTrace A = Σ_i ⟪b_i, A b_i⟫` in the fixed Hilbert basis. Only used for operators for which
the sum is shown to converge and to be independent of the basis (`T^m`, `m ≥ 2`). -/
def opTrace (A : SliceHilbert S →L[ℂ] SliceHilbert S) : ℂ :=
  ∑' i, inner ℂ (sliceBasis S i) (A (sliceBasis S i))

/-- **`tr T^{m+2} = ∫ K^{(m+1)}(a, a) da`**, and the same sum in any other Hilbert basis. -/
theorem opTrace_transferOp_pow {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    opTrace (((YangMillsMassGap.R5.transferOpG G (S := S)) hβ) ^ (m + 2)) =
      ((∫ a, kpow β (m + 1) (a, a) ∂((YangMillsMassGap.R5.sHaarG G (S := S))) : ℝ) : ℂ) :=
  (hasSum_trace_transferOp_pow hβ (sliceBasis S) m).tsum_eq

/-- **`Z_β = tr T^(n+2)`** on the rectangular torus with time extent `n + 2` and spatial sides `S`. -/
theorem partition_eq_opTrace {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    (((YangMillsMassGap.G5B.partitionG G (Site := RTorus (n + 2) S)) β : ℝ) : ℂ) =
      opTrace (((YangMillsMassGap.R5.transferOpG G (S := S)) hβ) ^ (n + 2)) := by
  rw [opTrace_transferOp_pow hβ n]
  exact congrArg (fun r : ℝ => (r : ℂ)) (partition_eq_trace (n := n + 1) hβ)

end YangMillsMassGap.R5
