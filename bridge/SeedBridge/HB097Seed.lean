import HB097Sym

/-! # HB-110: connection with the seed (item 7 of HB-107, lattice part)

* `gap_of_simple` / `gap_of_package`: the seed's contraction of `Ω⊥` gives `λᵢ ≤ r_N` (`i ≠ j0`) in
  **every** eigenbasis of `K = kernelAt hT N p` with `λ_{j0} = 1` (the top eigenvector is a
  multiple of the simple fixed vector `Ω`). `kernelAt hT N p` is by definition
  `normalizedTransfer g (side C N p) _`, so it is the operator of `smear_phi_sym`: no second
  operator, no basis comparison.
* `Zs_side_of_package`: in any eigenbasis, `Z_n = Σ λᵢⁿ = partition / ‖T‖ⁿ` (`n` = side), via
  the basis-free public trace `hasSum_trace_Zpub` evaluated in the seed basis and in ours; hence
  `0 ≤ Z_n − 1 ≤ e^{−gapTarget ℓ · P_p}/39`.
* `thermal_ref_normalized`: `mesh^{4n} R₁/Z ≤ √((Z − 1) · Ĥ)`, `Ĥ = mesh^{8n} H₁ / Z`
  (the mesh factors cancel exactly; no bound on the raw `H₁` is assumed).
* `smear_phi_seed`: the one-sided lattice inequality with the exact physical rate
  `r_N^{(s−1)D_N} = e^{−Δ(s−1)}` (`pow_rate_nat`), `Δ = gapTarget ℓ`, and the thermal remainder. -/

set_option autoImplicit false

noncomputable section

namespace HB097

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge MassGapBridge.Public YangMillsMassGap.PublicBridge MassGapBridge.Slab
  MassGapBridge.Replica MassGapBridge.TransferKernel YangMillsMassGap.R5 HB092 R4C YangMills.Wilson

/-! ## 1. The gap in any eigenbasis -/

section Gap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A simple fixed vector `Ω` and a contraction by `r` of `Ω⊥` give `λᵢ ≤ r` (`i ≠ j0`) in every
eigenbasis with `λ_{j0} = 1`. -/
theorem gap_of_simple (K : E →L[ℂ] E) (Ω : E) {r : ℝ}
    (hsimple : ∀ v, K v = v → v = inner ℂ Ω v • Ω)
    (hc : ∀ v, inner ℂ Ω v = 0 → ‖K v‖ ≤ r * ‖v‖)
    {ι : Type*} (b : HilbertBasis ι ℂ E) (lam : ι → ℝ)
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) {j0 : ι} (h1 : lam j0 = 1) :
    ∀ i, i ≠ j0 → lam i ≤ r := by
  intro i hi
  have hfix : K (b j0) = b j0 := by rw [hK, h1, Complex.ofReal_one, one_smul]
  have hv := hsimple _ hfix
  have horth : inner ℂ (b j0) (b i) = 0 := b.orthonormal.2 (Ne.symm hi)
  have hne : inner ℂ Ω (b j0) ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hv
    have := b.orthonormal.1 j0
    rw [hv, norm_zero] at this
    exact zero_ne_one this
  have hΩ : inner ℂ Ω (b i) = 0 := by
    rw [hv, inner_smul_left] at horth
    exact (mul_eq_zero.1 horth).resolve_left (fun h => hne ((map_eq_zero (starRingEnd ℂ)).1 h))
  have h := hc _ hΩ
  rw [hK, norm_smul, Complex.norm_real, Real.norm_eq_abs, b.orthonormal.1 i, mul_one,
    mul_one] at h
  exact (le_abs_self _).trans h

end Gap

/-! ## 2. The thermal reference, normalized -/

section Thermal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type} [DecidableEq ι] (b : HilbertBasis ι ℂ E) {lam : ι → ℝ} {K : E →L[ℂ] E}

theorem form_le_sq (hl : Spec lam) (hs : K.IsSymmetric) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i)
    (v : ℕ) (x : E) : RCLike.re (inner ℂ x ((K ^ v) x)) ≤ ‖x‖ ^ 2 := by
  have h1 := HB097P.form_hasSum b K lam (fun x y => hs x y) hK v x
  have h2 : HasSum (fun j => ‖inner ℂ (b j) x‖ ^ 2) (‖x‖ ^ 2) := by
    have := b.hasSum_inner_mul_inner x x
    rw [inner_self_eq_norm_sq_to_K] at this
    have h := this.mapL Complex.reCLM
    refine (h.congr_fun fun j => ?_).trans_eq ?_
    · simp only [Complex.reCLM_apply]
      rw [← inner_conj_symm x (b j), RCLike.conj_mul]
      norm_cast
    · simp only [Complex.reCLM_apply]; norm_cast
  refine hasSum_le (fun j => ?_) h1 h2
  have : lam j ^ v ≤ 1 := pow_le_one₀ (hl.nonneg j) (hl.le_one j)
  nlinarith [sq_nonneg ‖inner ℂ (b j) x‖]

theorem form_nonneg (hl : Spec lam) (hs : K.IsSymmetric) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i)
    (v : ℕ) (x : E) : 0 ≤ RCLike.re (inner ℂ x ((K ^ v) x)) :=
  (HB097P.form_hasSum b K lam (fun x y => hs x y) hK v x).nonneg fun j =>
    mul_nonneg (pow_nonneg (hl.nonneg j) v) (sq_nonneg _)

/-- The four-slab terms are summable as soon as `u_A ≥ 2`. -/
theorem summable_fourSlab (hl : Spec lam) (hs : K.IsSymmetric)
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (Cop : E →L[ℂ] E) {uA : ℕ} (huA : 2 ≤ uA) (vA : ℕ) :
    Summable fun i => lam i ^ uA * RCLike.re (inner ℂ (Cop (b i)) ((K ^ vA) (Cop (b i)))) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (hl.nonneg i) _)
    (form_nonneg b hl hs hK vA _)) (fun i => ?_) ((hl.summable uA huA).mul_right (‖Cop‖ ^ 2))
  refine mul_le_mul_of_nonneg_left ((form_le_sq b hl hs hK vA _).trans ?_)
    (pow_nonneg (hl.nonneg i) _)
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_basis_le b Cop i) 2

theorem tsum_update_eq (hl : Spec lam) {j0 : ι} (h1 : lam j0 = 1) {n : ℕ} (hn : 2 ≤ n) :
    ∑' i, Function.update (fun i => lam i ^ n) j0 0 i = Zs lam n - 1 := by
  have h := ((hl.summable n hn).hasSum.update j0 0)
  rw [h1, one_pow] at h
  rw [h.tsum_eq, Zs]; ring

theorem tau_le (hl : Spec lam) {j0 : ι} (h1 : lam j0 = 1) {n l : ℕ} (hn : 2 ≤ n) (hnl : n ≤ l) :
    ∑' i, Function.update (fun i => lam i ^ l) j0 0 i ≤ Zs lam n - 1 := by
  rw [← tsum_update_eq hl h1 hn]
  refine Summable.tsum_le_tsum (fun i => ?_) ((hl.summable l (hn.trans hnl)).update j0 0)
    ((hl.summable n hn).update j0 0)
  by_cases hi : i = j0
  · subst hi; simp
  · simp only [Function.update_of_ne hi]
    exact pow_le_pow_of_le_one (hl.nonneg i) (hl.le_one i) hnl

/-- **Normalized thermal remainder.** `2v₁ = l + u_A + v_A`, `n ≤ l`, `u_A ≥ 2`, `μ ≥ 0`:
`μ R₁ / Z_n ≤ √((Z_n − 1) · μ² H / Z_n)`, `H = Σ λᵢ^{u_A} ⟪C bᵢ, K^{v_A} C bᵢ⟫`, `C = X† K^{u₁} X`. -/
theorem thermal_ref_normalized (hl : Spec lam) (hs : K.IsSymmetric)
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (X : E →L[ℂ] E) {j0 : ι} (h1 : lam j0 = 1)
    {u1 v1 l uA vA n : ℕ} (hv1 : 2 ≤ v1) (hA2 : 2 * v1 = l + (uA + vA)) (hn : 2 ≤ n)
    (hnl : n ≤ l) (huA : 2 ≤ uA) {μ : ℝ} (hμ : 0 ≤ μ) :
    μ * ((∑' q, thPart b lam X j0 u1 v1 q) / Zs lam n) ≤
      √((Zs lam n - 1) * (μ ^ 2 * (∑' i, lam i ^ uA *
        RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint X * K ^ u1 * X) (b i))
          ((K ^ vA) ((ContinuousLinearMap.adjoint X * K ^ u1 * X) (b i))))) / Zs lam n)) := by
  set H := ∑' i, lam i ^ uA *
    RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint X * K ^ u1 * X) (b i))
      ((K ^ vA) ((ContinuousLinearMap.adjoint X * K ^ u1 * X) (b i)))) with hH
  set R := ∑' q, thPart b lam X j0 u1 v1 q with hR
  set Z := Zs lam n with hZ
  have hR0 : 0 ≤ R := tsum_thPart_nonneg b hl X j0 u1 v1
  have hH0 : 0 ≤ H := tsum_nonneg fun i => mul_nonneg (pow_nonneg (hl.nonneg i) _)
    (form_nonneg b hl hs hK vA _)
  have hZ1 : 1 ≤ Z := by
    have := tsum_update_eq hl h1 hn
    have h0 : 0 ≤ ∑' i, Function.update (fun i => lam i ^ n) j0 0 i := tsum_nonneg fun i => by
      by_cases hi : i = j0
      · subst hi; simp
      · simp only [Function.update_of_ne hi]; exact pow_nonneg (hl.nonneg i) n
    linarith
  have hZ0 : 0 < Z := by linarith
  have hsq := thermal_ref_sq_le b hl hs hK X j0 (u1 := u1) hv1 hA2 (hl.summable l (hn.trans hnl))
    (summable_fourSlab b hl hs hK (ContinuousLinearMap.adjoint X * K ^ u1 * X) huA vA)
  have htau := tau_le hl h1 hn hnl
  have hRsq : R ^ 2 ≤ (Z - 1) * H :=
    hsq.trans (mul_le_mul_of_nonneg_right htau hH0)
  rw [Real.le_sqrt (mul_nonneg hμ (div_nonneg hR0 hZ0.le))
    (mul_nonneg (by linarith) (div_nonneg (mul_nonneg (sq_nonneg μ) hH0) hZ0.le))]
  have e1 : (μ * (R / Z)) ^ 2 = μ ^ 2 * R ^ 2 / Z ^ 2 := by field_simp
  have e2 : (Z - 1) * (μ ^ 2 * H / Z) = μ ^ 2 * ((Z - 1) * H) * Z / Z ^ 2 := by
    field_simp
  rw [e1, e2]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg Z)
  have hA : 0 ≤ μ ^ 2 * ((Z - 1) * H) :=
    mul_nonneg (sq_nonneg μ) (mul_nonneg (by linarith) hH0)
  calc μ ^ 2 * R ^ 2 ≤ μ ^ 2 * ((Z - 1) * H) := mul_le_mul_of_nonneg_left hRsq (sq_nonneg μ)
    _ = μ ^ 2 * ((Z - 1) * H) * 1 := (mul_one _).symm
    _ ≤ μ ^ 2 * ((Z - 1) * H) * Z := mul_le_mul_of_nonneg_left hZ1 hA

end Thermal

/-! ## 3. The seed package in any eigenbasis -/

section Seed

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g} {m : ℕ}

theorem gap_of_package (hT : WilsonTrajectory B C) {ℓ : ℝ} {N p : ℕ}
    (hKP : KernelPackage hT ℓ N p)
    {ι : Type*} (b : HilbertBasis ι ℂ (SliceSpace g (SeedPublic.side C N p))) (lam : ι → ℝ)
    (hK : ∀ i, kernelAt hT N p (b i) = (lam i : ℂ) • b i) {j0 : ι} (h1 : lam j0 = 1) :
    ∀ i, i ≠ j0 → lam i ≤ Real.exp (-(C.mesh N * gapTarget ℓ)) := by
  obtain ⟨-, -, -, ι', b', μ, j0', -, -, -, -, -, hsimple, -, hc, -⟩ := hKP
  exact gap_of_simple _ (b' j0') hsimple hc b lam hK h1

/-- **The thermal residual in any eigenbasis.** -/
theorem Zs_side_of_package (hT : WilsonTrajectory B C) {ℓ : ℝ} {N p : ℕ}
    (hKP : KernelPackage hT ℓ N p) (hn3 : 3 ≤ SeedPublic.side C N p)
    {ι : Type} (b : HilbertBasis ι ℂ (SliceSpace g (SeedPublic.side C N p))) (lam : ι → ℝ)
    (hK : ∀ i, kernelAt hT N p (b i) = (lam i : ℂ) • b i) :
    0 ≤ Zs lam (SeedPublic.side C N p) - 1 ∧
      Zs lam (SeedPublic.side C N p) - 1 ≤
        (1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val)) := by
  obtain ⟨-, -, -, ι', b', μ, j0', -, -, -, -, -, -, -, -, -, htrT, -, hres0, hres⟩ := hKP
  set n := SeedPublic.side C N p with hn
  have hβ := (SeedPublic.beta_pos hT N p).le
  have hn3' : 3 ≤ (cubeSide C N p : ℕ+).val := by rw [cubeSide_val]; exact hn3
  have hZ' := hasSum_trace_Zpub C hβ (cubeSide C N p) hn3' b'
  have hZb := hasSum_trace_Zpub C hβ (cubeSide C N p) hn3' b
  have hPZ : ((partition g C.haar (C.beta N p) (cube (cubeSide C N p)) : ℝ) : ℂ) =
      ((Zpub g (cubeSide C N p) C (C.beta N p) : ℝ) : ℂ) := htrT.unique hZ'
  have hPZ' := Complex.ofReal_injective hPZ
  set c : ℝ := ‖transferAt hT N p‖⁻¹ with hc
  have hKn0 : HasSum (fun i => ((lam i ^ n : ℝ) : ℂ))
      (((c : ℝ) : ℂ) ^ n * ((Zpub g (cubeSide C N p) C (C.beta N p) : ℝ) : ℂ)) := by
    refine (hZb.mul_left (((c : ℝ) : ℂ) ^ n)).congr_fun fun i => ?_
    have e := pow_apply_basis b hK n i
    rw [kernelAt_eq, smul_pow] at e
    have e2 : inner ℂ (b i) ((((c : ℝ) : ℂ) ^ n • transferAt hT N p ^ n) (b i)) =
        ((lam i ^ n : ℝ) : ℂ) := by
      rw [e, inner_smul_right, TransferKernel.inner_self_basis, mul_one]
    rw [ContinuousLinearMap.smul_apply, inner_smul_right] at e2
    exact e2.symm
  have hKn : HasSum (fun i => ((lam i ^ n : ℝ) : ℂ))
      (((c ^ n * Zpub g (cubeSide C N p) C (C.beta N p) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow]; exact hKn0
  have hZs : Zs lam n = partition g C.haar (C.beta N p) (cube (cubeSide C N p)) /
      ‖transferAt hT N p‖ ^ n := by
    rw [Zs, (Complex.hasSum_ofReal.1 hKn).tsum_eq, hPZ', hc, inv_pow, div_eq_inv_mul]
  rw [hZs]
  exact ⟨hres0, hres⟩

open Classical in
set_option maxHeartbeats 4000000 in
/-- **HB-110 (lattice, seeded, one-sided).** Under the seed, in the contract's order
(`∀ᶠ p, 2ℓ ≤ P_p → ∀ᶠ N`), on every admissible symmetric torus, in one eigenbasis of the actual
normalized transfer operator:
* `Re smear(φ_s) − Re smear(φ_t) ≤ e^{−Δ(s−1)} Re smear(φ_1) + mesh^{4n} R₁ / Z` (`Δ = gapTarget ℓ`,
  exact conversion `r_N^{(s−1)D_N} = e^{−Δ(s−1)}`);
* `0 ≤ Z − 1 ≤ e^{−Δ P_p}/39` (`Z` = partition function of the torus, normalized);
* `mesh^{4n} R₁ / Z ≤ √((Z − 1) Ĥ)`, `Ĥ = mesh^{8n} H₁ / Z`, for every four-slab split
  `2v₁ = l + u_A + v_A` with `n ≤ l`, `u_A ≥ 2`. -/
theorem smear_phi_seed (hT : WilsonTrajectory B C) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hseed : RectangularSeedAt C ℓ) (D : Wilson.WilsonData B C) (hreg : WilsonRegularity C)
    (st : C.Token → Finset (Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    (labL labR : Fin (m + 1) → C.Token)
    (hlab : ∀ i, labL i = D.starToken (labR (Fin.rev i))) (k : ℕ)
    (hkL : ∀ i, ∀ z ∈ st (labL i), |z timeAxis| ≤ (k : ℤ))
    (hkR : ∀ j, ∀ z ∈ st (labR j), |z timeAxis| ≤ (k : ℤ))
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (F : Points (m + 1 + (m + 1)) → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) (f : Fin (m + 1 + (m + 1)) → TestFunction)
    (hFf : F = tensorTest f)
    (hf : ∀ i, f (Fin.castAdd (m + 1) i) = conjugateTest (f (Fin.natAdd (m + 1) (Fin.rev i))))
    {ε R : ℝ} (hε : 0 < ε) (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R) :
    ∀ᶠ p in atTop, 2 * ℓ ≤ ((C.period p : ℕ+) : ℕ) → ∀ᶠ N : ℕ in atTop,
      ∀ (hβ : 0 ≤ C.beta N p) {M1 m₀ r₀ K0 S : ℕ} (hr₀ : 1 ≤ r₀)
      (hl : C.period p * C.denominator N = lw r₀ (M1 + ((m₀ + (M1 + 1)) + 1)))
      (hsym : 2 * K0 = 2 * M1 + m₀ + 3)
      (hK0 : R * ((C.denominator N : ℕ) : ℝ) + k ≤ K0)
      (hM1 : (K0 : ℝ) + k ≤ M1 + 1 + ε * ((C.denominator N : ℕ) : ℝ))
      (hm0 : ((M1 + m₀ + 2 + k : ℕ) : ℝ) ≤ K0 + ε * ((C.denominator N : ℕ) : ℝ))
      (hup : (K0 : ℝ) + R * ((C.denominator N : ℕ) : ℝ) + k ≤ ((2 * M1 + m₀ + 3 : ℕ) : ℝ))
      (hwrap : 2 * ((R + S) * ((C.denominator N : ℕ) : ℝ)) <
        (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ))
      (hS : S * C.denominator N < r₀),
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g (C.period p * C.denominator N).val))
      (lam : ι → ℝ) (j0 : ι)
      (X : SliceSpace g (C.period p * C.denominator N).val →L[ℂ]
        SliceSpace g (C.period p * C.denominator N).val),
      (∀ i, normalizedTransfer g (C.period p * C.denominator N).val hβ (b i) = (lam i : ℂ) • b i) ∧
      lam j0 = 1 ∧ Spec lam ∧
      (∀ s : ℕ, s ≤ S → ∀ hs : (0 : ℝ) ≤ s,
        C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc hs) =
          (C.mesh N : ℂ) ^ (4 * (m + 1 + (m + 1))) *
            ((T1 b X lam (m₀ + 1 + s * C.denominator N) (r₀ + 1 - s * C.denominator N) /
              Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) : ℝ) : ℂ)) ∧
      (∀ s t : ℕ, 1 ≤ s → s ≤ t → t ≤ S →
          ∀ (hs : (0 : ℝ) ≤ s) (ht : (0 : ℝ) ≤ t) (h1 : (0 : ℝ) ≤ ((1 : ℕ) : ℝ)),
            (C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc hs)).re -
                (C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc ht)).re ≤
              Real.exp (-(gapTarget ℓ * ((s : ℝ) - 1))) *
                  (C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc h1)).re +
                C.mesh N ^ (4 * (m + 1 + (m + 1))) *
                  ((∑' q, thPart b lam X j0 (m₀ + 1 + C.denominator N)
                      (r₀ + 1 - C.denominator N) q) /
                    Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)))) ∧
      0 ≤ Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) - 1 ∧
      Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) - 1 ≤
        (1 / 39) * Real.exp (-(gapTarget ℓ * ((C.period p : ℕ+) : ℕ))) ∧
      (1 ≤ S → ∀ l uA vA : ℕ, 2 * (r₀ + 1 - C.denominator N) = l + (uA + vA) →
        2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1) ≤ l → 2 ≤ uA →
        C.mesh N ^ (4 * (m + 1 + (m + 1))) *
            ((∑' q, thPart b lam X j0 (m₀ + 1 + C.denominator N) (r₀ + 1 - C.denominator N) q) /
              Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1))) ≤
          √((Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) - 1) *
            ((C.mesh N ^ (4 * (m + 1 + (m + 1)))) ^ 2 * (∑' i, lam i ^ uA *
              RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint X *
                  normalizedTransfer g (C.period p * C.denominator N).val hβ ^
                    (m₀ + 1 + C.denominator N) * X) (b i))
                ((normalizedTransfer g (C.period p * C.denominator N).val hβ ^ vA)
                  ((ContinuousLinearMap.adjoint X *
                    normalizedTransfer g (C.period p * C.denominator N).val hβ ^
                      (m₀ + 1 + C.denominator N) * X) (b i))))) /
              Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1))))) := by
  have hOS := smear_phi_one_sided D hreg st hst labL labR hlab k hkL hkR G hG hGc hGg F hF hFc f
    hFf hf hε hb
  filter_upwards [transferKernel_of_seed hT hℓ hseed] with p hp hper
  filter_upwards [hp hper, hOS] with N hKP hN
  intro hβ M1 m₀ r₀ K0 S hr₀ hl hsym hK0 hM1 hm0 hup hwrap hS
  obtain ⟨ι, b, lam, j0, X, hK, h1, hlam, hfam, hone⟩ :=
    hN p hβ hr₀ hl hsym hK0 hM1 hm0 hup hwrap hS
  have hLv : (C.period p * C.denominator N).val = r₀ + (M1 + ((m₀ + (M1 + 1)) + 1) + 2) :=
    congrArg PNat.val hl
  have hside : SeedPublic.side C N p = (C.period p * C.denominator N).val := rfl
  have hidx : 2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1) = SeedPublic.side C N p := by
    rw [hside, hLv]; ring
  have hK' : ∀ i, kernelAt hT N p (b i) = (lam i : ℂ) • b i := hK
  have hgap := gap_of_package hT hKP b lam hK' h1
  have hZ := Zs_side_of_package hT hKP (by rw [← hidx]; omega) b lam hK'
  have hDpos : (0 : ℝ) < ((C.denominator N : ℕ) : ℝ) := by exact_mod_cast (C.denominator N).pos
  have hmesh : 0 < C.mesh N := by
    have h := HB093.mesh_mul_den (C := C) N
    rcases lt_or_ge 0 (C.mesh N) with hc | hc
    · exact hc
    · have : C.mesh N * ((C.denominator N).val : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc hDpos.le
      linarith
  have hsK : (normalizedTransfer g (C.period p * C.denominator N).val hβ).IsSymmetric :=
    normalize_isSymmetric (YangMillsMassGap.R5.transferOp_isSymmetric hβ) _
  refine ⟨ι, b, lam, j0, X, hK, h1, hlam, hfam, fun s t hs1 hst htS hs ht h1' => ?_, ?_, ?_, ?_⟩
  · have h := hone _ (Real.exp_pos _).le hgap s t hs1 hst htS hs ht h1'
    have e : (((s - 1 : ℕ)) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs1, Nat.cast_one]
    rw [HB093.pow_rate_nat, e] at h
    exact h
  · rw [hidx]; exact hZ.1
  · rw [hidx]; exact hZ.2
  · intro hS1 l uA vA hA2 hnl huA
    have hD : C.denominator N * 1 ≤ C.denominator N * S := Nat.mul_le_mul_left _ hS1
    have hv1 : 2 ≤ r₀ + 1 - C.denominator N := by
      have : S * C.denominator N = C.denominator N * S := Nat.mul_comm _ _
      omega
    exact thermal_ref_normalized b hlam hsK hK X h1 (u1 := m₀ + 1 + C.denominator N) hv1 hA2
      (by omega) hnl huA (pow_nonneg hmesh.le _)

end Seed

end HB097
