import HB097Seed

/-! # HB-114 errata, item 1: the spectral package from `SeedData`, pointwise in `(N, p)`

`transferKernel_of_seedData`: for `S : SeedData C`, `p ∈ Π`, `2ℓ_* ≤ P_p`, `N ≥ N₀(p)`:
`KernelPackage hT ℓ_* N p`. Verbatim from `transferKernel_of_seed` (upstream, untouched), with the
witness `b₀(N,p)` of `SeedData` (no `L₀(N)` uniform in `p`) and the only change
`gapTarget ℓ_* ≤ −log(78δ)/ℓ_*` (from `0 < δ ≤ 0.008`) in place of the equality `δ = 0.008`. -/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge

open MeasureTheory Filter
open YangMills YangMills.Wilson
open YangMillsMassGap.PublicBridge

namespace TransferKernel

open YangMillsMassGap

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

/-- **Pointwise spectral package from the seed data 𝐒.** -/
theorem transferKernel_of_seedData (hT : WilsonTrajectory B C) (S : SeedPublic.SeedData C) {p : ℕ}
    (hp : p ∈ S.Pi) (hper : 2 * S.ell ≤ (C.period p).val) {N : ℕ} (hN : S.N0 p ≤ N) :
    KernelPackage hT S.ell N p := by
  classical
  obtain ⟨hb2, ⟨h0, h1, h2, h3⟩, hmesh⟩ := S.seed p hp N hN
  set b₀ := S.b0 N p
  set n := SeedPublic.side C N p with hn_def
  have hβ := (SeedPublic.beta_pos hT N p).le
  have hn : 2 * b₀ ≤ n := SeedPublic.two_mul_le_side C hper hmesh
  -- the eigenbasis of the actual operator
  obtain ⟨ι, b, μ, j0, hb, hμ0, hmax, hj0, hpos, htr⟩ := wilson_eigenbasis (g := g) n hβ
  have key : ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (R5.ZqG (toUGroup g) (C.beta N p) ![t, n, n, n]) :=
    fun t ht => (htr t ht).2
  obtain ⟨hrat, hsumm, k, -, hkn, -, hX⟩ := wilson_eigen_seed (g := g) hβ hb2 hn S.δ_pos S.δ_le
    h0 h1 h2 h3 μ j0 hμ0 hmax hpos key
  -- lattice units (as in `SeedPublic.lattice_gap`)
  have h78 : 0 < 78 * S.δ := by linarith [S.δ_pos]
  have h78' : 78 * S.δ < 1 := by linarith [S.δ_le]
  set m := -Real.log (78 * S.δ) with hm
  have hm0 : 0 ≤ m := by rw [hm, neg_nonneg]; exact (Real.log_neg h78 h78').le
  have hbpos : (0 : ℝ) < b₀ := by exact_mod_cast (show 0 < b₀ by omega)
  have hkey : C.mesh N / S.ell ≤ 1 / b₀ := by
    rw [div_le_div_iff₀ S.ell_pos hbpos]; linarith
  -- the only change: `δ ≤ 0.008` gives `gapTarget S.ell_* ≤ −log(78δ)/ℓ_*` (instead of `=`)
  have hgap : gapTarget S.ell ≤ m / S.ell := by
    rw [gapTarget]
    refine div_le_div_of_nonneg_right ?_ S.ell_pos.le
    rw [hm, neg_le_neg_iff]
    exact Real.log_le_log h78 (by linarith [S.δ_le])
  set r := Real.exp (-(C.mesh N * gapTarget S.ell)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hratio : ∀ j, j ≠ j0 → μ j / μ j0 ≤ r := by
    intro j hj
    have hpow := hrat j hj
    have hle : μ j / μ j0 ≤ Real.exp (-m / b₀) := by
      by_contra hlt
      push Not at hlt
      have : Real.exp (-m / b₀) ^ b₀ < (μ j / μ j0) ^ b₀ :=
        pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by omega)
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hbpos.ne', hm, neg_neg,
        Real.exp_log h78] at this
      linarith
    refine hle.trans (Real.exp_le_exp.2 ?_)
    have hmesh0 : 0 ≤ C.mesh N := by
      unfold WilsonFamily.mesh; positivity
    have hg := mul_le_mul_of_nonneg_left hgap hmesh0
    have : C.mesh N * (m / S.ell) ≤ m / b₀ := by
      have := mul_le_mul_of_nonneg_left hkey hm0
      calc C.mesh N * (m / S.ell) = m * (C.mesh N / S.ell) := by ring
        _ ≤ m * (1 / b₀) := this
        _ = m / b₀ := by ring
    linarith [show -m / (b₀ : ℝ) = -(m / b₀) by ring]
  have hr1 : r < 1 := by
    -- the ratio bound `(μⱼ/μ_{j0})^{b₀} ≤ 78δ < 1` is what is used for simplicity;
    -- here `r < 1` follows from `a_N · gapTarget S.ell > 0`.
    rw [hr, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]
    have hmesh_pos : 0 < C.mesh N := by
      unfold WilsonFamily.mesh
      have : (0 : ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
      positivity
    have hgt : 0 < gapTarget S.ell := gapTarget_pos S.ell_pos
    exact mul_pos hmesh_pos hgt
  have hTs : (transferAt hT N p).IsSymmetric := R5.transferOp_isSymmetric _
  have hnT : ‖transferAt hT N p‖ = μ j0 := hj0.symm
  have hK : kernelAt hT N p = normalize (transferAt hT N p) (μ j0) := by
    rw [kernelAt, normalizedTransfer, ← hnT]; rfl
  -- traces
  have hZ : partition g C.haar (C.beta N p) (cube (cubeSide C N p)) =
      R5.ZqG (toUGroup g) (C.beta N p) ![n, n, n, n] := partition_cubeSide C N p _
  have hn2 : 2 ≤ n := by omega
  have hXbound : RPrime.X (R5.exRatio μ j0) n ≤
      (1 / 39) * Real.exp (-(gapTarget S.ell * (C.period p).val)) := by
    have h := hX n hkn
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
    have hE := SeedPublic.mesh_mul_side C N p
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have : (m / S.ell) * (C.period p).val ≤ m * n / b₀ := by
      rw [← hE]
      have := mul_le_mul_of_nonneg_left hkey (mul_nonneg hm0 hn0)
      calc m / S.ell * (C.mesh N * n) = m * n * (C.mesh N / S.ell) := by ring
        _ ≤ m * n * (1 / b₀) := this
        _ = m * n / b₀ := by ring
    have e : -(-Real.log (78 * S.δ)) * (n : ℝ) / b₀ = -(m * n / b₀) := by rw [hm]; ring
    rw [e]
    have hP0 : (0 : ℝ) ≤ (C.period p).val := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right hgap hP0
    linarith
  have hX0 : 0 ≤ RPrime.X (R5.exRatio μ j0) n := by
    unfold RPrime.X
    refine tsum_nonneg fun j => pow_nonneg ?_ _
    unfold R5.exRatio; split_ifs
    · exact le_rfl
    · exact div_nonneg (hμ0 j) hpos.le
  have hratsum : HasSum (fun i => (μ i / μ j0) ^ n) (1 + RPrime.X (R5.exRatio μ j0) n) :=
    hasSum_ratio_pow hpos (by omega) (hsumm n hn2)
  have hdiv : HasSum (fun i => (μ i / μ j0) ^ n)
      (R5.ZqG (toUGroup g) (C.beta N p) ![n, n, n, n] / μ j0 ^ n) := by
    have := (key n hn2).div_const (μ j0 ^ n)
    simpa only [div_pow] using this
  have hquot : partition g C.haar (C.beta N p) (cube (cubeSide C N p)) /
      ‖transferAt hT N p‖ ^ n = 1 + RPrime.X (R5.exRatio μ j0) n := by
    rw [hZ, hnT]
    exact hdiv.unique hratsum
  refine ⟨R5.transferOp_isPositive _, R5.transferOp_isCompactOperator _, by rw [hnT]; exact hpos,
    ι, b, μ, j0, hb, fun i => ⟨hμ0 i, hmax i⟩, hj0, b.orthonormal.1 j0, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hK]; exact normalize_top b hb hpos
  · intro v hv
    rw [hK] at hv
    exact normalize_fixed_eq b hTs hb hr1 hratio hv
  · intro v hv
    rw [hK]; exact normalize_orth b hTs hb hv
  · intro v hv
    rw [hK]; exact norm_normalize_le b hTs hb hμ0 hpos hr0 hratio hv
  · rw [hK]; exact opNorm_normalize_orth_le b hTs hb hμ0 hpos hr0 hratio
  · rw [hZ]; exact (htr n hn2).1
  · rw [hquot, hK]
    exact hasSum_trace_normalize_pow b hb (μ j0) n hratsum
  · rw [hquot]; linarith
  · rw [hquot]; linarith


end TransferKernel

end MassGapBridge
