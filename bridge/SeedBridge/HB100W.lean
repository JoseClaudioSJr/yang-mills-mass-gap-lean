import HB100

/-! # HB-100 (concrete): the abstract data for the normalized Wilson transfer operator

`K = ‖T‖⁻¹ T` on `L²((ℤ/n)³)`, its eigenbasis (from `wilson_eigenbasis`), `λᵢ = μᵢ/‖T‖`,
`λ_{i0} = 1`, `Σ λᵢᵗ = Z_t/‖T‖ᵗ`. The spectral gap `λⱼ ≤ (78δ)^{1/b₀}` (`j ≠ i0`) is stated
**only under the seed hypotheses** (`seed0..3 ≤ δ ≤ 0.008`, `2 ≤ b₀`, `2b₀ ≤ n`), i.e. as the
explicit conditional input of the seed, never assumed. -/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.TransferKernel

open YangMills YangMills.Wilson YangMillsMassGap YangMillsMassGap.PublicBridge

variable {g : GaugeGroup}

/-- **`HB100.wilson_normalized_data`.** -/
theorem _root_.HB100.wilson_normalized_data (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g n)) (lam : ι → ℝ) (i0 : ι),
      (∀ x y, inner ℂ (normalizedTransfer g n hβ x) y = inner ℂ x (normalizedTransfer g n hβ y)) ∧
      (∀ i, normalizedTransfer g n hβ (b i) = (lam i : ℂ) • b i) ∧ (∀ i, 0 ≤ lam i) ∧
      lam i0 = 1 ∧ (∀ i, lam i ≤ 1) ∧
      (∀ t, 2 ≤ t → HasSum (fun i => lam i ^ t)
        (R5.ZqG (toUGroup g) β ![t, n, n, n] / ‖wilsonTransfer g n hβ‖ ^ t)) ∧
      ∀ {b₀ : ℕ} {δ : ℝ}, 2 ≤ b₀ → 2 * b₀ ≤ n → 0 < δ → δ ≤ 0.008 →
        E8.seed0 (SeedPublic.Fw g β) b₀ ≤ δ → E8.seed1 (SeedPublic.Fw g β) b₀ ≤ δ →
        E8.seed2 (SeedPublic.Fw g β) b₀ ≤ δ → E8.seed3 (SeedPublic.Fw g β) b₀ ≤ δ →
        ∀ j, j ≠ i0 → lam j ≤ (78 * δ) ^ ((b₀ : ℝ)⁻¹) := by
  obtain ⟨ι, b, μ, j0, hb, h0, hle, hj0, hpos, htr⟩ := wilson_eigenbasis (g := g) n hβ
  have hs := R5.transferOp_isSymmetric (G := toUGroup g) (S := ![n, n, n]) hβ
  set c := ‖wilsonTransfer g n hβ‖ with hc
  have hc0 : 0 < c := hj0 ▸ hpos
  refine ⟨ι, b, fun i => μ i / c, j0, ?_, fun i => normalize_apply_eigen b hb c i,
    fun i => div_nonneg (h0 i) hc0.le, by simp [← hj0, hpos.ne'],
    fun i => (div_le_one hc0).2 (hj0 ▸ hle i), ?_, ?_⟩
  · intro x y
    show inner ℂ (((c⁻¹ : ℝ) : ℂ) • wilsonTransfer g n hβ x) y =
      inner ℂ x (((c⁻¹ : ℝ) : ℂ) • wilsonTransfer g n hβ y)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    exact congrArg _ (hs x y)
  · intro t ht
    have := ((htr t ht).2.div_const (c ^ t))
    refine this.congr_fun fun i => ?_
    simp only [div_pow]
  · intro b₀ δ hb₀ hn hδ0 hδ s0 s1 s2 s3 j hj
    obtain ⟨hgap, -⟩ := wilson_eigen_seed (g := g) hβ hb₀ hn hδ0 hδ s0 s1 s2 s3 μ j0 h0 hle hpos
      (fun t ht => (htr t ht).2)
    have h := hgap j hj
    show μ j / c ≤ _
    rw [← hj0]
    have hx : 0 ≤ μ j / μ j0 := div_nonneg (h0 j) hpos.le
    have hb0 : b₀ ≠ 0 := by omega
    calc μ j / μ j0 = ((μ j / μ j0) ^ b₀) ^ ((b₀ : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hb0).symm
      _ ≤ (78 * δ) ^ ((b₀ : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg hx _) h (inv_nonneg.2 (Nat.cast_nonneg _))

end MassGapBridge.TransferKernel
