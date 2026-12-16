import HB104W
import HB106

/-! # HB-106 (concrete): two separations, moments kept (no sup norms in the bound)

Under the contract seed `RectangularSeedAt C ℓ` (the only hypothesis), along the contract's ordered
quantifiers, the HB-100 decomposition is applied to the actual normalized Wilson operator
`K_{N,p}`, in the eigenbasis of `SeededThermal` (Phase 2.3a, reused, not re-proved):
* gap: `λᵢ ≤ r_N = e^{−a_N·gapTarget ℓ}` (`i ≠ i0`);
* thermal: `0 ≤ Z − 1 ≤ ε_p = e^{−gapTarget ℓ · P_p}/39`;
* public identification: every trace is `Z ·` an explicit Wilson moment on the cube torus `n⁴`,
  with `‖moment‖ ≤ sup` (`HB104Slab`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace MassGapBridge.ThermalSeed

open MeasureTheory Filter
open YangMills YangMills.Wilson
open YangMillsMassGap YangMillsMassGap.PublicBridge
open TransferKernel Replica
open scoped InnerProductSpace

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

set_option maxHeartbeats 2000000 in
/-- **`HB106.ordered_diff_moments`.** Under the seed only, eventually in `p` (`2ℓ ≤ P_p`), eventually
in `N`: for bounded measurable slab observables `F_A`, `F_B` (the bounds `c_A`, `c_B` are only used to
build the operators and **do not enter the estimate**), separations `d_s = e_s+1`, `d_t = e_t+1` and a
positive reference separation `d₀ = e₀+1 ≤ d_s, d_t`:
`|J(s) − J(t)| ≤ (r_N^{d_s−d₀} + r_N^{d_t−d₀}) √M_A √M_B + √ε_p [(H_{A,s}H_{B,s})^{1/4} + (H_{A,t}H_{B,t})^{1/4}]`
with `J(s) = ⟨(F_A⊠1_{d_s})⊠F_B⟩`, reference moments `M_A = Re⟨(F_A⊠1_{d₀})⊠F_A♯⟩`,
`M_B = Re⟨(F_B♯⊠1_{d₀})⊠F_B⟩` (independent of `s, t`) and thermal moments
`H_{A,s} = Re⟨(G_{A,s}♯⊠1_v)⊠G_{A,s}⟩`, `G_{A,s} = (F_A⊠1_{d_s})⊠F_A♯` (likewise `B`), all explicit
Wilson moments on the public cube torus `n⁴`. The vacuum cancels exactly (no one-point functions). -/
theorem _root_.HB106.ordered_diff_moments (hT : WilsonTrajectory B C) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : RectangularSeedAt C ℓ) :
    ∀ᶠ p in atTop, 2 * ℓ ≤ (C.period p).val → ∀ᶠ N in atTop,
      ∀ (mA mB es et e₀ : ℕ)
        (FA : Slab.SlabObs (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p,
          SeedPublic.side C N p] mA → ℂ)
        (FB : Slab.SlabObs (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p,
          SeedPublic.side C N p] mB → ℂ)
        (hFA : Measurable FA) (hFB : Measurable FB) {cA cB : ℝ}
        (hcA : ∀ x, ‖FA x‖ ≤ cA) (hcB : ∀ x, ‖FB x‖ ≤ cB),
        e₀ ≤ es → e₀ ≤ et →
        4 * (mA + 1) + 2 * (es + 1) + 2 ≤ SeedPublic.side C N p →
        4 * (mB + 1) + 2 * (es + 1) + 2 ≤ SeedPublic.side C N p →
        4 * (mA + 1) + 2 * (et + 1) + 2 ≤ SeedPublic.side C N p →
        4 * (mB + 1) + 2 * (et + 1) + 2 ≤ SeedPublic.side C N p →
        ‖Slab.wilsonMoment (C.beta N p)
            (SeedPublic.side C N p - (mA + 1) - (es + 1) - (mB + 1) - 1)
            (Slab.HB104.word3 FA es FB) -
          Slab.wilsonMoment (C.beta N p)
            (SeedPublic.side C N p - (mA + 1) - (et + 1) - (mB + 1) - 1)
            (Slab.HB104.word3 FA et FB)‖ ≤
        (Real.exp (-(C.mesh N * gapTarget ℓ)) ^ (es - e₀) +
            Real.exp (-(C.mesh N * gapTarget ℓ)) ^ (et - e₀)) *
          (√(Slab.wilsonMoment (C.beta N p) (SeedPublic.side C N p - (2 * mA + e₀ + 4))
              (Slab.HB104.word3 FA e₀ (Slab.HB104.refl FA))).re *
            √(Slab.wilsonMoment (C.beta N p) (SeedPublic.side C N p - (2 * mB + e₀ + 4))
              (Slab.HB104.word3 (Slab.HB104.refl FB) e₀ FB)).re) +
        √((1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val))) *
          (√√((Slab.wilsonMoment (C.beta N p) 0
              (Slab.HB104.word3 (Slab.HB104.refl (Slab.HB104.word3 FA es (Slab.HB104.refl FA)))
                (SeedPublic.side C N p - (4 * mA + 2 * es + 8))
                (Slab.HB104.word3 FA es (Slab.HB104.refl FA)))).re *
              (Slab.wilsonMoment (C.beta N p) 0
              (Slab.HB104.word3 (Slab.HB104.refl (Slab.HB104.word3 (Slab.HB104.refl FB) es FB))
                (SeedPublic.side C N p - (4 * mB + 2 * es + 8))
                (Slab.HB104.word3 (Slab.HB104.refl FB) es FB))).re) +
           √√((Slab.wilsonMoment (C.beta N p) 0
              (Slab.HB104.word3 (Slab.HB104.refl (Slab.HB104.word3 FA et (Slab.HB104.refl FA)))
                (SeedPublic.side C N p - (4 * mA + 2 * et + 8))
                (Slab.HB104.word3 FA et (Slab.HB104.refl FA)))).re *
              (Slab.wilsonMoment (C.beta N p) 0
              (Slab.HB104.word3 (Slab.HB104.refl (Slab.HB104.word3 (Slab.HB104.refl FB) et FB))
                (SeedPublic.side C N p - (4 * mB + 2 * et + 8))
                (Slab.HB104.word3 (Slab.HB104.refl FB) et FB))).re)) := by
  classical
  filter_upwards [seededThermal_of_seed hT hℓ h] with p hp hper
  filter_upwards [hp hper] with N hN
  obtain ⟨-, hST, -⟩ := hN
  obtain ⟨ι, b, μ, j0, -, -, hKb, h1, hl, hrat, -, hres0, hres, -, -⟩ := hST
  set n := SeedPublic.side C N p with hn
  set β := C.beta N p with hβdef
  intro mA mB es et e₀ FA FB hFA hFB cA cB hcA hcB hes het hAs hBs hAt hBt
  have hβ : 0 ≤ β := (SeedPublic.beta_pos hT N p).le
  set μ₀ := ‖transferAt hT N p‖ with hμ₀
  set K := Slab.Kop (G := toUGroup g) (S := ![n, n, n]) μ₀ hβ with hKdef
  set lam : ι → ℝ := fun i => μ i / μ j0 with hlam
  set r := Real.exp (-(C.mesh N * gapTarget ℓ)) with hr
  set ε := (1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val)) with hε
  have hK : ∀ i, K (b i) = (lam i : ℂ) • b i := hKb
  have hs := R5.transferOp_isSymmetric (G := toUGroup g) (S := ![n, n, n]) hβ
  have hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y) := by
    intro x y
    show inner ℂ (((μ₀⁻¹ : ℝ) : ℂ) • R5.transferOpG (toUGroup g) (S := ![n, n, n]) hβ x) y =
      inner ℂ x (((μ₀⁻¹ : ℝ) : ℂ) • R5.transferOpG (toUGroup g) (S := ![n, n, n]) hβ y)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    exact congrArg _ (hs x y)
  have hn2 : 2 ≤ n := by omega
  set Z := Zs lam n with hZdef
  have hZ : HasSum (fun i => lam i ^ n) Z := (hl.summable n hn2).hasSum
  have hZK : HasSum (fun i => ⟪b i, (K ^ n) (b i)⟫_ℂ) (Z : ℂ) := hasSum_trace_pow b hl hK hn2
  have hZ1 : 1 ≤ Z := by linarith only [hres0]
  have hZε : Z - 1 ≤ ε := hres
  have hZ0 : 0 ≤ Z := by linarith only [hZ1]
  set A := Slab.HB104.hat μ₀ hβ hFA hcA with hA
  set Bo := Slab.HB104.hat μ₀ hβ hFB hcB with hBo
  -- correlations at `s` and `t`
  have hWs : HasSum (fun i => ⟪b i, (K ^ (n - (mA + 1) - (es + 1) - (mB + 1) - 1 + 1))
      (A ((K ^ (es + 1)) (Bo (b i))))⟫_ℂ) ((Z : ℂ) * Slab.wilsonMoment β
        (n - (mA + 1) - (es + 1) - (mB + 1) - 1) (Slab.HB104.word3 FA es FB)) := by
    have hM : n - (mA + 1) - (es + 1) - (mB + 1) - 1 + 1 + ((mA + (es + 1)) + (mB + 1) + 1) = n := by
      omega
    have := Slab.HB104.trace_hat b hM (Slab.HB104.measurable_word3 hFA es hFB)
      (Slab.HB104.norm_word3_le hcA es hcB) hZK
    rw [← Slab.HB104.hat_word3 hFA hFB hcA hcB es] at this
    exact this
  have hWt : HasSum (fun i => ⟪b i, (K ^ (n - (mA + 1) - (et + 1) - (mB + 1) - 1 + 1))
      (A ((K ^ (et + 1)) (Bo (b i))))⟫_ℂ) ((Z : ℂ) * Slab.wilsonMoment β
        (n - (mA + 1) - (et + 1) - (mB + 1) - 1) (Slab.HB104.word3 FA et FB)) := by
    have hM : n - (mA + 1) - (et + 1) - (mB + 1) - 1 + 1 + ((mA + (et + 1)) + (mB + 1) + 1) = n := by
      omega
    have := Slab.HB104.trace_hat b hM (Slab.HB104.measurable_word3 hFA et hFB)
      (Slab.HB104.norm_word3_le hcA et hcB) hZK
    rw [← Slab.HB104.hat_word3 hFA hFB hcA hcB et] at this
    exact this
  -- reference moments
  have hSA := HB100.public_moment_identification b hKs hK (ContinuousLinearMap.adjoint A)
    (r := n - (2 * mA + e₀ + 4)) (M := n) (by omega)
    (Slab.HB104.measurable_word3 hFA e₀ (Slab.HB104.measurable_refl hFA))
    (Slab.HB104.norm_word3_le hcA e₀ (Slab.norm_reflect_le hcA)) (v := e₀ + 1)
    (by rw [ContinuousLinearMap.adjoint_adjoint, hA, Slab.HB104.hat_adjoint,
      Slab.HB104.hat_word3]) hZK
  have hSB := HB100.public_moment_identification b hKs hK Bo
    (r := n - (2 * mB + e₀ + 4)) (M := n) (by omega)
    (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl hFB) e₀ hFB)
    (Slab.HB104.norm_word3_le (Slab.norm_reflect_le hcB) e₀ hcB) (v := e₀ + 1)
    (by rw [hBo, Slab.HB104.hat_adjoint, Slab.HB104.hat_word3]) hZK
  -- thermal moments at a separation `e`
  have thermA : ∀ e : ℕ, 4 * (mA + 1) + 2 * (e + 1) + 2 ≤ n →
      HasSum (fun i => lam i ^ (0 + 1) * RCLike.re ⟪(A * K ^ (e + 1) *
          ContinuousLinearMap.adjoint A) (b i), (K ^ (n - (4 * mA + 2 * e + 8) + 1))
          ((A * K ^ (e + 1) * ContinuousLinearMap.adjoint A) (b i))⟫_ℂ)
        (Z * (Slab.wilsonMoment β 0
          (Slab.HB104.word3 (Slab.HB104.refl (Slab.HB104.word3 FA e (Slab.HB104.refl FA)))
            (n - (4 * mA + 2 * e + 8)) (Slab.HB104.word3 FA e (Slab.HB104.refl FA)))).re) := by
    intro e he
    have hCA : A * K ^ (e + 1) * ContinuousLinearMap.adjoint A =
        Slab.HB104.hat μ₀ hβ (Slab.HB104.measurable_word3 hFA e (Slab.HB104.measurable_refl hFA))
          (Slab.HB104.norm_word3_le hcA e (Slab.norm_reflect_le hcA)) := by
      rw [hA, Slab.HB104.hat_adjoint, Slab.HB104.hat_word3]
    exact HB100.public_moment_identification b hKs hK _ (r := 0) (M := n) (by omega)
      (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl
        (Slab.HB104.measurable_word3 hFA e (Slab.HB104.measurable_refl hFA))) _
        (Slab.HB104.measurable_word3 hFA e (Slab.HB104.measurable_refl hFA)))
      (Slab.HB104.norm_word3_le (Slab.norm_reflect_le
        (Slab.HB104.norm_word3_le hcA e (Slab.norm_reflect_le hcA))) _
        (Slab.HB104.norm_word3_le hcA e (Slab.norm_reflect_le hcA)))
      (by rw [hCA, Slab.HB104.hat_adjoint, Slab.HB104.hat_word3]) hZK
  have thermB : ∀ e : ℕ, 4 * (mB + 1) + 2 * (e + 1) + 2 ≤ n →
      HasSum (fun i => lam i ^ (0 + 1) * RCLike.re ⟪(ContinuousLinearMap.adjoint Bo *
          K ^ (e + 1) * Bo) (b i), (K ^ (n - (4 * mB + 2 * e + 8) + 1))
          ((ContinuousLinearMap.adjoint Bo * K ^ (e + 1) * Bo) (b i))⟫_ℂ)
        (Z * (Slab.wilsonMoment β 0
          (Slab.HB104.word3 (Slab.HB104.refl (Slab.HB104.word3 (Slab.HB104.refl FB) e FB))
            (n - (4 * mB + 2 * e + 8)) (Slab.HB104.word3 (Slab.HB104.refl FB) e FB))).re) := by
    intro e he
    have hCB : ContinuousLinearMap.adjoint Bo * K ^ (e + 1) * Bo =
        Slab.HB104.hat μ₀ hβ (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl hFB) e hFB)
          (Slab.HB104.norm_word3_le (Slab.norm_reflect_le hcB) e hcB) := by
      rw [hBo, Slab.HB104.hat_adjoint, Slab.HB104.hat_word3]
    exact HB100.public_moment_identification b hKs hK _ (r := 0) (M := n) (by omega)
      (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl
        (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl hFB) e hFB)) _
        (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl hFB) e hFB))
      (Slab.HB104.norm_word3_le (Slab.norm_reflect_le
        (Slab.HB104.norm_word3_le (Slab.norm_reflect_le hcB) e hcB)) _
        (Slab.HB104.norm_word3_le (Slab.norm_reflect_le hcB) e hcB))
      (by rw [hCB, Slab.HB104.hat_adjoint, Slab.HB104.hat_word3]) hZK
  have hHAs := thermA es hAs
  have hHBs := thermB es hBs
  have hHAt := thermA et hAt
  have hHBt := thermB et hBt
  have key := HB100.diff_bound_moments b K lam j0 hKs hK hl.nonneg h1 (Real.exp_pos _).le hrat A Bo
    (gs := n - (mA + 1) - (es + 1) - (mB + 1) - 1 + 1) (ds := es + 1)
    (gt := n - (mA + 1) - (et + 1) - (mB + 1) - 1 + 1) (dt := et + 1) (d₀ := e₀ + 1) (l := n)
    (gA := n - (2 * mA + e₀ + 4) + 1) (gB := n - (2 * mB + e₀ + 4) + 1)
    (gTAs := 2 * mA + es + n - (4 * mA + 2 * es + 8) + 5)
    (gTBs := 2 * mB + es + n - (4 * mB + 2 * es + 8) + 5)
    (gTAt := 2 * mA + et + n - (4 * mA + 2 * et + 8) + 5)
    (gTBt := 2 * mB + et + n - (4 * mB + 2 * et + 8) + 5)
    (uAs := 0 + 1) (vAs := n - (4 * mA + 2 * es + 8) + 1)
    (uBs := 0 + 1) (vBs := n - (4 * mB + 2 * es + 8) + 1)
    (uAt := 0 + 1) (vAt := n - (4 * mA + 2 * et + 8) + 1)
    (uBt := 0 + 1) (vBt := n - (4 * mB + 2 * et + 8) + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hZ hWs hWt hSA.summable hSB.summable hHAs.summable hHBs.summable hHAt.summable hHBt.summable
  exact HB100.div_Z_bound' hZ1 hZε (add_nonneg (pow_nonneg (Real.exp_pos _).le _)
    (pow_nonneg (Real.exp_pos _).le _))
    (by rw [show es + 1 - (e₀ + 1) = es - e₀ by omega, show et + 1 - (e₀ + 1) = et - e₀ by omega])
    hSA.tsum_eq hSB.tsum_eq hHAs.tsum_eq hHBs.tsum_eq hHAt.tsum_eq hHBt.tsum_eq key

end MassGapBridge.ThermalSeed
