import HB104Slab
import HB100W
import MassGapBridge.ThermalSeed

/-! # HB-104 (concrete): ordered limit of the connected public correlation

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

set_option maxHeartbeats 1000000 in
/-- **`HB100.ordered_limit`.** Under the seed, eventually in `p` (with `2ℓ ≤ P_p`), eventually in
`N`: for all bounded measurable slab observables `F_A` (width `t_A = m_A+1`, `‖F_A‖ ≤ c_A`), `F_B`,
every separation `d = e+1` and every positive reference separation `d₀ = e₀+1 ≤ d` with
`4 t_{A,B} + 2d + 2 ≤ n`,
`|⟨F_A ⊠ 1_d ⊠ F_B⟩ − ⟨F_A⟩⟨F_B⟩| ≤ (r_N^{d−d₀} + 2ε_p + 3√ε_p) c_A c_B`,
all moments normalized Wilson moments on the public cube torus `n⁴` (`n = side C N p`). -/
theorem _root_.HB100.ordered_limit (hT : WilsonTrajectory B C) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : RectangularSeedAt C ℓ) :
    ∀ᶠ p in atTop, 2 * ℓ ≤ (C.period p).val → ∀ᶠ N in atTop,
      ∀ (mA mB e e₀ : ℕ)
        (FA : Slab.SlabObs (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p,
          SeedPublic.side C N p] mA → ℂ)
        (FB : Slab.SlabObs (toUGroup g) ![SeedPublic.side C N p, SeedPublic.side C N p,
          SeedPublic.side C N p] mB → ℂ)
        (hFA : Measurable FA) (hFB : Measurable FB) {cA cB : ℝ} (hcA0 : 0 ≤ cA) (hcB0 : 0 ≤ cB)
        (hcA : ∀ x, ‖FA x‖ ≤ cA) (hcB : ∀ x, ‖FB x‖ ≤ cB),
        e₀ ≤ e → 4 * (mA + 1) + 2 * (e + 1) + 2 ≤ SeedPublic.side C N p →
        4 * (mB + 1) + 2 * (e + 1) + 2 ≤ SeedPublic.side C N p →
        ‖Slab.wilsonMoment (C.beta N p)
            (SeedPublic.side C N p - (mA + 1) - (e + 1) - (mB + 1) - 1)
            (Slab.HB104.word3 FA e FB) -
          Slab.wilsonMoment (C.beta N p) (SeedPublic.side C N p - (mA + 1) - 1) FA *
            Slab.wilsonMoment (C.beta N p) (SeedPublic.side C N p - (mB + 1) - 1) FB‖ ≤
        (Real.exp (-(C.mesh N * gapTarget ℓ)) ^ (e - e₀) +
          2 * ((1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val))) +
          3 * √((1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val)))) * (cA * cB) := by
  classical
  filter_upwards [seededThermal_of_seed hT hℓ h] with p hp hper
  filter_upwards [hp hper] with N hN
  obtain ⟨-, hST, -⟩ := hN
  obtain ⟨ι, b, μ, j0, -, -, hKb, h1, hl, hrat, -, hres0, hres, -, -⟩ := hST
  set n := SeedPublic.side C N p with hn
  set β := C.beta N p with hβdef
  intro mA mB e e₀ FA FB hFA hFB cA cB hcA0 hcB0 hcA hcB he hnA hnB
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
  -- the operators
  set A := Slab.HB104.hat μ₀ hβ hFA hcA with hA
  set Bo := Slab.HB104.hat μ₀ hβ hFB hcB with hBo
  -- exponents
  obtain ⟨rSA, hrSA⟩ : ∃ x, x + 1 + ((mA + (e₀ + 1)) + (mA + 1) + 1) = n := ⟨n - (2 * mA + e₀ + 4), by omega⟩
  obtain ⟨rSB, hrSB⟩ : ∃ x, x + 1 + ((mB + (e₀ + 1)) + (mB + 1) + 1) = n := ⟨n - (2 * mB + e₀ + 4), by omega⟩
  obtain ⟨evA, hevA⟩ : ∃ x, 0 + 1 + ((((mA + (e + 1)) + (mA + 1)) + (x + 1)) +
      (((mA + (e + 1)) + (mA + 1)) + 1) + 1) = n := ⟨n - (4 * mA + 2 * e + 8), by omega⟩
  obtain ⟨evB, hevB⟩ : ∃ x, 0 + 1 + ((((mB + (e + 1)) + (mB + 1)) + (x + 1)) +
      (((mB + (e + 1)) + (mB + 1)) + 1) + 1) = n := ⟨n - (4 * mB + 2 * e + 8), by omega⟩
  have hrW : n - (mA + 1) - (e + 1) - (mB + 1) - 1 + 1 + ((mA + (e + 1)) + (mB + 1) + 1) = n := by
    omega
  have hrA : n - (mA + 1) - 1 + 1 + (mA + 1) = n := by omega
  have hrB : n - (mB + 1) - 1 + 1 + (mB + 1) = n := by omega
  -- public identification of every trace
  set wW := Slab.wilsonMoment β (n - (mA + 1) - (e + 1) - (mB + 1) - 1)
    (Slab.HB104.word3 FA e FB) with hwW
  set wA := Slab.wilsonMoment β (n - (mA + 1) - 1) FA with hwA
  set wB := Slab.wilsonMoment β (n - (mB + 1) - 1) FB with hwB
  have hW : HasSum (fun i => ⟪b i, (K ^ (n - (mA + 1) - (e + 1) - (mB + 1) - 1 + 1))
      (A ((K ^ (e + 1)) (Bo (b i))))⟫_ℂ) ((Z : ℂ) * wW) := by
    have := Slab.HB104.trace_hat b hrW (Slab.HB104.measurable_word3 hFA e hFB)
      (Slab.HB104.norm_word3_le hcA e hcB) hZK
    rw [← Slab.HB104.hat_word3 hFA hFB hcA hcB e] at this
    exact this
  have hTA : HasSum (fun i => ⟪b i, (K ^ (rSA + 1 + (mA + 1) + (e₀ + 1))) (A (b i))⟫_ℂ)
      ((Z : ℂ) * wA) := by
    rw [show rSA + 1 + (mA + 1) + (e₀ + 1) = n - (mA + 1) - 1 + 1 by omega]
    exact Slab.HB104.trace_hat b hrA hFA hcA hZK
  have hTB : HasSum (fun i => ⟪b i, (K ^ (rSB + 1 + (mB + 1) + (e₀ + 1))) (Bo (b i))⟫_ℂ)
      ((Z : ℂ) * wB) := by
    rw [show rSB + 1 + (mB + 1) + (e₀ + 1) = n - (mB + 1) - 1 + 1 by omega]
    exact Slab.HB104.trace_hat b hrB hFB hcB hZK
  -- two-slab moments
  have hSA := HB100.public_moment_identification b hKs hK (ContinuousLinearMap.adjoint A) hrSA
    (Slab.HB104.measurable_word3 hFA e₀ (Slab.HB104.measurable_refl hFA))
    (Slab.HB104.norm_word3_le hcA e₀ (Slab.norm_reflect_le hcA)) (v := e₀ + 1)
    (by rw [ContinuousLinearMap.adjoint_adjoint, hA, Slab.HB104.hat_adjoint,
      Slab.HB104.hat_word3]) hZK
  have hSB := HB100.public_moment_identification b hKs hK Bo hrSB
    (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl hFB) e₀ hFB)
    (Slab.HB104.norm_word3_le (Slab.norm_reflect_le hcB) e₀ hcB) (v := e₀ + 1)
    (by rw [hBo, Slab.HB104.hat_adjoint, Slab.HB104.hat_word3]) hZK
  -- four-slab moments
  have hCA : A * K ^ (e + 1) * ContinuousLinearMap.adjoint A =
      Slab.HB104.hat μ₀ hβ (Slab.HB104.measurable_word3 hFA e (Slab.HB104.measurable_refl hFA))
        (Slab.HB104.norm_word3_le hcA e (Slab.norm_reflect_le hcA)) := by
    rw [hA, Slab.HB104.hat_adjoint, Slab.HB104.hat_word3]
  have hCB : ContinuousLinearMap.adjoint Bo * K ^ (e + 1) * Bo =
      Slab.HB104.hat μ₀ hβ (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl hFB) e hFB)
        (Slab.HB104.norm_word3_le (Slab.norm_reflect_le hcB) e hcB) := by
    rw [hBo, Slab.HB104.hat_adjoint, Slab.HB104.hat_word3]
  have hHA := HB100.public_moment_identification b hKs hK (A * K ^ (e + 1) *
      ContinuousLinearMap.adjoint A) hevA
    (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl
      (Slab.HB104.measurable_word3 hFA e (Slab.HB104.measurable_refl hFA))) evA
      (Slab.HB104.measurable_word3 hFA e (Slab.HB104.measurable_refl hFA)))
    (Slab.HB104.norm_word3_le (Slab.norm_reflect_le
      (Slab.HB104.norm_word3_le hcA e (Slab.norm_reflect_le hcA))) evA
      (Slab.HB104.norm_word3_le hcA e (Slab.norm_reflect_le hcA))) (v := evA + 1)
    (by rw [hCA, Slab.HB104.hat_adjoint, Slab.HB104.hat_word3]) hZK
  have hHB := HB100.public_moment_identification b hKs hK (ContinuousLinearMap.adjoint Bo *
      K ^ (e + 1) * Bo) hevB
    (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl
      (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl hFB) e hFB)) evB
      (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl hFB) e hFB))
    (Slab.HB104.norm_word3_le (Slab.norm_reflect_le
      (Slab.HB104.norm_word3_le (Slab.norm_reflect_le hcB) e hcB)) evB
      (Slab.HB104.norm_word3_le (Slab.norm_reflect_le hcB) e hcB)) (v := evB + 1)
    (by rw [hCB, Slab.HB104.hat_adjoint, Slab.HB104.hat_word3]) hZK
  -- moment bounds `≤ Z c²`, `≤ Z c⁴`
  have hZ0 : 0 ≤ Z := by linarith only [hZ1]
  have mb : ∀ {m : ℕ} {r' : ℕ} {F : Slab.SlabObs (toUGroup g) ![n, n, n] m → ℂ}
      (hF : Measurable F) {c c' : ℝ} (hc : ∀ x, ‖F x‖ ≤ c), c = c' →
      Z * (Slab.wilsonMoment β r' F).re ≤ Z * c' := by
    intro m r' F hF c c' hc hcc
    subst hcc
    exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
      (Slab.HB104.norm_wilsonMoment_le hβ hF hc)) hZ0
  have hgap : ∀ j, j ≠ j0 → lam j ≤ r := hrat
  obtain ⟨gTA, hgTA⟩ : ∃ x, 2 * x = n + (1 + (evA + 1)) := ⟨((mA + (e + 1)) + (mA + 1)) + evA + 3, by omega⟩
  obtain ⟨gTB, hgTB⟩ : ∃ x, 2 * x = n + (1 + (evB + 1)) := ⟨((mB + (e + 1)) + (mB + 1)) + evB + 3, by omega⟩
  have key := HB100.combined_bound b K lam j0 hKs hK hl.nonneg h1 (Real.exp_pos _).le hgap A Bo
    (g := n - (mA + 1) - (e + 1) - (mB + 1) - 1 + 1) (d := e + 1) (d₀ := e₀ + 1) (l := n)
    (gA := rSA + 1) (gB := rSB + 1) (a := mA + 1) (b' := mB + 1) (gTA := gTA) (gTB := gTB)
    (uA := 0 + 1) (vA := evA + 1) (uB := 0 + 1) (vB := evB + 1) (by omega) (by omega) (by omega)
    (by omega) hgTA hgTB hZ hZ1 hZε hcA0 hcB0 hW hTA hTB hSA.summable hSB.summable
    hHA.summable hHB.summable
    (by rw [hSA.tsum_eq]
        exact mb (Slab.HB104.measurable_word3 hFA e₀ (Slab.HB104.measurable_refl hFA))
          (Slab.HB104.norm_word3_le hcA e₀ (Slab.norm_reflect_le hcA)) (by ring))
    (by rw [hSB.tsum_eq]
        exact mb (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl hFB) e₀ hFB)
          (Slab.HB104.norm_word3_le (Slab.norm_reflect_le hcB) e₀ hcB) (by ring))
    (by rw [hHA.tsum_eq]
        exact mb (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl
          (Slab.HB104.measurable_word3 hFA e (Slab.HB104.measurable_refl hFA))) evA
          (Slab.HB104.measurable_word3 hFA e (Slab.HB104.measurable_refl hFA)))
          (Slab.HB104.norm_word3_le (Slab.norm_reflect_le
          (Slab.HB104.norm_word3_le hcA e (Slab.norm_reflect_le hcA))) evA
          (Slab.HB104.norm_word3_le hcA e (Slab.norm_reflect_le hcA))) (by ring))
    (by rw [hHB.tsum_eq]
        exact mb (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl
          (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl hFB) e hFB)) evB
          (Slab.HB104.measurable_word3 (Slab.HB104.measurable_refl hFB) e hFB))
          (Slab.HB104.norm_word3_le (Slab.norm_reflect_le
          (Slab.HB104.norm_word3_le (Slab.norm_reflect_le hcB) e hcB)) evB
          (Slab.HB104.norm_word3_le (Slab.norm_reflect_le hcB) e hcB)) (by ring))
  -- divide by `Z²`
  have hZ2 : 0 < Z ^ 2 := by positivity
  have e1 : (Z : ℂ) * wW * (Z : ℂ) - (Z : ℂ) * wA * ((Z : ℂ) * wB) = ((Z ^ 2 : ℝ) : ℂ) * (wW - wA * wB) := by
    push_cast; ring
  rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ2.le,
    show e + 1 - (e₀ + 1) = e - e₀ by omega] at key
  have h2 : Z ^ 2 * ‖wW - wA * wB‖ ≤ Z ^ 2 * ((r ^ (e - e₀) + 2 * ε + 3 * √ε) * (cA * cB)) := by
    linarith only [key]
  exact le_of_mul_le_mul_left h2 hZ2

/-- **The thermal error vanishes along `p`**: `2ε_p + 3√ε_p → 0`, `ε_p = e^{−gapTarget ℓ · P_p}/39`
(`P_p → ∞` from `C.periodStrict`). With `HB100.ordered_limit` this leaves
`limsup |⟨F_A ⊠ 1_d ⊠ F_B⟩ − ⟨F_A⟩⟨F_B⟩| ≤ r_N^{d−d₀} c_A c_B` in the ordered limit. -/
theorem _root_.HB100.thermal_error_tendsto (C : WilsonFamily g) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (fun p => 2 * ((1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val))) +
      3 * √((1 / 39) * Real.exp (-(gapTarget ℓ * (C.period p).val)))) atTop (nhds 0) := by
  have hper : Tendsto (fun p => ((C.period p).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  have h1 : Tendsto (fun p => gapTarget ℓ * ((C.period p).val : ℝ)) atTop atTop :=
    hper.const_mul_atTop (gapTarget_pos hℓ)
  have h2 : Tendsto (fun p => (1 / 39 : ℝ) * Real.exp (-(gapTarget ℓ * (C.period p).val)))
      atTop (nhds 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (1 / 39 : ℝ)
    simpa only [mul_zero, Function.comp_def] using this
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  have := (h2.const_mul 2).add (h3.const_mul 3)
  simpa only [mul_zero, add_zero, Function.comp_def] using this

end MassGapBridge.ThermalSeed
