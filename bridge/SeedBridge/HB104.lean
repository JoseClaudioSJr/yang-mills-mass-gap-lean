import HB100

/-! # HB-104 (abstract): the four HB-100 bounds combined, with moment bounds as inputs

All HB-100 quantities are multiplied out (`×Z`) so that no division is needed. Inputs:
* the gap `λⱼ ≤ ρ` (`j ≠ i0`), only to bound the excited vacuum term;
* `Z = Σ λᵢˡ` with `1 ≤ Z` and `Z − 1 ≤ ε` (the thermal input; not assumed physically here, it
  is the explicit hypothesis that `KernelPackage` supplies under the seed);
* the moment bounds `S ≤ Z c²`, `h ≤ Z c⁴` (supplied by the public identification). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace HB100

open scoped InnerProductSpace

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H) (K : H →L[ℂ] H) (lam : ι → ℝ) (i0 : ι)

theorem sqrt_le_mul_sqrt {S Z c : ℝ} (hc : 0 ≤ c) (h : S ≤ Z * c ^ 2) : √S ≤ c * √Z := by
  calc √S ≤ √(Z * c ^ 2) := Real.sqrt_le_sqrt h
    _ = c * √Z := by rw [Real.sqrt_mul' _ (sq_nonneg c), Real.sqrt_sq hc, mul_comm]

/-- **`HB104.combined_bound`** (multiplied form): `‖W·Z − T_A·T_B‖ ≤ (ρ^{d−d₀} + 2ε + 3√ε)·c_A c_B·Z²`,
i.e. `|W/Z − (T_A/Z)(T_B/Z)| ≤ (ρ^{d−d₀} + 2ε + 3√ε)·c_A c_B`. -/
theorem combined_bound (hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y))
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (hl0 : ∀ i, 0 ≤ lam i) (hi0 : lam i0 = 1)
    [DecidableEq ι] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ j, j ≠ i0 → lam j ≤ ρ) (A B : H →L[ℂ] H)
    {g d d₀ l gA gB a b' gTA gTB uA vA uB vB : ℕ} (hd : d₀ ≤ d)
    (hlA : l = gA + 2 * a + d₀) (hlB : l = gB + 2 * b' + d₀)
    (hg : gTA + gTB = 2 * g) (hA2 : 2 * gTA = l + (uA + vA)) (hB2 : 2 * gTB = l + (uB + vB))
    {Z ε cA cB : ℝ} (hZ : HasSum (fun i => lam i ^ l) Z) (hZ1 : 1 ≤ Z) (hε : Z - 1 ≤ ε)
    (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    {W TA TB : ℂ} (hW : HasSum (fun i => inner ℂ (b i) ((K ^ g) (A ((K ^ d) (B (b i)))))) W)
    (hTA : HasSum (fun i => inner ℂ (b i) ((K ^ (gA + a + d₀)) (A (b i)))) TA)
    (hTB : HasSum (fun i => inner ℂ (b i) ((K ^ (gB + b' + d₀)) (B (b i)))) TB)
    (hSA : Summable fun i => lam i ^ gA * RCLike.re (inner ℂ (ContinuousLinearMap.adjoint A (b i))
      ((K ^ d₀) (ContinuousLinearMap.adjoint A (b i)))))
    (hSB : Summable fun i => lam i ^ gB * RCLike.re (inner ℂ (B (b i)) ((K ^ d₀) (B (b i)))))
    (hHA : Summable fun i => lam i ^ uA *
      RCLike.re (inner ℂ ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i))
        ((K ^ vA) ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i)))))
    (hHB : Summable fun i => lam i ^ uB *
      RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i))
        ((K ^ vB) ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i)))))
    (hSAle : ∑' i, lam i ^ gA * RCLike.re (inner ℂ (ContinuousLinearMap.adjoint A (b i))
      ((K ^ d₀) (ContinuousLinearMap.adjoint A (b i)))) ≤ Z * cA ^ 2)
    (hSBle : ∑' i, lam i ^ gB * RCLike.re (inner ℂ (B (b i)) ((K ^ d₀) (B (b i)))) ≤ Z * cB ^ 2)
    (hHAle : ∑' i, lam i ^ uA *
      RCLike.re (inner ℂ ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i))
        ((K ^ vA) ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i)))) ≤ Z * (cA ^ 2) ^ 2)
    (hHBle : ∑' i, lam i ^ uB *
      RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i))
        ((K ^ vB) ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i)))) ≤ Z * (cB ^ 2) ^ 2) :
    ‖W * (Z : ℂ) - TA * TB‖ ≤ (ρ ^ (d - d₀) + 2 * ε + 3 * √ε) * (cA * cB) * Z ^ 2 := by
  -- names
  obtain ⟨SA, hSA'⟩ : ∃ x, x = ∑' i, lam i ^ gA * RCLike.re (inner ℂ
      (ContinuousLinearMap.adjoint A (b i)) ((K ^ d₀) (ContinuousLinearMap.adjoint A (b i)))) :=
    ⟨_, rfl⟩
  obtain ⟨SB, hSB'⟩ : ∃ x, x = ∑' i, lam i ^ gB * RCLike.re (inner ℂ (B (b i))
      ((K ^ d₀) (B (b i)))) := ⟨_, rfl⟩
  obtain ⟨hAm, hAm'⟩ : ∃ x, x = ∑' i, lam i ^ uA *
      RCLike.re (inner ℂ ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i))
        ((K ^ vA) ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i)))) := ⟨_, rfl⟩
  obtain ⟨hBm, hBm'⟩ : ∃ x, x = ∑' i, lam i ^ uB *
      RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i))
        ((K ^ vB) ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i)))) := ⟨_, rfl⟩
  -- the four HB-100 statements
  obtain ⟨hsplit, -⟩ := trace_vac_thermal_split b K lam i0 hKs hK hi0 A B g d hW
  have hE := vac_excited_bound b K lam i0 hKs hK hl0 hi0 hρ0 hρ A B hd
  have hvA := vac_le_trace b K lam i0 hKs hK hl0 hi0 (ContinuousLinearMap.adjoint A) hSA
  have hvB := vac_le_trace b K lam i0 hKs hK hl0 hi0 B hSB
  obtain ⟨-, hR⟩ := thermal_four_slab_bound b K lam i0 hKs hK hl0 A B hg hA2 hB2 hZ.summable hHA hHB
  have hC := connected_bound b K lam i0 hKs hK hl0 hi0 A B hlA hlB hZ hSA hSB hTA hTB
  rw [← hSA'] at hvA
  rw [← hSB'] at hvB
  rw [← hSA', ← hSB'] at hC
  rw [← hAm', ← hBm', tau_eq lam i0 hi0 hZ, hsplit.tsum_eq] at hR
  rw [← hSA'] at hSAle
  rw [← hSB'] at hSBle
  rw [← hAm'] at hHAle
  rw [← hBm'] at hHBle
  -- auxiliary bounds
  have hτ : 0 ≤ Z - 1 := by linarith only [hZ1]
  have hZ0 : 0 ≤ Z := by linarith only [hZ1]
  have hPd := pow_isPositive b K lam hKs hK hl0
  have hA0 : 0 ≤ hAm := by
    rw [hAm']; exact tsum_nonneg fun i =>
      mul_nonneg (pow_nonneg (hl0 i) _) ((hPd vA).re_inner_nonneg_right _)
  have hB0 : 0 ≤ hBm := by
    rw [hBm']; exact tsum_nonneg fun i =>
      mul_nonneg (pow_nonneg (hl0 i) _) ((hPd vB).re_inner_nonneg_right _)
  have hsA := sqrt_le_mul_sqrt hcA hSAle
  have hsB := sqrt_le_mul_sqrt hcB hSBle
  have hsZ : √Z * √Z = Z := Real.mul_self_sqrt hZ0
  have hSS : √SA * √SB ≤ cA * cB * Z := by
    calc √SA * √SB ≤ (cA * √Z) * (cB * √Z) :=
          mul_le_mul hsA hsB (Real.sqrt_nonneg _) (by positivity)
      _ = cA * cB * Z := by linear_combination (cA * cB) * hsZ
  -- excited vacuum term
  set α := inner ℂ (b i0) (A (b i0))
  set β := inner ℂ (b i0) (B (b i0))
  set ω := inner ℂ (b i0) (A ((K ^ d) (B (b i0))))
  have hE' : ‖ω - α * β‖ ≤ ρ ^ (d - d₀) * (cA * cB * Z) := by
    refine hE.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0 _))
    exact (mul_le_mul (Real.sqrt_le_sqrt hvA) (Real.sqrt_le_sqrt hvB) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans hSS
  -- thermal term
  have hR' : ‖W - ω‖ ≤ √(Z - 1) * (cA * cB * Z) := by
    have hh : √(hAm * hBm) ≤ Z * (cA ^ 2 * cB ^ 2) := by
      have : hAm * hBm ≤ (Z * (cA ^ 2 * cB ^ 2)) ^ 2 := by
        calc hAm * hBm ≤ (Z * (cA ^ 2) ^ 2) * (Z * (cB ^ 2) ^ 2) :=
              mul_le_mul hHAle hHBle hB0 (by positivity)
          _ = (Z * (cA ^ 2 * cB ^ 2)) ^ 2 := by ring
      calc √(hAm * hBm) ≤ √((Z * (cA ^ 2 * cB ^ 2)) ^ 2) := Real.sqrt_le_sqrt this
        _ = Z * (cA ^ 2 * cB ^ 2) := Real.sqrt_sq (by positivity)
    have h2 : ‖W - ω‖ ^ 2 ≤ (√(Z - 1) * (cA * cB * Z)) ^ 2 := by
      calc ‖W - ω‖ ^ 2 ≤ (Z - 1) * √(hAm * hBm) := hR
        _ ≤ (Z - 1) * (Z * (cA ^ 2 * cB ^ 2)) := mul_le_mul_of_nonneg_left hh hτ
        _ ≤ (Z - 1) * (Z ^ 2 * (cA ^ 2 * cB ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ hτ
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith only [hZ1]
        _ = (√(Z - 1) * (cA * cB * Z)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hτ]; ring
    have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this
  -- connected term
  have hC' : ‖α * β * (Z : ℂ) - TA * TB‖ ≤ (2 * (Z - 1) + 2 * √(Z - 1)) * (cA * cB * Z) :=
    hC.trans (mul_le_mul_of_nonneg_left hSS (by positivity))
  -- assembly
  have e : W * (Z : ℂ) - TA * TB = (Z : ℂ) * ((ω - α * β) + (W - ω)) + (α * β * (Z : ℂ) - TA * TB) := by
    ring
  have hsτ : √(Z - 1) ≤ √ε := Real.sqrt_le_sqrt hε
  have hcc : 0 ≤ cA * cB := mul_nonneg hcA hcB
  have hsτ0 : 0 ≤ √(Z - 1) := Real.sqrt_nonneg _
  rw [e]
  calc ‖(Z : ℂ) * ((ω - α * β) + (W - ω)) + (α * β * (Z : ℂ) - TA * TB)‖
      ≤ Z * (‖ω - α * β‖ + ‖W - ω‖) + ‖α * β * (Z : ℂ) - TA * TB‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ0]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hZ0
    _ ≤ Z * (ρ ^ (d - d₀) * (cA * cB * Z) + √(Z - 1) * (cA * cB * Z)) +
        (2 * (Z - 1) + 2 * √(Z - 1)) * (cA * cB * Z) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add hE' hR') hZ0) hC'
    _ = (ρ ^ (d - d₀) + √(Z - 1)) * (cA * cB) * Z ^ 2 +
        (2 * (Z - 1) + 2 * √(Z - 1)) * (cA * cB) * Z := by ring
    _ ≤ (ρ ^ (d - d₀) + √(Z - 1)) * (cA * cB) * Z ^ 2 +
        (2 * (Z - 1) + 2 * √(Z - 1)) * (cA * cB) * Z ^ 2 := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [hZ1]
    _ = (ρ ^ (d - d₀) + 2 * (Z - 1) + 3 * √(Z - 1)) * (cA * cB) * Z ^ 2 := by ring
    _ ≤ (ρ ^ (d - d₀) + 2 * ε + 3 * √ε) * (cA * cB) * Z ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hcc
        linarith only [hε, hsτ]

end HB100
