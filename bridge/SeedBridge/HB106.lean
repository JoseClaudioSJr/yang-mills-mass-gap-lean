import HB104

/-! # HB-106 (abstract): HB-100 bounds keeping the moments (no sup norms)

* `combined_bound_moments`: the version of `combined_bound` *before* the moments `S`, `h` are bounded
  by `c²`, `c⁴`.
* `diff_bound_moments`: two separations `d_s`, `d_t` with the same `A`, `B`: the vacuum product
  `V = ⟨Ω,AΩ⟩⟨Ω,BΩ⟩` cancels exactly, no subtraction of one-point functions is needed:
  `|W_s − W_t| ≤ (ρ^{d_s−d₀} + ρ^{d_t−d₀})√S_A√S_B + √τ [(h_{A,s}h_{B,s})^{1/4} + (h_{A,t}h_{B,t})^{1/4}]`
  with reference moments `S` independent of `s, t`, thermal moments `h` at each fixed separation. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace HB100

open scoped InnerProductSpace

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H) (K : H →L[ℂ] H) (lam : ι → ℝ) (i0 : ι)

/-- The two-slab reference moment `S_Y = Σ λᵢ^g ⟨Ybᵢ, K^{d₀} Ybᵢ⟩` (`= Tr(K^g Y† K^{d₀} Y)`). -/
def momS (Y : H →L[ℂ] H) (g d₀ : ℕ) : ℝ :=
  ∑' i, lam i ^ g * RCLike.re (inner ℂ (Y (b i)) ((K ^ d₀) (Y (b i))))

/-- The four-slab thermal moment `h_X = Σ λᵢ^u ⟨Xbᵢ, K^v Xbᵢ⟩` (`= Tr(K^u X† K^v X)`). -/
def momH (X : H →L[ℂ] H) (u v : ℕ) : ℝ :=
  ∑' i, lam i ^ u * RCLike.re (inner ℂ (X (b i)) ((K ^ v) (X (b i))))

/-- `|E + R| ≤ ρ^{d−d₀}√S_A√S_B + √τ (h_A h_B)^{1/4}` for one separation (the non-vacuum part
`W − V` of HB-100, with the moments kept). -/
theorem excited_thermal_bound (hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y))
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (hl0 : ∀ i, 0 ≤ lam i) (hi0 : lam i0 = 1)
    [DecidableEq ι] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ j, j ≠ i0 → lam j ≤ ρ) (A B : H →L[ℂ] H)
    {g d d₀ l gA gB gTA gTB uA vA uB vB : ℕ} (hd : d₀ ≤ d)
    (hg : gTA + gTB = 2 * g) (hA2 : 2 * gTA = l + (uA + vA)) (hB2 : 2 * gTB = l + (uB + vB))
    {Z : ℝ} (hZ : HasSum (fun i => lam i ^ l) Z)
    {W : ℂ} (hW : HasSum (fun i => inner ℂ (b i) ((K ^ g) (A ((K ^ d) (B (b i)))))) W)
    (hSA : Summable fun i => lam i ^ gA * RCLike.re (inner ℂ (ContinuousLinearMap.adjoint A (b i))
      ((K ^ d₀) (ContinuousLinearMap.adjoint A (b i)))))
    (hSB : Summable fun i => lam i ^ gB * RCLike.re (inner ℂ (B (b i)) ((K ^ d₀) (B (b i)))))
    (hHA : Summable fun i => lam i ^ uA *
      RCLike.re (inner ℂ ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i))
        ((K ^ vA) ((A * K ^ d * ContinuousLinearMap.adjoint A) (b i)))))
    (hHB : Summable fun i => lam i ^ uB *
      RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i))
        ((K ^ vB) ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i))))) :
    ‖W - inner ℂ (b i0) (A (b i0)) * inner ℂ (b i0) (B (b i0))‖ ≤
      ρ ^ (d - d₀) * (√(momS b K lam (ContinuousLinearMap.adjoint A) gA d₀) *
        √(momS b K lam B gB d₀)) +
      √(Z - 1) * √√(momH b K lam (A * K ^ d * ContinuousLinearMap.adjoint A) uA vA *
        momH b K lam (ContinuousLinearMap.adjoint B * K ^ d * B) uB vB) := by
  obtain ⟨hsplit, -⟩ := trace_vac_thermal_split b K lam i0 hKs hK hi0 A B g d hW
  have hE := vac_excited_bound b K lam i0 hKs hK hl0 hi0 hρ0 hρ A B hd
  have hvA := vac_le_trace b K lam i0 hKs hK hl0 hi0 (ContinuousLinearMap.adjoint A) hSA
  have hvB := vac_le_trace b K lam i0 hKs hK hl0 hi0 B hSB
  obtain ⟨-, hR⟩ := thermal_four_slab_bound b K lam i0 hKs hK hl0 A B hg hA2 hB2 hZ.summable hHA hHB
  rw [tau_eq lam i0 hi0 hZ, hsplit.tsum_eq] at hR
  have hτ : 0 ≤ Z - 1 := by
    rw [← tau_eq lam i0 hi0 hZ]
    exact tsum_nonneg fun i => by
      by_cases h : i = i0
      · subst h; simp
      · rw [Function.update_of_ne h]; exact pow_nonneg (hl0 i) l
  set ω := inner ℂ (b i0) (A ((K ^ d) (B (b i0))))
  have hE' : ‖ω - inner ℂ (b i0) (A (b i0)) * inner ℂ (b i0) (B (b i0))‖ ≤
      ρ ^ (d - d₀) * (√(momS b K lam (ContinuousLinearMap.adjoint A) gA d₀) *
        √(momS b K lam B gB d₀)) :=
    hE.trans (mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hvA)
      (Real.sqrt_le_sqrt hvB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (pow_nonneg hρ0 _))
  have hR' : ‖W - ω‖ ≤ √(Z - 1) * √√(momH b K lam (A * K ^ d * ContinuousLinearMap.adjoint A) uA vA *
        momH b K lam (ContinuousLinearMap.adjoint B * K ^ d * B) uB vB) := by
    rw [← Real.sqrt_mul hτ]
    calc ‖W - ω‖ = √(‖W - ω‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hR
  calc _ = ‖(ω - inner ℂ (b i0) (A (b i0)) * inner ℂ (b i0) (B (b i0))) + (W - ω)‖ := by
          congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hE' hR')

/-- **`HB106.combined_bound_moments`** (multiplied by `Z`; moments kept):
`‖W·Z − T_A T_B‖ ≤ Z·[ρ^{d−d₀}√S_A√S_B + √τ (h_A h_B)^{1/4}] + (2τ + 2√τ)√S_A√S_B`, `τ = Z − 1`.
Divided by `Z²`: `|W/Z − ⟨A⟩⟨B⟩| ≤ ρ^{d−d₀}√(M_AM_B) + √(τ/Z)(H_AH_B)^{1/4} + (2τ+2√τ)/Z·√(M_AM_B)`. -/
theorem combined_bound_moments (hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y))
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (hl0 : ∀ i, 0 ≤ lam i) (hi0 : lam i0 = 1)
    [DecidableEq ι] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ j, j ≠ i0 → lam j ≤ ρ) (A B : H →L[ℂ] H)
    {g d d₀ l gA gB a b' gTA gTB uA vA uB vB : ℕ} (hd : d₀ ≤ d)
    (hlA : l = gA + 2 * a + d₀) (hlB : l = gB + 2 * b' + d₀)
    (hg : gTA + gTB = 2 * g) (hA2 : 2 * gTA = l + (uA + vA)) (hB2 : 2 * gTB = l + (uB + vB))
    {Z : ℝ} (hZ : HasSum (fun i => lam i ^ l) Z)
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
        ((K ^ vB) ((ContinuousLinearMap.adjoint B * K ^ d * B) (b i))))) :
    ‖W * (Z : ℂ) - TA * TB‖ ≤
      Z * (ρ ^ (d - d₀) * (√(momS b K lam (ContinuousLinearMap.adjoint A) gA d₀) *
          √(momS b K lam B gB d₀)) +
        √(Z - 1) * √√(momH b K lam (A * K ^ d * ContinuousLinearMap.adjoint A) uA vA *
          momH b K lam (ContinuousLinearMap.adjoint B * K ^ d * B) uB vB)) +
      (2 * (Z - 1) + 2 * √(Z - 1)) * (√(momS b K lam (ContinuousLinearMap.adjoint A) gA d₀) *
          √(momS b K lam B gB d₀)) := by
  have h1 := excited_thermal_bound b K lam i0 hKs hK hl0 hi0 hρ0 hρ A B hd hg hA2 hB2 hZ hW
    hSA hSB hHA hHB
  have hC := connected_bound b K lam i0 hKs hK hl0 hi0 A B hlA hlB hZ hSA hSB hTA hTB
  have hZ1 : 1 ≤ Z := by
    have := (hZ.update i0 0)
    have h0 : 0 ≤ ∑' i, Function.update (fun i => lam i ^ l) i0 0 i := tsum_nonneg fun i => by
      by_cases h : i = i0
      · subst h; simp
      · rw [Function.update_of_ne h]; exact pow_nonneg (hl0 i) l
    rw [tau_eq lam i0 hi0 hZ] at h0
    linarith only [h0]
  have hZ0 : 0 ≤ Z := by linarith only [hZ1]
  set α := inner ℂ (b i0) (A (b i0))
  set β := inner ℂ (b i0) (B (b i0))
  have e : W * (Z : ℂ) - TA * TB = (Z : ℂ) * (W - α * β) + (α * β * (Z : ℂ) - TA * TB) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ hC)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ0]
  exact mul_le_mul_of_nonneg_left h1 hZ0

/-- **`HB106.diff_bound_moments`** — two separations, the vacuum cancels exactly:
`‖W_s − W_t‖ ≤ (ρ^{d_s−d₀} + ρ^{d_t−d₀})√S_A√S_B + √τ[(h_{A,s}h_{B,s})^{1/4} + (h_{A,t}h_{B,t})^{1/4}]`. -/
theorem diff_bound_moments (hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y))
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (hl0 : ∀ i, 0 ≤ lam i) (hi0 : lam i0 = 1)
    [DecidableEq ι] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ j, j ≠ i0 → lam j ≤ ρ) (A B : H →L[ℂ] H)
    {gs ds gt dt d₀ l gA gB gTAs gTBs gTAt gTBt uAs vAs uBs vBs uAt vAt uBt vBt : ℕ}
    (hds : d₀ ≤ ds) (hdt : d₀ ≤ dt)
    (hgs : gTAs + gTBs = 2 * gs) (hAs : 2 * gTAs = l + (uAs + vAs)) (hBs : 2 * gTBs = l + (uBs + vBs))
    (hgt : gTAt + gTBt = 2 * gt) (hAt : 2 * gTAt = l + (uAt + vAt)) (hBt : 2 * gTBt = l + (uBt + vBt))
    {Z : ℝ} (hZ : HasSum (fun i => lam i ^ l) Z)
    {Ws Wt : ℂ} (hWs : HasSum (fun i => inner ℂ (b i) ((K ^ gs) (A ((K ^ ds) (B (b i)))))) Ws)
    (hWt : HasSum (fun i => inner ℂ (b i) ((K ^ gt) (A ((K ^ dt) (B (b i)))))) Wt)
    (hSA : Summable fun i => lam i ^ gA * RCLike.re (inner ℂ (ContinuousLinearMap.adjoint A (b i))
      ((K ^ d₀) (ContinuousLinearMap.adjoint A (b i)))))
    (hSB : Summable fun i => lam i ^ gB * RCLike.re (inner ℂ (B (b i)) ((K ^ d₀) (B (b i)))))
    (hHAs : Summable fun i => lam i ^ uAs *
      RCLike.re (inner ℂ ((A * K ^ ds * ContinuousLinearMap.adjoint A) (b i))
        ((K ^ vAs) ((A * K ^ ds * ContinuousLinearMap.adjoint A) (b i)))))
    (hHBs : Summable fun i => lam i ^ uBs *
      RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint B * K ^ ds * B) (b i))
        ((K ^ vBs) ((ContinuousLinearMap.adjoint B * K ^ ds * B) (b i)))))
    (hHAt : Summable fun i => lam i ^ uAt *
      RCLike.re (inner ℂ ((A * K ^ dt * ContinuousLinearMap.adjoint A) (b i))
        ((K ^ vAt) ((A * K ^ dt * ContinuousLinearMap.adjoint A) (b i)))))
    (hHBt : Summable fun i => lam i ^ uBt *
      RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint B * K ^ dt * B) (b i))
        ((K ^ vBt) ((ContinuousLinearMap.adjoint B * K ^ dt * B) (b i))))) :
    ‖Ws - Wt‖ ≤
      (ρ ^ (ds - d₀) + ρ ^ (dt - d₀)) * (√(momS b K lam (ContinuousLinearMap.adjoint A) gA d₀) *
          √(momS b K lam B gB d₀)) +
      √(Z - 1) * (√√(momH b K lam (A * K ^ ds * ContinuousLinearMap.adjoint A) uAs vAs *
          momH b K lam (ContinuousLinearMap.adjoint B * K ^ ds * B) uBs vBs) +
        √√(momH b K lam (A * K ^ dt * ContinuousLinearMap.adjoint A) uAt vAt *
          momH b K lam (ContinuousLinearMap.adjoint B * K ^ dt * B) uBt vBt)) := by
  have h1 := excited_thermal_bound b K lam i0 hKs hK hl0 hi0 hρ0 hρ A B hds hgs hAs hBs hZ hWs
    hSA hSB hHAs hHBs
  have h2 := excited_thermal_bound b K lam i0 hKs hK hl0 hi0 hρ0 hρ A B hdt hgt hAt hBt hZ hWt
    hSA hSB hHAt hHBt
  set V := inner ℂ (b i0) (A (b i0)) * inner ℂ (b i0) (B (b i0))
  calc ‖Ws - Wt‖ = ‖(Ws - V) - (Wt - V)‖ := by congr 1; ring
    _ ≤ ‖Ws - V‖ + ‖Wt - V‖ := norm_sub_le _ _
    _ ≤ _ := by linarith only [h1, h2]

/-- Division by `Z ≥ 1` of the multiplied two-separation bound (pure real algebra). -/
theorem div_Z_bound {Z ε R MA MB HAs HBs HAt HBt : ℝ} (hZ1 : 1 ≤ Z) (hε : Z - 1 ≤ ε)
    (hR : 0 ≤ R) {wS wT : ℂ}
    (h : ‖(Z : ℂ) * wS - (Z : ℂ) * wT‖ ≤ R * (√(Z * MA) * √(Z * MB)) +
      √(Z - 1) * (√√(Z * HAs * (Z * HBs)) + √√(Z * HAt * (Z * HBt)))) :
    ‖wS - wT‖ ≤ R * (√MA * √MB) + √ε * (√√(HAs * HBs) + √√(HAt * HBt)) := by
  have hZ0 : 0 ≤ Z := by linarith only [hZ1]
  have hZp : 0 < Z := by linarith only [hZ1]
  have hsq : ∀ X Y : ℝ, √(Z * X) * √(Z * Y) = Z * (√X * √Y) := fun X Y => by
    rw [Real.sqrt_mul hZ0, Real.sqrt_mul hZ0]
    have := Real.mul_self_sqrt hZ0
    linear_combination (√X * √Y) * this
  have h4 : ∀ X Y : ℝ, √√(Z * X * (Z * Y)) = √Z * √√(X * Y) := fun X Y => by
    rw [show Z * X * (Z * Y) = (Z * Z) * (X * Y) by ring, Real.sqrt_mul (mul_self_nonneg Z),
      Real.sqrt_mul_self hZ0, Real.sqrt_mul hZ0]
  rw [hsq, h4, h4, show (Z : ℂ) * wS - (Z : ℂ) * wT = (Z : ℂ) * (wS - wT) by ring, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hZ0] at h
  have hτ : 0 ≤ Z - 1 := by linarith only [hZ1]
  have hsZ : 1 ≤ √Z := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hZ1
  have hs1 : √(Z - 1) ≤ √ε := Real.sqrt_le_sqrt hε
  set Q := √√(HAs * HBs) + √√(HAt * HBt)
  have hQ : 0 ≤ Q := by positivity
  have hP : 0 ≤ √MA * √MB := by positivity
  -- `Z‖Δ‖ ≤ R Z P + √τ √Z Q ≤ Z (R P + √ε Q)`
  have h2 : √(Z - 1) * (√Z * Q) ≤ Z * (√ε * Q) := by
    have hZZ : √Z ≤ Z := by
      have := Real.mul_self_sqrt hZ0
      nlinarith only [this, hsZ]
    calc √(Z - 1) * (√Z * Q) ≤ √ε * (Z * Q) :=
          mul_le_mul hs1 (mul_le_mul_of_nonneg_right hZZ hQ) (by positivity) (Real.sqrt_nonneg _)
      _ = Z * (√ε * Q) := by ring
  have h3 : Z * ‖wS - wT‖ ≤ Z * (R * (√MA * √MB) + √ε * Q) := by
    have : √Z * √√(HAs * HBs) + √Z * √√(HAt * HBt) = √Z * Q := by ring
    rw [this] at h
    nlinarith only [h, h2]
  exact le_of_mul_le_mul_left h3 hZp

/-- `div_Z_bound` with the moments given by equations (avoids rewriting inside large terms). -/
theorem div_Z_bound' {Z ε R R' sA sB hAs hBs hAt hBt MA MB HAs HBs HAt HBt : ℝ} (hZ1 : 1 ≤ Z)
    (hε : Z - 1 ≤ ε) (hR : 0 ≤ R') (hRR : R = R') (hsA : sA = Z * MA) (hsB : sB = Z * MB)
    (hhAs : hAs = Z * HAs) (hhBs : hBs = Z * HBs) (hhAt : hAt = Z * HAt) (hhBt : hBt = Z * HBt)
    {wS wT : ℂ}
    (h : ‖(Z : ℂ) * wS - (Z : ℂ) * wT‖ ≤ R * (√sA * √sB) +
      √(Z - 1) * (√√(hAs * hBs) + √√(hAt * hBt))) :
    ‖wS - wT‖ ≤ R' * (√MA * √MB) + √ε * (√√(HAs * HBs) + √√(HAt * HBt)) := by
  subst hRR hsA hsB hhAs hhBs hhAt hhBt
  exact div_Z_bound hZ1 hε hR h

end HB100
