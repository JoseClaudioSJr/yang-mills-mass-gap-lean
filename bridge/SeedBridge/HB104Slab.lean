import HB104
import MassGapBridge.ReplicaWilson

/-! # HB-104 (slab layer): explicit public identification of the HB-100 traces

`Â_F = μ₀^{-(m+1)} A_F` is the normalized slab operator of a bounded measurable slab observable `F`
of width `m + 1`. Words are composed with the existing rules (`slabOpC_comp`, `slabOpC_one`,
`slabOpC_reflect`), so `Â_{F₁} K^{e+1} Â_{F₂} = Â_{(F₁ ⊠ 1_{e+1}) ⊠ F₂}`, and a trace
`Tr(K^{r+1} Â_G)` on the torus of length `M = r + 1 + (m + 1)` is `Z_M · ⟨G⟩` with `⟨G⟩` the
**explicit** normalized Wilson moment (`wilsonMoment β r G`), by `trace_slabC_value`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5 ComplexConjugate
open scoped InnerProductSpace

noncomputable section

namespace MassGapBridge.Slab.HB104

open MassGapBridge.Slab

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G
local notation "transferOp" => YangMillsMassGap.R5.transferOpG G
local notation "slices" => YangMillsMassGap.R5.slicesG G

variable (μ₀ : ℝ) {β : ℝ} (hβ : 0 ≤ β)

/-- The normalized slab operator `Â_F = μ₀^{-(m+1)} A_F`. -/
def hat {m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    SliceHilbert S →L[ℂ] SliceHilbert S :=
  (((μ₀ ^ (m + 1))⁻¹ : ℝ) : ℂ) • slabOpC hβ hF hC

variable {μ₀ hβ}

theorem hat_comp {m₁ m₂ : ℕ} {F : SlabObs G S m₁ → ℂ} {F' : SlabObs G S m₂ → ℂ}
    (hF : Measurable F) (hF' : Measurable F') {C C' : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) (hC' : ∀ x, ‖F' x‖ ≤ C') :
    hat μ₀ hβ hF hC * hat μ₀ hβ hF' hC' =
      hat μ₀ hβ (measurable_prodObsC hF hF') (norm_prodObsC_le hC hC') := by
  unfold hat
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    smul_smul, slabOpC_comp hβ hF hF' hC hC']
  congr 1
  rw [← Complex.ofReal_mul, ← mul_inv, ← pow_add,
    show m₁ + 1 + (m₂ + 1) = m₁ + (m₂ + 1) + 1 by omega]

/-- The unit observable of width `m + 1`. -/
abbrev one (m : ℕ) : SlabObs G S m → ℂ := fun _ => 1

theorem measurable_one (m : ℕ) : Measurable (one (G := G) (S := S) m) := measurable_const

theorem norm_one_le (m : ℕ) : ∀ x, ‖one (G := G) (S := S) m x‖ ≤ 1 := fun _ => by simp

/-- `K^{m+1} = Â_{1}` (`slabOpC_one`). -/
theorem hat_one (m : ℕ) :
    hat μ₀ hβ (measurable_one (G := G) (S := S) m) (norm_one_le m) =
      (Kop (G := G) (S := S) μ₀ hβ) ^ (m + 1) := by
  unfold hat
  rw [slabOpC_one, Kop, smul_pow]
  congr 1
  push_cast
  rw [inv_pow]

/-- The reflected observable `F♯ = conj ∘ F ∘ Θ`. -/
abbrev refl {m : ℕ} (F : SlabObs G S m → ℂ) : SlabObs G S m → ℂ := (starRingEnd ℂ ∘ F) ∘ thetaObs

theorem measurable_refl {m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F) :
    Measurable (refl F) :=
  (Complex.continuous_conj.measurable.comp hF).comp (measurable_thetaObs m)

/-- `Â_F† = Â_{F♯}` (`slabOpC_reflect`). -/
theorem hat_adjoint {m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) :
    ContinuousLinearMap.adjoint (hat μ₀ hβ hF hC) =
      hat μ₀ hβ (measurable_refl hF) (norm_reflect_le hC) := by
  unfold hat
  rw [LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal, ← slabOpC_reflect hβ hF hC]

/-- The composite observable `(F₁ ⊠ 1_{e+1}) ⊠ F₂`: `F₁` on the first `m₁+1` time steps, nothing
on the next `e+1`, `F₂` on the last `m₂+1`. -/
abbrev word3 {m₁ m₂ : ℕ} (F₁ : SlabObs G S m₁ → ℂ) (e : ℕ) (F₂ : SlabObs G S m₂ → ℂ) :
    SlabObs G S ((m₁ + (e + 1)) + (m₂ + 1)) → ℂ :=
  prodObsC (prodObsC F₁ (one e)) F₂

theorem measurable_word3 {m₁ m₂ : ℕ} {F₁ : SlabObs G S m₁ → ℂ} {F₂ : SlabObs G S m₂ → ℂ}
    (h₁ : Measurable F₁) (e : ℕ) (h₂ : Measurable F₂) : Measurable (word3 F₁ e F₂) :=
  measurable_prodObsC (measurable_prodObsC h₁ (measurable_one e)) h₂

theorem norm_word3_le {m₁ m₂ : ℕ} {F₁ : SlabObs G S m₁ → ℂ} {F₂ : SlabObs G S m₂ → ℂ} {c₁ c₂ : ℝ}
    (h₁ : ∀ x, ‖F₁ x‖ ≤ c₁) (e : ℕ) (h₂ : ∀ x, ‖F₂ x‖ ≤ c₂) :
    ∀ x, ‖word3 F₁ e F₂ x‖ ≤ c₁ * 1 * c₂ :=
  norm_prodObsC_le (norm_prodObsC_le h₁ (norm_one_le e)) h₂

/-- **Composite word**: `Â_{F₁} K^{e+1} Â_{F₂} = Â_{(F₁ ⊠ 1_{e+1}) ⊠ F₂}`. -/
theorem hat_word3 {m₁ m₂ : ℕ} {F₁ : SlabObs G S m₁ → ℂ} {F₂ : SlabObs G S m₂ → ℂ}
    (h₁ : Measurable F₁) (h₂ : Measurable F₂) {c₁ c₂ : ℝ} (hc₁ : ∀ x, ‖F₁ x‖ ≤ c₁)
    (hc₂ : ∀ x, ‖F₂ x‖ ≤ c₂) (e : ℕ) :
    hat μ₀ hβ h₁ hc₁ * (Kop (G := G) (S := S) μ₀ hβ) ^ (e + 1) * hat μ₀ hβ h₂ hc₂ =
      hat μ₀ hβ (measurable_word3 h₁ e h₂) (norm_word3_le hc₁ e hc₂) := by
  rw [← hat_one, hat_comp, hat_comp]

/-- **Explicit trace of a normalized slab word**: if `Tr K^M = Z` (`M = r + 1 + (m + 1)`), then
`Tr(K^{r+1} Â_F) = Z · ⟨F⟩`, `⟨F⟩ = wilsonMoment β r F` (Wilson moment on the torus of time length
`r + (m + 2) = M`). Any Hilbert basis. -/
theorem trace_hat {ι : Type} (b : HilbertBasis ι ℂ (SliceHilbert S)) {r m M : ℕ}
    (hM : r + 1 + (m + 1) = M) {F : SlabObs G S m → ℂ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) {Zc : ℂ}
    (hZ : HasSum (fun i => ⟪b i, ((Kop (G := G) (S := S) μ₀ hβ) ^ M) (b i)⟫_ℂ) Zc) :
    HasSum (fun i => ⟪b i, ((Kop (G := G) (S := S) μ₀ hβ) ^ (r + 1)) (hat μ₀ hβ hF hC (b i))⟫_ℂ)
      (Zc * wilsonMoment β r F) := by
  subst hM
  obtain ⟨hτ, -⟩ := trace_slabC_value hβ (r := r) hF hC b
  set Zr := ∫ U, boltz β U
    ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) with hZr
  set τ := ∫ U, F (slabProj r (slices U)) * (boltz β U : ℂ)
    ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) with hτdef
  have hZr0 : 0 < Zr :=
    YangMillsMassGap.G5B.partition_pos (G := G) (Site := RTorus (r + (m + 2)) S) hβ
  set aR : ℝ := (μ₀⁻¹) ^ (r + 1 + (m + 1)) with haR
  have e1 : ∀ i, ⟪b i, ((Kop (G := G) (S := S) μ₀ hβ) ^ (r + 1)) (hat μ₀ hβ hF hC (b i))⟫_ℂ =
      (aR : ℂ) * ⟪b i, ((YangMillsMassGap.R5.transferOpG G (S := S) hβ) ^ (r + 1))
        (slabOpC hβ hF hC (b i))⟫_ℂ := fun i => by
    rw [hat, Kop, smul_pow, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      map_smul, inner_smul_right, inner_smul_right, haR]
    push_cast
    ring
  have e2 : ∀ i, ⟪b i, ((Kop (G := G) (S := S) μ₀ hβ) ^ (r + 1 + (m + 1))) (b i)⟫_ℂ =
      (aR : ℂ) * ⟪b i, ((YangMillsMassGap.R5.transferOpG G (S := S) hβ) ^ (r + 1))
        (((YangMillsMassGap.R5.transferOpG G (S := S) hβ) ^ (m + 1)) (b i))⟫_ℂ := fun i => by
    rw [Kop, smul_pow, ContinuousLinearMap.smul_apply, inner_smul_right,
      pow_add (YangMillsMassGap.R5.transferOpG G (S := S) hβ), haR]
    push_cast
    rfl
  have hZ2 : HasSum (fun i => ⟪b i, ((Kop (G := G) (S := S) μ₀ hβ) ^ (r + 1 + (m + 1))) (b i)⟫_ℂ)
      ((aR : ℂ) * (Zr : ℂ)) := by
    simp_rw [e2]
    exact (hasSum_trace_pow_torus hβ m r b).mul_left _
  have hZeq : Zc = (aR : ℂ) * (Zr : ℂ) := hZ.unique hZ2
  have hval : Zc * wilsonMoment β r F = (aR : ℂ) * τ := by
    rw [hZeq]
    change (aR : ℂ) * (Zr : ℂ) * (τ / (Zr : ℂ)) = _
    have : (Zr : ℂ) ≠ 0 := by exact_mod_cast hZr0.ne'
    field_simp
  rw [hval]
  simp_rw [e1]
  exact hτ.mul_left _

/-- `‖⟨F⟩‖ ≤ C` (`IsMoment.norm_le`). -/
theorem norm_wilsonMoment_le (hβ : 0 ≤ β) {r m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) : ‖wilsonMoment (G := G) (S := S) β r F‖ ≤ C :=
  IsMoment.norm_le (G := G) (S := S) hβ ⟨r, m, rfl, F, hF, hC, rfl⟩

/-- **`HB100.public_moment_identification`** (form version). If `Y† K^v Y = Â_F` and `Tr K^M = Z`
(`M = r + 1 + (m + 1)`), the HB-100 moment `Σᵢ λᵢ^{r+1} ⟨Ybᵢ, K^v Ybᵢ⟩` (two-slab `S` for
`Y = A†, B`; four-slab `h` for `Y = C_A, C_B`) is `Z · Re⟨F⟩`, with `⟨F⟩` the explicit public
Wilson moment of the composite observable on the torus of time length `M`. -/
theorem _root_.HB100.public_moment_identification {ι : Type}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) {lam : ι → ℝ}
    (hKs : ∀ x y, inner ℂ (Kop (G := G) (S := S) μ₀ hβ x) y =
      inner ℂ x (Kop (G := G) (S := S) μ₀ hβ y))
    (hK : ∀ i, Kop (G := G) (S := S) μ₀ hβ (b i) = (lam i : ℂ) • b i)
    (Y : SliceHilbert S →L[ℂ] SliceHilbert S) {r v m M : ℕ} (hM : r + 1 + (m + 1) = M)
    {F : SlabObs G S m → ℂ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C)
    (hX : ContinuousLinearMap.adjoint Y * (Kop (G := G) (S := S) μ₀ hβ) ^ v * Y = hat μ₀ hβ hF hC)
    {Zc : ℝ} (hZ : HasSum (fun i => ⟪b i, ((Kop (G := G) (S := S) μ₀ hβ) ^ M) (b i)⟫_ℂ) (Zc : ℂ)) :
    HasSum (fun i => lam i ^ (r + 1) *
        RCLike.re ⟪Y (b i), ((Kop (G := G) (S := S) μ₀ hβ) ^ v) (Y (b i))⟫_ℂ)
      (Zc * (wilsonMoment β r F).re) := by
  have h := Complex.hasSum_re (trace_hat b hM hF hC hZ)
  have hpt : ∀ i, (⟪b i, ((Kop (G := G) (S := S) μ₀ hβ) ^ (r + 1)) (hat μ₀ hβ hF hC (b i))⟫_ℂ).re =
      lam i ^ (r + 1) * RCLike.re ⟪Y (b i), ((Kop (G := G) (S := S) μ₀ hβ) ^ v) (Y (b i))⟫_ℂ := by
    intro i
    rw [HB100.inner_basis_pow b _ lam hKs hK, ← hX, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.adjoint_inner_right,
      Complex.re_ofReal_mul]
    rfl
  simp_rw [hpt] at h
  convert h using 1
  rw [Complex.re_ofReal_mul]

end MassGapBridge.Slab.HB104
