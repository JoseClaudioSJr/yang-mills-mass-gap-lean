import MassGapBridge.ReplicaTrace
import MassGapBridge.InsertionCompose

/-!
# MassGapBridge.ReplicaWilson — Phase 2.3c, item 6 (concrete): `H ≤ 16 C⁴` per lattice

Concrete side of item 6, on the rectangular torus with spatial slice `S`, `T = transferOpG`,
`μ₀ ≥ 0` (in the application `μ₀ = ‖T‖`), `K = μ₀⁻¹ T`, `A = Â_F = μ₀^{−(m+1)} A_F` for a bounded
measurable complex slab observable `F` (`‖F‖ ≤ C`).

1. **Trace bound from the Wilson integral** (`trace_slabC_bound`): for any Hilbert basis,
   `Σᵢ ⟪bᵢ, T^{r+1} A_F bᵢ⟫ = ∫ F(slab) e^{−βS}` (2.3b) has modulus `≤ C · ∫ e^{−βS}`, and
   `Σᵢ ⟪bᵢ, T^{r+1} T^{m+1} bᵢ⟫ = ∫ e^{−βS}` on the same torus `r + m + 2`.
2. **Normalized slab words** (`NWord X t c`): `X = μ₀^{−t} A_H` for a slab observable `H` of width
   `t − 1` with `‖H‖ ≤ c`. Closed under composition (`NWord.comp`, via `slabOpC_comp`: no gap
   needed), adjoint (`NWord.adjoint`, via `slabOpC_reflect`), powers `K^t`, `t ≥ 1`
   (`nword_pow`, via `slabOpC_one`). `Â_F` is `NWord (m+1) C`.
3. **Word traces** (`trace_word_bound`): if `K bᵢ = λᵢ bᵢ` (`Spec`), `w ≥ 1`, `NWord Z t c`,
   `w + t ≥ 2`: `|Σᵢ ⟪bᵢ, K^w Z bᵢ⟫| ≤ c · Z_{w+t}` — a normalized physical moment is bounded by
   the sup of its observable.
4. **`H ≤ 16 C⁴`** (`Hq_le_wilson`): every one of the 16 single-replica traces of `Zsq_Hq_trace`
   is a word of length `M` (`time_length`) with constant `C^{k}`, `k` the number of insertions it
   carries, and the two replicas carry `4` in total.
5. **Identification** (`Hq_eq_moments`, `Hq_eq_moments_wilson`): `H = Σ_{α,γ} σ_ασ_γ ⟨H^L_{αγ}⟩_M
   ⟨H^R_{αγ}⟩_M`, each factor a normalized Wilson moment (`wilsonMoment`, `IsMoment`) on the torus
   of time length `M`, of an observable bounded by the constant of its word.

`C` is the bound of `F` **on the given lattice**. Nothing is claimed uniform in `N`, `p` or the
continuum; no smallness is claimed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5 ComplexConjugate
open scoped InnerProductSpace

noncomputable section

namespace MassGapBridge.Slab

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G
local notation "transferOp" => YangMillsMassGap.R5.transferOpG G
local notation "slices" => YangMillsMassGap.R5.slicesG G

/-! ## 1. The unit slab, complex -/

theorem slabOp_zero {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    slabOp hβ (measurable_const : Measurable fun _ : SlabObs G S m => (0 : ℝ)) (C := 0)
      (fun _ => by simp) = 0 := by
  have h := slabOp_eq_sub hβ (H := fun _ : SlabObs G S m => (0 : ℝ))
    (F₁ := fun _ => (1 : ℝ)) (F₂ := fun _ => (1 : ℝ)) measurable_const measurable_const
    measurable_const (C₀ := 0) (C₁ := 1) (C₂ := 1) (fun _ => by simp) (fun _ => by simp)
    (fun _ => by simp) (fun _ => by ring)
  rw [h, sub_self]

/-- **`A_1 = T^{m+1}`** for the complex slab operator. -/
theorem slabOpC_one {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    slabOpC hβ (measurable_const : Measurable fun _ : SlabObs G S m => (1 : ℂ)) (C := 1)
      (fun _ => by simp) = (YangMillsMassGap.R5.transferOpG G (S := S) hβ) ^ (m + 1) := by
  unfold slabOpC
  have h1 : slabOp hβ (Complex.measurable_re.comp
      (measurable_const : Measurable fun _ : SlabObs G S m => (1 : ℂ)))
      (abs_re_le_of (C := 1) (fun _ => by simp)) =
      slabOp hβ (measurable_const : Measurable fun _ : SlabObs G S m => (1 : ℝ)) (C := 1)
        (fun _ => by simp) := kOp_congr rfl _ _ _ _
  have h2 : slabOp hβ (Complex.measurable_im.comp
      (measurable_const : Measurable fun _ : SlabObs G S m => (1 : ℂ)))
      (abs_im_le_of (C := 1) (fun _ => by simp)) =
      slabOp hβ (measurable_const : Measurable fun _ : SlabObs G S m => (0 : ℝ)) (C := 0)
        (fun _ => by simp) := kOp_congr rfl _ _ _ _
  rw [h1, h2, slabOp_one, slabOp_zero, smul_zero, add_zero]

/-! ## 2. Trace bound from the Wilson integral -/

/-- The slab variables at times `r … r+m+1` of a torus configuration. -/
def slabProj {m : ℕ} (r : ℕ)
    (z : (Fin (r + (m + 2)) → SConfigG G S) × (Fin (r + (m + 2)) → TConfigG G S)) :
    SlabObs G S m :=
  (fun j => z.1 (Fin.natAdd r j), fun j => z.2 (Fin.natAdd r j.castSucc))

theorem measurable_slabProj {m : ℕ} (r : ℕ) : Measurable (slabProj (G := G) (S := S) (m := m) r) :=
  (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp measurable_snd)

/-- **Trace of a slab operator = the complex Wilson integral `∫ F(slab) e^{−βS}`, and its modulus
is `≤ C ∫ e^{−βS}`.** -/
theorem trace_slabC_value {β : ℝ} (hβ : 0 ≤ β) {m r : ℕ} {F : SlabObs G S m → ℂ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => ⟪b i, ((transferOp hβ) ^ (r + 1)) (slabOpC hβ hF hC (b i))⟫_ℂ)
        (∫ U, F (slabProj r (slices U)) * (boltz β U : ℂ)
          ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S))) ∧
      ‖∫ U, F (slabProj r (slices U)) * (boltz β U : ℂ)
          ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S))‖ ≤
        C * ∫ U, boltz β U
          ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) := by
  set μ := YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S) with hμ
  set φ : GaugeConfig G (RTorus (r + (m + 2)) S) → ℂ := fun U => F (slabProj r (slices U)) with hφ
  have hφm : Measurable φ := hF.comp ((measurable_slabProj r).comp measurable_slices)
  have hbm : Measurable fun U : GaugeConfig G (RTorus (r + (m + 2)) S) => boltz β U :=
    (continuous_boltz β).measurable
  set ψ : GaugeConfig G (RTorus (r + (m + 2)) S) → ℂ := fun U => φ U * (boltz β U : ℂ) with hψ
  have hb0 : ∀ U : GaugeConfig G (RTorus (r + (m + 2)) S), 0 ≤ boltz β U := fun U => by
    unfold boltz; exact (Real.exp_pos _).le
  have hψb : ∀ U, ‖ψ U‖ ≤ C * boltz β U := fun U => by
    rw [hψ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb0 U)]
    exact mul_le_mul_of_nonneg_right (hC _) (hb0 U)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (Classical.arbitrary _))
  have hψi : Integrable ψ μ := by
    refine Integrable.of_bound (hφm.mul (Complex.measurable_ofReal.comp hbm)).aestronglyMeasurable
      C (Filter.Eventually.of_forall fun U => (hψb U).trans ?_)
    calc C * boltz β U ≤ C * 1 := mul_le_mul_of_nonneg_left (boltz_le_one hβ U) hC0
      _ = C := mul_one C
  refine ⟨?_, ?_⟩
  · have h := hasSum_trace_torus_slabC hβ (r := r) hF hC b
    have hre : (∫ U, placeG G r (Complex.re ∘ F) (slices U) * boltz β U ∂μ) =
        (∫ U, ψ U ∂μ).re := by
      have hi := integral_re hψi
      simp only [RCLike.re_to_complex] at hi
      rw [← hi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      simp only [hψ, hφ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rfl
    have him : (∫ U, placeG G r (Complex.im ∘ F) (slices U) * boltz β U ∂μ) =
        (∫ U, ψ U ∂μ).im := by
      have hi := integral_im hψi
      simp only [RCLike.im_to_complex] at hi
      rw [← hi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      simp only [hψ, hφ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      rfl
    rw [hre, him, mul_comm Complex.I, Complex.re_add_im] at h
    exact h
  · calc ‖∫ U, ψ U ∂μ‖ ≤ ∫ U, C * boltz β U ∂μ :=
          norm_integral_le_of_norm_le ((integrable_boltz hβ).const_mul C)
            (Filter.Eventually.of_forall hψb)
      _ = C * ∫ U, boltz β U ∂μ := integral_const_mul C _

theorem trace_slabC_bound {β : ℝ} (hβ : 0 ≤ β) {m r : ℕ} {F : SlabObs G S m → ℂ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    ∃ τ : ℂ, HasSum (fun i => ⟪b i, ((transferOp hβ) ^ (r + 1)) (slabOpC hβ hF hC (b i))⟫_ℂ) τ ∧
      ‖τ‖ ≤ C * ∫ U, boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) :=
  ⟨_, trace_slabC_value hβ hF hC b⟩

/-- **`Σᵢ ⟪bᵢ, T^{r+1} T^{m+1} bᵢ⟫ = ∫ e^{−βS}`** on the torus `r + m + 2`. -/
theorem hasSum_trace_pow_torus {β : ℝ} (hβ : 0 ≤ β) (m r : ℕ) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => ⟪b i, ((transferOp hβ) ^ (r + 1)) (((transferOp hβ) ^ (m + 1)) (b i))⟫_ℂ)
      (((∫ U, boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) : ℝ) : ℂ)) := by
  have h := hasSum_trace_torus_slab hβ (r := r)
    (measurable_const : Measurable fun _ : SlabObs G S m => (1 : ℝ)) (C := 1) (fun _ => by simp) b
  rw [slabOp_one] at h
  simpa only [placeG, one_mul] using h

/-! ## 3. Normalized slab words -/

variable (μ₀ : ℝ) {β : ℝ} (hβ : 0 ≤ β)

/-- `K = μ₀⁻¹ T`. -/
def Kop : SliceHilbert S →L[ℂ] SliceHilbert S :=
  (((μ₀⁻¹ : ℝ) : ℂ)) • YangMillsMassGap.R5.transferOpG G (S := S) hβ

/-- **Normalized slab word**: `X = μ₀^{-t} A_H` with `H` a slab observable of width `t − 1`,
`‖H‖ ≤ c`. -/
def NWord (X : SliceHilbert S →L[ℂ] SliceHilbert S) (t : ℕ) (c : ℝ) : Prop :=
  ∃ (m : ℕ) (_ : m + 1 = t) (F : SlabObs G S m → ℂ) (hF : Measurable F) (hC : ∀ x, ‖F x‖ ≤ c),
    X = (((μ₀ ^ t)⁻¹ : ℝ) : ℂ) • slabOpC hβ hF hC

variable {μ₀ hβ}

theorem NWord.congr {X : SliceHilbert S →L[ℂ] SliceHilbert S} {t t' : ℕ} {c c' : ℝ}
    (hX : NWord μ₀ hβ X t c) (ht : t = t') (hc : c = c') : NWord μ₀ hβ X t' c' := by
  subst ht hc
  exact hX

/-- `Â_F = μ₀^{-(m+1)} A_F` is a normalized slab word. -/
theorem nword_hat {m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) :
    NWord μ₀ hβ ((((μ₀ ^ (m + 1))⁻¹ : ℝ) : ℂ) • slabOpC hβ hF hC) (m + 1) C :=
  ⟨m, rfl, F, hF, hC, rfl⟩

/-- Composition of adjacent slab words (no temporal gap; `slabOpC_comp`). -/
theorem NWord.comp {X Y : SliceHilbert S →L[ℂ] SliceHilbert S} {t t' : ℕ} {c c' : ℝ}
    (hX : NWord μ₀ hβ X t c) (hY : NWord μ₀ hβ Y t' c') :
    NWord μ₀ hβ (X.comp Y) (t + t') (c * c') := by
  obtain ⟨m, hm, F, hF, hC, rfl⟩ := hX
  obtain ⟨m', hm', F', hF', hC', rfl⟩ := hY
  subst hm hm'
  refine ⟨m + (m' + 1), by omega, prodObsC F F', measurable_prodObsC hF hF',
    norm_prodObsC_le hC hC', ?_⟩
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
    slabOpC_comp hβ hF hF' hC hC']
  congr 1
  rw [← Complex.ofReal_mul, ← mul_inv, ← pow_add]

/-- Adjoint of a slab word (`slabOpC_reflect`). -/
theorem NWord.adjoint {X : SliceHilbert S →L[ℂ] SliceHilbert S} {t : ℕ} {c : ℝ}
    (hX : NWord μ₀ hβ X t c) : NWord μ₀ hβ (ContinuousLinearMap.adjoint X) t c := by
  obtain ⟨m, hm, F, hF, hC, rfl⟩ := hX
  refine ⟨m, hm, (starRingEnd ℂ ∘ F) ∘ thetaObs,
    (Complex.continuous_conj.measurable.comp hF).comp (measurable_thetaObs m), norm_reflect_le hC, ?_⟩
  rw [LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal, slabOpC_reflect hβ hF hC]

/-- `K^t` (`t ≥ 1`) is a normalized slab word (`slabOpC_one`). -/
theorem nword_pow {t : ℕ} (ht : 1 ≤ t) : NWord μ₀ hβ ((Kop (G := G) (S := S) μ₀ hβ) ^ t) t 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  refine ⟨m, rfl, fun _ => 1, measurable_const, fun _ => by simp, ?_⟩
  rw [slabOpC_one, Kop, smul_pow]
  congr 1
  push_cast
  rw [inv_pow]

theorem NWord.pow_comp {X : SliceHilbert S →L[ℂ] SliceHilbert S} {t : ℕ} {c : ℝ}
    (hX : NWord μ₀ hβ X t c) (j : ℕ) :
    NWord μ₀ hβ (((Kop (G := G) (S := S) μ₀ hβ) ^ j).comp X) (j + t) c := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, zero_add]
    exact (show (1 : SliceHilbert S →L[ℂ] SliceHilbert S).comp X = X from
      ContinuousLinearMap.id_comp X) ▸ hX
  · exact ((nword_pow hj).comp hX).congr rfl (one_mul c)

theorem NWord.comp_pow {X : SliceHilbert S →L[ℂ] SliceHilbert S} {t : ℕ} {c : ℝ}
    (hX : NWord μ₀ hβ X t c) (j : ℕ) :
    NWord μ₀ hβ (X.comp ((Kop (G := G) (S := S) μ₀ hβ) ^ j)) (t + j) c := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, add_zero]
    exact (show X.comp (1 : SliceHilbert S →L[ℂ] SliceHilbert S) = X from
      ContinuousLinearMap.comp_id X) ▸ hX
  · exact (hX.comp (nword_pow hj)).congr rfl (mul_one c)

/-! ## 4. Traces of words: normalized moments are bounded by the sup of the observable -/

/-- **`|Σᵢ ⟪bᵢ, K^w Z bᵢ⟫| ≤ c · Z_{w+t}`** for a slab word `Z` of length `t` and constant `c`,
`w ≥ 1`: the trace is `μ₀^{-(w+t)} ∫ H e^{−βS}` on the torus of time length `w + t`, and
`Z_{w+t} = μ₀^{-(w+t)} ∫ e^{−βS}`. -/
theorem trace_word_bound (hμ : 0 ≤ μ₀) {ι : Type} (b : HilbertBasis ι ℂ (SliceHilbert S))
    {lam : ι → ℝ} (hl : Replica.Spec lam)
    (hK : ∀ i, Kop (G := G) (S := S) μ₀ hβ (b i) = (lam i : ℂ) • b i) {w t : ℕ} (hw : 1 ≤ w)
    (hwt : 2 ≤ w + t) {Z : SliceHilbert S →L[ℂ] SliceHilbert S} {c : ℝ}
    (hZ : NWord μ₀ hβ Z t c) :
    ∃ τ : ℂ, HasSum (fun i => ⟪b i, (((Kop (G := G) (S := S) μ₀ hβ) ^ w).comp Z) (b i)⟫_ℂ) τ ∧
      ‖τ‖ ≤ c * Replica.Zs lam (w + t) := by
  obtain ⟨m, rfl, F, hF, hC, rfl⟩ := hZ
  obtain ⟨r, rfl⟩ : ∃ r, w = r + 1 := ⟨w - 1, by omega⟩
  obtain ⟨τ, hτ, hτb⟩ := trace_slabC_bound hβ (r := r) hF hC b
  set Zr := ∫ U, boltz β U
    ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) with hZr
  set aR : ℝ := (μ₀⁻¹) ^ (r + 1 + (m + 1)) with haR
  have haR0 : 0 ≤ aR := pow_nonneg (inv_nonneg.2 hμ) _
  have e1 : ∀ i, ⟪b i, (((Kop (G := G) (S := S) μ₀ hβ) ^ (r + 1)).comp
      ((((μ₀ ^ (m + 1))⁻¹ : ℝ) : ℂ) • slabOpC hβ hF hC)) (b i)⟫_ℂ =
      (aR : ℂ) * ⟪b i, ((YangMillsMassGap.R5.transferOpG G (S := S) hβ) ^ (r + 1))
        (slabOpC hβ hF hC (b i))⟫_ℂ := fun i => by
    rw [Kop, smul_pow, ContinuousLinearMap.comp_apply, smul_apply,
      smul_apply, map_smul, inner_smul_right, inner_smul_right, haR]
    push_cast
    ring
  have e2 : ∀ i, ⟪b i, ((Kop (G := G) (S := S) μ₀ hβ) ^ (r + 1 + (m + 1))) (b i)⟫_ℂ =
      (aR : ℂ) * ⟪b i, ((YangMillsMassGap.R5.transferOpG G (S := S) hβ) ^ (r + 1))
        (((YangMillsMassGap.R5.transferOpG G (S := S) hβ) ^ (m + 1)) (b i))⟫_ℂ := fun i => by
    rw [Kop, smul_pow, smul_apply, inner_smul_right,
      pow_add (YangMillsMassGap.R5.transferOpG G (S := S) hβ), haR]
    push_cast
    rfl
  have hZs := Replica.hasSum_trace_pow b hl hK hwt
  have hZ2 : HasSum (fun i => ⟪b i, ((Kop (G := G) (S := S) μ₀ hβ) ^ (r + 1 + (m + 1))) (b i)⟫_ℂ)
      ((aR : ℂ) * (Zr : ℂ)) := by
    simp_rw [e2]
    exact (hasSum_trace_pow_torus hβ m r b).mul_left _
  have hZeq : Replica.Zs lam (r + 1 + (m + 1)) = aR * Zr := by
    have := hZs.unique hZ2
    exact_mod_cast this
  refine ⟨(aR : ℂ) * τ, ?_, ?_⟩
  · simp_rw [e1]
    exact hτ.mul_left _
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg haR0, hZeq]
    calc aR * ‖τ‖ ≤ aR * (c * Zr) := mul_le_mul_of_nonneg_left hτb haR0
      _ = c * (aR * Zr) := by ring

/-! ## 5. The 16 single-replica traces and `H ≤ 16 C⁴` -/

/-- Constants of the left words `(A†K^uA, A†K^{s+u}, K^{s+u}A, K^{2s+u})`. -/
def cL (C : ℝ) : Fin 4 → ℝ := ![C * C, C, C, 1]

/-- Constants of the right words `(K^{2s+u}, K^{s+u}A, A†K^{s+u}, A†K^uA)`. -/
def cR (C : ℝ) : Fin 4 → ℝ := ![1, C, C, C * C]

theorem cL_mul_cR (C : ℝ) (α : Fin 4) : cL C α * cR C α = C * C := by
  fin_cases α <;> simp [cL, cR]

theorem cL_nonneg {C : ℝ} (hC : 0 ≤ C) (α : Fin 4) : 0 ≤ cL C α := by
  fin_cases α <;> simp [cL, hC, mul_nonneg hC hC]

theorem cR_nonneg {C : ℝ} (hC : 0 ≤ C) (α : Fin 4) : 0 ≤ cR C α := by
  fin_cases α <;> simp [cR, hC, mul_nonneg hC hC]

theorem nword_opL {m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) (u : ℕ) (α : Fin 4) :
    NWord μ₀ hβ (Replica.opL ((((μ₀ ^ (m + 1))⁻¹ : ℝ) : ℂ) • slabOpC hβ hF hC)
      (Kop (G := G) (S := S) μ₀ hβ) (m + 1) u α) (2 * (m + 1) + u) (cL C α) := by
  have hA := nword_hat (μ₀ := μ₀) (hβ := hβ) hF hC
  fin_cases α
  · exact (hA.adjoint.comp (hA.pow_comp u)).congr (by omega) rfl
  · exact (hA.adjoint.comp (nword_pow (by omega))).congr (by omega) (mul_one C)
  · exact ((nword_pow (by omega)).comp hA).congr (by omega) (one_mul C)
  · exact nword_pow (by omega)

theorem nword_opR {m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) (u : ℕ) (α : Fin 4) :
    NWord μ₀ hβ (Replica.opR ((((μ₀ ^ (m + 1))⁻¹ : ℝ) : ℂ) • slabOpC hβ hF hC)
      (Kop (G := G) (S := S) μ₀ hβ) (m + 1) u α) (2 * (m + 1) + u) (cR C α) := by
  have hA := nword_hat (μ₀ := μ₀) (hβ := hβ) hF hC
  fin_cases α
  · exact nword_pow (by omega)
  · exact ((nword_pow (by omega)).comp hA).congr (by omega) (one_mul C)
  · exact (hA.adjoint.comp (nword_pow (by omega))).congr (by omega) (mul_one C)
  · exact (hA.adjoint.comp (hA.pow_comp u)).congr (by omega) rfl

theorem norm_sg (α : Fin 4) : ‖((Replica.sg α : ℝ) : ℂ)‖ = 1 := by
  fin_cases α <;> simp [Replica.sg]

/-- One single-replica trace of `Zsq_Hq_trace` has modulus `≤ c_α c_γ Z_M`. -/
theorem norm_dtr_word_le (hμ : 0 ≤ μ₀) {ι : Type} (b : HilbertBasis ι ℂ (SliceHilbert S))
    {lam : ι → ℝ} (hl : Replica.Spec lam)
    (hK : ∀ i, Kop (G := G) (S := S) μ₀ hβ (b i) = (lam i : ℂ) • b i) {X Y : SliceHilbert S →L[ℂ] SliceHilbert S}
    {t : ℕ} {cX cY : ℝ} (hX : NWord μ₀ hβ X t cX) (hY : NWord μ₀ hβ Y t cY) {w w' M : ℕ}
    (hw : 1 ≤ w) (hM : w + w' + 2 * t = M) (hM2 : 2 ≤ M) :
    ‖Replica.dtr b (((Kop (G := G) (S := S) μ₀ hβ) ^ w).comp (X.comp (((Kop (G := G) (S := S) μ₀ hβ) ^ w').comp
      (ContinuousLinearMap.adjoint Y))))‖ ≤ cX * cY * Replica.Zs lam M := by
  have hZ := hX.comp (hY.adjoint.pow_comp w')
  obtain ⟨τ, hτ, hτb⟩ := trace_word_bound hμ b hl hK hw (by omega) hZ
  rw [Replica.dtr, hτ.tsum_eq]
  have he : w + (t + (w' + t)) = M := by omega
  rwa [he] at hτb

/-- **`H ≤ 16 C⁴`** for `A = Â_F`, `‖F‖ ≤ C`, on the given lattice. -/
theorem Hq_le_sixteen (hμ : 0 ≤ μ₀) {ι : Type} (b : HilbertBasis ι ℂ (SliceHilbert S))
    {lam : ι → ℝ} (hl : Replica.Spec lam) (hs : (Kop (G := G) (S := S) μ₀ hβ).IsSymmetric)
    (hK : ∀ i, Kop (G := G) (S := S) μ₀ hβ (b i) = (lam i : ℂ) • b i) {m : ℕ} {F : SlabObs G S m → ℂ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) (u v : ℕ) {w w' : ℕ} (hw : 2 ≤ w)
    (hM : 2 * (m + 1) + u + v + w + w' = 2 * v) (hZ : 0 < Replica.Zs lam (2 * (m + 1) + u + v)) :
    Replica.Hq b ((((μ₀ ^ (m + 1))⁻¹ : ℝ) : ℂ) • slabOpC hβ hF hC) lam (m + 1) u v w w' ≤
      16 * C ^ 4 := by
  set A := (((μ₀ ^ (m + 1))⁻¹ : ℝ) : ℂ) • slabOpC hβ hF hC with hAdef
  set Z := Replica.Zs lam (2 * (m + 1) + u + v) with hZdef
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (Classical.arbitrary _))
  have hH0 := Replica.Hq_nonneg b A hl (m + 1) u v w w'
  have hid := Replica.Zsq_Hq_trace b A hl hs hK (m + 1) u v hw w' hZ.ne'
  have hlen : w + w' + 2 * (2 * (m + 1) + u) = 2 * (m + 1) + u + v := by omega
  have hM2 : 2 ≤ 2 * (m + 1) + u + v := by omega
  have hterm : ∀ α γ : Fin 4, ‖((Replica.sg α : ℝ) : ℂ) * ((Replica.sg γ : ℝ) : ℂ) *
      (Replica.dtr b (((Kop (G := G) (S := S) μ₀ hβ) ^ w).comp ((Replica.opL A (Kop (G := G) (S := S) μ₀ hβ) (m + 1) u α).comp
          (((Kop (G := G) (S := S) μ₀ hβ) ^ w').comp
            (ContinuousLinearMap.adjoint (Replica.opL A (Kop (G := G) (S := S) μ₀ hβ) (m + 1) u γ))))) *
        Replica.dtr b (((Kop (G := G) (S := S) μ₀ hβ) ^ w).comp ((Replica.opR A (Kop (G := G) (S := S) μ₀ hβ) (m + 1) u α).comp
          (((Kop (G := G) (S := S) μ₀ hβ) ^ w').comp
            (ContinuousLinearMap.adjoint (Replica.opR A (Kop (G := G) (S := S) μ₀ hβ) (m + 1) u γ))))))‖ ≤
      C ^ 4 * Z ^ 2 := fun α γ => by
    rw [norm_mul, norm_mul, norm_mul, norm_sg, norm_sg, one_mul, one_mul]
    have hL := norm_dtr_word_le hμ b hl hK (nword_opL hF hC u α) (nword_opL hF hC u γ)
      (by omega : 1 ≤ w) hlen hM2
    have hR := norm_dtr_word_le hμ b hl hK (nword_opR hF hC u α) (nword_opR hF hC u γ)
      (by omega : 1 ≤ w) hlen hM2
    have hLα := cL_nonneg hC0 α
    have hLγ := cL_nonneg hC0 γ
    have hRα := cR_nonneg hC0 α
    have hRγ := cR_nonneg hC0 γ
    calc _ ≤ (cL C α * cL C γ * Z) * (cR C α * cR C γ * Z) :=
          mul_le_mul hL hR (norm_nonneg _) (by positivity)
      _ = (cL C α * cR C α) * (cL C γ * cR C γ) * Z ^ 2 := by ring
      _ = C ^ 4 * Z ^ 2 := by rw [cL_mul_cR, cL_mul_cR]; ring
  have hle : Z ^ 2 * Replica.Hq b A lam (m + 1) u v w w' ≤ 16 * (C ^ 4 * Z ^ 2) := by
    have h1 : Z ^ 2 * Replica.Hq b A lam (m + 1) u v w w' =
        ‖((Z ^ 2 * Replica.Hq b A lam (m + 1) u v w w' : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hH0)]
    rw [h1, hid]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ α : Fin 4, ‖∑ γ : Fin 4, _‖ ≤ ∑ _α : Fin 4, ∑ _γ : Fin 4, C ^ 4 * Z ^ 2 :=
          Finset.sum_le_sum fun α _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun γ _ => hterm α γ)
      _ = 16 * (C ^ 4 * Z ^ 2) := by simp; ring
  have hZ2 : 0 < Z ^ 2 := by positivity
  nlinarith

/-! ## 6. Identification: `H` is a signed sum of 16 products of normalized Wilson moments -/

/-- The **normalized Wilson moment** `⟨F⟩ = ∫ F(slab) e^{−βS} / ∫ e^{−βS}` of a slab observable
placed at times `r … r+m+1` of the torus of time length `r + m + 2` (slice `S`). -/
def wilsonMoment (β : ℝ) {m : ℕ} (r : ℕ) (F : SlabObs G S m → ℂ) : ℂ :=
  (∫ U, F (slabProj r (slices U)) * (boltz β U : ℂ)
      ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S))) /
    ((∫ U, boltz β U ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) : ℝ) : ℂ)

variable (G S) in
/-- `z` is a normalized Wilson moment on the torus of time length `M` of a bounded measurable slab
observable with `‖F‖ ≤ c`. -/
def IsMoment (β : ℝ) (M : ℕ) (c : ℝ) (z : ℂ) : Prop :=
  ∃ (r m : ℕ) (_ : r + (m + 2) = M) (F : SlabObs G S m → ℂ) (_ : Measurable F)
    (_ : ∀ x, ‖F x‖ ≤ c), z = wilsonMoment β r F

theorem IsMoment.norm_le {β : ℝ} (hβ' : 0 ≤ β) {M : ℕ} {c : ℝ} {z : ℂ}
    (hz : IsMoment G S β M c z) : ‖z‖ ≤ c := by
  obtain ⟨r, m, -, F, hF, hc, rfl⟩ := hz
  have hZ : 0 < ∫ U, boltz β U
      ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) :=
    YangMillsMassGap.G5B.partition_pos (G := G) (Site := RTorus (r + (m + 2)) S) hβ'
  obtain ⟨w, bb, -⟩ := exists_hilbertBasis ℂ (SliceHilbert S)
  have h := (trace_slabC_value hβ' (r := r) hF hc bb).2
  rw [wilsonMoment, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_le_iff₀ hZ]
  exact h

/-- **The trace of a word is `Z_{w+t}` times a normalized Wilson moment** of an observable bounded
by the constant of the word. -/
theorem trace_word_moment {ι : Type} (b : HilbertBasis ι ℂ (SliceHilbert S))
    {lam : ι → ℝ} (hl : Replica.Spec lam)
    (hK : ∀ i, Kop (G := G) (S := S) μ₀ hβ (b i) = (lam i : ℂ) • b i) {w t : ℕ} (hw : 1 ≤ w)
    (hwt : 2 ≤ w + t) (hZpos : 0 < Replica.Zs lam (w + t))
    {Z : SliceHilbert S →L[ℂ] SliceHilbert S} {c : ℝ} (hZ : NWord μ₀ hβ Z t c) :
    ∃ z : ℂ, IsMoment G S β (w + t) c z ∧
      HasSum (fun i => ⟪b i, (((Kop (G := G) (S := S) μ₀ hβ) ^ w).comp Z) (b i)⟫_ℂ)
        ((Replica.Zs lam (w + t) : ℂ) * z) := by
  obtain ⟨m, rfl, F, hF, hC, rfl⟩ := hZ
  obtain ⟨r, rfl⟩ : ∃ r, w = r + 1 := ⟨w - 1, by omega⟩
  obtain ⟨hτ, -⟩ := trace_slabC_value hβ (r := r) hF hC b
  set Zr := ∫ U, boltz β U
    ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) with hZr
  set τ := ∫ U, F (slabProj r (slices U)) * (boltz β U : ℂ)
    ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) with hτdef
  have hZr0 : 0 < Zr := YangMillsMassGap.G5B.partition_pos (G := G) (Site := RTorus (r + (m + 2)) S) hβ
  set aR : ℝ := (μ₀⁻¹) ^ (r + 1 + (m + 1)) with haR
  have e1 : ∀ i, ⟪b i, (((Kop (G := G) (S := S) μ₀ hβ) ^ (r + 1)).comp
      ((((μ₀ ^ (m + 1))⁻¹ : ℝ) : ℂ) • slabOpC hβ hF hC)) (b i)⟫_ℂ =
      (aR : ℂ) * ⟪b i, ((YangMillsMassGap.R5.transferOpG G (S := S) hβ) ^ (r + 1))
        (slabOpC hβ hF hC (b i))⟫_ℂ := fun i => by
    rw [Kop, smul_pow, ContinuousLinearMap.comp_apply, smul_apply,
      smul_apply, map_smul, inner_smul_right, inner_smul_right, haR]
    push_cast
    ring
  have e2 : ∀ i, ⟪b i, ((Kop (G := G) (S := S) μ₀ hβ) ^ (r + 1 + (m + 1))) (b i)⟫_ℂ =
      (aR : ℂ) * ⟪b i, ((YangMillsMassGap.R5.transferOpG G (S := S) hβ) ^ (r + 1))
        (((YangMillsMassGap.R5.transferOpG G (S := S) hβ) ^ (m + 1)) (b i))⟫_ℂ := fun i => by
    rw [Kop, smul_pow, smul_apply, inner_smul_right,
      pow_add (YangMillsMassGap.R5.transferOpG G (S := S) hβ), haR]
    push_cast
    rfl
  have hZs := Replica.hasSum_trace_pow b hl hK hwt
  have hZ2 : HasSum (fun i => ⟪b i, ((Kop (G := G) (S := S) μ₀ hβ) ^ (r + 1 + (m + 1))) (b i)⟫_ℂ)
      ((aR : ℂ) * (Zr : ℂ)) := by
    simp_rw [e2]
    exact (hasSum_trace_pow_torus hβ m r b).mul_left _
  have hZeq : Replica.Zs lam (r + 1 + (m + 1)) = aR * Zr := by
    have := hZs.unique hZ2
    exact_mod_cast this
  refine ⟨τ / (Zr : ℂ), ⟨r, m, by omega, F, hF, hC, rfl⟩, ?_⟩
  have hval : (Replica.Zs lam (r + 1 + (m + 1)) : ℂ) * (τ / (Zr : ℂ)) = (aR : ℂ) * τ := by
    rw [hZeq]
    have : (Zr : ℂ) ≠ 0 := by exact_mod_cast hZr0.ne'
    push_cast
    field_simp
  rw [hval]
  simp_rw [e1]
  exact hτ.mul_left _

/-- One single-replica trace of `Zsq_Hq_trace` is `Z_M` times a normalized Wilson moment on the
torus of time length `M`, of an observable bounded by `c_X c_Y`. -/
theorem dtr_word_moment {ι : Type} (b : HilbertBasis ι ℂ (SliceHilbert S))
    {lam : ι → ℝ} (hl : Replica.Spec lam)
    (hK : ∀ i, Kop (G := G) (S := S) μ₀ hβ (b i) = (lam i : ℂ) • b i)
    {X Y : SliceHilbert S →L[ℂ] SliceHilbert S} {t : ℕ} {cX cY : ℝ} (hX : NWord μ₀ hβ X t cX)
    (hY : NWord μ₀ hβ Y t cY) {w w' M : ℕ} (hw : 1 ≤ w) (hM : w + w' + 2 * t = M)
    (hM2 : 2 ≤ M) (hZpos : 0 < Replica.Zs lam M) :
    ∃ z : ℂ, IsMoment G S β M (cX * cY) z ∧
      Replica.dtr b (((Kop (G := G) (S := S) μ₀ hβ) ^ w).comp (X.comp
        (((Kop (G := G) (S := S) μ₀ hβ) ^ w').comp (ContinuousLinearMap.adjoint Y)))) =
        (Replica.Zs lam M : ℂ) * z := by
  have hZ := hX.comp (hY.adjoint.pow_comp w')
  have he : w + (t + (w' + t)) = M := by omega
  have hZpos' : 0 < Replica.Zs lam (w + (t + (w' + t))) := by rw [he]; exact hZpos
  obtain ⟨z, hz, hsum⟩ := trace_word_moment b hl hK hw (by omega) hZpos' hZ
  rw [he] at hz hsum
  exact ⟨z, hz, by rw [Replica.dtr, hsum.tsum_eq]⟩

/-- **Identification of `H`.** `H = Σ_{α,γ} σ_ασ_γ ⟨H^L_{αγ}⟩_M ⟨H^R_{αγ}⟩_M`: a signed sum of 16
products of normalized Wilson moments on the torus of time length `M = 2s+u+v` (slice `S`), with
observables bounded by `c^L_α c^L_γ` and `c^R_α c^R_γ` (`c^L_α c^R_α = C²`). -/
theorem Hq_eq_moments {ι : Type} (b : HilbertBasis ι ℂ (SliceHilbert S))
    {lam : ι → ℝ} (hl : Replica.Spec lam) (hs : (Kop (G := G) (S := S) μ₀ hβ).IsSymmetric)
    (hK : ∀ i, Kop (G := G) (S := S) μ₀ hβ (b i) = (lam i : ℂ) • b i) {m : ℕ}
    {F : SlabObs G S m → ℂ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) (u v : ℕ)
    {w w' : ℕ} (hw : 2 ≤ w) (hM : 2 * (m + 1) + u + v + w + w' = 2 * v)
    (hZ : 0 < Replica.Zs lam (2 * (m + 1) + u + v)) :
    ∃ zL zR : Fin 4 → Fin 4 → ℂ,
      (∀ α γ, IsMoment G S β (2 * (m + 1) + u + v) (cL C α * cL C γ) (zL α γ) ∧
        IsMoment G S β (2 * (m + 1) + u + v) (cR C α * cR C γ) (zR α γ)) ∧
      ((Replica.Hq b ((((μ₀ ^ (m + 1))⁻¹ : ℝ) : ℂ) • slabOpC hβ hF hC) lam (m + 1) u v w w' : ℝ) : ℂ) =
        ∑ α : Fin 4, ∑ γ : Fin 4, ((Replica.sg α : ℝ) : ℂ) * ((Replica.sg γ : ℝ) : ℂ) *
          (zL α γ * zR α γ) := by
  set A := (((μ₀ ^ (m + 1))⁻¹ : ℝ) : ℂ) • slabOpC hβ hF hC with hAdef
  set M := 2 * (m + 1) + u + v with hMdef
  have hlen : w + w' + 2 * (2 * (m + 1) + u) = M := by omega
  have hM2 : 2 ≤ M := by omega
  have hL : ∀ α γ : Fin 4, ∃ z, IsMoment G S β M (cL C α * cL C γ) z ∧
      Replica.dtr b (((Kop (G := G) (S := S) μ₀ hβ) ^ w).comp
        ((Replica.opL A (Kop (G := G) (S := S) μ₀ hβ) (m + 1) u α).comp
          (((Kop (G := G) (S := S) μ₀ hβ) ^ w').comp
            (ContinuousLinearMap.adjoint (Replica.opL A (Kop (G := G) (S := S) μ₀ hβ) (m + 1) u γ))))) =
        (Replica.Zs lam M : ℂ) * z := fun α γ =>
    dtr_word_moment b hl hK (nword_opL hF hC u α) (nword_opL hF hC u γ) (by omega) hlen hM2 hZ
  have hR : ∀ α γ : Fin 4, ∃ z, IsMoment G S β M (cR C α * cR C γ) z ∧
      Replica.dtr b (((Kop (G := G) (S := S) μ₀ hβ) ^ w).comp
        ((Replica.opR A (Kop (G := G) (S := S) μ₀ hβ) (m + 1) u α).comp
          (((Kop (G := G) (S := S) μ₀ hβ) ^ w').comp
            (ContinuousLinearMap.adjoint (Replica.opR A (Kop (G := G) (S := S) μ₀ hβ) (m + 1) u γ))))) =
        (Replica.Zs lam M : ℂ) * z := fun α γ =>
    dtr_word_moment b hl hK (nword_opR hF hC u α) (nword_opR hF hC u γ) (by omega) hlen hM2 hZ
  choose zL hzL using hL
  choose zR hzR using hR
  refine ⟨zL, zR, fun α γ => ⟨(hzL α γ).1, (hzR α γ).1⟩, ?_⟩
  have hid := Replica.Zsq_Hq_trace b A hl hs hK (m + 1) u v hw w' hZ.ne'
  have hZc : ((Replica.Zs lam M ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hZ 2).ne'
  refine mul_left_cancel₀ hZc ?_
  rw [← Complex.ofReal_mul, hid, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [(hzL α γ).2, (hzR α γ).2]
  push_cast
  ring

end MassGapBridge.Slab

/-! ## 7. The concrete normalized Wilson transfer operator -/

namespace MassGapBridge.Replica

open YangMills YangMillsMassGap.PublicBridge TransferKernel

variable {g : GaugeGroup}

theorem normalizedTransfer_eq_Kop (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    normalizedTransfer g n hβ =
      Slab.Kop (G := toUGroup g) (S := ![n, n, n]) ‖wilsonTransfer g n hβ‖ hβ := rfl

/-- **Item 6 for the concrete operator: `H ≤ 16 C⁴` and the target estimate with `√H ≤ 4C²`.**
For the normalized Wilson transfer operator `K = ‖T‖⁻¹ T` of the slice `(ℤ/n)³` there is an
eigenbasis with `λ_{j0} = 1` such that, for every bounded measurable complex slab observable `F`
of width `m` (`‖F‖ ≤ C`) and `A = Â_F = ‖T‖^{-(m+1)} A_F`, `s = m + 1`, and all admissible
`u, v, w ≥ 2, w'` (`M + w + w' = 2v`, `M = 2s+u+v`): `H ≤ 16 C⁴`. If moreover `λᵢ ≤ r` for
`i ≠ j0` (explicit spectral hypothesis; the seed is not used), then
`C_M(u₀+d) ≤ r^d C_M(u₀) + 2 C² √((Z−1)/Z)`. `C` is the bound of `F` on this lattice: no
uniformity in `N, p` is claimed. -/
theorem Hq_le_wilson (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g n)) (lam : ι → ℝ) (j0 : ι),
      (∀ i, normalizedTransfer g n hβ (b i) = (lam i : ℂ) • b i) ∧ lam j0 = 1 ∧ Spec lam ∧
      ∀ (m : ℕ) (F : Slab.SlabObs (toUGroup g) ![n, n, n] m → ℂ) (hF : Measurable F) (C : ℝ)
        (hC : ∀ x, ‖F x‖ ≤ C) (u v w w' : ℕ), 2 ≤ w → 2 * (m + 1) + u + v + w + w' = 2 * v →
        Hq b ((((‖wilsonTransfer g n hβ‖ ^ (m + 1))⁻¹ : ℝ) : ℂ) • Slab.slabOpC hβ hF hC) lam
          (m + 1) u v w w' ≤ 16 * C ^ 4 := by
  obtain ⟨ι, b, lam, j0, hK, h1, hl, -⟩ := replica_identity_wilson (g := g) n hβ
  have hs : (normalizedTransfer g n hβ).IsSymmetric :=
    normalize_isSymmetric (YangMillsMassGap.R5.transferOp_isSymmetric hβ) _
  refine ⟨ι, b, lam, j0, hK, h1, hl, fun m F hF C hC u v w w' hw hM => ?_⟩
  exact Slab.Hq_le_sixteen (norm_nonneg _) b hl hs hK hF hC u v hw hM
    (Zs_pos hl h1 (by omega))

theorem corr_le_wilson_moment (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g n)) (lam : ι → ℝ) (j0 : ι),
      (∀ i, normalizedTransfer g n hβ (b i) = (lam i : ℂ) • b i) ∧ lam j0 = 1 ∧ Spec lam ∧
      ∀ (m : ℕ) (F : Slab.SlabObs (toUGroup g) ![n, n, n] m → ℂ) (hF : Measurable F) (C : ℝ)
        (hC : ∀ x, ‖F x‖ ≤ C) (r : ℝ), 0 ≤ r → (∀ i, i ≠ j0 → lam i ≤ r) →
        ∀ (u0 d v w w' : ℕ), 2 ≤ w → 2 * (m + 1) + (u0 + d) + v + w + w' = 2 * v →
          corr b ((((‖wilsonTransfer g n hβ‖ ^ (m + 1))⁻¹ : ℝ) : ℂ) • Slab.slabOpC hβ hF hC) lam
              (m + 1) (u0 + d) v ≤
            r ^ d * corr b ((((‖wilsonTransfer g n hβ‖ ^ (m + 1))⁻¹ : ℝ) : ℂ) •
              Slab.slabOpC hβ hF hC) lam (m + 1) u0 (v + d) +
              2 * C ^ 2 * Real.sqrt ((Zs lam (2 * (m + 1) + (u0 + d) + v) ^ 2 - 1) /
                Zs lam (2 * (m + 1) + (u0 + d) + v) ^ 2) := by
  obtain ⟨ι, b, lam, j0, hK, h1, hl, hH⟩ := Hq_le_wilson (g := g) n hβ
  refine ⟨ι, b, lam, j0, hK, h1, hl, fun m F hF C hC r hr0 hr u0 d v w w' hw hM => ?_⟩
  set A := (((‖wilsonTransfer g n hβ‖ ^ (m + 1))⁻¹ : ℝ) : ℂ) • Slab.slabOpC hβ hF hC
  have hmain := corr_le_vacuum_add_thermal b A hl (m + 1) u0 d hw hM h1 hr0 hr
  have hHle := hH m F hF C hC (u0 + d) v w w' hw hM
  have hsq : Real.sqrt (Hq b A lam (m + 1) (u0 + d) v w w') ≤ 4 * C ^ 2 := by
    calc Real.sqrt (Hq b A lam (m + 1) (u0 + d) v w w') ≤ Real.sqrt (16 * C ^ 4) :=
          Real.sqrt_le_sqrt hHle
      _ = 4 * C ^ 2 := by
          rw [show (16 : ℝ) * C ^ 4 = (4 * C ^ 2) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
  have hq := Real.sqrt_nonneg ((Zs lam (2 * (m + 1) + (u0 + d) + v) ^ 2 - 1) /
    Zs lam (2 * (m + 1) + (u0 + d) + v) ^ 2)
  refine hmain.trans (add_le_add_right ?_ _)
  calc 1 / 2 * Real.sqrt (Hq b A lam (m + 1) (u0 + d) v w w') * _ ≤ 1 / 2 * (4 * C ^ 2) * _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hq
    _ = 2 * C ^ 2 * _ := by ring

/-- **Identification of `H` for the concrete Wilson operator**: `H` is a signed sum of 16 products
of normalized Wilson moments on the torus of time length `M = 2s+u+v` with slice `(ℤ/n)³`, of
observables bounded by `c^L_α c^L_γ`, `c^R_α c^R_γ` (built from `F`, `conj F ∘ Θ` and `1`). -/
theorem Hq_eq_moments_wilson (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g n)) (lam : ι → ℝ) (j0 : ι),
      (∀ i, normalizedTransfer g n hβ (b i) = (lam i : ℂ) • b i) ∧ lam j0 = 1 ∧ Spec lam ∧
      ∀ (m : ℕ) (F : Slab.SlabObs (toUGroup g) ![n, n, n] m → ℂ) (hF : Measurable F) (C : ℝ)
        (hC : ∀ x, ‖F x‖ ≤ C) (u v w w' : ℕ), 2 ≤ w → 2 * (m + 1) + u + v + w + w' = 2 * v →
        ∃ zL zR : Fin 4 → Fin 4 → ℂ,
          (∀ α γ, Slab.IsMoment (toUGroup g) ![n, n, n] β (2 * (m + 1) + u + v)
              (Slab.cL C α * Slab.cL C γ) (zL α γ) ∧
            Slab.IsMoment (toUGroup g) ![n, n, n] β (2 * (m + 1) + u + v)
              (Slab.cR C α * Slab.cR C γ) (zR α γ)) ∧
          ((Hq b ((((‖wilsonTransfer g n hβ‖ ^ (m + 1))⁻¹ : ℝ) : ℂ) • Slab.slabOpC hβ hF hC) lam
              (m + 1) u v w w' : ℝ) : ℂ) =
            ∑ α : Fin 4, ∑ γ : Fin 4, ((sg α : ℝ) : ℂ) * ((sg γ : ℝ) : ℂ) * (zL α γ * zR α γ) := by
  obtain ⟨ι, b, lam, j0, hK, h1, hl, -⟩ := replica_identity_wilson (g := g) n hβ
  have hs : (normalizedTransfer g n hβ).IsSymmetric :=
    normalize_isSymmetric (YangMillsMassGap.R5.transferOp_isSymmetric hβ) _
  refine ⟨ι, b, lam, j0, hK, h1, hl, fun m F hF C hC u v w w' hw hM => ?_⟩
  exact Slab.Hq_eq_moments b hl hs hK hF hC u v hw hM (Zs_pos hl h1 (by omega))

end MassGapBridge.Replica
