import HB097Norm

/-! # HB-097 (A.6): the lattice family `d ↦ Σ w_L w_R ⟨…⟩` is `corrMix` with fixed `X`, `Y`

On the public torus `l = lw r₀ (m + ((m₀ + (m+1)) + 1))` (two blocks of the same width `m`,
`σ = m+1`), with the right block at a fixed absolute position and the left block translated
back by `d` sites:

`Σ_{x_L,x_R} w_L(x_L) w_R(x_R) ⟨Π I(x_L + c₀ − d·e_t) Π I(x_R + c₀)⟩
  = corrMix(X, Y)(σ, m₀+1+d, r₀+1−d) + mixTr(X, Y)(σ, m₀+1, r₀+1)`

for every `d < r₀`, with `X = μ₀^{-σ} A_{F_R}`, `Y = (μ₀^{-σ} A_{F_L})†` **independent of `d`**
(`F_L = obsAt (sobs_L) r₀`, `F_R = obsAt (sobs_R) (r₀+m+m₀+2)`), `μ₀ = ‖T‖`, and the eigenbasis of
`K = ‖T‖⁻¹ T` of `replica_identity_wilson`. The additive term is the same for all `d`.
-/

set_option autoImplicit false

noncomputable section

namespace HB097

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  MassGapBridge MassGapBridge.Slab MassGapBridge.Public YangMillsMassGap.PublicBridge
  MassGapBridge.Replica MassGapBridge.TransferKernel

section Smear

variable {g : YangMills.GaugeGroup}

/-- `sobs` with the translation `c + b` is `sobs` with `c` composed with `tshift b`. -/
theorem sobs_add {B : YangMills.Maxwell.Reference g} {C : YangMills.WilsonFamily g}
    (D : YangMills.Wilson.WilsonData B C) (N p : ℕ) {n : ℕ} (lab : Fin n → C.Token)
    (w : (Fin n → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (c bb : YangMills.Site (C.period p * C.denominator N))
    (V : YangMills.Configuration g (C.period p * C.denominator N)) :
    sobs C N p lab w (c + bb) V = sobs C N p lab w c (tshift g _ bb V) := by
  unfold sobs
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← add_assoc, D.translate]
  rfl

/-- **Explicit smeared split** (separate translations `c_L`, `c_R`). -/
theorem smear_split (C : YangMills.WilsonFamily g) (hreg : YangMills.WilsonRegularity C)
    (st : C.Token → Finset (YangMills.Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : YangMills.Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    {r m₁ m₀ m₂ : ℕ} (hr : 1 ≤ r) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (hl : C.period p * C.denominator N = lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))) {a bn : ℕ}
    (labL : Fin a → C.Token) (labR : Fin bn → C.Token)
    (wL : (Fin a → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (wR : (Fin bn → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (cL cR : YangMills.Site (C.period p * C.denominator N))
    (hsL : ∀ s ∈ sobsSites C N p st labL wL cL,
      r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1)
    (hsR : ∀ s ∈ sobsSites C N p st labR wR cR,
      r + (m₁ + 1 + (m₀ + 1)) ≤ (s YangMills.timeAxis).val)
    {KL KR : ℝ} (hKL : ∀ V, ‖sobs C N p labL wL cL V‖ ≤ KL)
    (hKR : ∀ V, ‖sobs C N p labR wR cR V‖ ≤ KR) {ι : Type*}
    (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
      ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
        (C.period p * C.denominator N).val])) :
    HasSum (fun i => inner ℂ (b i)
        (((YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![(C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val, (C.period p * C.denominator N).val]) hβ) ^ (r + 1))
          (((slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labL wL cL) r (m := m₁))
              (fun _ => hKL _)).comp
            (((YangMillsMassGap.R5.transferOpG (toUGroup g)
              (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
                (C.period p * C.denominator N).val]) hβ) ^ (m₀ + 1)).comp
              (slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labR wR cR)
                (r + (m₁ + 1 + (m₀ + 1))) (m := m₂)) (fun _ => hKR _)))) (b i))))
      ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
        ∑ xL, ∑ xR, wL xL * wR xR * C.finiteMoment N p (Fin.append labL labR)
          (Fin.append (fun i => xL i + cL) (fun j => xR j + cR))) := by
  have h := hasSum_trace_split_place g C hβ hr _ hl hsL hsR
    (publicLocal_sobs C N p st hst labL wL cL) (publicLocal_sobs C N p st hst labR wR cR)
    (measurable_sobs C hreg N p labL wL cL) (measurable_sobs C hreg N p labR wR cR) hKL hKR b
  have hm : Measurable (sobs C N p labL wL cL * sobs C N p labR wR cR) :=
    (measurable_sobs C hreg N p labL wL cL).mul (measurable_sobs C hreg N p labR wR cR)
  have hK : ∀ V, ‖(sobs C N p labL wL cL * sobs C N p labR wR cR) V‖ ≤ KL * KR := fun V => by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hKL V) (hKR V) (norm_nonneg _) ((norm_nonneg _).trans (hKL V))
  have hW := Zpub_mul_integral_wilsonLaw g _ C hβ hm hK
  rw [← hW] at h
  convert h using 2
  -- `∫ sobs_L sobs_R dW` as the double sum
  have hint : ∀ (xL : Fin a → YangMills.Site (C.period p * C.denominator N))
      (xR : Fin bn → YangMills.Site (C.period p * C.denominator N)),
      Integrable (fun V => ∏ k, C.insertion N p (Fin.append labL labR k)
        (Fin.append (fun i => xL i + cL) (fun j => xR j + cR) k) V)
        (YangMills.wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) := by
    intro xL xR
    obtain ⟨K, hK⟩ := exists_bound_prod_insertion g C hreg N p (Fin.append labL labR)
      (Fin.append (fun i => xL i + cL) (fun j => xR j + cR))
    exact integrable_wilsonLaw g C hβ _ (measurable_prod_insertion g C hreg N p _ _) hK
  have hexp : (sobs C N p labL wL cL * sobs C N p labR wR cR) =
      fun V => ∑ xL, ∑ xR, wL xL * wR xR *
        ∏ k, C.insertion N p (Fin.append labL labR k)
          (Fin.append (fun i => xL i + cL) (fun j => xR j + cR) k) V := by
    funext V
    simp only [Pi.mul_apply, sobs, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun xL _ => Finset.sum_congr rfl fun xR _ => ?_
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring
  rw [hexp, integral_finset_sum _ fun xL _ => integrable_finset_sum _ fun xR _ =>
    (hint xL xR).const_mul _]
  refine Finset.sum_congr rfl fun xL _ => ?_
  rw [integral_finset_sum _ fun xR _ => (hint xL xR).const_mul _]
  refine Finset.sum_congr rfl fun xR _ => ?_
  rw [integral_const_mul]
  rfl

/-- **`Zpub` is the trace of `T^l`** (any Hilbert basis, `l ≥ 3`). -/
theorem hasSum_trace_Zpub (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (l : ℕ+)
    (hl3 : 3 ≤ l.val) {ι : Type*}
    (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g) ![l.val, l.val, l.val])) :
    HasSum (fun i => inner ℂ (b i)
        (((YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![l.val, l.val, l.val]) hβ) ^ l.val)
          (b i))) (Zpub g l C β : ℂ) := by
  obtain ⟨m, hm⟩ : ∃ m, l = lw 1 m := ⟨l.val - 3, PNat.eq (by show l.val = 1 + (l.val - 3 + 2); omega)⟩
  subst hm
  have h := hasSum_trace_public g C hβ (r := 1) (m := m) le_rfl (sites := ∅) (by simp)
    (I := fun _ => (1 : ℂ)) (fun _ _ _ => rfl) measurable_const (K := 1) (fun _ => by simp) b
  have hop : slabOpC hβ ((measurable_const (a := (1 : ℂ))).comp
        (toPublic g (lw 1 m)).measurable |>.comp (measurable_fillConfig 1 m))
        (fun _ => (by simp : ‖(1 : ℂ)‖ ≤ 1)) =
      (YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![(lw 1 m).val, (lw 1 m).val,
        (lw 1 m).val]) hβ) ^ (m + 1) := by
    rw [← slabOpC_one hβ m]
    exact slabOpC_congr hβ rfl _ _ _ _
  rw [hop] at h
  have hZ : ((∫ V, ((fun _ => (1 : ℂ)) V).re * Real.exp (-β * YangMills.wilsonEnergy V)
        ∂(Measure.pi fun _ : YangMills.Site (lw 1 m) × YangMills.Axis => C.haar) : ℝ) : ℂ) +
      Complex.I * ((∫ V, ((fun _ => (1 : ℂ)) V).im * Real.exp (-β * YangMills.wilsonEnergy V)
        ∂(Measure.pi fun _ : YangMills.Site (lw 1 m) × YangMills.Axis => C.haar) : ℝ) : ℂ) =
      (Zpub g (lw 1 m) C β : ℂ) := by
    simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, integral_zero,
      Complex.ofReal_zero, mul_zero, add_zero]
    rfl
  rw [hZ] at h
  refine h.congr_fun fun i => ?_
  rw [← ContinuousLinearMap.mul_apply, ← pow_add]
  congr 3
  show 1 + (m + 2) = 1 + 1 + (m + 1)
  omega

end Smear

end HB097
