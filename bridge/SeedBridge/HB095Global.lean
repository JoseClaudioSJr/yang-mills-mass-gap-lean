import HB095Gap

/-! # HB-095r (B + D, public level): explicit block observables, gap `T^{d'+1}`, and the global
two-slab identity for weighted sums of moments with one common translation -/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5

noncomputable section

namespace MassGapBridge.Public

open MassGapBridge.TransferKernel YangMillsMassGap.PublicBridge

variable (g : YangMills.GaugeGroup)

/-- Public locality in a sub-window `[r, r+m₁+1]` (`m₁ < m`) ⇒ `LocalSub`. -/
theorem localSub_of_publicLocal {r m m₁ : ℕ} (hm : m₁ < m)
    {sites : Finset (YangMills.Site (lw r m))}
    (hs : ∀ s ∈ sites, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1)
    {E : Type*} {I : YangMills.Configuration g (lw r m) → E}
    (hI : PublicLocal g (lw r m) sites I) :
    Slab.LocalSub (G := toUGroup g) (S := ![(lw r m).val, (lw r m).val, (lw r m).val])
      (n := (lw r m).val) r m₁ (fun U => I (toPublic g (lw r m) U)) := by
  intro U U' h
  apply hI
  rintro ⟨s, i⟩ hs1 hs2
  apply (imageEquiv g).injective
  rw [toPublic_apply, toPublic_apply]
  apply h
  refine ⟨(hs s hs1).1, (hs s hs1).2, fun h0 => ?_⟩
  have h0' : axisPerm.symm i = 0 := h0
  have hi : i = YangMills.timeAxis := by
    clear h0 hs2 h
    revert h0'; fin_cases i <;> decide
  subst hi
  have hs2' : s + Pi.single YangMills.timeAxis (1 : ZMod (lw r m).val) ∈ sites := hs2
  have h2 := hs _ hs2'
  rw [time_succ_val] at h2
  have h1 := (hs s hs1).2
  show (s YangMills.timeAxis).val ≤ r + m₁
  by_contra hc
  have hlt : (s YangMills.timeAxis).val + 1 < (lw r m).val := by
    show _ < r + (m + 2); omega
  have hone : (1 : ZMod (lw r m).val).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt (by show 1 < r + (m + 2); omega)
  have hadd := ZMod.val_add_of_lt (a := s YangMills.timeAxis) (b := 1) (by rw [hone]; exact hlt)
  rw [hadd, hone] at h2
  omega

/-- **Public two-slab identity with gap.** -/
theorem exists_gap_public_l (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    {r m₁ d' m₂ : ℕ} (hr : 1 ≤ r) {l : ℕ+} (hl : l = lw r ((m₁ + (d' + 1)) + (m₂ + 1)))
    {sL sR : Finset (YangMills.Site l)}
    (hsL : ∀ s ∈ sL, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1)
    (hsR : ∀ s ∈ sR, r + (m₁ + (d' + 1)) + 1 ≤ (s YangMills.timeAxis).val)
    {IL IR : YangMills.Configuration g l → ℂ}
    (hIL : PublicLocal g _ sL IL) (hIR : PublicLocal g _ sR IR)
    (hLm : Measurable IL) (hRm : Measurable IR) {KL KR : ℝ}
    (hKL : ∀ V, ‖IL V‖ ≤ KL) (hKR : ∀ V, ‖IR V‖ ≤ KR) {ι : Type*}
    (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g) ![l.val, l.val, l.val])) :
    ∃ (FL : Slab.SlabObs (toUGroup g) ![l.val, l.val, l.val] m₁ → ℂ) (hFL : Measurable FL)
      (hFLK : ∀ y, ‖FL y‖ ≤ KL)
      (FR : Slab.SlabObs (toUGroup g) ![l.val, l.val, l.val] m₂ → ℂ) (hFR : Measurable FR)
      (hFRK : ∀ y, ‖FR y‖ ≤ KR),
      HasSum (fun i => inner ℂ (b i)
          (((YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![l.val, l.val, l.val]) hβ) ^ (r + 1))
            (Slab.slabOpC hβ hFL hFLK
              (((YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![l.val, l.val, l.val]) hβ) ^ (d' + 1))
                (Slab.slabOpC hβ hFR hFRK (b i))))))
        (((∫ V, (IL V * IR V).re * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ) +
          Complex.I * ((∫ V, (IL V * IR V).im * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ)) := by
  subst hl
  rw [integral_public_eq g _ C β (fun V => (IL V * IR V).re),
    integral_public_eq g _ C β (fun V => (IL V * IR V).im)]
  have hL' := localSub_of_publicLocal g (m := (m₁ + (d' + 1)) + (m₂ + 1)) (by omega) hsL hIL
  have hR' := localR_of_publicLocal g (m₁ := m₁ + (d' + 1)) (m₂ := m₂) hsR hIR
  have hLm' := hLm.comp (toPublic g (lw r ((m₁ + (d' + 1)) + (m₂ + 1)))).measurable
  have hRm' := hRm.comp (toPublic g (lw r ((m₁ + (d' + 1)) + (m₂ + 1)))).measurable
  exact ⟨_, _, fun _ => Slab.norm_obsL_le (fun U => hKL _) _, _, _,
    Slab.norm_obsR_le (fun U => hKR _),
    Slab.hasSum_trace_window_gap hβ hL' hR' hLm' hRm' (fun U => hKL _) (fun U => hKR _) b⟩

/-! ## Linearity of the unnormalized public moment -/

section Mom

variable {g} {l : ℕ+} (C : YangMills.WilsonFamily g)

/-- `∫ Re I e^{-βE} + i ∫ Im I e^{-βE}` against `(C.haar)^⊗`. -/
def momC (β : ℝ) (I : YangMills.Configuration g l → ℂ) : ℂ :=
  ((∫ V, (I V).re * Real.exp (-β * YangMills.wilsonEnergy V)
      ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ) +
    Complex.I * ((∫ V, (I V).im * Real.exp (-β * YangMills.wilsonEnergy V)
      ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ)

theorem integrable_e_mul {β : ℝ} (hβ : 0 ≤ β) {I : YangMills.Configuration g l → ℂ}
    (hIm : Measurable I) {K : ℝ} (hK : ∀ V, ‖I V‖ ≤ K) :
    Integrable (fun V : YangMills.Configuration g l =>
      ((Real.exp (-β * YangMills.wilsonEnergy V) : ℝ) : ℂ) * I V)
      (Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) := by
  haveI := C.probability
  have hE := measurable_exp_energy g l β
  have hb : ∀ V : YangMills.Configuration g l, Real.exp (-β * YangMills.wilsonEnergy V) ≤ 1 :=
    fun V => by
      rw [exp_energy_public]
      exact boltz_le_one hβ _
  refine Integrable.of_bound ((Complex.measurable_ofReal.comp hE).mul hIm).aestronglyMeasurable
    K (Filter.Eventually.of_forall fun V => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-β * YangMills.wilsonEnergy V) * ‖I V‖ ≤ 1 * K :=
        mul_le_mul (hb V) (hK V) (norm_nonneg _) zero_le_one
    _ = K := one_mul K

theorem momC_eq {β : ℝ} (hβ : 0 ≤ β) {I : YangMills.Configuration g l → ℂ}
    (hIm : Measurable I) {K : ℝ} (hK : ∀ V, ‖I V‖ ≤ K) :
    momC C β I = ∫ V, ((Real.exp (-β * YangMills.wilsonEnergy V) : ℝ) : ℂ) * I V
      ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) := by
  have hint := integrable_e_mul C hβ hIm hK
  unfold momC
  apply Complex.ext
  · have hre := integral_re hint
    simp only [RCLike.re_to_complex] at hre
    rw [← hre]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    simp [mul_comm]
  · have him := integral_im hint
    simp only [RCLike.im_to_complex] at him
    rw [← him]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, add_zero]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    simp [mul_comm]

theorem momC_tshift (β : ℝ) (b : YangMills.Site l) (I : YangMills.Configuration g l → ℂ) :
    momC C β (fun V => I (tshift g l b V)) = momC C β I := by
  unfold momC
  rw [integral_tshift g l C β b (fun V => (I V).re), integral_tshift g l C β b (fun V => (I V).im)]

end Mom

/-! ## The global identity with one common translation -/

set_option maxHeartbeats 2000000 in
/-- **Global two-slab identity with gap.** There are stencils `st` such that: on the public
lattice of side `l = r + ((m₁ + (d'+1)) + (m₂+1)) + 2`, for weights `φL`, `φR` on the left and right
lattice configurations and **one** `a ∈ ℤ/l` such that every left configuration in the support
of `φL` has shifted stencil times in `[0, m₁+1]` and every right configuration in the support of
`φR` in `[m₁+d'+2, m₁+d'+m₂+3]`, there are explicit block observables with
`Σ_{xL,xR} φL(xL) φR(xR) Zpub·finiteMoment(lL ++ lR, xL ++ xR)
  = Σᵢ ⟪bᵢ, T^{r+1} A_{F_L} T^{d'+1} A_{F_R} bᵢ⟫`. -/
theorem exists_gap_global {B : YangMills.Maxwell.Reference g} {C : YangMills.WilsonFamily g}
    (D : YangMills.Wilson.WilsonData B C) (hreg : YangMills.WilsonRegularity C) :
    ∃ st : C.Token → Finset (YangMills.Axis → ℤ),
      ∀ {r m₁ d' m₂ : ℕ} (_ : 1 ≤ r) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
        (_ : C.period p * C.denominator N = lw r ((m₁ + (d' + 1)) + (m₂ + 1))) {n₁ n₂ : ℕ}
        (lL : Fin n₁ → C.Token) (lR : Fin n₂ → C.Token)
        (φL : (Fin n₁ → YangMills.Site (C.period p * C.denominator N)) → ℂ)
        (φR : (Fin n₂ → YangMills.Site (C.period p * C.denominator N)) → ℂ)
        (a : ZMod (C.period p * C.denominator N).val)
        (_ : ∀ xL, φL xL ≠ 0 → ∀ i, ∀ z ∈ st (lL i),
          (((z YangMills.timeAxis : ℤ) : ZMod (C.period p * C.denominator N).val) +
            xL i YangMills.timeAxis - a).val ≤ m₁ + 1)
        (_ : ∀ xR, φR xR ≠ 0 → ∀ j, ∀ z ∈ st (lR j),
          (m₁ + (d' + 1)) + 1 ≤ (((z YangMills.timeAxis : ℤ) :
            ZMod (C.period p * C.denominator N).val) + xR j YangMills.timeAxis - a).val ∧
          (((z YangMills.timeAxis : ℤ) : ZMod (C.period p * C.denominator N).val) +
            xR j YangMills.timeAxis - a).val ≤ (m₁ + (d' + 1)) + (m₂ + 1) + 1)
        {ι : Type*} (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
          ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val])),
        ∃ (KL KR : ℝ)
          (FL : Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] m₁ → ℂ)
          (hFL : Measurable FL) (hFLK : ∀ y, ‖FL y‖ ≤ KL)
          (FR : Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] m₂ → ℂ)
          (hFR : Measurable FR) (hFRK : ∀ y, ‖FR y‖ ≤ KR),
          HasSum (fun i => inner ℂ (b i)
              (((YangMillsMassGap.R5.transferOpG (toUGroup g)
                (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
                  (C.period p * C.denominator N).val]) hβ) ^ (r + 1))
                (Slab.slabOpC hβ hFL hFLK
                  (((YangMillsMassGap.R5.transferOpG (toUGroup g)
                    (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
                      (C.period p * C.denominator N).val]) hβ) ^ (d' + 1))
                    (Slab.slabOpC hβ hFR hFRK (b i))))))
            (∑ xL, ∑ xR, φL xL * φR xR *
              ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
                C.finiteMoment N p (Fin.append lL lR) (Fin.append xL xR))) := by
  choose st hst using fun v => publicLocal_insertion g C hreg v
  refine ⟨st, ?_⟩
  intro r m₁ d' m₂ hr N p hβ hl n₁ n₂ lL lR φL φR a hfL hfR ι b
  have hLval : (C.period p * C.denominator N).val = r + ((m₁ + (d' + 1)) + (m₂ + 1) + 2) := congrArg PNat.val hl
  haveI : NeZero (C.period p * C.denominator N).val := ⟨by omega⟩
  set bv : YangMills.Site (C.period p * C.denominator N) := Pi.single YangMills.timeAxis ((r : ZMod (C.period p * C.denominator N).val) - a) with hbv
  have hcoord : ∀ (z : YangMills.Axis → ℤ) (y : YangMills.Site (C.period p * C.denominator N)),
      ((fun j => (z j : ZMod (C.period p * C.denominator N).val)) + (y + bv)) YangMills.timeAxis =
        (((z YangMills.timeAxis : ℤ) : ZMod (C.period p * C.denominator N).val) + y YangMills.timeAxis) +
          ((r : ZMod (C.period p * C.denominator N).val) - a) := by
    intro z y
    simp only [Pi.add_apply, hbv, Pi.single_eq_same]
    ring
  -- block observables (translated) and their untranslated versions
  set PL : (Fin n₁ → YangMills.Site (C.period p * C.denominator N)) → YangMills.Configuration g (C.period p * C.denominator N) → ℂ :=
    fun xL V => ∏ i, C.insertion N p (lL i) (xL i) V with hPL
  set PR : (Fin n₂ → YangMills.Site (C.period p * C.denominator N)) → YangMills.Configuration g (C.period p * C.denominator N) → ℂ :=
    fun xR V => ∏ j, C.insertion N p (lR j) (xR j) V with hPR
  set IL : YangMills.Configuration g (C.period p * C.denominator N) → ℂ :=
    fun V => ∑ xL, φL xL * PL (fun i => xL i + bv) V with hIL
  set IR : YangMills.Configuration g (C.period p * C.denominator N) → ℂ :=
    fun V => ∑ xR, φR xR * PR (fun j => xR j + bv) V with hIR
  set I0L : YangMills.Configuration g (C.period p * C.denominator N) → ℂ := fun V => ∑ xL, φL xL * PL xL V with hI0L
  set I0R : YangMills.Configuration g (C.period p * C.denominator N) → ℂ := fun V => ∑ xR, φR xR * PR xR V with hI0R
  have htrL : ∀ V, IL V = I0L (tshift g (C.period p * C.denominator N) bv V) := fun V => by
    refine Finset.sum_congr rfl fun xL _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [D.translate]; rfl
  have htrR : ∀ V, IR V = I0R (tshift g (C.period p * C.denominator N) bv V) := fun V => by
    refine Finset.sum_congr rfl fun xR _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [D.translate]; rfl
  -- bounds and measurability
  choose KPL hKPL using fun xL : Fin n₁ → YangMills.Site (C.period p * C.denominator N) =>
    exists_bound_prod_insertion g C hreg N p lL xL
  choose KPR hKPR using fun xR : Fin n₂ → YangMills.Site (C.period p * C.denominator N) =>
    exists_bound_prod_insertion g C hreg N p lR xR
  have hmPL : ∀ xL, Measurable (PL xL) := fun xL => measurable_prod_insertion g C hreg N p lL xL
  have hmPR : ∀ xR, Measurable (PR xR) := fun xR => measurable_prod_insertion g C hreg N p lR xR
  have hbIL : ∀ V, ‖IL V‖ ≤ ∑ xL, ‖φL xL‖ * KPL (fun i => xL i + bv) := fun V =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun xL _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hKPL _ V) (norm_nonneg _))
  have hbIR : ∀ V, ‖IR V‖ ≤ ∑ xR, ‖φR xR‖ * KPR (fun j => xR j + bv) := fun V =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun xR _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hKPR _ V) (norm_nonneg _))
  have hmIL : Measurable IL :=
    Finset.measurable_sum _ fun xL _ => measurable_const.mul (hmPL _)
  have hmIR : Measurable IR :=
    Finset.measurable_sum _ fun xR _ => measurable_const.mul (hmPR _)
  -- locality
  obtain ⟨sL, hsL⟩ : ∃ sL : Finset (YangMills.Site (C.period p * C.denominator N)),
      sL = Finset.univ.biUnion fun xL : Fin n₁ → YangMills.Site (C.period p * C.denominator N) =>
        if φL xL = 0 then ∅ else Finset.univ.biUnion fun i =>
          (st (lL i)).image fun z => (fun j => (z j : ZMod (C.period p * C.denominator N).val)) +
            (xL i + bv) := ⟨_, rfl⟩
  obtain ⟨sR, hsR⟩ : ∃ sR : Finset (YangMills.Site (C.period p * C.denominator N)),
      sR = Finset.univ.biUnion fun xR : Fin n₂ → YangMills.Site (C.period p * C.denominator N) =>
        if φR xR = 0 then ∅ else Finset.univ.biUnion fun j =>
          (st (lR j)).image fun z => (fun k => (z k : ZMod (C.period p * C.denominator N).val)) +
            (xR j + bv) := ⟨_, rfl⟩
  have hlocL : PublicLocal g (C.period p * C.denominator N) sL IL := by
    intro V V' h
    refine Finset.sum_congr rfl fun xL _ => ?_
    by_cases hφ : φL xL = 0
    · rw [hφ, zero_mul, zero_mul]
    · congr 1
      refine publicLocal_mono g ?_ (publicLocal_prod g _ fun i => hst (lL i) N p (xL i + bv)) V V' h
      intro s hs
      rw [hsL]
      exact Finset.mem_biUnion.2 ⟨xL, Finset.mem_univ _, by rw [if_neg hφ]; exact hs⟩
  have hlocR : PublicLocal g (C.period p * C.denominator N) sR IR := by
    intro V V' h
    refine Finset.sum_congr rfl fun xR _ => ?_
    by_cases hφ : φR xR = 0
    · rw [hφ, zero_mul, zero_mul]
    · congr 1
      refine publicLocal_mono g ?_ (publicLocal_prod g _ fun j => hst (lR j) N p (xR j + bv)) V V' h
      intro s hs
      rw [hsR]
      exact Finset.mem_biUnion.2 ⟨xR, Finset.mem_univ _, by rw [if_neg hφ]; exact hs⟩
  have htL : ∀ s ∈ sL, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1 := by
    intro s hs
    rw [hsL] at hs
    obtain ⟨xL, -, hx⟩ := Finset.mem_biUnion.1 hs
    by_cases hφ : φL xL = 0
    · rw [if_pos hφ] at hx; exact absurd hx (Finset.notMem_empty _)
    rw [if_neg hφ] at hx
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hi
    have := hfL xL hφ i z hz
    rw [hcoord, val_shift_eq _ _ (by omega)]
    omega
  have htR : ∀ s ∈ sR, r + (m₁ + (d' + 1)) + 1 ≤ (s YangMills.timeAxis).val := by
    intro s hs
    rw [hsR] at hs
    obtain ⟨xR, -, hx⟩ := Finset.mem_biUnion.1 hs
    by_cases hφ : φR xR = 0
    · rw [if_pos hφ] at hx; exact absurd hx (Finset.notMem_empty _)
    rw [if_neg hφ] at hx
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hj
    have := hfR xR hφ j z hz
    rw [hcoord, val_shift_eq _ _ (by omega)]
    omega
  obtain ⟨FL, hFL, hFLK, FR, hFR, hFRK, hsum⟩ :=
    exists_gap_public_l g C hβ hr hl htL htR hlocL hlocR hmIL hmIR hbIL hbIR b
  refine ⟨_, _, FL, hFL, hFLK, FR, hFR, hFRK, ?_⟩
  -- identify the value
  have hval : momC C (C.beta N p) (fun V => IL V * IR V) =
      ∑ xL, ∑ xR, φL xL * φR xR *
        ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) * C.finiteMoment N p (Fin.append lL lR) (Fin.append xL xR)) := by
    have e1 : momC C (C.beta N p) (fun V => IL V * IR V) =
        momC C (C.beta N p) (fun W => I0L W * I0R W) := by
      rw [← momC_tshift C (C.beta N p) bv (fun W => I0L W * I0R W)]
      congr 1
      funext V
      simp only [htrL, htrR]
    rw [e1]
    have hmI0L : Measurable I0L := Finset.measurable_sum _ fun xL _ => measurable_const.mul (hmPL _)
    have hmI0R : Measurable I0R := Finset.measurable_sum _ fun xR _ => measurable_const.mul (hmPR _)
    have hbI0 : ∀ V, ‖I0L V * I0R V‖ ≤
        (∑ xL, ‖φL xL‖ * KPL xL) * ∑ xR, ‖φR xR‖ * KPR xR := fun V => by
      rw [norm_mul]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) ?_
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun xL _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hKPL _ V) (norm_nonneg _))
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun xR _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hKPR _ V) (norm_nonneg _))
      · exact Finset.sum_nonneg fun xL _ =>
          mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hKPL xL V))
    rw [momC_eq C hβ (I := fun W => I0L W * I0R W) (hmI0L.mul hmI0R) hbI0]
    have hterm : ∀ xL xR, (Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
        C.finiteMoment N p (Fin.append lL lR) (Fin.append xL xR) =
        ∫ V, ((Real.exp (-(C.beta N p) * YangMills.wilsonEnergy V) : ℝ) : ℂ) * (PL xL V * PR xR V)
          ∂(Measure.pi fun _ : YangMills.Site (C.period p * C.denominator N) × YangMills.Axis => C.haar) := by
      intro xL xR
      have hprod : ∀ V, (∏ i, C.insertion N p (Fin.append lL lR i) (Fin.append xL xR i) V) =
          PL xL V * PR xR V := fun V => by
        rw [Fin.prod_univ_add]
        simp only [Fin.append_left, Fin.append_right, hPL, hPR]
      rw [Zpub_mul_finiteMoment_prod g C hreg N p hβ]
      have := momC_eq C hβ (I := fun V => PL xL V * PR xR V) ((hmPL xL).mul (hmPR xR))
        (K := KPL xL * KPR xR) (fun V => by
        show ‖PL xL V * PR xR V‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul (hKPL xL V) (hKPR xR V) (norm_nonneg _) ((norm_nonneg _).trans (hKPL xL V)))
      unfold momC at this
      simp_rw [hprod]
      exact this
    have hint : ∀ xL xR, Integrable (fun V => ((Real.exp (-(C.beta N p) *
        YangMills.wilsonEnergy V) : ℝ) : ℂ) * (PL xL V * PR xR V))
        (Measure.pi fun _ : YangMills.Site (C.period p * C.denominator N) × YangMills.Axis => C.haar) := fun xL xR =>
      integrable_e_mul C hβ (I := fun V => PL xL V * PR xR V) ((hmPL xL).mul (hmPR xR))
        (K := KPL xL * KPR xR) (fun V => by
        show ‖PL xL V * PR xR V‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul (hKPL xL V) (hKPR xR V) (norm_nonneg _) ((norm_nonneg _).trans (hKPL xL V)))
    simp_rw [hterm]
    have eint : ∀ V, ((Real.exp (-(C.beta N p) * YangMills.wilsonEnergy V) : ℝ) : ℂ) *
        (I0L V * I0R V) = ∑ xL, ∑ xR, φL xL * φR xR *
          (((Real.exp (-(C.beta N p) * YangMills.wilsonEnergy V) : ℝ) : ℂ) * (PL xL V * PR xR V)) :=
      fun V => by
        show _ * ((∑ xL, φL xL * PL xL V) * (∑ xR, φR xR * PR xR V)) = _
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun xL _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xR _ => ?_
        ring
    simp_rw [eint]
    rw [integral_finsetSum _ fun xL _ => integrable_finsetSum _ fun xR _ =>
      (hint xL xR).const_mul _]
    refine Finset.sum_congr rfl fun xL _ => ?_
    rw [integral_finsetSum _ fun xR _ => (hint xL xR).const_mul _]
    refine Finset.sum_congr rfl fun xR _ => ?_
    rw [integral_const_mul]
  rw [← hval]
  exact hsum

end MassGapBridge.Public
