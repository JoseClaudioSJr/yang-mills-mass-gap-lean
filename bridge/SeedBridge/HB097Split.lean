import HB097Place

/-! # HB-097 (A.4): explicit `F_L`, `F_R` for smeared public observables

* `obsAt g l I a`: the slab observable read by the public observable `I` in the window at
  offset `a` (`I ∘ toPublic ∘ placeAt a`), on any public side `l`;
* `hasSum_trace_split_place`: the HB-094 three-block trace identity with these **explicit**
  observables (no existential);
* `sobs`: the smeared public observable `Σₓ w(x) Πᵢ I(labᵢ, xᵢ + c)` (finite sum), with
  measurability, bound and public locality on the union of the stencils of its support;
* `integral_sobs_mul`: `∫ sobs_L · sobs_R dW = Σ_{x_L,x_R} w_L w_R ⟨Π I⟩` (finite linearity;
  `wilsonLaw` is a finite measure, `isFiniteMeasure_wilsonLaw`);
* `smear_split`: `Zpub · Σ_{x_L,x_R} w_L(x_L) w_R(x_R) finiteMoment(x_L ++ x_R)
  = Σᵢ ⟪bᵢ, T^{r+1} A_{F_L} T^{m₀+1} A_{F_R} bᵢ⟫` with `F_L = obsAt (sobs_L) r`,
  `F_R = obsAt (sobs_R) (r+m₁+m₀+2)`. -/

set_option autoImplicit false

noncomputable section

namespace HB097

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  MassGapBridge MassGapBridge.Slab MassGapBridge.Public YangMillsMassGap.PublicBridge

section Meas

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ}

theorem measurable_placeAt {n : ℕ} (a : ℕ) {m : ℕ} :
    Measurable (placeAt (G := G) (S := S) (n := n) a (m := m)) := by
  refine measurable_pi_lambda _ fun ℓ => ?_
  by_cases h : a ≤ ℓ.site.1.val ∧ ℓ.site.1.val < a + (m + 2)
  · by_cases h0 : ℓ.dir = 0
    · by_cases hk : ℓ.site.1.val - a < m + 1
      · simp only [placeAt, dif_pos h, dif_pos h0, dif_pos hk]
        exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
      · simp only [placeAt, dif_pos h, dif_pos h0, dif_neg hk]
        exact measurable_const
    · simp only [placeAt, dif_pos h, dif_neg h0]
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [placeAt, dif_neg h]
    exact measurable_const

end Meas

section Split

variable (g : YangMills.GaugeGroup)

/-- The slab observable read by `I` in the window at offset `a` of the public torus of side `l`. -/
def obsAt (l : ℕ+) {E : Type*} (I : YangMills.Configuration g l → E) (a : ℕ) {m : ℕ} :
    SlabObs (toUGroup g) ![l.val, l.val, l.val] m → E :=
  fun y => I (toPublic g l (placeAt (n := l.val) a y))

theorem measurable_obsAt (l : ℕ+) {I : YangMills.Configuration g l → ℂ} (hI : Measurable I)
    (a : ℕ) {m : ℕ} : Measurable (obsAt g l I a (m := m)) :=
  (hI.comp (toPublic g l).measurable).comp (measurable_placeAt a)

/-- **Explicit three-block split trace.** As `HB096.hasSum_trace_split`, with the slab observables
given explicitly by `obsAt`. -/
theorem hasSum_trace_split_place (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    {r m₁ m₀ m₂ : ℕ} (hr : 1 ≤ r) (l : ℕ+) (hl : l = lw r (m₁ + ((m₀ + (m₂ + 1)) + 1)))
    {sL sR : Finset (YangMills.Site l)}
    (hsL : ∀ s ∈ sL, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1)
    (hsR : ∀ s ∈ sR, r + (m₁ + 1 + (m₀ + 1)) ≤ (s YangMills.timeAxis).val)
    {IL IR : YangMills.Configuration g l → ℂ}
    (hIL : PublicLocal g _ sL IL) (hIR : PublicLocal g _ sR IR)
    (hmL : Measurable IL) (hmR : Measurable IR) {KL KR : ℝ}
    (hKL : ∀ V, ‖IL V‖ ≤ KL) (hKR : ∀ V, ‖IR V‖ ≤ KR) {ι : Type*}
    (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g) ![l.val, l.val, l.val])) :
    HasSum (fun i => inner ℂ (b i)
        (((YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![l.val, l.val, l.val]) hβ) ^ (r + 1))
          (((slabOpC hβ (measurable_obsAt g l hmL r (m := m₁)) (fun _ => hKL _)).comp
            (((YangMillsMassGap.R5.transferOpG (toUGroup g)
              (S := ![l.val, l.val, l.val]) hβ) ^ (m₀ + 1)).comp
              (slabOpC hβ (measurable_obsAt g l hmR (r + (m₁ + 1 + (m₀ + 1))) (m := m₂))
                (fun _ => hKR _)))) (b i))))
      (((∫ V, ((IL * IR) V).re * Real.exp (-β * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ) +
        Complex.I * ((∫ V, ((IL * IR) V).im * Real.exp (-β * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ)) := by
  subst hl
  have hl2 : 2 ≤ (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val := by
    show 2 ≤ r + ((m₁ + ((m₀ + (m₂ + 1)) + 1)) + 2); omega
  have hs : ∀ s ∈ sL ∪ sR, r ≤ (s YangMills.timeAxis).val ∧
      (s YangMills.timeAxis).val ≤ r + (m₁ + ((m₀ + (m₂ + 1)) + 1)) + 1 := by
    intro s hs
    have hlt : (s YangMills.timeAxis).val < r + ((m₁ + ((m₀ + (m₂ + 1)) + 1)) + 2) :=
      ZMod.val_lt _
    rcases Finset.mem_union.1 hs with h | h
    · have := hsL s h; omega
    · have := hsR s h; omega
  have hK : ∀ V, ‖(IL * IR) V‖ ≤ KL * KR := fun V => by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hKL V) (hKR V) (norm_nonneg _) ((norm_nonneg _).trans (hKL V))
  have htr := hasSum_trace_public g C hβ hr hs (HB096.publicLocal_mul g hIL hIR) (hmL.mul hmR) hK b
  have e1 : obsAt g (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))) IL r (m := m₁) =
      fun y => IL (toPublic g _ (fillConfig r (m₁ + ((m₀ + (m₂ + 1)) + 1))
        (HB096.padHead m₁ y))) := funext fun y => by
    simp only [obsAt]
    rw [fill_padHead (by omega)]
    rfl
  have e2 : obsAt g (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))) IR (r + (m₁ + 1 + (m₀ + 1))) (m := m₂) =
      fun y => IR (toPublic g _ (fillConfig r (m₁ + ((m₀ + (m₂ + 1)) + 1))
        (HB096.padTail (m₁ + 1 + (m₀ + 1)) m₂ (by omega) y))) := funext fun y => by
    simp only [obsAt]
    rw [fill_padTail]
    rfl
  have hfac : (fun x => (IL * IR) (toPublic g (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1)))
      (fillConfig r (m₁ + ((m₀ + (m₂ + 1)) + 1)) x))) =
      prodObsC (obsAt g _ IL r (m := m₁))
        (prodObsC (fun _ : SlabObs (toUGroup g) ![(lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val,
          (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val, (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val] m₀ =>
            (1 : ℂ)) (obsAt g _ IR (r + (m₁ + 1 + (m₀ + 1))) (m := m₂))) := by
    rw [e1, e2]
    funext x
    exact HB096.fill_factor (fun U => IL (toPublic g (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))) U))
      (fun U => IR (toPublic g (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))) U))
      (fun U U' h => HB096.local_of_publicLocal g hl2 (by omega : 1 ≤ r) hsL hIL U U'
        fun ℓ h1 h2 h3 => h ℓ h1 h2 fun h0 => Nat.le_of_succ_le_succ (h3 h0))
      (fun U U' h => HB096.local_of_publicLocal g hl2 (by omega : 1 ≤ r + (m₁ + 1 + (m₀ + 1)))
        (b := r + (m₁ + ((m₀ + (m₂ + 1)) + 1)) + 1) (fun s hs => ⟨hsR s hs, by
          have hlt : (s YangMills.timeAxis).val < r + ((m₁ + ((m₀ + (m₂ + 1)) + 1)) + 2) :=
            ZMod.val_lt _
          omega⟩) hIR U U' fun ℓ h1 _ _ => h ℓ h1) x
  have hop : slabOpC hβ (((hmL.mul hmR).comp
        (toPublic g (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1)))).measurable).comp
        (measurable_fillConfig r (m₁ + ((m₀ + (m₂ + 1)) + 1)))) (fun _ => hK _) =
      (slabOpC hβ (measurable_obsAt g _ hmL r (m := m₁)) (fun _ => hKL _)).comp
        (((YangMillsMassGap.R5.transferOpG (toUGroup g)
          (S := ![(lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val, (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val,
            (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val]) hβ) ^ (m₀ + 1)).comp
          (slabOpC hβ (measurable_obsAt g _ hmR (r + (m₁ + 1 + (m₀ + 1))) (m := m₂))
            (fun _ => hKR _))) := by
    rw [← slabOpC_one hβ m₀, slabOpC_comp, slabOpC_comp]
    exact slabOpC_congr hβ hfac _ _ _ _
  rw [hop] at htr
  exact htr

/-! ## The Wilson law is a finite measure -/

theorem isFiniteMeasure_wilsonLaw (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    (l : ℕ+) : IsFiniteMeasure (YangMills.wilsonLaw g l β C.haar) := by
  haveI := C.probability
  have hZ := Zpub_pos g l C hβ
  have hint : Integrable (fun V : YangMills.Configuration g l =>
      Real.exp (-β * YangMills.wilsonEnergy V))
      (Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) := by
    by_contra h
    have h0 : Zpub g l C β = 0 := integral_undef h
    linarith
  show IsFiniteMeasure ((Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar).withDensity
    fun U => ENNReal.ofReal (Real.exp (-β * YangMills.wilsonEnergy U) /
      ∫ V, Real.exp (-β * YangMills.wilsonEnergy V)
        ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar)))
  exact isFiniteMeasure_withDensity_ofReal (hint.div_const _).hasFiniteIntegral

theorem integrable_wilsonLaw (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (l : ℕ+)
    {f : YangMills.Configuration g l → ℂ} (hf : Measurable f) {K : ℝ} (hK : ∀ V, ‖f V‖ ≤ K) :
    Integrable f (YangMills.wilsonLaw g l β C.haar) := by
  haveI := isFiniteMeasure_wilsonLaw g C hβ l
  exact Integrable.mono' (integrable_const K) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hK)

end Split

/-! ## Smeared public observables -/

section Smeared

variable {g : YangMills.GaugeGroup} (C : YangMills.WilsonFamily g)

/-- `Σₓ w(x) Πᵢ I(labᵢ, xᵢ + c)`. -/
def sobs (N p : ℕ) {n : ℕ} (lab : Fin n → C.Token)
    (w : (Fin n → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (c : YangMills.Site (C.period p * C.denominator N))
    (V : YangMills.Configuration g (C.period p * C.denominator N)) : ℂ :=
  ∑ x, w x * ∏ i, C.insertion N p (lab i) (x i + c) V

variable (hreg : YangMills.WilsonRegularity C)

include hreg in
theorem measurable_sobs (N p : ℕ) {n : ℕ} (lab : Fin n → C.Token)
    (w : (Fin n → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (c : YangMills.Site (C.period p * C.denominator N)) : Measurable (sobs C N p lab w c) :=
  Finset.measurable_sum _ fun x _ =>
    measurable_const.mul (measurable_prod_insertion g C hreg N p lab (fun i => x i + c))

include hreg in
theorem exists_bound_sobs (N p : ℕ) {n : ℕ} (lab : Fin n → C.Token)
    (w : (Fin n → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (c : YangMills.Site (C.period p * C.denominator N)) :
    ∃ K : ℝ, ∀ V, ‖sobs C N p lab w c V‖ ≤ K := by
  choose K hK using fun x : Fin n → YangMills.Site (C.period p * C.denominator N) =>
    exists_bound_prod_insertion g C hreg N p lab (fun i => x i + c)
  refine ⟨∑ x, ‖w x‖ * K x, fun V => (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hK x V) (norm_nonneg _)

/-- Sites read by `sobs`: the stencils of the insertions of the support of `w`. -/
def sobsSites (N p : ℕ) {n : ℕ} (st : C.Token → Finset (YangMills.Axis → ℤ)) (lab : Fin n → C.Token)
    (w : (Fin n → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (c : YangMills.Site (C.period p * C.denominator N)) :
    Finset (YangMills.Site (C.period p * C.denominator N)) :=
  (Finset.univ.filter fun x => w x ≠ 0).biUnion fun x => Finset.univ.biUnion fun i =>
    (st (lab i)).image fun z =>
      (fun j => (z j : ZMod (C.period p * C.denominator N).val)) + (x i + c)

theorem publicLocal_sobs (N p : ℕ) {n : ℕ} (st : C.Token → Finset (YangMills.Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : YangMills.Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    (lab : Fin n → C.Token) (w : (Fin n → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (c : YangMills.Site (C.period p * C.denominator N)) :
    PublicLocal g _ (sobsSites C N p st lab w c) (sobs C N p lab w c) := by
  intro V V' h
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hw : w x = 0
  · rw [hw, zero_mul, zero_mul]
  · congr 1
    have hloc := publicLocal_prod g (fun i => (st (lab i)).image fun z =>
      (fun j => (z j : ZMod (C.period p * C.denominator N).val)) + (x i + c))
      (fun i => hst (lab i) N p (x i + c))
    refine publicLocal_mono g ?_ hloc V V' h
    intro s hs
    exact Finset.mem_biUnion.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩, hs⟩

theorem mem_sobsSites {N p : ℕ} {n : ℕ} {st : C.Token → Finset (YangMills.Axis → ℤ)}
    {lab : Fin n → C.Token} {w : (Fin n → YangMills.Site (C.period p * C.denominator N)) → ℂ}
    {c : YangMills.Site (C.period p * C.denominator N)} {s : YangMills.Site (C.period p * C.denominator N)}
    (hs : s ∈ sobsSites C N p st lab w c) :
    ∃ x, w x ≠ 0 ∧ ∃ i, ∃ z ∈ st (lab i),
      s = (fun j => (z j : ZMod (C.period p * C.denominator N).val)) + (x i + c) := by
  obtain ⟨x, hx, hs⟩ := Finset.mem_biUnion.1 hs
  obtain ⟨i, -, hs⟩ := Finset.mem_biUnion.1 hs
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
  exact ⟨x, (Finset.mem_filter.1 hx).2, i, z, hz, rfl⟩

include hreg in
/-- **Finite linearity.** `∫ sobs_L · sobs_R dW = Σ_{x_L} Σ_{x_R} w_L w_R ⟨Πᵢ I(xᵢ + c)⟩`. -/
theorem integral_sobs_mul (N p : ℕ) (hβ : 0 ≤ C.beta N p) {a b : ℕ}
    (labL : Fin a → C.Token) (labR : Fin b → C.Token)
    (wL : (Fin a → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (wR : (Fin b → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (c : YangMills.Site (C.period p * C.denominator N)) :
    ∫ V, sobs C N p labL wL c V * sobs C N p labR wR c V
        ∂YangMills.wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar =
      ∑ xL, ∑ xR, wL xL * wR xR *
        C.finiteMoment N p (Fin.append labL labR) (fun k => Fin.append xL xR k + c) := by
  have hint : ∀ (xL : Fin a → YangMills.Site (C.period p * C.denominator N))
      (xR : Fin b → YangMills.Site (C.period p * C.denominator N)),
      Integrable (fun V => ∏ k, C.insertion N p (Fin.append labL labR k)
        (Fin.append xL xR k + c) V)
        (YangMills.wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) := by
    intro xL xR
    obtain ⟨K, hK⟩ := exists_bound_prod_insertion g C hreg N p (Fin.append labL labR)
      (fun k => Fin.append xL xR k + c)
    exact integrable_wilsonLaw g C hβ _ (measurable_prod_insertion g C hreg N p _ _) hK
  have hprod : ∀ (xL : Fin a → YangMills.Site (C.period p * C.denominator N))
      (xR : Fin b → YangMills.Site (C.period p * C.denominator N)) V,
      (∏ i, C.insertion N p (labL i) (xL i + c) V) * ∏ j, C.insertion N p (labR j) (xR j + c) V =
        ∏ k, C.insertion N p (Fin.append labL labR k) (Fin.append xL xR k + c) V := by
    intro xL xR V
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  have hexp : (fun V => sobs C N p labL wL c V * sobs C N p labR wR c V) =
      fun V => ∑ xL, ∑ xR, wL xL * wR xR *
        ∏ k, C.insertion N p (Fin.append labL labR k) (Fin.append xL xR k + c) V := by
    funext V
    simp only [sobs, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun xL _ => Finset.sum_congr rfl fun xR _ => ?_
    rw [← hprod]
    ring
  rw [hexp, integral_finset_sum _ fun xL _ => integrable_finset_sum _ fun xR _ =>
    (hint xL xR).const_mul _]
  refine Finset.sum_congr rfl fun xL _ => ?_
  rw [integral_finset_sum _ fun xR _ => (hint xL xR).const_mul _]
  refine Finset.sum_congr rfl fun xR _ => ?_
  rw [integral_const_mul]
  rfl

end Smeared

end HB097
