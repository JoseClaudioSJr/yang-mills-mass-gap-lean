import MassGapBridge.InsertionMoment
set_option autoImplicit false
open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5 ComplexConjugate
noncomputable section
namespace MassGapBridge.Slab
variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}
local notation "SConfig" => YangMillsMassGap.R5.SConfigG G
local notation "sHaar" => YangMillsMassGap.R5.sHaarG G
local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G
local notation "TConfig" => YangMillsMassGap.R5.TConfigG G
local notation "tHaar" => YangMillsMassGap.R5.tHaarG G
local notation "sAction" => YangMillsMassGap.R5.sActionG G
local notation "slabWeight" => slabWeightG G
local notation "slabKer" => slabKerG G
local notation "slices" => YangMillsMassGap.R5.slicesG G
local notation "transferOp" => YangMillsMassGap.R5.transferOpG G
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- **Adjoint of a real integral operator**: `⟪T_k f, g⟫ = ⟪f, T_{k∘swap} g⟫`. -/
theorem inner_kOp_swap {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ}
    (hC : ∀ p, |k p| ≤ C) (f g : SliceHilbert S) :
    inner ℂ (kOp hk hC f) g =
      inner ℂ f (kOp (hk.comp measurable_swap) (fun p => hC p.swap) g) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary _))
  have hf := integrable_slice (G := G) (S := S) f
  have hg := integrable_slice (G := G) (S := S) g
  set H : SConfig S × SConfig S → ℂ := fun q => conj ((k (q.1, q.2) : ℂ) * f q.2) * g q.1 with hH
  have hHm : AEStronglyMeasurable H ((YangMillsMassGap.R5.sHaarG G (S := S)).prod
      (YangMillsMassGap.R5.sHaarG G (S := S))) := by
    have hk' : AEStronglyMeasurable (fun q : SConfig S × SConfig S => (k (q.1, q.2) : ℂ))
        ((YangMillsMassGap.R5.sHaarG G (S := S)).prod (YangMillsMassGap.R5.sHaarG G (S := S))) :=
      (Complex.measurable_ofReal.comp hk).aestronglyMeasurable
    exact ((hk'.mul hf.aestronglyMeasurable.comp_snd).star).mul hg.aestronglyMeasurable.comp_fst
  have hHi : Integrable H ((YangMillsMassGap.R5.sHaarG G (S := S)).prod
      (YangMillsMassGap.R5.sHaarG G (S := S))) := by
    refine Integrable.mono' (((hg.norm.mul_prod hf.norm)).const_mul C) hHm
      (Filter.Eventually.of_forall fun q => ?_)
    show ‖conj ((k (q.1, q.2) : ℂ) * f q.2) * g q.1‖ ≤ C * (‖g q.1‖ * ‖f q.2‖)
    rw [norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := hC (q.1, q.2)
    nlinarith [norm_nonneg (f q.2), norm_nonneg (g q.1), mul_nonneg (norm_nonneg (f q.2)) (norm_nonneg (g q.1)), abs_nonneg (k (q.1, q.2))]
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hL : ∫ x, inner ℂ ((kOp hk hC f) x) (g x) ∂(YangMillsMassGap.R5.sHaarG G (S := S)) =
      ∫ x, ∫ y, H (x, y) ∂(YangMillsMassGap.R5.sHaarG G (S := S)) ∂(YangMillsMassGap.R5.sHaarG G (S := S)) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_kOp hk hC f] with x hx
    rw [hx, RCLike.inner_apply', hH]
    simp only
    rw [integral_mul_const, integral_conj]
    rfl
  have hR : ∫ y, inner ℂ (f y) ((kOp (hk.comp measurable_swap) (fun p => hC p.swap) g) y)
        ∂(YangMillsMassGap.R5.sHaarG G (S := S)) =
      ∫ y, ∫ x, H (x, y) ∂(YangMillsMassGap.R5.sHaarG G (S := S)) ∂(YangMillsMassGap.R5.sHaarG G (S := S)) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_kOp (hk.comp measurable_swap) (fun p => hC p.swap) g] with y hy
    rw [hy, RCLike.inner_apply']
    unfold applyK
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hH, Function.comp, Prod.swap, map_mul, Complex.conj_ofReal]
    ring
  rw [hL, hR]
  exact integral_integral_swap hHi

/-! ## Time reflection of a slab -/

/-- Reversed and inverted temporal layers: `(ΘW)_j(y) = W_{m-j}(y)⁻¹`. -/
def thetaW {m : ℕ} (W : Fin (m + 1) → TConfig S) : Fin (m + 1) → TConfig S :=
  fun j y => (W (Fin.rev j) y)⁻¹

/-- Time reflection of the slab variables: slices reversed, temporal links reversed and inverted. -/
def thetaObs {m : ℕ} (x : SlabObs G S m) : SlabObs G S m :=
  (fun j => x.1 (Fin.rev j), thetaW x.2)

theorem rho_inv (β : ℝ) (V V' : SConfig S) (W : TConfig S) :
    rho β V' (fun y => (W y)⁻¹) V = rho β V W V' := by
  unfold rho
  have ht : tAction V' V (fun y => (W y)⁻¹) = tAction V V' W := by
    simp only [tAction, tTerm_inv]
  rw [ht, mul_comm (Real.exp (-(β / 2) * sAction V'))]

theorem slabWeight_theta (β : ℝ) {m : ℕ} (V : Fin (m + 2) → SConfig S)
    (W : Fin (m + 1) → TConfig S) :
    slabWeight β (fun j => V (Fin.rev j)) (thetaW W) = slabWeight β V W := by
  unfold slabWeightG thetaW
  simp only [Fin.rev_castSucc, Fin.rev_succ]
  simp_rw [rho_inv]
  exact Fintype.prod_equiv Fin.revPerm _ _ fun t => rfl

omit [∀ k, NeZero (S k)] in
theorem path_rev {m : ℕ} (a : SConfig S) (z : Fin m → SConfig S) (b : SConfig S) :
    (fun j => path a z b (Fin.rev j)) = path b (fun j => z (Fin.rev j)) a := by
  funext j
  induction j using Fin.cases with
  | zero =>
    rw [Fin.rev_zero, path_zero]
    exact path_last a z b
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.rev_succ, Fin.rev_last, Fin.castSucc_zero, path_zero]
      exact (path_last b _ a).symm
    | cast k =>
      rw [Fin.rev_succ, Fin.rev_castSucc, ← Fin.succ_castSucc]
      show (Fin.snoc z b : Fin (m + 1) → SConfig S) (Fin.rev k).castSucc =
        (Fin.snoc (fun j => z (Fin.rev j)) a : Fin (m + 1) → SConfig S) k.castSucc
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

theorem measurePreserving_rev_pi {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (fun z : Fin k → X => fun j => z (Fin.rev j))
      (Measure.pi fun _ : Fin k => μ) (Measure.pi fun _ : Fin k => μ) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin k => μ) (Fin.revPerm (n := k))
  convert h using 1
  funext z
  funext j
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft', Fin.revPerm]

theorem measurePreserving_thetaW (m : ℕ) :
    MeasurePreserving (thetaW (G := G) (S := S) (m := m))
      (Measure.pi fun _ : Fin (m + 1) => tHaar) (Measure.pi fun _ : Fin (m + 1) => tHaar) := by
  have hinv : MeasurePreserving (fun W : TConfig S => fun y => (W y)⁻¹) tHaar tHaar :=
    ⟨measurable_pi_lambda _ fun y => (measurable_pi_apply y).inv, tHaar_map_inv⟩
  have hpi := measurePreserving_pi (fun _ : Fin (m + 1) => tHaar) (fun _ : Fin (m + 1) => tHaar)
    (fun _ => hinv)
  exact hpi.comp (measurePreserving_rev_pi tHaar (m + 1))

/-- **Reflection of the slab kernel**: `k_{F∘Θ}(a, b) = k_F(b, a)`. -/
theorem slabKer_reflect (β : ℝ) {m : ℕ} {F : SlabObs G S m → ℝ} (hF : Measurable F)
    (a b : SConfig S) : slabKer β (F ∘ thetaObs) (a, b) = slabKer β F (b, a) := by
  have hΦ : MeasurePreserving (fun z : SlabVar G S m => ((fun j => z.1 (Fin.rev j)), thetaW z.2))
      (slabMeasureG G (S := S) m) (slabMeasureG G (S := S) m) := by
    unfold slabMeasureG
    exact (measurePreserving_rev_pi sHaar m).prod (measurePreserving_thetaW m)
  have hpt : ∀ z : SlabVar G S m,
      (F ∘ thetaObs) (path a z.1 b, z.2) * slabWeight β (path a z.1 b) z.2 =
        (fun z' : SlabVar G S m => F (path b z'.1 a, z'.2) * slabWeight β (path b z'.1 a) z'.2)
          ((fun j => z.1 (Fin.rev j)), thetaW z.2) := fun z => by
    simp only [Function.comp, thetaObs]
    rw [path_rev, ← slabWeight_theta β (path a z.1 b) z.2, path_rev]
  unfold slabKerG
  simp_rw [hpt]
  have hg : Measurable fun z' : SlabVar G S m => F (path b z'.1 a, z'.2) * slabWeight β (path b z'.1 a) z'.2 :=
    (measurable_slabIntegrand (G := G) (S := S) β hF).comp
      ((measurable_const : Measurable fun _ : SlabVar G S m => (b, a)).prodMk measurable_id)
  have key := integral_map hΦ.measurable.aemeasurable
    (by rw [hΦ.map_eq]; exact hg.aestronglyMeasurable)
  rw [hΦ.map_eq] at key
  exact key.symm

omit [∀ k, NeZero (S k)] in
theorem measurable_thetaObs (m : ℕ) : Measurable (thetaObs (G := G) (S := S) (m := m)) := by
  unfold thetaObs thetaW
  refine (measurable_pi_lambda _ fun j => (measurable_pi_apply _).comp measurable_fst).prodMk ?_
  refine measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun y => ?_
  have h : Measurable fun c : SlabObs G S m => c.2 (Fin.rev j) y :=
    (measurable_pi_apply y).comp ((measurable_pi_apply (Fin.rev j)).comp measurable_snd)
  exact h.inv

/-- **`A_{F∘Θ} = A_F*`** for real slab observables, on every finite lattice. -/
theorem slabOp_reflect {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    slabOp hβ (hF.comp (measurable_thetaObs m)) (fun x => hC (thetaObs x)) =
      ContinuousLinearMap.adjoint (slabOp hβ hF hC) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  have hk := measurable_slabKer (G := G) (S := S) β hF
  have hb := abs_slabKer_le (G := G) (S := S) hβ hC
  have e1 : slabOp hβ (hF.comp (measurable_thetaObs m)) (fun x => hC (thetaObs x)) =
      kOp (hk.comp measurable_swap) (fun p => hb p.swap) :=
    kOp_congr (funext fun p => slabKer_reflect β hF p.1 p.2) _ _ _ _
  rw [e1, inner_kOp_swap]
  exact congrArg (inner ℂ f) (congrArg (fun A => A g) (kOp_congr rfl _ _ _ _))

/-! ## Complex slab observables -/

theorem kOp_neg {k : SConfig S × SConfig S → ℝ} (hk : Measurable k) {C : ℝ} (hC : ∀ p, |k p| ≤ C) :
    kOp hk.neg (fun p => (abs_neg (k p)).le.trans (hC p) : ∀ p, |(-k) p| ≤ C) = -kOp hk hC := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_kOp hk.neg (fun p => (abs_neg (k p)).le.trans (hC p) : ∀ p, |(-k) p| ≤ C) f,
    Lp.coeFn_neg (kOp hk hC f), coeFn_kOp hk hC f] with V e en e1
  show (kOp hk.neg _ f) V = (-(kOp hk hC f)) V
  rw [e, en, Pi.neg_apply, e1]
  unfold applyK
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
  simp only [Pi.neg_apply, Complex.ofReal_neg, neg_mul]

omit [∀ k, NeZero (S k)] in
theorem abs_re_le_of {m : ℕ} {F : SlabObs G S m → ℂ} {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    ∀ x, |(F x).re| ≤ C := fun x => (Complex.abs_re_le_norm _).trans (hC x)

omit [∀ k, NeZero (S k)] in
theorem abs_im_le_of {m : ℕ} {F : SlabObs G S m → ℂ} {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    ∀ x, |(F x).im| ≤ C := fun x => (Complex.abs_im_le_norm _).trans (hC x)

/-- **Complex slab operator** `A_F = A_{Re F} + i A_{Im F}`. -/
def slabOpC {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) : SliceHilbert S →L[ℂ] SliceHilbert S :=
  slabOp hβ (Complex.measurable_re.comp hF) (abs_re_le_of hC) +
    Complex.I • slabOp hβ (Complex.measurable_im.comp hF) (abs_im_le_of hC)

/-- `‖A_F‖ ≤ 2C` on each finite lattice. -/
theorem norm_slabOpC_le {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℂ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) : ‖slabOpC hβ hF hC‖ ≤ 2 * C := by
  unfold slabOpC
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  linarith [norm_slabOp_le hβ (Complex.measurable_re.comp hF) (abs_re_le_of hC),
    norm_slabOp_le hβ (Complex.measurable_im.comp hF) (abs_im_le_of hC)]

omit [∀ k, NeZero (S k)] in
theorem norm_reflect_le {m : ℕ} {F : SlabObs G S m → ℂ} {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    ∀ x, ‖((starRingEnd ℂ ∘ F) ∘ thetaObs) x‖ ≤ C := fun x => by
  simp only [Function.comp_apply, RCLike.norm_conj]
  exact hC _

/-- **`A_{Θ F} = A_F*`** for complex slab observables, with `(ΘF)(x) = conj F(Θx)`: the
time reflection includes the order reversal of the slices, the inversion of the temporal links
and complex conjugation. -/
theorem slabOpC_reflect {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    slabOpC hβ ((Complex.continuous_conj.measurable.comp hF).comp (measurable_thetaObs m))
        (norm_reflect_le hC) =
      ContinuousLinearMap.adjoint (slabOpC hβ hF hC) := by
  have hre := Complex.measurable_re.comp hF
  have him := Complex.measurable_im.comp hF
  have e1 : slabOp hβ (Complex.measurable_re.comp
        ((Complex.continuous_conj.measurable.comp hF).comp (measurable_thetaObs m)))
        (abs_re_le_of (F := (starRingEnd ℂ ∘ F) ∘ thetaObs) (norm_reflect_le hC)) =
      slabOp hβ (hre.comp (measurable_thetaObs m)) (fun x => abs_re_le_of hC (thetaObs x)) :=
    kOp_congr (by
      funext p
      unfold slabKerG
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp [Function.comp]) _ _ _ _
  have e2 : slabOp hβ (Complex.measurable_im.comp
        ((Complex.continuous_conj.measurable.comp hF).comp (measurable_thetaObs m)))
        (abs_im_le_of (F := (starRingEnd ℂ ∘ F) ∘ thetaObs) (norm_reflect_le hC)) =
      -slabOp hβ (him.comp (measurable_thetaObs m)) (fun x => abs_im_le_of hC (thetaObs x)) := by
    unfold slabOp
    rw [← kOp_neg]
    refine kOp_congr ?_ _ _ _ _
    funext p
    unfold slabKerG
    rw [Pi.neg_apply, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp [Function.comp]
  unfold slabOpC
  rw [e1, e2, slabOp_reflect hβ hre (abs_re_le_of hC), slabOp_reflect hβ him (abs_im_le_of hC),
    map_add, map_smulₛₗ]
  simp only [Complex.conj_I, smul_neg, neg_smul]

/-- **Moment identity for complex slab observables**: in any Hilbert basis,
`Σ_i ⟪b_i, T^{r+1} A_F b_i⟫ = ∫ Re F e^{-βS} + i ∫ Im F e^{-βS}` on the torus of time extent
`r + m + 2`, with `F` placed at times `r, …, r+m+1`. -/
theorem hasSum_trace_torus_slabC {β : ℝ} (hβ : 0 ≤ β) {m r : ℕ} {F : SlabObs G S m → ℂ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => inner ℂ (b i) (((transferOp hβ) ^ (r + 1)) (slabOpC hβ hF hC (b i))))
      (((∫ U, placeG G r (Complex.re ∘ F) (slices U) * boltz β U
          ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) : ℝ) : ℂ) +
        Complex.I * ((∫ U, placeG G r (Complex.im ∘ F) (slices U) * boltz β U
          ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) : ℝ) : ℂ)) := by
  have hre := hasSum_trace_torus_slab (r := r) hβ (Complex.measurable_re.comp hF) (abs_re_le_of hC) b
  have him := (hasSum_trace_torus_slab (r := r) hβ (Complex.measurable_im.comp hF)
    (abs_im_le_of hC) b).mul_left Complex.I
  convert hre.add him using 1
  funext i
  unfold slabOpC
  rw [add_apply, map_add, inner_add_right, smul_apply,
    map_smul, inner_smul_right]
end MassGapBridge.Slab
