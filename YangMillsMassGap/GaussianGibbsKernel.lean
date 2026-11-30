import YangMillsMassGap.GaussianResidualLaw
import YangMillsMassGap.GibbsSpecification

/-!
# G4-D2: the Gaussian conditional kernel and the DLR equation (one finite volume)

For `X ∼ N(0, Q⁻¹)` on `I ⊕ B` (`gaussPrec Q`, `Q` positive definite) and boundary
values `b = X_B` (`bdry`), the kernel

  `γ(x, ·) = law of recon (bdry x) Y,  Y ∼ N(0, Q_II⁻¹)`,
  `recon b y = (y − K b, b)`,  `K = Q_II⁻¹ Q_IB`,

keeps the boundary coordinates of `x` and draws the interior from `N(−K x_B, Q_II⁻¹)`
(`gibbsKernel`). It is a Markov kernel, `x ↦ γ(x, S)` is measurable for the
boundary σ-algebra `outSigma = σ(X_B)`, and it satisfies the DLR equation

  `∫_A γ(x, S) dμ(x) = μ(A ∩ S)`  for `A ∈ σ(X_B)`, `S` Borel

(`gibbsKernel_isGibbs`, an instance of the existing `Gibbs.IsGibbsKernel`). Hence
`γ(·, S)` is a version of `μ[1_S | σ(X_B)]` (`gibbsKernel_condExp`, from
`IsGibbsKernel.condExp_indicator_ae_eq`, not re-proved here).

Proof of DLR: `x = recon (X_B x) (Y x)` with `Y = resid Q x` (`recon_resid`); `Y` is
independent of `X_B` (`indep_residual`, G4-A) and has law `N(0, Q_II⁻¹)` (`law_residual`,
G4-D1), so the joint law of `(Y, X_B)` is the product and Tonelli gives the identity.

Scope: one pair (interior `I`, boundary `B`) of one finite-dimensional Gaussian. No family
of volumes, no compatibility between volumes (that is D3), no infinite-volume statement.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace YangMillsMassGap.GaussianCond

variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]

/-- Boundary values `X_B`. -/
def bdry (x : EuclideanSpace ℝ (I ⊕ B)) : B → ℝ := fun t => x (Sum.inr t)

omit [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B] in
theorem measurable_bdry : Measurable (bdry (I := I) (B := B)) := by
  unfold bdry
  fun_prop

/-- The boundary σ-algebra `σ(X_B)`. -/
abbrev outSigma : MeasurableSpace (EuclideanSpace ℝ (I ⊕ B)) :=
  MeasurableSpace.comap (bdry (I := I) (B := B)) MeasurableSpace.pi

/-- Reconstruction from boundary values `b` and residual `y`: interior `y − K b`, boundary `b`. -/
def recon (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) (b : B → ℝ) (y : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ (I ⊕ B) :=
  WithLp.toLp 2 (Sum.elim (fun i => y i - ∑ c, regMat Q i c * b c) b)

omit [DecidableEq B] in
theorem bdry_recon (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) (b : B → ℝ) (y : EuclideanSpace ℝ I) :
    bdry (recon Q b y) = b := by
  funext t
  simp [bdry, recon]

omit [DecidableEq B] in
theorem continuous_recon (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) :
    Continuous fun p : (B → ℝ) × EuclideanSpace ℝ I => recon Q p.1 p.2 := by
  unfold recon
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  cases j with
  | inl i =>
    simp only [Sum.elim_inl]
    exact ((PiLp.continuous_apply 2 _ i).comp continuous_snd).sub
      (continuous_finsetSum _ fun c _ => continuous_const.mul ((continuous_apply c).comp
        continuous_fst))
  | inr c =>
    simp only [Sum.elim_inr]
    exact (continuous_apply c).comp continuous_fst

omit [DecidableEq B] in
theorem measurable_recon (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) (b : B → ℝ) :
    Measurable (recon Q b) :=
  ((continuous_recon Q).comp (continuous_const.prodMk continuous_id)).measurable

/-- `x = recon (X_B) (Y)`: every configuration is recovered from its boundary values and its
residual. -/
theorem recon_resid (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) (x : EuclideanSpace ℝ (I ⊕ B)) :
    recon Q (bdry x) (resid Q x) = x := by
  ext j
  cases j with
  | inl i =>
    simp only [recon, PiLp.toLp_apply, Sum.elim_inl, resid_apply, bdry, yvec, map_add,
      _root_.add_apply, he, hk]
    ring
  | inr c => simp [recon, bdry]

/-- The law `N(0, Q_II⁻¹)` of the residual. -/
abbrev resLaw (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) : Measure (EuclideanSpace ℝ I) :=
  multivariateGaussian 0 (Q.toBlocks₁₁⁻¹)

/-- Conditional law given boundary values `b`: `recon b` pushed forward from `N(0, Q_II⁻¹)`,
i.e. interior `∼ N(−K b, Q_II⁻¹)`, boundary `= b`. -/
def condLaw (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) : Kernel (B → ℝ) (EuclideanSpace ℝ (I ⊕ B)) where
  toFun b := (resLaw Q).map (recon Q b)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hS : MeasurableSet {p : (B → ℝ) × EuclideanSpace ℝ I | recon Q p.1 p.2 ∈ s} :=
      (continuous_recon Q).measurable hs
    have h : (fun b => (resLaw Q).map (recon Q b) s) =
        fun b => resLaw Q (Prod.mk b ⁻¹' {p : (B → ℝ) × EuclideanSpace ℝ I |
          recon Q p.1 p.2 ∈ s}) := by
      funext b
      exact Measure.map_apply (measurable_recon Q b) hs
    rw [h]
    exact measurable_measure_prodMk_left hS

omit [DecidableEq B] in
theorem condLaw_apply (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) (b : B → ℝ) {s : Set (EuclideanSpace ℝ (I ⊕ B))}
    (hs : MeasurableSet s) : condLaw Q b s = resLaw Q (recon Q b ⁻¹' s) :=
  Measure.map_apply (measurable_recon Q b) hs

instance (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) : IsMarkovKernel (condLaw Q) :=
  ⟨fun b => Measure.isProbabilityMeasure_map (measurable_recon Q b).aemeasurable⟩

/-- **The Gaussian conditional kernel** `γ(x, ·) = condLaw (X_B x)`. -/
def gibbsKernel (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) :
    Kernel (EuclideanSpace ℝ (I ⊕ B)) (EuclideanSpace ℝ (I ⊕ B)) :=
  (condLaw Q).comap bdry measurable_bdry

omit [DecidableEq B] in
theorem gibbsKernel_apply (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) (x : EuclideanSpace ℝ (I ⊕ B)) :
    gibbsKernel Q x = (multivariateGaussian 0 (Q.toBlocks₁₁⁻¹)).map (recon Q (bdry x)) :=
  rfl

instance (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) : IsMarkovKernel (gibbsKernel Q) := by
  unfold gibbsKernel
  infer_instance

omit [DecidableEq B] in
/-- The kernel does not move the boundary: `γ(x, {z | X_B z ≠ X_B x}) = 0`. -/
theorem gibbsKernel_bdry (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) (x : EuclideanSpace ℝ (I ⊕ B)) :
    gibbsKernel Q x {z | bdry z ≠ bdry x} = 0 := by
  have hs : MeasurableSet {z : EuclideanSpace ℝ (I ⊕ B) | bdry z ≠ bdry x} :=
    (measurableSet_singleton (bdry x)).compl.preimage measurable_bdry
  rw [gibbsKernel, Kernel.comap_apply, condLaw_apply Q _ hs]
  have : recon Q (bdry x) ⁻¹' {z | bdry z ≠ bdry x} = ∅ := by
    ext y
    simp [bdry_recon]
  rw [this, measure_empty]

omit [DecidableEq B] in
/-- `resid Q` is the coordinate map `Y` of G4-A, viewed in `EuclideanSpace ℝ I`. -/
theorem resid_eq_comp (Q : Matrix (I ⊕ B) (I ⊕ B) ℝ) :
    (resid Q : EuclideanSpace ℝ (I ⊕ B) → EuclideanSpace ℝ I) =
      (MeasurableEquiv.toLp 2 (I → ℝ)) ∘ fun x (s : I) => innerSL ℝ (yvec Q s) x := by
  funext x
  ext i
  simp [resid_apply]

theorem indep_resid_bdry {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) :
    IndepFun (resid Q) bdry (gaussPrec Q) := by
  rw [resid_eq_comp]
  exact (indep_residual hQ).comp (MeasurableEquiv.toLp 2 (I → ℝ)).measurable measurable_id

/-- The joint law of `(Y, X_B)` is `N(0, Q_II⁻¹) ⊗ law(X_B)`. -/
theorem map_resid_bdry {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) :
    (gaussPrec Q).map (fun x => (resid Q x, bdry x)) =
      (resLaw Q).prod ((gaussPrec Q).map bdry) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map (resid Q).continuous.aemeasurable
    measurable_bdry.aemeasurable).1 (indep_resid_bdry hQ), law_residual hQ]

/-- **G4-D2: DLR equation.** `gibbsKernel Q` is a Gibbs kernel for `N(0, Q⁻¹)` relative to the
boundary σ-algebra `σ(X_B)`. -/
theorem gibbsKernel_isGibbs {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) :
    Gibbs.IsGibbsKernel outSigma (gaussPrec Q) (gibbsKernel Q) where
  le := measurable_bdry.comap_le
  measurable_out S hS := by
    have h1 : Measurable[outSigma] (bdry (I := I) (B := B)) := Measurable.of_comap_le le_rfl
    exact (Kernel.measurable_coe (condLaw Q) hS).comp h1
  dlr A S hA hS := by
    obtain ⟨A', hA', rfl⟩ := hA
    set T : Set (EuclideanSpace ℝ I × (B → ℝ)) := {p | p.2 ∈ A' ∧ recon Q p.2 p.1 ∈ S}
      with hT
    have hrec : MeasurableSet ((fun p : EuclideanSpace ℝ I × (B → ℝ) => recon Q p.2 p.1) ⁻¹' S) :=
      ((continuous_recon Q).comp continuous_swap).measurable hS
    have hTm : MeasurableSet T := (measurable_snd hA').inter hrec
    have hpair : Measurable fun x => (resid Q x, bdry x) :=
      (resid Q).continuous.measurable.prodMk measurable_bdry
    -- `μ(A ∩ S)` through the joint law of `(Y, X_B)`
    have hset : bdry ⁻¹' A' ∩ S = (fun x => (resid Q x, bdry x)) ⁻¹' T := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, hT, Set.mem_setOf_eq, recon_resid]
    have hsec : ∀ b : B → ℝ, resLaw Q ((fun y => (y, b)) ⁻¹' T) =
        A'.indicator (fun b => condLaw Q b S) b := by
      intro b
      by_cases hb : b ∈ A'
      · rw [Set.indicator_of_mem hb, condLaw_apply Q b hS]
        congr 1
        ext y
        simp [hT, hb]
      · rw [Set.indicator_of_notMem hb]
        have : (fun y => (y, b)) ⁻¹' T = ∅ := by
          ext y
          simp [hT, hb]
        rw [this, measure_empty]
    rw [hset, ← Measure.map_apply hpair hTm, map_resid_bdry hQ, Measure.prod_apply_symm hTm]
    simp_rw [hsec]
    rw [lintegral_indicator hA', setLIntegral_map hA' (Kernel.measurable_coe _ hS)
      measurable_bdry]
    rfl

/-- `γ(·, S)` is a version of `𝔼[1_S | σ(X_B)]` (from `IsGibbsKernel.condExp_indicator_ae_eq`). -/
theorem gibbsKernel_condExp {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef)
    {S : Set (EuclideanSpace ℝ (I ⊕ B))} (hS : MeasurableSet S) :
    (fun x => (gibbsKernel Q x S).toReal) =ᵐ[gaussPrec Q]
      (gaussPrec Q)[S.indicator (fun _ => (1 : ℝ)) | outSigma] :=
  (gibbsKernel_isGibbs hQ).condExp_indicator_ae_eq hS

/-- Invariance `μ γ = μ` (from `IsGibbsKernel.stationary`). -/
theorem gibbsKernel_stationary {Q : Matrix (I ⊕ B) (I ⊕ B) ℝ} (hQ : Q.PosDef) :
    (gaussPrec Q).bind (gibbsKernel Q) = gaussPrec Q :=
  (gibbsKernel_isGibbs hQ).stationary

end YangMillsMassGap.GaussianCond
