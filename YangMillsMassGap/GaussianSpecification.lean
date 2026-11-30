import YangMillsMassGap.GaussianGibbsKernel
import YangMillsMassGap.GibbsCompatibility

/-!
# G4-D3: the Gaussian kernels of all regions, and their compatibility

Fix a finite index set `V` and `Q` positive definite on `V`; `μ = N(0, Q⁻¹)` (`gaussV Q`)
on `EuclideanSpace ℝ V`. For a region `Λ : Finset V`:

* `outside Λ = σ(x_v : v ∉ Λ)`, and `Λ ⊆ Δ → outside Δ ≤ outside Λ` (`outside_anti`);
* `regionKernel Q Λ`: split `V = Λ ⊕ Λᶜ` (`split`), reindex (`reidx`, a linear isometry),
  apply the D2 kernel of `Q.submatrix split split` (`Qreg`), and reindex back. It keeps the
  coordinates outside `Λ` and draws those in `Λ` from the Gaussian conditional law;
* `map_reidx`: the reindexed `μ` is `N(0, (Qreg Q Λ)⁻¹)` (`IsGaussian.ext`);
* `regionKernel_isGibbs`: DLR for `μ` relative to `outside Λ` (D2 transported along the
  reindexing, `IsGibbsKernel.transport`).

**Compatibility** (`region_compat`, `region_compat_op`): for `Λ ⊆ Δ`, with the convention of
`GibbsCompatibility` (first resample `Δ`, then `Λ`; kernel `γ_Λ ∘ₖ γ_Δ`),

  `γ_Λ ∘ₖ γ_Δ = γ_Δ`  as measures, outside one `μ`-null set,

and `(Γ_Δ Γ_Λ) f = Γ_Δ f` for every measurable `f ≥ 0`, outside the same null set.

The regions all live inside one fixed finite `V`, for one fixed `Q`: this is a consistent
family of finite-volume kernels for one finite-dimensional Gaussian, not an
infinite-volume specification, and nothing is said about thermodynamic limits.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace YangMillsMassGap

namespace Gibbs

/-- **Transport of the DLR condition** along a measurable equivalence `T : Ω ≃ᵐ Ω'`. -/
theorem IsGibbsKernel.transport {Ω Ω' : Type*} [MeasurableSpace Ω] {mO' : MeasurableSpace Ω'}
    [MeasurableSpace Ω'] (T : Ω ≃ᵐ Ω') {μ : Measure Ω} {K' : Kernel Ω' Ω'}
    (hK : IsGibbsKernel mO' (μ.map T) K') :
    IsGibbsKernel (mO'.comap T) μ ((K'.comap T T.measurable).map T.symm) where
  le := (MeasurableSpace.comap_mono hK.le).trans T.measurable.comap_le
  measurable_out B hB := by
    have h1 : @Measurable Ω Ω' (mO'.comap T) mO' T := Measurable.of_comap_le le_rfl
    have h2 : @Measurable Ω' ℝ≥0∞ mO' _ (fun y => K' y (T.symm ⁻¹' B)) :=
      hK.measurable_out _ (T.symm.measurable hB)
    have heq : (fun x => (K'.comap T T.measurable).map T.symm x B) =
        fun x => K' (T x) (T.symm ⁻¹' B) := by
      funext x
      rw [Kernel.map_apply' _ T.symm.measurable _ hB, Kernel.comap_apply]
    rw [heq]
    exact h2.comp h1
  dlr A B hA hB := by
    obtain ⟨A', hA', rfl⟩ := hA
    have hB' : MeasurableSet (T.symm ⁻¹' B) := T.symm.measurable hB
    have heq : ∀ x, (K'.comap T T.measurable).map T.symm x B = K' (T x) (T.symm ⁻¹' B) := by
      intro x
      rw [Kernel.map_apply' _ T.symm.measurable _ hB, Kernel.comap_apply]
    simp_rw [heq]
    have hmapint : ∫⁻ y in A', K' y (T.symm ⁻¹' B) ∂(μ.map T) =
        ∫⁻ x in T ⁻¹' A', K' (T x) (T.symm ⁻¹' B) ∂μ :=
      setLIntegral_map (hK.le A' hA') (Kernel.measurable_coe K' hB') T.measurable
    rw [← hmapint, hK.dlr A' _ hA' hB',
      Measure.map_apply T.measurable ((hK.le A' hA').inter hB')]
    congr 1
    ext x
    simp

end Gibbs

namespace GaussianSpec

open Gibbs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `N(0, Q⁻¹)` on `EuclideanSpace ℝ V`. -/
abbrev gaussV (Q : Matrix V V ℝ) : Measure (EuclideanSpace ℝ V) := multivariateGaussian 0 Q⁻¹

/-- The splitting `V ≃ Λ ⊕ Λᶜ`. -/
def split (Λ : Finset V) : {v // v ∈ Λ} ⊕ {v // v ∉ Λ} ≃ V := Equiv.sumCompl (· ∈ Λ)

/-- The precision in the order `Λ ⊕ Λᶜ`. -/
def Qreg (Q : Matrix V V ℝ) (Λ : Finset V) :
    Matrix ({v // v ∈ Λ} ⊕ {v // v ∉ Λ}) ({v // v ∈ Λ} ⊕ {v // v ∉ Λ}) ℝ :=
  Q.submatrix (split Λ) (split Λ)

theorem Qreg_posDef {Q : Matrix V V ℝ} (hQ : Q.PosDef) (Λ : Finset V) : (Qreg Q Λ).PosDef :=
  hQ.submatrix (split Λ).injective

/-- Reindexing `x ↦ x ∘ split Λ`, a linear isometry. -/
def reidx (Λ : Finset V) :
    EuclideanSpace ℝ V ≃ₗᵢ[ℝ] EuclideanSpace ℝ ({v // v ∈ Λ} ⊕ {v // v ∉ Λ}) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (split Λ).symm

/-- The reindexing as a continuous linear map. -/
def reidxL (Λ : Finset V) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ ({v // v ∈ Λ} ⊕ {v // v ∉ Λ}) :=
  (reidx Λ).toContinuousLinearEquiv

omit [DecidableEq V] in
theorem reidxL_apply (Λ : Finset V) (x : EuclideanSpace ℝ V) (j : {v // v ∈ Λ} ⊕ {v // v ∉ Λ}) :
    reidxL Λ x j = x (split Λ j) := by
  simp [reidxL, reidx, Equiv.piCongrLeft'_apply]

/-- **The reindexed Gaussian**: `(reidx Λ)_* N(0, Q⁻¹) = N(0, (Qreg Q Λ)⁻¹)`. -/
theorem map_reidx {Q : Matrix V V ℝ} (hQ : Q.PosDef) (Λ : Finset V) :
    (gaussV Q).map (reidxL Λ) = GaussianCond.gaussPrec (Qreg Q Λ) := by
  have hS : ((Qreg Q Λ)⁻¹).PosSemidef := (Qreg_posDef hQ Λ).inv.posSemidef
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id]
    simp [gaussV]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis
      (EuclideanSpace.basisFun ({v // v ∈ Λ} ⊕ {v // v ∉ Λ}) ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covariance_map]
    · have h (k : {v // v ∈ Λ} ⊕ {v // v ∉ Λ}) :
          (fun u => ⟪(EuclideanSpace.basisFun ({v // v ∈ Λ} ⊕ {v // v ∉ Λ}) ℝ).toBasis k, u⟫) ∘
            reidxL Λ = fun x : EuclideanSpace ℝ V => x (split Λ k) := by
        funext x
        simp [EuclideanSpace.basisFun_inner, reidxL_apply]
      simp_rw [h, covariance_eval_multivariateGaussian hQ.inv.posSemidef,
        covarianceBilin_multivariateGaussian hS]
      simp [EuclideanSpace.basisFun_apply, Qreg, Matrix.inv_submatrix_equiv]
    any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
    · exact (reidxL Λ).continuous.aemeasurable

/-- The reindexing as a measurable equivalence. -/
def reidxM (Λ : Finset V) :
    EuclideanSpace ℝ V ≃ᵐ EuclideanSpace ℝ ({v // v ∈ Λ} ⊕ {v // v ∉ Λ}) :=
  (reidx Λ).toHomeomorph.toMeasurableEquiv

omit [DecidableEq V] in
theorem coe_reidxM (Λ : Finset V) :
    (reidxM Λ : EuclideanSpace ℝ V → EuclideanSpace ℝ ({v // v ∈ Λ} ⊕ {v // v ∉ Λ})) =
      reidxL Λ :=
  rfl

/-- Coordinates outside `Λ`. -/
def outF (Λ : Finset V) (x : EuclideanSpace ℝ V) : {v // v ∉ Λ} → ℝ := fun t => x t.1

/-- The outside σ-algebra `σ(x_v : v ∉ Λ)`. -/
abbrev outside (Λ : Finset V) : MeasurableSpace (EuclideanSpace ℝ V) :=
  MeasurableSpace.comap (outF Λ) MeasurableSpace.pi

omit [Fintype V] [DecidableEq V] in
/-- `Λ ⊆ Δ`: what lies outside `Δ` lies outside `Λ`. -/
theorem outside_anti {Λ Δ : Finset V} (h : Λ ⊆ Δ) : outside Δ ≤ outside Λ := by
  have hr : Measurable fun (y : {v // v ∉ Λ} → ℝ) (t : {v // v ∉ Δ}) =>
      y ⟨t.1, fun hm => t.2 (h hm)⟩ :=
    measurable_pi_lambda _ fun t => measurable_pi_apply _
  have hΛ : Measurable[outside Λ] (outF Λ) := Measurable.of_comap_le le_rfl
  exact (hr.comp hΛ).comap_le

omit [DecidableEq V] in
theorem outside_eq (Λ : Finset V) :
    outside Λ = MeasurableSpace.comap (reidxM Λ) GaussianCond.outSigma := by
  rw [GaussianCond.outSigma, MeasurableSpace.comap_comp]
  congr 1
  funext x t
  simp [outF, GaussianCond.bdry, coe_reidxM, reidxL_apply, split]

/-- **Kernel of the region `Λ`**: keep `x` outside `Λ`, draw `x_Λ` from the Gaussian
conditional law (D2 kernel in the coordinates `Λ ⊕ Λᶜ`). -/
def regionKernel (Q : Matrix V V ℝ) (Λ : Finset V) :
    Kernel (EuclideanSpace ℝ V) (EuclideanSpace ℝ V) :=
  ((GaussianCond.gibbsKernel (Qreg Q Λ)).comap (reidxM Λ) (reidxM Λ).measurable).map
    (reidxM Λ).symm

theorem regionKernel_apply (Q : Matrix V V ℝ) (Λ : Finset V) (x : EuclideanSpace ℝ V) :
    regionKernel Q Λ x =
      (GaussianCond.gibbsKernel (Qreg Q Λ) (reidxM Λ x)).map (reidxM Λ).symm := by
  rw [regionKernel, Kernel.map_apply _ (reidxM Λ).symm.measurable, Kernel.comap_apply]

instance (Q : Matrix V V ℝ) (Λ : Finset V) : IsMarkovKernel (regionKernel Q Λ) :=
  Kernel.IsMarkovKernel.map _ (reidxM Λ).symm.measurable

/-- **DLR for every region.** -/
theorem regionKernel_isGibbs {Q : Matrix V V ℝ} (hQ : Q.PosDef) (Λ : Finset V) :
    IsGibbsKernel (outside Λ) (gaussV Q) (regionKernel Q Λ) := by
  have hmap : (gaussV Q).map (reidxM Λ) = GaussianCond.gaussPrec (Qreg Q Λ) := by
    rw [coe_reidxM]
    exact map_reidx hQ Λ
  have h := GaussianCond.gibbsKernel_isGibbs (Qreg_posDef hQ Λ)
  rw [← hmap] at h
  rw [outside_eq]
  exact IsGibbsKernel.transport (reidxM Λ) h

/-- **G4-D3: compatibility** (`Λ ⊆ Δ`; first `Δ`, then `Λ`): `γ_Λ ∘ₖ γ_Δ = γ_Δ` as measures,
outside one `μ`-null set. -/
theorem region_compat {Q : Matrix V V ℝ} (hQ : Q.PosDef) {Λ Δ : Finset V} (h : Λ ⊆ Δ) :
    ∀ᵐ x ∂gaussV Q, (regionKernel Q Λ ∘ₖ regionKernel Q Δ) x = regionKernel Q Δ x :=
  (regionKernel_isGibbs hQ Δ).comp_ae_eq (regionKernel_isGibbs hQ Λ) (outside_anti h)

/-- Operator form: `(Γ_Δ Γ_Λ) f = Γ_Δ f` for all measurable `f ≥ 0`, one null set. -/
theorem region_compat_op {Q : Matrix V V ℝ} (hQ : Q.PosDef) {Λ Δ : Finset V} (h : Λ ⊆ Δ) :
    ∀ᵐ x ∂gaussV Q, ∀ f : EuclideanSpace ℝ V → ℝ≥0∞, Measurable f →
      ∫⁻ y, (∫⁻ z, f z ∂regionKernel Q Λ y) ∂regionKernel Q Δ x =
        ∫⁻ z, f z ∂regionKernel Q Δ x :=
  (regionKernel_isGibbs hQ Δ).compat_ae (regionKernel_isGibbs hQ Λ) (outside_anti h)

end GaussianSpec

end YangMillsMassGap
