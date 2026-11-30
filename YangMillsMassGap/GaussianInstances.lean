import YangMillsMassGap.GaussianSpecification
import YangMillsMassGap.MassiveGaussian
import YangMillsMassGap.MaxwellGaussian

/-!
# G4-D4: the massive scalar and the (gauge-fixed, regularized) Maxwell field as instances

Two levels are kept separate.

1. **What is general** (D3): for *any* positive definite `Q` on a finite `V`, the Gaussian
   region kernels are Gibbs kernels for `N(0, Q⁻¹)` and are compatible for nested regions,
   outside one null set (`GaussianSpec.regionKernel_isGibbs`, `GaussianSpec.region_compat`).
   Nothing in this uses a gauge, a mass or a regularization: only `Q > 0`.

2. **What is specific to each model** is only *which* `Q` and *why* it is positive definite.

**Massive scalar** (`V` = vertices of the cube, `Q = (2d + m²) I − N`, G4-B): positive
definite for `m² > 0` (`MassiveGauss.Qf_posDef`). Hence `massive_region_isGibbs`,
`massive_region_compat`, for all regions `Λ ⊆ Δ` of the cube.

**Maxwell** (`V` = free links ⊕ boundary links, G4-C):
* *gauge*: the forest links are fixed to `0` (axial gauge) and are not variables at all;
  positivity of `Q` on the free links uses that `D_I` is injective (no residual gauge mode,
  G2-A, needs `d ≥ 2`). It is **not** proved here that every configuration is gauge
  equivalent to one vanishing on the forest;
* *regularization*: `Q = DᵀD + diag(0, P)` with `P > 0` on the boundary links, whose
  Maxwell energy is degenerate. `P` is a choice, not physics.

  `maxwell_region_isGibbs`, `maxwell_region_compat` hold for every `P > 0` and all regions;
  these kernels depend on `P` in general.

* **`P`-independence, only for regions of free links** (`maxwell_regionKernel_P_indep`): if
  every site of `Λ` is a free link, the kernel of `Λ` is the same for all `P`, *exactly*
  (not only a.e.), because the rows of `Q` indexed by free links do not contain `P`
  (`Qmax_row_inl`). This is a statement about the block structure of the regularization.
* **It fails for regions containing a boundary link** (`maxwell_block11_bdry`): the diagonal
  precision entry of a boundary link `c ∈ Λ` is `(D_Bᵀ D_B)_cc + P_cc`, so the conditional
  law inside `Λ` sees `P`. We do not extend `P`-independence beyond free links.

Scope: one finite cube, one `Q` per model; no infinite volume, no continuum limit, no claim
about Yang–Mills.
-/

set_option autoImplicit false

open scoped Classical
open Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace YangMillsMassGap

open GaussianSpec Gibbs Cube

/-! ## Massive scalar -/

namespace MassiveGauss

variable {m n : ℕ}

/-- **Massive scalar, DLR in every region** of the cube (`m² > 0`). -/
theorem massive_region_isGibbs {massSq : ℝ} (hmass : 0 < massSq) (Λ : Finset (FVert m n)) :
    IsGibbsKernel (outside Λ) (gaussV (Qf m n massSq)) (regionKernel (Qf m n massSq) Λ) :=
  regionKernel_isGibbs (Qf_posDef hmass) Λ

/-- **Massive scalar, compatibility** for `Λ ⊆ Δ` (first `Δ`, then `Λ`). -/
theorem massive_region_compat {massSq : ℝ} (hmass : 0 < massSq) {Λ Δ : Finset (FVert m n)}
    (h : Λ ⊆ Δ) :
    ∀ᵐ x ∂gaussV (Qf m n massSq),
      (regionKernel (Qf m n massSq) Λ ∘ₖ regionKernel (Qf m n massSq) Δ) x =
        regionKernel (Qf m n massSq) Δ x :=
  region_compat (Qf_posDef hmass) h

end MassiveGauss

/-! ## Maxwell (axial gauge, regularized boundary) -/

namespace MaxwellGauss

variable {m n : ℕ}

/-- **Maxwell, DLR in every region** (axial gauge, `d ≥ 2`, any `P > 0`). -/
theorem maxwell_region_isGibbs (hm : 1 ≤ m) {P : Matrix (BLink m n) (BLink m n) ℝ}
    (hP : P.PosDef) (Λ : Finset (FreeLink m n ⊕ BLink m n)) :
    IsGibbsKernel (outside Λ) (gaussV (Qmax m n P)) (regionKernel (Qmax m n P) Λ) :=
  regionKernel_isGibbs (Qmax_posDef hm hP) Λ

/-- **Maxwell, compatibility** for `Λ ⊆ Δ` (first `Δ`, then `Λ`), for each fixed `P > 0`. -/
theorem maxwell_region_compat (hm : 1 ≤ m) {P : Matrix (BLink m n) (BLink m n) ℝ}
    (hP : P.PosDef) {Λ Δ : Finset (FreeLink m n ⊕ BLink m n)} (h : Λ ⊆ Δ) :
    ∀ᵐ x ∂gaussV (Qmax m n P),
      (regionKernel (Qmax m n P) Λ ∘ₖ regionKernel (Qmax m n P) Δ) x =
        regionKernel (Qmax m n P) Δ x :=
  region_compat (Qmax_posDef hm hP) h

/-- The rows of `Q` indexed by free links do not contain `P`. -/
theorem Qmax_row_inl (P P' : Matrix (BLink m n) (BLink m n) ℝ) (a : FreeLink m n)
    (w : FreeLink m n ⊕ BLink m n) : Qmax m n P (Sum.inl a) w = Qmax m n P' (Sum.inl a) w := by
  cases w <;> simp [Qmax]

/-- The D2 kernel depends on `Q` only through `Q_II` and `Q_IB`. (Instances are implicit
binders so that the lemma unifies with whatever instances a goal carries.) -/
theorem gibbsKernel_congr {I B : Type*} {_ : Fintype I} {_ : Fintype B} {_ : DecidableEq I}
    {_ : DecidableEq B} {Q Q' : Matrix (I ⊕ B) (I ⊕ B) ℝ} (h11 : Q.toBlocks₁₁ = Q'.toBlocks₁₁)
    (h12 : Q.toBlocks₁₂ = Q'.toBlocks₁₂) :
    GaussianCond.gibbsKernel Q = GaussianCond.gibbsKernel Q' := by
  have hr : GaussianCond.recon Q = GaussianCond.recon Q' := by
    funext b y
    simp only [GaussianCond.recon, GaussianCond.regMat, h11, h12]
  refine Kernel.ext fun x => ?_
  rw [GaussianCond.gibbsKernel_apply, GaussianCond.gibbsKernel_apply, hr, h11]

/-- **`P`-independence for regions of free links**: if every site of `Λ` is a free link,
the kernel of `Λ` does not depend on the regularization `P` (exact equality of kernels). -/
theorem maxwell_regionKernel_P_indep (P P' : Matrix (BLink m n) (BLink m n) ℝ)
    {Λ : Finset (FreeLink m n ⊕ BLink m n)} (hΛ : ∀ v ∈ Λ, v.isLeft = true) :
    regionKernel (Qmax m n P) Λ = regionKernel (Qmax m n P') Λ := by
  have key : ∀ (i : {v // v ∈ Λ}) (w : FreeLink m n ⊕ BLink m n),
      Qmax m n P i.1 w = Qmax m n P' i.1 w := by
    intro i w
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.1 (hΛ i.1 i.2)
    rw [ha]
    exact Qmax_row_inl P P' a w
  have h11 : (Qreg (Qmax m n P) Λ).toBlocks₁₁ = (Qreg (Qmax m n P') Λ).toBlocks₁₁ := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Qreg, Matrix.submatrix_apply, Matrix.of_apply, split,
      Equiv.sumCompl_apply_inl]
    exact key i _
  have h12 : (Qreg (Qmax m n P) Λ).toBlocks₁₂ = (Qreg (Qmax m n P') Λ).toBlocks₁₂ := by
    ext i j
    simp only [Matrix.toBlocks₁₂, Qreg, Matrix.submatrix_apply, Matrix.of_apply, split,
      Equiv.sumCompl_apply_inl]
    exact key i _
  unfold regionKernel
  rw [gibbsKernel_congr h11 h12]

/-- **A boundary link in the region sees `P`**: its diagonal precision entry is
`(D_Bᵀ D_B)_cc + P_cc`. -/
theorem maxwell_block11_bdry (P : Matrix (BLink m n) (BLink m n) ℝ)
    {Λ : Finset (FreeLink m n ⊕ BLink m n)} (c : BLink m n) (hc : Sum.inr c ∈ Λ) :
    (Qreg (Qmax m n P) Λ).toBlocks₁₁ ⟨Sum.inr c, hc⟩ ⟨Sum.inr c, hc⟩ =
      ((DB m n)ᵀ * DB m n) c c + P c c := by
  simp [Matrix.toBlocks₁₁, Qreg, split, Qmax, Dmat, Matrix.mul_apply]

end MaxwellGauss

end YangMillsMassGap
