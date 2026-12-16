import MassGapBridge.InsertionPublic

/-!
# MassGapBridge.InsertionMulti — Phase 2.3c, item 3/6: multi-point public moments

`InsertionPublic` handles one public insertion. Here products of several public insertions
`∏ᵢ C.insertion N p (labels i) (x i)` (exactly the integrand of `C.finiteMoment N p labels x`):

* locality is monotone in the site set and stable under finite products (`publicLocal_mono`,
  `publicLocal_prod`): the product is local on the union of the supports;
* the product is measurable and bounded by the product of the bounds (`measurable_prod_insertion`,
  `exists_bound_prod_insertion`);
* **normalization**: `Zpub · finiteMoment N p labels x = ∫ Re ∏ e^{−βE} + i ∫ Im ∏ e^{−βE}`
  (`Zpub_mul_finiteMoment_prod`);
* **position**: a common translation of all points does not change the unnormalized moment
  (`integral_prod_insertion_translate`, from `WilsonData.translate`);
* **moment = trace** (`exists_slab_finiteMoment`): if all translated stencils lie in the window
  `[r, r+m+1]` (`1 ≤ r`, side `l = r+m+2`), then `Zpub · finiteMoment` is the trace
  `Σᵢ ⟪bᵢ, T^{r+1} A_F bᵢ⟫` of one slab operator, in any Hilbert basis.

The window fit of the joint support is an explicit hypothesis; bounds are per lattice; nothing is
claimed uniform in `N, p`.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5

noncomputable section

namespace MassGapBridge.Public

open MassGapBridge.TransferKernel
open YangMillsMassGap.PublicBridge

variable (g : YangMills.GaugeGroup)

/-! ## Locality of products -/

theorem publicLocal_mono {l : ℕ+} {E : Type*} {S S' : Finset (YangMills.Site l)} (hS : S ⊆ S')
    {I : YangMills.Configuration g l → E} (hI : PublicLocal g l S I) : PublicLocal g l S' I :=
  fun V V' h => hI V V' fun e h1 h2 => h e (hS h1) (hS h2)

theorem publicLocal_prod {l : ℕ+} {n : ℕ} (S : Fin n → Finset (YangMills.Site l))
    {I : Fin n → YangMills.Configuration g l → ℂ} (hI : ∀ i, PublicLocal g l (S i) (I i)) :
    PublicLocal g l (Finset.univ.biUnion S) (fun V => ∏ i, I i V) := by
  intro V V' h
  refine Finset.prod_congr rfl fun i _ => ?_
  exact publicLocal_mono g (Finset.subset_biUnion_of_mem S (Finset.mem_univ i)) (hI i) V V' h

/-! ## Measurability and bounds -/

theorem measurable_prod_insertion (C : YangMills.WilsonFamily g) (hreg : YangMills.WilsonRegularity C)
    (N p : ℕ) {n : ℕ} (labels : Fin n → C.Token)
    (x : Fin n → YangMills.Site (C.period p * C.denominator N)) :
    Measurable (fun V => ∏ i, C.insertion N p (labels i) (x i) V) :=
  Finset.measurable_prod _ fun i _ => measurable_insertion g C hreg N p (labels i) (x i)

theorem exists_bound_prod_insertion (C : YangMills.WilsonFamily g)
    (hreg : YangMills.WilsonRegularity C) (N p : ℕ) {n : ℕ} (labels : Fin n → C.Token)
    (x : Fin n → YangMills.Site (C.period p * C.denominator N)) :
    ∃ K : ℝ, ∀ V, ‖∏ i, C.insertion N p (labels i) (x i) V‖ ≤ K := by
  choose K hK using fun i => exists_bound_insertion g C hreg N p (labels i) (x i)
  refine ⟨∏ i, K i, fun V => (Finset.norm_prod_le _ _).trans ?_⟩
  exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hK i V)

/-! ## Normalization of the multi-point finite moment -/

/-- **`Zpub · finiteMoment` is the unnormalized multi-point Wilson integral.** -/
theorem Zpub_mul_finiteMoment_prod (C : YangMills.WilsonFamily g)
    (hreg : YangMills.WilsonRegularity C) (N p : ℕ) (hβ : 0 ≤ C.beta N p) {n : ℕ}
    (labels : Fin n → C.Token) (x : Fin n → YangMills.Site (C.period p * C.denominator N)) :
    (Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) * C.finiteMoment N p labels x =
      ((∫ V, (∏ i, C.insertion N p (labels i) (x i) V).re *
            Real.exp (-(C.beta N p) * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site (C.period p * C.denominator N) × YangMills.Axis =>
            C.haar) : ℝ) : ℂ) +
        Complex.I * ((∫ V, (∏ i, C.insertion N p (labels i) (x i) V).im *
            Real.exp (-(C.beta N p) * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site (C.period p * C.denominator N) × YangMills.Axis =>
            C.haar) : ℝ) : ℂ) := by
  obtain ⟨K, hK⟩ := exists_bound_prod_insertion g C hreg N p labels x
  rw [← Zpub_mul_integral_wilsonLaw g _ C hβ (measurable_prod_insertion g C hreg N p labels x) hK]
  rfl

/-! ## Common translation -/

/-- **A common translation of all points leaves the unnormalized moment unchanged.** -/
theorem integral_prod_insertion_translate {B : YangMills.Maxwell.Reference g}
    {C : YangMills.WilsonFamily g} (D : YangMills.Wilson.WilsonData B C) (β : ℝ) (N p : ℕ)
    {n : ℕ} (labels : Fin n → C.Token) (x : Fin n → YangMills.Site (C.period p * C.denominator N))
    (b : YangMills.Site (C.period p * C.denominator N)) (f : ℂ → ℝ) :
    ∫ V, f (∏ i, C.insertion N p (labels i) (x i + b) V) * Real.exp (-β * YangMills.wilsonEnergy V)
        ∂(Measure.pi fun _ : YangMills.Site (C.period p * C.denominator N) × YangMills.Axis => C.haar) =
      ∫ V, f (∏ i, C.insertion N p (labels i) (x i) V) * Real.exp (-β * YangMills.wilsonEnergy V)
        ∂(Measure.pi fun _ : YangMills.Site (C.period p * C.denominator N) × YangMills.Axis => C.haar) := by
  have h : ∀ V, (∏ i, C.insertion N p (labels i) (x i + b) V) =
      ∏ i, C.insertion N p (labels i) (x i) (tshift g _ b V) := fun V =>
    Finset.prod_congr rfl fun i _ => by rw [D.translate]; rfl
  simp_rw [h]
  exact integral_tshift g _ C β b (fun V => f (∏ i, C.insertion N p (labels i) (x i) V))

/-! ## Moment = trace for the multi-point finite moment -/

/-- **O-2.3b-2, multi-point.** On the public torus of side `l = period p · denominator N = r+m+2`,
if the support of every insertion lies in sites with time coordinate in `[r, r+m+1]` (`1 ≤ r`),
then `Zpub · finiteMoment N p labels x` is the trace of `T^{r+1} A_F` for one bounded measurable
slab observable `F`, in any Hilbert basis. -/
theorem exists_slab_finiteMoment (C : YangMills.WilsonFamily g) (hreg : YangMills.WilsonRegularity C)
    {r m : ℕ} (hr : 1 ≤ r) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (hl : C.period p * C.denominator N = lw r m) {n : ℕ} (labels : Fin n → C.Token)
    (x : Fin n → YangMills.Site (C.period p * C.denominator N))
    (S : Fin n → Finset (YangMills.Site (C.period p * C.denominator N)))
    (hloc : ∀ i, PublicLocal g _ (S i) (C.insertion N p (labels i) (x i)))
    (hs : ∀ i, ∀ s ∈ S i, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m + 1)
    {ι : Type*} (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
      ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
        (C.period p * C.denominator N).val])) :
    ∃ (K : ℝ) (F : Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
        (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] m → ℂ)
      (hF : Measurable F) (hFK : ∀ y, ‖F y‖ ≤ K),
      (∀ V, ‖∏ i, C.insertion N p (labels i) (x i) V‖ ≤ K) ∧
      HasSum (fun i => inner ℂ (b i)
          (((YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![(C.period p * C.denominator N).val,
              (C.period p * C.denominator N).val, (C.period p * C.denominator N).val]) hβ) ^ (r + 1))
            (Slab.slabOpC hβ hF hFK (b i))))
        ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) * C.finiteMoment N p labels x) := by
  obtain ⟨K, hK⟩ := exists_bound_prod_insertion g C hreg N p labels x
  have hsU : ∀ s ∈ Finset.univ.biUnion S,
      r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m + 1 := fun s hs' => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hs'
    exact hs i s hi
  obtain ⟨F, hF, hFK, h⟩ := exists_slab_of_publicLocal g C hβ hr hl hsU
    (publicLocal_prod g S hloc) (measurable_prod_insertion g C hreg N p labels x) hK b
  refine ⟨K, F, hF, hFK, hK, ?_⟩
  rw [Zpub_mul_finiteMoment_prod g C hreg N p hβ labels x]
  exact h

end MassGapBridge.Public
