import MassGapBridge.InsertionWindow
import MassGapBridge.TransferKernel
import YangMillsMassGap.LatticeSymm

/-!
# Phase 2.3c, item 3 (part 2) — public insertions as slab observables (O-2.3b-2)

The public cubic torus `Site l = Axis → ZMod l` has `timeAxis = 3`; the R5 torus
`RTorus n ![n,n,n] = ZMod n × SSite` has time first. We use the explicit site bijection
`siteE : RTorus n ![n,n,n] ≃ QTorus (fun _ => n)` (`(t, y) ↦ (y₀, y₁, y₂, t)`) and the axis
permutation `axisPerm` (`0 ↦ 3`, `k+1 ↦ k`). They intertwine the shifts, so the Wilson action is
preserved (`LSymm.wilsonAction_iso`). Composed with the corridor's `configE` this gives a
measure-preserving map `toPublic` from R5 configurations to public configurations with
`exp(-β E_public (toPublic U)) = boltz β U`.

Main results:
* `integral_public_eq`: `∫ f(V) e^{-β E(V)} d(C.haar)^⊗ = ∫ f(toPublic U) boltz β U dU`;
* `windowLocal_of_publicLocal`: a public observable depending only on links with both
  endpoints in a site set whose time coordinates lie in `[r, r+m+1]` (`1 ≤ r`) is `WindowLocal`;
* `hasSum_trace_public`: for such an observable `I` (e.g. `C.insertion N p v x`, through
  `WilsonRegularity.localSupport`), `Σᵢ ⟪bᵢ, T^{r+1} A_{F_I} bᵢ⟫ = ∫ Re I e^{-βE} + i ∫ Im I e^{-βE}`
  on the public torus of side `l = r + m + 2`.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5

noncomputable section

namespace MassGapBridge.Public

open MassGapBridge.TransferKernel

/-! ## Sites and axes -/

/-- `(t, y) ↦ (y₀, y₁, y₂, t)`. -/
def siteE (n : ℕ) : RTorus n ![n, n, n] ≃ QTorus (fun _ : Fin 4 => n) where
  toFun x := fun μ => match μ with
    | 0 => x.2 0
    | 1 => x.2 1
    | 2 => x.2 2
    | 3 => x.1
  invFun s := (s 3, fun k => match k with
    | 0 => s 0
    | 1 => s 1
    | 2 => s 2)
  left_inv x := by
    obtain ⟨t, y⟩ := x
    refine Prod.ext rfl (funext fun k => ?_)
    fin_cases k <;> rfl
  right_inv s := by
    funext μ
    fin_cases μ <;> rfl

/-- Axis permutation: R5 direction `0` (time) ↦ public `3`, `k+1 ↦ k`. -/
def axisPerm : Equiv.Perm (Fin 4) where
  toFun := ![3, 0, 1, 2]
  invFun := ![1, 2, 3, 0]
  left_inv := by decide
  right_inv := by decide

theorem siteE_shift (n : ℕ) [NeZero n] (x : RTorus n ![n, n, n]) (μ : Fin 4) :
    siteE n (Lattice4D.shift x μ) = Lattice4D.shift (siteE n x) (axisPerm μ) := by
  obtain ⟨t, y⟩ := x
  funext ν
  rw [shift_rtorus, YangMillsMassGap.R5.shift_qtorus]
  induction μ using Fin.cases with
  | zero =>
    simp only [rshift, Fin.cases_zero]
    fin_cases ν <;> simp [siteE, qshift, axisPerm]
  | succ k =>
    simp only [rshift, Fin.cases_succ]
    fin_cases k <;> fin_cases ν <;> simp [siteE, sshift, qshift, axisPerm] <;>
      first | rfl | exact add_zero _

/-! ## Configurations -/

open YangMillsMassGap.PublicBridge

variable (g : YangMills.GaugeGroup) (l : ℕ+)

instance neZero_pnat : NeZero l.val := ⟨l.ne_zero⟩

/-- The R5 torus of side `l` (time first). -/
abbrev RT := RTorus l.val ![l.val, l.val, l.val]

/-- Links of the R5 torus ≃ links of the public cubic torus. -/
def linkR : Link (RT l) ≃ Link (QT l) := YangMillsMassGap.LSymm.linkMap (siteE l.val) axisPerm

/-- R5 configurations ≃ᵐ project configurations on the cubic torus `QT l`. -/
def toQ : GaugeConfig (toUGroup g) (RT l) ≃ᵐ GaugeConfig (toUGroup g) (QT l) :=
  MeasurableEquiv.piCongrLeft (fun _ => (toUGroup g).carrier) (linkR l)

/-- **R5 configurations ≃ᵐ public configurations** (`toQ` followed by `configE⁻¹`). -/
def toPublic : GaugeConfig (toUGroup g) (RT l) ≃ᵐ YangMills.Configuration g l :=
  (toQ g l).trans (configE g l).symm

theorem toQ_apply (U : GaugeConfig (toUGroup g) (RT l)) (ℓ : Link (RT l)) :
    toQ g l U (linkR l ℓ) = U ℓ :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => (toUGroup g).carrier) (linkR l) U ℓ

theorem boltz_toQ (β : ℝ) (U : GaugeConfig (toUGroup g) (RT l)) :
    boltz β (toQ g l U) = boltz β U := by
  have h := YangMillsMassGap.LSymm.wilsonAction_iso (G := toUGroup g) (siteE l.val) axisPerm
    (siteE_shift l.val) β (toQ g l U)
  have hU : (fun ℓ => toQ g l U (YangMillsMassGap.LSymm.linkMap (siteE l.val) axisPerm ℓ)) = U :=
    funext fun ℓ => toQ_apply g l U ℓ
  rw [hU] at h
  unfold boltz
  rw [h]

theorem exp_energy_public (β : ℝ) (V : YangMills.Configuration g l) :
    Real.exp (-β * YangMills.wilsonEnergy V) = boltz β (configE g l V) := by
  rw [boltz, wilsonAction, wilsonEnergy_eq, neg_mul]

/-- **The public Boltzmann factor of the transported configuration is the R5 one.** -/
theorem exp_energy_toPublic (β : ℝ) (U : GaugeConfig (toUGroup g) (RT l)) :
    Real.exp (-β * YangMills.wilsonEnergy (toPublic g l U)) = boltz β U := by
  rw [exp_energy_public]
  show boltz β ((configE g l) ((configE g l).symm (toQ g l U))) = boltz β U
  rw [MeasurableEquiv.apply_symm_apply, boltz_toQ]

theorem measurePreserving_toPublic (C : YangMills.WilsonFamily g) :
    MeasurePreserving (toPublic g l)
      (YangMillsMassGap.G5B.haarConfigG (toUGroup g) (Site := RT l))
      (Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) := by
  have h1 := measurePreserving_piCongrLeft
    (fun _ : Link (QT l) => YangMillsMassGap.G5B.haarG (toUGroup g)) (linkR l)
  have h2 := (measurePreserving_configE g l C).symm (configE g l)
  exact h2.comp h1

/-- **Integrals against the public Wilson weight are R5 Wilson integrals.** -/
theorem integral_public_eq (C : YangMills.WilsonFamily g) (β : ℝ)
    (f : YangMills.Configuration g l → ℝ) :
    ∫ V, f V * Real.exp (-β * YangMills.wilsonEnergy V)
        ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) =
      ∫ U, f (toPublic g l U) * boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG (toUGroup g) (Site := RT l)) := by
  rw [← (measurePreserving_toPublic g l C).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [exp_energy_toPublic]

theorem toPublic_apply (U : GaugeConfig (toUGroup g) (RT l)) (s : YangMills.Site l)
    (i : YangMills.Axis) :
    imageEquiv g (toPublic g l U (s, i)) = U ⟨(siteE l.val).symm s, axisPerm.symm i⟩ := by
  rw [← configE_apply]
  show configE g l ((configE g l).symm (toQ g l U)) ⟨s, i⟩ = _
  rw [MeasurableEquiv.apply_symm_apply]
  have e : (⟨s, i⟩ : Link (QT l)) = linkR l ⟨(siteE l.val).symm s, axisPerm.symm i⟩ := by
    simp [linkR, YangMillsMassGap.LSymm.linkMap]
  rw [e, toQ_apply]

/-! ## Public locality ⇒ window locality -/

/-- A public observable depending only on links with both endpoints in `sites` (the form of
`WilsonRegularity.localSupport`). -/
def PublicLocal {E : Type*} (sites : Finset (YangMills.Site l))
    (I : YangMills.Configuration g l → E) : Prop :=
  ∀ V V' : YangMills.Configuration g l,
    (∀ e : YangMills.Site l × YangMills.Axis, e.1 ∈ sites → e.1 + Pi.single e.2 1 ∈ sites →
      V e = V' e) → I V = I V'

/-- The public side `l = r + m + 2`. -/
def lw (r m : ℕ) : ℕ+ := ⟨r + (m + 2), by omega⟩

theorem val_add_one_last {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : ZMod n) (ha : a.val = n - 1) :
    (a + 1).val = 0 := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n), ha,
    Nat.sub_add_cancel (by omega), Nat.mod_self]

/-- **Public locality ⇒ window locality.** If the time coordinates of the sites lie in
`[r, r+m+1]` with `1 ≤ r`, the transported observable is `WindowLocal r m`. -/
theorem windowLocal_of_publicLocal {r m : ℕ} (hr : 1 ≤ r) {sites : Finset (YangMills.Site (lw r m))}
    (hs : ∀ s ∈ sites, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m + 1)
    {E : Type*} {I : YangMills.Configuration g (lw r m) → E} (hI : PublicLocal g (lw r m) sites I) :
    Slab.WindowLocal (G := toUGroup g) (S := ![(lw r m).val, (lw r m).val, (lw r m).val]) r m
      (fun U => I (toPublic g (lw r m) U)) := by
  intro U U' h
  apply hI
  rintro ⟨s, i⟩ hs1 hs2
  apply (imageEquiv g).injective
  rw [toPublic_apply, toPublic_apply]
  apply h
  refine ⟨(hs s hs1).1, fun h0 => ?_⟩
  have h0' : axisPerm.symm i = 0 := h0
  have hi : i = YangMills.timeAxis := by
    clear h0 hs2 h
    revert h0'; fin_cases i <;> decide
  subst hi
  have hs2' : s + Pi.single YangMills.timeAxis (1 : ZMod (lw r m).val) ∈ sites := hs2
  have h2 := hs _ hs2'
  have e : ((s + Pi.single YangMills.timeAxis (1 : ZMod (lw r m).val) : YangMills.Site (lw r m))
      YangMills.timeAxis) =
      s YangMills.timeAxis + 1 := by
    simp
  rw [e] at h2
  have h1 := (hs s hs1).2
  show (s YangMills.timeAxis).val ≤ r + m
  by_contra hc
  have hv : (s YangMills.timeAxis).val = (lw r m).val - 1 := by
    show _ = r + (m + 2) - 1; omega
  have := val_add_one_last (n := (lw r m).val) (by show 2 ≤ r + (m + 2); omega) _ hv
  omega

/-! ## Public moment = trace of the slab operator -/

/-- **O-2.3b-2 (public wiring).** For a bounded measurable public observable `I` that depends only
on links with both endpoints in a site set whose time coordinates lie in `[r, r+m+1]`
(`1 ≤ r`), on the public torus of side `l = r + m + 2`:
`Σᵢ ⟪bᵢ, T^{r+1} A_{F_I} bᵢ⟫ = ∫ Re I e^{-βE} d(C.haar)^⊗ + i ∫ Im I e^{-βE} d(C.haar)^⊗`,
in any Hilbert basis of the slice space, with `F_I = I ∘ toPublic ∘ fillConfig`. -/
theorem hasSum_trace_public (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) {r m : ℕ}
    (hr : 1 ≤ r) {sites : Finset (YangMills.Site (lw r m))}
    (hs : ∀ s ∈ sites, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m + 1)
    {I : YangMills.Configuration g (lw r m) → ℂ} (hI : PublicLocal g (lw r m) sites I)
    (hIm : Measurable I) {K : ℝ} (hK : ∀ V, ‖I V‖ ≤ K) {ι : Type*}
    (b : HilbertBasis ι ℂ
      (YangMillsMassGap.R5.SliceHilbertG (toUGroup g) ![(lw r m).val, (lw r m).val, (lw r m).val])) :
    HasSum (fun i => inner ℂ (b i)
        (((YangMillsMassGap.R5.transferOpG (toUGroup g)
            (S := ![(lw r m).val, (lw r m).val, (lw r m).val]) hβ) ^ (r + 1))
          (Slab.slabOpC hβ ((hIm.comp (toPublic g (lw r m)).measurable).comp
            (Slab.measurable_fillConfig r m)) (fun _ => hK _) (b i))))
      (((∫ V, (I V).re * Real.exp (-β * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site (lw r m) × YangMills.Axis => C.haar) : ℝ) : ℂ) +
        Complex.I * ((∫ V, (I V).im * Real.exp (-β * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site (lw r m) × YangMills.Axis => C.haar) : ℝ) : ℂ)) := by
  rw [integral_public_eq g (lw r m) C β (fun V => (I V).re),
    integral_public_eq g (lw r m) C β (fun V => (I V).im)]
  exact Slab.hasSum_trace_windowC hβ (windowLocal_of_publicLocal g hr hs hI)
    (hIm.comp (toPublic g (lw r m)).measurable) (fun _ => hK _) b

/-! ## General side `l` (for `l = period p · denominator N`) and the public insertions -/

/-- The same statement for any public side `l` with `l = r + m + 2`; the slab observable is
given existentially (for `l = lw r m` it is `I ∘ toPublic ∘ fillConfig`, `hasSum_trace_public`).
The slice space and the transfer operator are those of `![l, l, l]`, i.e. of `TransferKernel`. -/
theorem exists_slab_of_publicLocal (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) {r m : ℕ}
    (hr : 1 ≤ r) {l : ℕ+} (hl : l = lw r m) {sites : Finset (YangMills.Site l)}
    (hs : ∀ s ∈ sites, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m + 1)
    {I : YangMills.Configuration g l → ℂ} (hI : PublicLocal g l sites I)
    (hIm : Measurable I) {K : ℝ} (hK : ∀ V, ‖I V‖ ≤ K) {ι : Type*}
    (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g) ![l.val, l.val, l.val])) :
    ∃ (F : Slab.SlabObs (toUGroup g) ![l.val, l.val, l.val] m → ℂ) (hF : Measurable F)
      (hFK : ∀ x, ‖F x‖ ≤ K),
      HasSum (fun i => inner ℂ (b i)
          (((YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![l.val, l.val, l.val]) hβ) ^ (r + 1))
            (Slab.slabOpC hβ hF hFK (b i))))
        (((∫ V, (I V).re * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ) +
          Complex.I * ((∫ V, (I V).im * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ)) := by
  subst hl
  exact ⟨_, _, _, hasSum_trace_public g C hβ hr hs hI hIm hK b⟩

/-- `g.image` is compact (it is homeomorphic to the compact project gauge group). -/
instance compactSpace_image : CompactSpace g.image :=
  (Homeomorph.mk (imageEquiv g).toEquiv (continuous_imageEquiv g)
    (continuous_imageEquiv_symm g)).symm.compactSpace

instance secondCountable_matrix (k : ℕ) :
    SecondCountableTopology (Matrix (Fin k) (Fin k) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℂ))

/-- The public insertions are measurable. -/
theorem measurable_insertion (C : YangMills.WilsonFamily g) (hreg : YangMills.WilsonRegularity C)
    (N p : ℕ) (v : C.Token) (x : YangMills.Site (C.period p * C.denominator N)) :
    Measurable (C.insertion N p v x) :=
  (hreg.continuous N p v x).measurable

/-- The public insertions are bounded on each finite lattice. -/
theorem exists_bound_insertion (C : YangMills.WilsonFamily g) (hreg : YangMills.WilsonRegularity C)
    (N p : ℕ) (v : C.Token) (x : YangMills.Site (C.period p * C.denominator N)) :
    ∃ K : ℝ, ∀ V, ‖C.insertion N p v x V‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hreg.continuous N p v x).continuousOn
  exact ⟨K, fun V => hK V (Set.mem_univ V)⟩

/-- `WilsonRegularity.localSupport` is `PublicLocal` for the translated stencil. -/
theorem publicLocal_insertion (C : YangMills.WilsonFamily g) (hreg : YangMills.WilsonRegularity C)
    (v : C.Token) : ∃ stencil : Finset (YangMills.Axis → ℤ), ∀ (N p : ℕ)
      (x : YangMills.Site (C.period p * C.denominator N)),
      PublicLocal g (C.period p * C.denominator N)
        (stencil.image fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x)
        (C.insertion N p v x) := by
  obtain ⟨stencil, h⟩ := hreg.localSupport v
  exact ⟨stencil, fun N p x U V hUV => h N p x U V hUV⟩

/-- **O-2.3b-2 for the public insertions.** For a public insertion `C.insertion N p v x` whose
translated stencil has time coordinates in `[r, r+m+1]` (`1 ≤ r`) on the public torus of side
`l = period p · denominator N = r + m + 2`, its unnormalized Wilson moment is the trace of
`T^{r+1} A_F` for a slab observable `F` (bounded by the bound of the insertion), in any Hilbert
basis of the slice space `SliceSpace g l` of `TransferKernel`. -/
theorem exists_slab_insertion (C : YangMills.WilsonFamily g) (hreg : YangMills.WilsonRegularity C)
    {β : ℝ} (hβ : 0 ≤ β) {r m : ℕ} (hr : 1 ≤ r) (N p : ℕ)
    (hl : C.period p * C.denominator N = lw r m) (v : C.Token)
    (x : YangMills.Site (C.period p * C.denominator N))
    {sites : Finset (YangMills.Site (C.period p * C.denominator N))}
    (hloc : PublicLocal g _ sites (C.insertion N p v x))
    (hs : ∀ s ∈ sites, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m + 1)
    {ι : Type*} (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
      ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
        (C.period p * C.denominator N).val])) :
    ∃ (K : ℝ) (F : Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
        (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] m → ℂ)
      (hF : Measurable F) (hFK : ∀ y, ‖F y‖ ≤ K),
      (∀ V, ‖C.insertion N p v x V‖ ≤ K) ∧
      HasSum (fun i => inner ℂ (b i)
          (((YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![(C.period p * C.denominator N).val,
              (C.period p * C.denominator N).val, (C.period p * C.denominator N).val]) hβ) ^ (r + 1))
            (Slab.slabOpC hβ hF hFK (b i))))
        (((∫ V, (C.insertion N p v x V).re * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site (C.period p * C.denominator N) × YangMills.Axis =>
              C.haar) : ℝ) : ℂ) +
          Complex.I * ((∫ V, (C.insertion N p v x V).im * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site (C.period p * C.denominator N) × YangMills.Axis =>
              C.haar) : ℝ) : ℂ)) := by
  obtain ⟨K, hK⟩ := exists_bound_insertion g C hreg N p v x
  obtain ⟨F, hF, hFK, h⟩ := exists_slab_of_publicLocal g C hβ hr hl hs hloc
    (measurable_insertion g C hreg N p v x) hK b
  exact ⟨K, F, hF, hFK, hK, h⟩

/-! ## Reflection: `reflLinks` is the public `timeMirrorLinks` up to a time translation -/

/-- Public translation of a configuration, in the form of `WilsonData.translate`. -/
def tshift (b : YangMills.Site l) (V : YangMills.Configuration g l) : YangMills.Configuration g l :=
  fun e => V (e.1 + b, e.2)

/-- The time translation by `-τ`. -/
def tvec (τ : ZMod l.val) : YangMills.Site l := Pi.single YangMills.timeAxis (-τ)

/-- **`refl_τ` on R5 configurations is `timeMirrorLinks` followed by the translation by `-τ`.** -/
theorem toPublic_reflLinks (τ : ZMod l.val) (U : GaugeConfig (toUGroup g) (RT l)) :
    toPublic g l (Slab.reflLinks τ U) =
      tshift g l (tvec l τ) (YangMills.Wilson.timeMirrorLinks (toPublic g l U)) := by
  have d0 : ((0 : Fin 4) = YangMills.timeAxis) = False := eq_false (by decide)
  have d1 : ((1 : Fin 4) = YangMills.timeAxis) = False := eq_false (by decide)
  have d2 : ((2 : Fin 4) = YangMills.timeAxis) = False := eq_false (by decide)
  have d3 : ((3 : Fin 4) = YangMills.timeAxis) = True := eq_true rfl
  have ps : ∀ x : ZMod l.val,
      (Pi.single YangMills.timeAxis x : YangMills.Axis → ZMod l.val) 3 = x :=
    fun x => Pi.single_eq_same (M := fun _ => ZMod l.val) YangMills.timeAxis x
  funext e
  obtain ⟨s, i⟩ := e
  apply (imageEquiv g).injective
  rw [toPublic_apply]
  simp only [tshift, YangMills.Wilson.timeMirrorLinks]
  by_cases hi : i = YangMills.timeAxis
  · subst hi
    have h0 : axisPerm.symm YangMills.timeAxis = 0 := by decide
    rw [if_pos rfl, map_inv, toPublic_apply]
    simp only [Slab.reflLinks, h0]
    refine congrArg (fun x => (U ⟨x, 0⟩)⁻¹) (Prod.ext ?_ (funext fun k => ?_))
    · show τ - s 3 - 1 = ((YangMills.Wilson.timeMirror (s + tvec l τ) -
        Pi.single YangMills.timeAxis 1 : YangMills.Site l) 3)
      simp [tvec, YangMills.Wilson.timeMirror, d3, ps]; ring
    · fin_cases k <;> simp [siteE, tvec, YangMills.Wilson.timeMirror, Pi.single_apply, d0, d1, d2]
  · have h0 : ∀ j : Fin 4, j ≠ YangMills.timeAxis → axisPerm.symm j ≠ 0 := by decide
    rw [if_neg hi, toPublic_apply]
    simp only [Slab.reflLinks, if_neg (h0 i hi)]
    refine congrArg (fun x => U ⟨x, axisPerm.symm i⟩) (Prod.ext ?_ (funext fun k => ?_))
    · show τ - s 3 = (YangMills.Wilson.timeMirror (s + tvec l τ)) 3
      simp [tvec, YangMills.Wilson.timeMirror, d3, ps]; ring
    · fin_cases k <;> simp [siteE, tvec, YangMills.Wilson.timeMirror, Pi.single_apply, d0, d1, d2]

/-- **Reflection of public observables (window level).** If `J V = conj (I (τ_b (Θ_pub V)))`, with
`Θ_pub = timeMirrorLinks` and the translation by `-τ` to the window centre `τ = 2r + m + 1`, then
`A_{F_J} = (A_{F_I})*`. -/
theorem slabOpC_public_reflect {β : ℝ} (hβ : 0 ≤ β) {r m : ℕ} (hr : 1 ≤ r)
    {sites : Finset (YangMills.Site (lw r m))}
    (hs : ∀ s ∈ sites, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m + 1)
    {I J : YangMills.Configuration g (lw r m) → ℂ} (hI : PublicLocal g (lw r m) sites I)
    (hIm : Measurable I) (hJm : Measurable J) {K : ℝ} (hK : ∀ V, ‖I V‖ ≤ K)
    (hJK : ∀ V, ‖J V‖ ≤ K)
    (hJ : ∀ V, J V = star (I (tshift g (lw r m) (tvec (lw r m) (Slab.windowCentre r m))
      (YangMills.Wilson.timeMirrorLinks V)))) :
    Slab.slabOpC hβ ((hJm.comp (toPublic g (lw r m)).measurable).comp
        (Slab.measurable_fillConfig r m)) (fun _ => hJK _) =
      ContinuousLinearMap.adjoint (Slab.slabOpC hβ ((hIm.comp (toPublic g (lw r m)).measurable).comp
        (Slab.measurable_fillConfig r m)) (fun _ => hK _)) := by
  refine (Slab.slabOpC_congr hβ (funext fun y => ?_) _ _ _ _).trans
    (Slab.slabOpC_window_reflect hβ (windowLocal_of_publicLocal g hr hs hI)
      (hIm.comp (toPublic g (lw r m)).measurable) (fun _ => hK _))
  show J (toPublic g (lw r m) (Slab.fillConfig r m y)) =
    star (I (toPublic g (lw r m) (Slab.reflLinks (Slab.windowCentre r m) (Slab.fillConfig r m y))))
  rw [hJ, toPublic_reflLinks]

/-- The public reflection and translation laws give the form used above:
`insertion (starToken v) (timeMirror (x + b)) V = conj (insertion v x (τ_b (timeMirrorLinks V)))`,
eventually in `N` (as `WilsonData.reflection`). -/
theorem insertion_reflect_shift {B : YangMills.Maxwell.Reference g} {C : YangMills.WilsonFamily g}
    (D : YangMills.Wilson.WilsonData B C) (v : C.Token) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (p : ℕ) (x b : YangMills.Site (C.period p * C.denominator N))
      (V : YangMills.Configuration g (C.period p * C.denominator N)),
      C.insertion N p (D.starToken v) (YangMills.Wilson.timeMirror (x + b)) V =
        star (C.insertion N p v x (tshift g _ b (YangMills.Wilson.timeMirrorLinks V))) :=
  (D.reflection v).mono fun N hN p x b V => by
    rw [hN, D.translate]
    rfl

/-- **Packaged form for any side `l = r + m + 2`** (e.g. `l = period p · denominator N`): a slab
observable for `I` with the moment identity, and one for the reflected observable `J` whose
complex slab operator is the adjoint. -/
theorem exists_slab_reflect (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) {r m : ℕ}
    (hr : 1 ≤ r) {l : ℕ+} (hl : l = lw r m) {sites : Finset (YangMills.Site l)}
    (hs : ∀ s ∈ sites, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m + 1)
    {I J : YangMills.Configuration g l → ℂ} (hI : PublicLocal g l sites I)
    (hIm : Measurable I) (hJm : Measurable J) {K : ℝ} (hK : ∀ V, ‖I V‖ ≤ K)
    (hJK : ∀ V, ‖J V‖ ≤ K)
    (hJ : ∀ V, J V = star (I (tshift g l (tvec l ((2 * r + m + 1 : ℕ) : ZMod l.val))
      (YangMills.Wilson.timeMirrorLinks V))))
    {ι : Type*} (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g) ![l.val, l.val, l.val])) :
    ∃ (F F' : Slab.SlabObs (toUGroup g) ![l.val, l.val, l.val] m → ℂ) (hF : Measurable F)
      (hF' : Measurable F') (hFK : ∀ x, ‖F x‖ ≤ K) (hF'K : ∀ x, ‖F' x‖ ≤ K),
      HasSum (fun i => inner ℂ (b i)
          (((YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![l.val, l.val, l.val]) hβ) ^ (r + 1))
            (Slab.slabOpC hβ hF hFK (b i))))
        (((∫ V, (I V).re * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ) +
          Complex.I * ((∫ V, (I V).im * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ)) ∧
      Slab.slabOpC hβ hF' hF'K = ContinuousLinearMap.adjoint (Slab.slabOpC hβ hF hFK) := by
  subst hl
  exact ⟨_, _, _, _, _, _, hasSum_trace_public g C hβ hr hs hI hIm hK b,
    slabOpC_public_reflect g hβ hr hs hI hIm hJm hK hJK hJ⟩

/-! ## Translation invariance of the public Wilson weight; position of the insertion -/

/-- The site translation on links. -/
def shiftE (b : YangMills.Site l) : (YangMills.Site l × YangMills.Axis) ≃ (YangMills.Site l × YangMills.Axis) :=
  (Equiv.addRight b).prodCongr (Equiv.refl _)

theorem tshift_eq_piCongrLeft (b : YangMills.Site l) :
    tshift g l b = ⇑(MeasurableEquiv.piCongrLeft (fun _ => g.image) (shiftE l b).symm) := by
  funext V e
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => g.image) (shiftE l b).symm V
    (shiftE l b e)
  rw [Equiv.symm_apply_apply] at h
  rw [h]
  rfl

theorem wilsonEnergy_tshift (b : YangMills.Site l) (V : YangMills.Configuration g l) :
    YangMills.wilsonEnergy (tshift g l b V) = YangMills.wilsonEnergy V := by
  unfold YangMills.wilsonEnergy
  have hp : ∀ (x : YangMills.Site l) (i j : YangMills.Axis),
      YangMills.plaquette (tshift g l b V) x i j = YangMills.plaquette V (x + b) i j := by
    intro x i j
    simp only [YangMills.plaquette, tshift, add_right_comm]
  simp_rw [hp]
  exact Fintype.sum_equiv ((Equiv.addRight b).prodCongr (Equiv.refl _)) _ _ fun _ => rfl

/-- **Translation invariance** of the unnormalized public Wilson integral. -/
theorem integral_tshift (C : YangMills.WilsonFamily g) (β : ℝ) (b : YangMills.Site l)
    (f : YangMills.Configuration g l → ℝ) :
    ∫ V, f (tshift g l b V) * Real.exp (-β * YangMills.wilsonEnergy V)
        ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) =
      ∫ V, f V * Real.exp (-β * YangMills.wilsonEnergy V)
        ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) := by
  haveI := C.probability
  have hmp := measurePreserving_piCongrLeft (fun _ : YangMills.Site l × YangMills.Axis => C.haar)
    (shiftE l b).symm
  rw [← hmp.integral_comp' (g := fun V => f V * Real.exp (-β * YangMills.wilsonEnergy V))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  dsimp only
  rw [← tshift_eq_piCongrLeft, wilsonEnergy_tshift]

/-- **The Wilson moment of an insertion does not depend on its position** (from `translate` and
translation invariance); so any insertion can be moved into the window of `hasSum_trace_public`. -/
theorem integral_insertion_translate {B : YangMills.Maxwell.Reference g} {C : YangMills.WilsonFamily g}
    (D : YangMills.Wilson.WilsonData B C) (β : ℝ) (N p : ℕ) (v : C.Token)
    (x b : YangMills.Site (C.period p * C.denominator N))
    (f : ℂ → ℝ) :
    ∫ V, f (C.insertion N p v (x + b) V) * Real.exp (-β * YangMills.wilsonEnergy V)
        ∂(Measure.pi fun _ : YangMills.Site (C.period p * C.denominator N) × YangMills.Axis => C.haar) =
      ∫ V, f (C.insertion N p v x V) * Real.exp (-β * YangMills.wilsonEnergy V)
        ∂(Measure.pi fun _ : YangMills.Site (C.period p * C.denominator N) × YangMills.Axis => C.haar) := by
  have h : ∀ V, C.insertion N p v (x + b) V = C.insertion N p v x (tshift g _ b V) := fun V => by
    rw [D.translate]; rfl
  simp_rw [h]
  exact integral_tshift g _ C β b (fun V => f (C.insertion N p v x V))

/-! ## Normalization: the public finite moment -/

/-- The public normalizer `Z = ∫ e^{-βE} d(C.haar)^⊗`. -/
def Zpub (C : YangMills.WilsonFamily g) (β : ℝ) : ℝ :=
  ∫ V, Real.exp (-β * YangMills.wilsonEnergy V)
    ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar)

theorem Zpub_pos (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) : 0 < Zpub g l C β := by
  have h := integral_public_eq g l C β (fun _ => 1)
  simp only [one_mul] at h
  unfold Zpub
  rw [h]
  exact YangMillsMassGap.G5B.partition_pos (G := toUGroup g) (Site := RT l) hβ

theorem measurable_exp_energy (β : ℝ) :
    Measurable fun V : YangMills.Configuration g l => Real.exp (-β * YangMills.wilsonEnergy V) := by
  have h : (fun V : YangMills.Configuration g l => Real.exp (-β * YangMills.wilsonEnergy V)) =
      (fun W => boltz β W) ∘ (configE g l) := funext fun V => exp_energy_public g l β V
  rw [h]
  exact (continuous_boltz β).measurable.comp (configE g l).measurable

/-- **Normalized public moment.** For a bounded measurable `I`,
`Z · ∫ I d(wilsonLaw) = ∫ Re I e^{-βE} + i ∫ Im I e^{-βE}` (integrals against `(C.haar)^⊗`). -/
theorem Zpub_mul_integral_wilsonLaw (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    {I : YangMills.Configuration g l → ℂ} (hIm : Measurable I) {K : ℝ} (hK : ∀ V, ‖I V‖ ≤ K) :
    (Zpub g l C β : ℂ) * ∫ V, I V ∂(YangMills.wilsonLaw g l β C.haar) =
      ((∫ V, (I V).re * Real.exp (-β * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ) +
        Complex.I * ((∫ V, (I V).im * Real.exp (-β * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ) := by
  haveI := C.probability
  have hZ := Zpub_pos g l C hβ
  have hE := measurable_exp_energy g l β
  have hden : Measurable fun V : YangMills.Configuration g l =>
      ENNReal.ofReal (Real.exp (-β * YangMills.wilsonEnergy V) / Zpub g l C β) :=
    ENNReal.measurable_ofReal.comp (hE.div_const _)
  have hw : ∫ V, I V ∂(YangMills.wilsonLaw g l β C.haar) =
      ∫ V, ((Real.exp (-β * YangMills.wilsonEnergy V) / Zpub g l C β : ℝ) : ℂ) * I V
        ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) := by
    show ∫ V, I V ∂((Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar).withDensity
      fun U => ENNReal.ofReal (Real.exp (-β * YangMills.wilsonEnergy U) / Zpub g l C β)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hden
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), Complex.real_smul]
  have hint : Integrable (fun V : YangMills.Configuration g l =>
      ((Real.exp (-β * YangMills.wilsonEnergy V) : ℝ) : ℂ) * I V)
      (Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) := by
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
  have hsplit : ∫ V, ((Real.exp (-β * YangMills.wilsonEnergy V) : ℝ) : ℂ) * I V
        ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) =
      ((∫ V, (I V).re * Real.exp (-β * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ) +
        Complex.I * ((∫ V, (I V).im * Real.exp (-β * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ) := by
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
  rw [hw, ← hsplit]
  have e : ∀ V : YangMills.Configuration g l,
      ((Real.exp (-β * YangMills.wilsonEnergy V) / Zpub g l C β : ℝ) : ℂ) * I V =
        ((Zpub g l C β)⁻¹ : ℂ) * (((Real.exp (-β * YangMills.wilsonEnergy V) : ℝ) : ℂ) * I V) :=
    fun V => by push_cast; ring
  simp_rw [e]
  rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hZ.ne'), one_mul]

/-- **One-point finite moment.** `Z · C.finiteMoment N p ![v] ![x] = ∫ Re e^{-βE} + i ∫ Im e^{-βE}`
for the insertion `C.insertion N p v x` (`β = C.beta N p`). -/
theorem Zpub_mul_finiteMoment (C : YangMills.WilsonFamily g) (hreg : YangMills.WilsonRegularity C)
    (N p : ℕ) (hβ : 0 ≤ C.beta N p) (v : C.Token) (x : YangMills.Site (C.period p * C.denominator N)) :
    (Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) * C.finiteMoment N p ![v] ![x] =
      ((∫ V, (C.insertion N p v x V).re * Real.exp (-(C.beta N p) * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site (C.period p * C.denominator N) × YangMills.Axis =>
            C.haar) : ℝ) : ℂ) +
        Complex.I * ((∫ V, (C.insertion N p v x V).im *
            Real.exp (-(C.beta N p) * YangMills.wilsonEnergy V)
          ∂(Measure.pi fun _ : YangMills.Site (C.period p * C.denominator N) × YangMills.Axis =>
            C.haar) : ℝ) : ℂ) := by
  obtain ⟨K, hK⟩ := exists_bound_insertion g C hreg N p v x
  rw [← Zpub_mul_integral_wilsonLaw g _ C hβ (measurable_insertion g C hreg N p v x) hK]
  unfold YangMills.WilsonFamily.finiteMoment
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero]

end MassGapBridge.Public
