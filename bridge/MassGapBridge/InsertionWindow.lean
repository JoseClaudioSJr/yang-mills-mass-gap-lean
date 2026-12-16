import MassGapBridge.InsertionReflection

/-!
# Phase 2.3c, item 3 (part 1) — window-local observables are slab observables (O-2.3b-2)

On the rectangular torus `RTorus (r + m + 2) S`, the slab placed at times `r, …, r+m+1` reads
* the spatial links of the slices `r, …, r+m+1`, and
* the temporal links leaving the slices `r, …, r+m`.

`InSlab r m ℓ` says that the link `ℓ` is one of them. An observable `I` of the full configuration
is *window-local* (`WindowLocal r m I`) if it depends only on those links. For such `I` we build
the slab observable `slabObsOf r m I (V, W) := I (fillConfig r m (V, W))`, where `fillConfig` puts
`(V, W)` on the window links and the neutral element `1` on every other link, and prove:

* `window_factor`: `I U = slabObsOf r m I (windowObs r m U)` for every `U`, where `windowObs`
  reads the slab variables of `U`; so the choice of the neutral filling is irrelevant;
* `hasSum_trace_window`: `Σᵢ ⟪bᵢ, T^{r+1} A_{slabObsOf I} bᵢ⟫ = ∫ I e^{-βS}` in any Hilbert basis;
* `hasSum_trace_windowC`: the same for complex `I` (real and imaginary parts).

No seed is used. The public insertions are connected to `WindowLocal` in a later step.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5

noncomputable section

namespace MassGapBridge.Slab

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}
local notation "SConfig" => YangMillsMassGap.R5.SConfigG G
local notation "TConfig" => YangMillsMassGap.R5.TConfigG G
local notation "slices" => YangMillsMassGap.R5.slicesG G
local notation "transferOp" => YangMillsMassGap.R5.transferOpG G
local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- The links read by the slab at times `r, …, r+m+1`. -/
def InSlab (r m : ℕ) (ℓ : Link (RTorus (r + (m + 2)) S)) : Prop :=
  r ≤ ℓ.site.1.val ∧ (ℓ.dir = 0 → ℓ.site.1.val ≤ r + m)

/-- The slab variables of a configuration (the same as `placeG` reads). -/
def windowObs (r m : ℕ) (U : GaugeConfig G (RTorus (r + (m + 2)) S)) : SlabObs G S m :=
  (fun j => sliceV U (Fin.natAdd r j), fun j => sliceW U (Fin.natAdd r j.castSucc))

/-- The configuration equal to `(V, W)` on the window links and to `1` elsewhere. -/
def fillConfig (r m : ℕ) (x : SlabObs G S m) : GaugeConfig G (RTorus (r + (m + 2)) S) :=
  fun ℓ =>
    if h : r ≤ ℓ.site.1.val then
      if h0 : ℓ.dir = 0 then
        if hk : ℓ.site.1.val - r < m + 1 then x.2 ⟨ℓ.site.1.val - r, hk⟩ ℓ.site.2 else 1
      else
        x.1 ⟨ℓ.site.1.val - r, by have := ZMod.val_lt ℓ.site.1; omega⟩ (ℓ.site.2, ℓ.dir.pred h0)
    else 1

/-- Observables depending only on the window links. -/
def WindowLocal (r m : ℕ) {E : Type*} (I : GaugeConfig G (RTorus (r + (m + 2)) S) → E) : Prop :=
  ∀ U U' : GaugeConfig G (RTorus (r + (m + 2)) S), (∀ ℓ, InSlab r m ℓ → U ℓ = U' ℓ) → I U = I U'

/-- The slab observable of a window-local observable. -/
def slabObsOf (r m : ℕ) {E : Type*} (I : GaugeConfig G (RTorus (r + (m + 2)) S) → E) :
    SlabObs G S m → E :=
  fun x => I (fillConfig r m x)

omit [∀ k, NeZero (S k)] in
theorem measurable_fillConfig (r m : ℕ) : Measurable (fillConfig (G := G) (S := S) r m) := by
  refine measurable_pi_lambda _ fun ℓ => ?_
  by_cases h : r ≤ ℓ.site.1.val
  · by_cases h0 : ℓ.dir = 0
    · by_cases hk : ℓ.site.1.val - r < m + 1
      · simp only [fillConfig, dif_pos h, dif_pos h0, dif_pos hk]
        exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
      · simp only [fillConfig, dif_pos h, dif_pos h0, dif_neg hk]
        exact measurable_const
    · simp only [fillConfig, dif_pos h, dif_neg h0]
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [fillConfig, dif_neg h]
    exact measurable_const

theorem natAdd_sub_eq {r m : ℕ} (t : ZMod (r + (m + 2))) (h : r ≤ t.val) (hk : t.val - r < m + 2) :
    (Fin.natAdd r ⟨t.val - r, hk⟩ : ZMod (r + (m + 2))) = t := by
  have key : ∀ s : Fin (r + (m + 2)), r ≤ s.val → (hs : s.val - r < m + 2) →
      Fin.natAdd r ⟨s.val - r, hs⟩ = s := fun s hs _ => Fin.ext (by simp only [Fin.val_natAdd]; omega)
  exact key t h hk

omit [∀ k, NeZero (S k)] in
/-- `fillConfig` of the slab variables of `U` agrees with `U` on every window link. -/
theorem fillConfig_window (r m : ℕ) (U : GaugeConfig G (RTorus (r + (m + 2)) S))
    (ℓ : Link (RTorus (r + (m + 2)) S)) (hℓ : InSlab r m ℓ) :
    fillConfig r m (windowObs r m U) ℓ = U ℓ := by
  obtain ⟨⟨t, y⟩, μ⟩ := ℓ
  obtain ⟨h, h0'⟩ := hℓ
  change r ≤ t.val at h
  change μ = 0 → t.val ≤ r + m at h0'
  have ht : t.val < r + (m + 2) := ZMod.val_lt t
  by_cases h0 : μ = 0
  · subst h0
    have hk : t.val - r < m + 1 := by have := h0' rfl; omega
    dsimp only [fillConfig]
    rw [dif_pos h, dif_pos rfl, dif_pos hk]
    show U ⟨site (Fin.natAdd r ⟨t.val - r, (by omega : t.val - r < m + 2)⟩) y, 0⟩ = U ⟨(t, y), 0⟩
    rw [natAdd_sub_eq t h]
    rfl
  · dsimp only [fillConfig]
    rw [dif_pos h, dif_neg h0]
    show U ⟨site (Fin.natAdd r ⟨t.val - r, (by omega : t.val - r < m + 2)⟩) y, (μ.pred h0).succ⟩ =
      U ⟨(t, y), μ⟩
    rw [natAdd_sub_eq t h, Fin.succ_pred]
    rfl

omit [∀ k, NeZero (S k)] in
/-- **Window factorization.** A window-local observable is its slab observable evaluated on the
slab variables; the neutral filling outside the window is irrelevant. -/
theorem window_factor {r m : ℕ} {E : Type*} {I : GaugeConfig G (RTorus (r + (m + 2)) S) → E}
    (hI : WindowLocal r m I) (U : GaugeConfig G (RTorus (r + (m + 2)) S)) :
    I U = slabObsOf r m I (windowObs r m U) :=
  hI _ _ fun ℓ hℓ => (fillConfig_window r m U ℓ hℓ).symm

omit [∀ k, NeZero (S k)] in
theorem placeG_slices {r m : ℕ} (F : SlabObs G S m → ℝ)
    (U : GaugeConfig G (RTorus (r + (m + 2)) S)) :
    placeG G r F (slices U) = F (windowObs r m U) := rfl

/-- **Moment of a window-local observable = trace of the slab operator** (real case), in any
Hilbert basis, on the torus of time extent `r + m + 2`. -/
theorem hasSum_trace_window {β : ℝ} (hβ : 0 ≤ β) {r m : ℕ}
    {I : GaugeConfig G (RTorus (r + (m + 2)) S) → ℝ} (hI : WindowLocal r m I)
    (hIm : Measurable I) {C : ℝ} (hC : ∀ U, |I U| ≤ C) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => inner ℂ (b i) (((transferOp hβ) ^ (r + 1))
        (slabOp hβ (hIm.comp (measurable_fillConfig r m)) (fun _ => hC _) (b i))))
      ((∫ U, I U * boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) : ℝ) : ℂ) := by
  have e : ∫ U, I U * boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) =
      ∫ U, placeG G r (slabObsOf r m I) (slices U) * boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by
      dsimp only
      rw [placeG_slices, ← window_factor hI U])
  rw [e]
  exact hasSum_trace_torus_slab hβ (hIm.comp (measurable_fillConfig r m)) (fun _ => hC _) b

/-- **Moment of a complex window-local observable = trace of the complex slab operator.** -/
theorem hasSum_trace_windowC {β : ℝ} (hβ : 0 ≤ β) {r m : ℕ}
    {I : GaugeConfig G (RTorus (r + (m + 2)) S) → ℂ} (hI : WindowLocal r m I)
    (hIm : Measurable I) {C : ℝ} (hC : ∀ U, ‖I U‖ ≤ C) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => inner ℂ (b i) (((transferOp hβ) ^ (r + 1))
        (slabOpC hβ (hIm.comp (measurable_fillConfig r m)) (fun _ => hC _) (b i))))
      (((∫ U, (I U).re * boltz β U
          ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) : ℝ) : ℂ) +
        Complex.I * ((∫ U, (I U).im * boltz β U
          ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) : ℝ) : ℂ)) := by
  have eR : ∫ U, (I U).re * boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) =
      ∫ U, placeG G r (Complex.re ∘ slabObsOf r m I) (slices U) * boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by
      dsimp only
      rw [placeG_slices, Function.comp_apply, ← window_factor hI U])
  have eI : ∫ U, (I U).im * boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) =
      ∫ U, placeG G r (Complex.im ∘ slabObsOf r m I) (slices U) * boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by
      dsimp only
      rw [placeG_slices, Function.comp_apply, ← window_factor hI U])
  rw [eR, eI]
  exact hasSum_trace_torus_slabC hβ (hIm.comp (measurable_fillConfig r m)) (fun _ => hC _) b

/-- A time index of the slab, as an element of `ZMod (r + (m + 2))`. -/
abbrev tz (r m : ℕ) (a : Fin (r + (m + 2))) : ZMod (r + (m + 2)) := a

theorem val_tz (r m : ℕ) (a : Fin (r + (m + 2))) : ZMod.val (tz r m a) = a.val := rfl

/-! ## Slab variables of the filled configuration; locality of `windowObs` -/

omit [∀ k, NeZero (S k)] in
/-- Reading the slab variables of the filled configuration gives them back. -/
theorem windowObs_fill (r m : ℕ) (x : SlabObs G S m) : windowObs r m (fillConfig r m x) = x := by
  refine Prod.ext (funext fun j => funext fun e => ?_) (funext fun j => funext fun y => ?_)
  · have h : r ≤ ZMod.val (tz r m (Fin.natAdd r j)) := by
      show r ≤ (Fin.natAdd r j).val; simp
    show fillConfig r m x ⟨site (Fin.natAdd r j) e.1, e.2.succ⟩ = x.1 j e
    dsimp only [fillConfig, site]
    rw [dif_pos h, dif_neg (Fin.succ_ne_zero _)]
    refine congrArg₂ (fun (a : Fin (m + 2)) (b : SLink S) => x.1 a b) (Fin.ext ?_)
      (Prod.ext rfl (Fin.pred_succ (h := Fin.succ_ne_zero _) _))
    show (Fin.natAdd r j).val - r = j.val
    simp
  · have h : r ≤ ZMod.val (tz r m (Fin.natAdd r j.castSucc)) := by
      show r ≤ (Fin.natAdd r j.castSucc).val; simp
    have hk : ZMod.val (tz r m (Fin.natAdd r j.castSucc)) - r < m + 1 := by
      show (Fin.natAdd r j.castSucc).val - r < m + 1
      simp only [Fin.val_natAdd, Fin.val_castSucc]; omega
    show fillConfig r m x ⟨site (Fin.natAdd r j.castSucc) y, 0⟩ = x.2 j y
    dsimp only [fillConfig, site]
    rw [dif_pos h, dif_pos rfl, dif_pos hk]
    refine congrArg₂ (fun (a : Fin (m + 1)) (b : SSite S) => x.2 a b) (Fin.ext ?_) rfl
    show (Fin.natAdd r j.castSucc).val - r = j.val
    simp

omit [∀ k, NeZero (S k)] in
/-- `windowObs` only reads window links. -/
theorem windowObs_congr (r m : ℕ) {U U' : GaugeConfig G (RTorus (r + (m + 2)) S)}
    (h : ∀ ℓ, InSlab r m ℓ → U ℓ = U' ℓ) : windowObs r m U = windowObs r m U' := by
  refine Prod.ext (funext fun j => funext fun e => ?_) (funext fun j => funext fun y => ?_)
  · refine h ⟨site (Fin.natAdd r j) e.1, e.2.succ⟩ ⟨?_, fun h0 => absurd h0 (Fin.succ_ne_zero _)⟩
    show r ≤ (Fin.natAdd r j).val; simp
  · refine h ⟨site (Fin.natAdd r j.castSucc) y, 0⟩ ⟨?_, fun _ => ?_⟩
    · show r ≤ (Fin.natAdd r j.castSucc).val; simp
    · show (Fin.natAdd r j.castSucc).val ≤ r + m
      simp only [Fin.val_natAdd, Fin.val_castSucc]; omega

omit [∀ k, NeZero (S k)] in
/-- Observables factoring through `windowObs` are window-local. -/
theorem windowLocal_of_factor (r m : ℕ) {E : Type*} {I : GaugeConfig G (RTorus (r + (m + 2)) S) → E}
    (F : SlabObs G S m → E) (hF : ∀ U, I U = F (windowObs r m U)) : WindowLocal r m I :=
  fun U U' h => by rw [hF U, hF U', windowObs_congr r m h]

/-! ## Time reflection of the window -/

/-- Time reflection `t ↦ τ - t` of a configuration on `RTorus n S`. Spatial links are carried to the
reflected slice; the temporal link leaving `t` becomes the inverse of the temporal link leaving
`τ - t - 1` (the convention of the public `timeMirrorLinks`, there with `τ = 0`). -/
def reflLinks {n : ℕ} (τ : ZMod n) (U : GaugeConfig G (RTorus n S)) : GaugeConfig G (RTorus n S) :=
  fun ℓ => if ℓ.dir = 0 then (U ⟨(τ - ℓ.site.1 - 1, ℓ.site.2), 0⟩)⁻¹
    else U ⟨(τ - ℓ.site.1, ℓ.site.2), ℓ.dir⟩

/-- The centre `τ = 2r + m + 1`, which maps the window `r, …, r+m+1` onto itself. -/
def windowCentre (r m : ℕ) : ZMod (r + (m + 2)) := ((2 * r + m + 1 : ℕ) : ZMod (r + (m + 2)))

theorem centre_sub_natAdd (r m : ℕ) (j : Fin (m + 2)) :
    windowCentre r m - tz r m (Fin.natAdd r j) =
      tz r m (Fin.natAdd r (Fin.rev j)) := by
  apply ZMod.val_injective
  have hv : ZMod.val (tz r m (Fin.natAdd r j)) = r + j.val := by
    show (Fin.natAdd r j).val = _; simp
  have hv' : ZMod.val (tz r m (Fin.natAdd r (Fin.rev j))) = r + (m + 1 - j.val) := by
    show (Fin.natAdd r (Fin.rev j)).val = _; simp [Fin.val_rev]
  have hj := j.isLt
  have e : windowCentre r m - tz r m (Fin.natAdd r j) =
      ((r + (m + 1 - j.val) : ℕ) : ZMod (r + (m + 2))) := by
    rw [← ZMod.natCast_zmod_val (tz r m (Fin.natAdd r j)), hv]
    unfold windowCentre
    rw [Nat.cast_add r (m + 1 - j.val), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [e, hv', ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem centre_sub_natAdd_one (r m : ℕ) (j : Fin (m + 1)) :
    windowCentre r m - tz r m (Fin.natAdd r j.castSucc) - 1 =
      tz r m (Fin.natAdd r (Fin.rev j).castSucc) := by
  apply ZMod.val_injective
  have hv : ZMod.val (tz r m (Fin.natAdd r j.castSucc)) = r + j.val := by
    show (Fin.natAdd r j.castSucc).val = _; simp
  have hv' : ZMod.val (tz r m (Fin.natAdd r (Fin.rev j).castSucc)) =
      r + (m - j.val) := by
    show (Fin.natAdd r (Fin.rev j).castSucc).val = _; simp [Fin.val_rev]
  have hj := j.isLt
  have e : windowCentre r m - tz r m (Fin.natAdd r j.castSucc) - 1 =
      ((r + (m - j.val) : ℕ) : ZMod (r + (m + 2))) := by
    rw [← ZMod.natCast_zmod_val (tz r m (Fin.natAdd r j.castSucc)), hv]
    unfold windowCentre
    rw [Nat.cast_add r (m - j.val), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [e, hv', ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

omit [∀ k, NeZero (S k)] in
/-- **The reflection about the window centre acts on slab variables as `Θ`.** -/
theorem windowObs_refl (r m : ℕ) (U : GaugeConfig G (RTorus (r + (m + 2)) S)) :
    windowObs r m (reflLinks (windowCentre r m) U) = thetaObs (windowObs r m U) := by
  refine Prod.ext (funext fun j => funext fun e => ?_) (funext fun j => funext fun y => ?_)
  · show reflLinks (windowCentre r m) U ⟨site (Fin.natAdd r j) e.1, e.2.succ⟩ =
      U ⟨site (Fin.natAdd r (Fin.rev j)) e.1, e.2.succ⟩
    dsimp only [reflLinks]
    rw [if_neg (Fin.succ_ne_zero _)]
    show U ⟨(windowCentre r m - tz r m (Fin.natAdd r j), e.1), e.2.succ⟩ = _
    rw [centre_sub_natAdd]
    rfl
  · show reflLinks (windowCentre r m) U ⟨site (Fin.natAdd r j.castSucc) y, 0⟩ =
      (U ⟨site (Fin.natAdd r (Fin.rev j).castSucc) y, 0⟩)⁻¹
    dsimp only [reflLinks]
    rw [if_pos rfl]
    show (U ⟨(windowCentre r m - tz r m (Fin.natAdd r j.castSucc) - 1, y), 0⟩)⁻¹ = _
    rw [centre_sub_natAdd_one]
    rfl

omit [∀ k, NeZero (S k)] in
theorem windowLocal_refl {r m : ℕ} {E : Type*} {I : GaugeConfig G (RTorus (r + (m + 2)) S) → E}
    (hI : WindowLocal r m I) : WindowLocal r m (I ∘ reflLinks (windowCentre r m)) :=
  windowLocal_of_factor r m (slabObsOf r m I ∘ thetaObs) fun U => by
    rw [Function.comp_apply, window_factor hI, windowObs_refl]; rfl

omit [∀ k, NeZero (S k)] in
/-- The slab observable of the reflected observable is `F ∘ Θ`. -/
theorem slabObsOf_refl {r m : ℕ} {E : Type*} {I : GaugeConfig G (RTorus (r + (m + 2)) S) → E}
    (hI : WindowLocal r m I) :
    slabObsOf r m (I ∘ reflLinks (windowCentre r m)) = slabObsOf r m I ∘ thetaObs :=
  funext fun x => by
    show I (reflLinks (windowCentre r m) (fillConfig r m x)) = I (fillConfig r m (thetaObs x))
    rw [window_factor hI (reflLinks _ _), windowObs_refl, windowObs_fill]
    rfl

omit [∀ k, NeZero (S k)] in
theorem measurable_reflLinks {n : ℕ} (τ : ZMod n) :
    Measurable (reflLinks (G := G) (S := S) τ) := by
  refine measurable_pi_lambda _ fun ℓ => ?_
  by_cases h0 : ℓ.dir = 0
  · simp only [reflLinks, if_pos h0]
    exact measurable_inv.comp (measurable_pi_apply _)
  · simp only [reflLinks, if_neg h0]
    exact measurable_pi_apply _

/-- `slabOpC` depends only on the observable, not on the proofs or the bound. -/
theorem slabOpC_congr {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F F' : SlabObs G S m → ℂ} (h : F = F')
    (hF : Measurable F) (hF' : Measurable F') {C C' : ℝ} (hC : ∀ x, ‖F x‖ ≤ C)
    (hC' : ∀ x, ‖F' x‖ ≤ C') : slabOpC hβ hF hC = slabOpC hβ hF' hC' := by
  subst h
  have h1 : slabOp hβ (Complex.measurable_re.comp hF) (abs_re_le_of hC) =
      slabOp hβ (Complex.measurable_re.comp hF') (abs_re_le_of hC') := kOp_congr rfl _ _ _ _
  have h2 : slabOp hβ (Complex.measurable_im.comp hF) (abs_im_le_of hC) =
      slabOp hβ (Complex.measurable_im.comp hF') (abs_im_le_of hC') := kOp_congr rfl _ _ _ _
  unfold slabOpC
  rw [h1, h2]

/-- **Reflection of a window-local observable gives the adjoint slab operator**:
`A_{conj ∘ I ∘ refl} = (A_I)*`, with the reflection about the window centre. -/
theorem slabOpC_window_reflect {β : ℝ} (hβ : 0 ≤ β) {r m : ℕ}
    {I : GaugeConfig G (RTorus (r + (m + 2)) S) → ℂ} (hI : WindowLocal r m I)
    (hIm : Measurable I) {C : ℝ} (hC : ∀ U, ‖I U‖ ≤ C) :
    slabOpC hβ (((Complex.continuous_conj.measurable.comp hIm).comp
        (measurable_reflLinks (windowCentre r m))).comp (measurable_fillConfig r m))
        (fun _ => by simp only [Function.comp_apply, Complex.norm_conj]; exact hC _) =
      ContinuousLinearMap.adjoint (slabOpC hβ (hIm.comp (measurable_fillConfig r m)) (fun _ => hC _)) := by
  rw [← slabOpC_reflect]
  refine slabOpC_congr hβ ?_ _ _ _ _
  have h := slabObsOf_refl (E := ℂ) hI
  funext x
  have hx := congrFun h x
  simp only [Function.comp_apply] at hx ⊢
  show (starRingEnd ℂ) (I (reflLinks (windowCentre r m) (fillConfig r m x))) =
    (starRingEnd ℂ) (slabObsOf r m I (thetaObs x))
  rw [← hx]
  rfl

end MassGapBridge.Slab
