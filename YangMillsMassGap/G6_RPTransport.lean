import YangMillsMassGap.G6_Symmetry
import YangMillsMassGap.G5C_RP

/-!
# G6 (chessboard, step 2): reflection positivity in every direction and at every position

Setting: the torus `(ℤ/L)^4` with `L = 2N`, `N ≥ 1`, and the SU(2) Wilson measure `μ_β`.
G5-C1 proved reflection positivity for the time reflection `Θ` (`reflConfig`), planes between
sites at times `−½` and `N − ½`, for bounded measurable real `F` depending only on the links of
`Λ₊ = {0 ≤ t < N}` (`IsPosLink N`).

* **General transport** (`rp_conj`): if `S` is measurable, preserves `μ_β`, has a measurable left
  inverse `S⁻¹`, and every function depending only on the links of a set `P` becomes, after
  `S⁻¹`, a function depending only on the links of `Λ₊`, then
  `∫ F(S⁻¹ Θ S U) F(U) dμ_β ≥ 0` for every bounded measurable real `F` depending only on `P`.
  Proof: with `G = F ∘ S⁻¹`, the integral equals `∫ G(ΘV) G(V) dμ_β(V) ≥ 0`.
* **Time reflection preserves the Wilson measure** (`ymMeasure_reflConfig`).
* **Frame change** (`frameConfig μ c`): translate by `c e_μ`, then swap the coordinates `0` and
  `μ` (`frameConfig = P_{(0 μ)} ∘ T_{c e_μ}`); it preserves `μ_β` (`ymMeasure_frame`) and has the
  two-sided inverse `frameInv`.
* **Transported reflection** `reflAt μ c = frameInv ∘ Θ ∘ frameConfig`, for every direction `μ`
  and every offset `c ∈ ℤ/L`:
  - involution (`reflAt_reflAt`), preserves `μ_β` (`ymMeasure_reflAt`);
  - **positive half** `posAt N μ c`: links whose `μ`-coordinate satisfies `(x_μ − c).val < N`, and,
    for links in direction `μ`, also `(x_μ − c).val + 1 < N` (both endpoints in the half). Exact
    correspondence with `Λ₊` (`isPosLink_frame_iff`): `ℓ ∈ posAt N μ c` iff the link that
    `frameInv` reads at `ℓ` is in `Λ₊`;
  - **reflection positivity** (`reflection_positivity_at`): for every bounded measurable real `F`
    depending only on the links of `posAt N μ c`, `∫ F(reflAt μ c U) F(U) dμ_β(U) ≥ 0`.

Functions depending on links outside `posAt N μ c` (in particular on links crossing a reflection
plane) are **not** covered. Nothing here is a chessboard estimate yet.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C

variable {L : ℕ} [NeZero L] {N : ℕ}

/-! ## The time reflection preserves the Wilson measure -/

/-- `θ` on plaquettes, as an equivalence. -/
def reflPlaqEquiv : Plaquette (Torus4D L) ≃ Plaquette (Torus4D L) :=
  ⟨reflPlaq, reflPlaq, reflPlaq_reflPlaq, reflPlaq_reflPlaq⟩

theorem wilsonAction_reflConfig (β : ℝ) (U : GaugeConfig (Torus4D L)) :
    wilsonAction β (reflConfig U) = wilsonAction β U := by
  unfold wilsonAction
  refine congrArg (β * ·) ?_
  exact (Fintype.sum_equiv reflPlaqEquiv (fun p => plaqTerm U p)
    (fun p => plaqTerm (reflConfig U) p) fun p => (plaqTerm_refl U p).symm).symm

/-- **`Θ` preserves the Wilson measure.** -/
theorem ymMeasure_reflConfig (β : ℝ) :
    (ymMeasure (Site := Torus4D L) β).map reflConfig = ymMeasure β :=
  ymMeasure_map_of_invariant β measurable_reflConfig haarConfig_reflConfig
    (wilsonAction_reflConfig β)

/-! ## General transport of reflection positivity -/

/-- **Transport of reflection positivity by a measure-preserving map.** -/
theorem rp_conj (hLN : L = 2 * N) (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {S Sinv : GaugeConfig (Torus4D L) → GaugeConfig (Torus4D L)}
    (hS : Measurable S) (hSinv : Measurable Sinv) (hinv : ∀ U, Sinv (S U) = U)
    (hμ : (ymMeasure (Site := Torus4D L) β).map S = ymMeasure β)
    {P : Link (Torus4D L) → Prop}
    (hP : ∀ U U' : GaugeConfig (Torus4D L), (∀ ℓ, IsPosLink N ℓ → U ℓ = U' ℓ) →
      ∀ ℓ, P ℓ → Sinv U ℓ = Sinv U' ℓ)
    (F : GaugeConfig (Torus4D L) → ℝ) (hF : Measurable F) {C : ℝ} (hC : ∀ U, |F U| ≤ C)
    (hloc : ∀ U U' : GaugeConfig (Torus4D L), (∀ ℓ, P ℓ → U ℓ = U' ℓ) → F U = F U') :
    0 ≤ ∫ U, F (Sinv (reflConfig (S U))) * F U ∂(ymMeasure (Site := Torus4D L) β) := by
  have hG := reflection_positivity (N := N) hLN hN hβ (fun V => F (Sinv V)) (hF.comp hSinv)
    (C := C) (fun V => hC _) (fun V V' h => hloc _ _ (hP V V' h))
  have hm : Measurable fun V : GaugeConfig (Torus4D L) => F (Sinv (reflConfig V)) * F (Sinv V) :=
    (hF.comp (hSinv.comp measurable_reflConfig)).mul (hF.comp hSinv)
  rw [← hμ, integral_map hS.aemeasurable hm.aestronglyMeasurable] at hG
  simpa only [hinv] using hG

/-! ## Frame change: direction `μ` and offset `c` become time and `0` -/

/-- The vector `c e_μ`. -/
def frameShift (μ : Fin 4) (c : ZMod L) : Torus4D L := fun ν => if ν = μ then c else 0

/-- Frame change `P_{(0 μ)} ∘ T_{c e_μ}`. -/
def frameConfig (μ : Fin 4) (c : ZMod L) (U : GaugeConfig (Torus4D L)) :
    GaugeConfig (Torus4D L) :=
  dirPermConfig (Equiv.swap 0 μ) (transConfig (frameShift μ c) U)

/-- Inverse frame change `T_{−c e_μ} ∘ P_{(0 μ)}`. -/
def frameInv (μ : Fin 4) (c : ZMod L) (V : GaugeConfig (Torus4D L)) : GaugeConfig (Torus4D L) :=
  transConfig (-frameShift μ c) (dirPermConfig (Equiv.swap 0 μ) V)

omit [NeZero L] in
theorem permLink_swap_swap (μ : Fin 4) (ℓ : Link (Torus4D L)) :
    permLink (Equiv.swap 0 μ) (permLink (Equiv.swap 0 μ) ℓ) = ℓ := by
  obtain ⟨x, κ⟩ := ℓ
  have hs : permSite (Equiv.swap 0 μ) (permSite (Equiv.swap 0 μ) x) = x := by
    funext ν
    show x ((Equiv.swap 0 μ).symm ((Equiv.swap 0 μ).symm ν)) = x ν
    rw [Equiv.symm_swap, Equiv.swap_apply_self]
  simp only [permLink, Equiv.swap_apply_self, hs]

omit [NeZero L] in
theorem dirPermConfig_swap_swap (μ : Fin 4) (V : GaugeConfig (Torus4D L)) :
    dirPermConfig (Equiv.swap 0 μ) (dirPermConfig (Equiv.swap 0 μ) V) = V := by
  funext ℓ
  show V (permLink (Equiv.swap 0 μ) (permLink (Equiv.swap 0 μ) ℓ)) = V ℓ
  rw [permLink_swap_swap]

omit [NeZero L] in
theorem transConfig_neg_trans (a : Torus4D L) (U : GaugeConfig (Torus4D L)) :
    transConfig (-a) (transConfig a U) = U := by
  funext ℓ
  obtain ⟨x, κ⟩ := ℓ
  show U ⟨x + -a + a, κ⟩ = U ⟨x, κ⟩
  rw [neg_add_cancel_right]

omit [NeZero L] in
theorem transConfig_trans_neg (a : Torus4D L) (U : GaugeConfig (Torus4D L)) :
    transConfig a (transConfig (-a) U) = U := by
  funext ℓ
  obtain ⟨x, κ⟩ := ℓ
  show U ⟨x + a + -a, κ⟩ = U ⟨x, κ⟩
  rw [add_neg_cancel_right]

omit [NeZero L] in
theorem frameInv_frameConfig (μ : Fin 4) (c : ZMod L) (U : GaugeConfig (Torus4D L)) :
    frameInv μ c (frameConfig μ c U) = U := by
  simp only [frameInv, frameConfig, dirPermConfig_swap_swap, transConfig_neg_trans]

omit [NeZero L] in
theorem frameConfig_frameInv (μ : Fin 4) (c : ZMod L) (V : GaugeConfig (Torus4D L)) :
    frameConfig μ c (frameInv μ c V) = V := by
  simp only [frameInv, frameConfig, transConfig_trans_neg, dirPermConfig_swap_swap]

omit [NeZero L] in
theorem measurable_frameConfig (μ : Fin 4) (c : ZMod L) :
    Measurable (frameConfig (L := L) μ c) :=
  (measurable_dirPermConfig _).comp (measurable_transConfig _)

omit [NeZero L] in
theorem measurable_frameInv (μ : Fin 4) (c : ZMod L) : Measurable (frameInv (L := L) μ c) :=
  (measurable_transConfig _).comp (measurable_dirPermConfig _)

theorem ymMeasure_frame (β : ℝ) (μ : Fin 4) (c : ZMod L) :
    (ymMeasure (Site := Torus4D L) β).map (frameConfig μ c) = ymMeasure β := by
  have h : frameConfig (L := L) μ c =
      dirPermConfig (Equiv.swap 0 μ) ∘ transConfig (frameShift μ c) := rfl
  rw [h, ← Measure.map_map (measurable_dirPermConfig _) (measurable_transConfig _),
    ymMeasure_trans, ymMeasure_dirPerm]

theorem ymMeasure_frameInv (β : ℝ) (μ : Fin 4) (c : ZMod L) :
    (ymMeasure (Site := Torus4D L) β).map (frameInv μ c) = ymMeasure β := by
  have h : frameInv (L := L) μ c =
      transConfig (-frameShift μ c) ∘ dirPermConfig (Equiv.swap 0 μ) := rfl
  rw [h, ← Measure.map_map (measurable_transConfig _) (measurable_dirPermConfig _),
    ymMeasure_dirPerm, ymMeasure_trans]

/-! ## The transported reflection and its positive half -/

/-- **Reflection in direction `μ` with offset `c`**: `frameInv ∘ Θ ∘ frameConfig`. Its planes lie
between sites, at `x_μ = c − ½` and `x_μ = c + N − ½`. -/
def reflAt (μ : Fin 4) (c : ZMod L) (U : GaugeConfig (Torus4D L)) : GaugeConfig (Torus4D L) :=
  frameInv μ c (reflConfig (frameConfig μ c U))

variable (N) in
/-- **Positive half for `reflAt μ c`**: links with both endpoints at `μ`-coordinate in
`{c, …, c + N − 1}`. -/
def posAt (μ : Fin 4) (c : ZMod L) (ℓ : Link (Torus4D L)) : Prop :=
  if ℓ.dir = μ then (ℓ.site μ - c).val + 1 < N else (ℓ.site μ - c).val < N

omit [NeZero L] in
/-- `frameInv V` reads `V` at the link `permLink (0 μ) (ℓ − c e_μ)`. -/
theorem frameInv_apply (μ : Fin 4) (c : ZMod L) (V : GaugeConfig (Torus4D L))
    (ℓ : Link (Torus4D L)) :
    frameInv μ c V ℓ = V (permLink (Equiv.swap 0 μ) (transLink (-frameShift μ c) ℓ)) := rfl

omit [NeZero L] in
/-- **Exact correspondence of positive halves**: `ℓ` is in the positive half of `reflAt μ c` iff the
link that `frameInv` reads at `ℓ` is in `Λ₊`. -/
theorem isPosLink_frame_iff (μ : Fin 4) (c : ZMod L) (ℓ : Link (Torus4D L)) :
    IsPosLink N (permLink (Equiv.swap 0 μ) (transLink (-frameShift μ c) ℓ)) ↔
      posAt N μ c ℓ := by
  have h0 : (permLink (Equiv.swap 0 μ) (transLink (-frameShift μ c) ℓ)).site 0 =
      ℓ.site μ - c := by
    show (ℓ.site + -frameShift μ c) ((Equiv.swap 0 μ).symm 0) = ℓ.site μ - c
    rw [Equiv.symm_swap, Equiv.swap_apply_left, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
    simp [frameShift]
  have hd : (permLink (Equiv.swap 0 μ) (transLink (-frameShift μ c) ℓ)).dir = 0 ↔
      ℓ.dir = μ := by
    show Equiv.swap 0 μ ℓ.dir = 0 ↔ ℓ.dir = μ
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  unfold IsPosLink posAt
  rw [h0]
  by_cases h : ℓ.dir = μ
  · rw [if_pos (hd.2 h), if_pos h]
  · rw [if_neg (mt hd.1 h), if_neg h]

omit [NeZero L] in
/-- **`reflAt μ c` is an involution.** -/
theorem reflAt_reflAt (μ : Fin 4) (c : ZMod L) (U : GaugeConfig (Torus4D L)) :
    reflAt μ c (reflAt μ c U) = U := by
  simp only [reflAt, frameConfig_frameInv, reflConfig_reflConfig, frameInv_frameConfig]

omit [NeZero L] in
theorem measurable_reflAt (μ : Fin 4) (c : ZMod L) : Measurable (reflAt (L := L) μ c) :=
  (measurable_frameInv μ c).comp (measurable_reflConfig.comp (measurable_frameConfig μ c))

/-- **`reflAt μ c` preserves the Wilson measure.** -/
theorem ymMeasure_reflAt (β : ℝ) (μ : Fin 4) (c : ZMod L) :
    (ymMeasure (Site := Torus4D L) β).map (reflAt μ c) = ymMeasure β := by
  have h : reflAt (L := L) μ c = frameInv μ c ∘ reflConfig ∘ frameConfig μ c := rfl
  rw [h, ← Measure.map_map (measurable_frameInv μ c)
      (measurable_reflConfig.comp (measurable_frameConfig μ c)),
    ← Measure.map_map measurable_reflConfig (measurable_frameConfig μ c),
    ymMeasure_frame, ymMeasure_reflConfig, ymMeasure_frameInv]

/-- **Reflection positivity in direction `μ` at offset `c`.** For `L = 2N`, `N ≥ 1`, `β ≥ 0` and
every bounded measurable real `F` depending only on the links of `posAt N μ c`,
`∫ F(reflAt μ c U) F(U) dμ_β(U) ≥ 0`. -/
theorem reflection_positivity_at (hLN : L = 2 * N) (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (μ : Fin 4) (c : ZMod L) (F : GaugeConfig (Torus4D L) → ℝ) (hF : Measurable F) {C : ℝ}
    (hC : ∀ U, |F U| ≤ C)
    (hloc : ∀ U U' : GaugeConfig (Torus4D L), (∀ ℓ, posAt N μ c ℓ → U ℓ = U' ℓ) → F U = F U') :
    0 ≤ ∫ U, F (reflAt μ c U) * F U ∂(ymMeasure (Site := Torus4D L) β) :=
  rp_conj hLN hN hβ (measurable_frameConfig μ c) (measurable_frameInv μ c)
    (frameInv_frameConfig μ c) (ymMeasure_frame β μ c) (P := posAt N μ c)
    (fun _ _ h ℓ hℓ => h _ ((isPosLink_frame_iff μ c ℓ).2 hℓ)) F hF hC hloc

end YangMillsMassGap.G6
