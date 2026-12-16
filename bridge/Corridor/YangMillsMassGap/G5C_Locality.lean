import YangMillsMassGap.G5C_Kernel

/-!
# G5-C1-E (first part): locality of `S₊` and reflection invariance of the product Haar measure

Torus `(ZMod L)^4`, `L = 2N`, `N ≥ 1`, time = coordinate `0`, `Λ₊ = {val t < N}`.

**Links of `Λ₊`** (`IsPosLink`): a spatial link `⟨x, k⟩` with `x ∈ Λ₊`; a temporal link
`⟨x, 0⟩` with both endpoints in `Λ₊`, i.e. `val(x₀) + 1 < N`.

* `plaqTerm_local`: the four links of every `Pos` plaquette are links of `Λ₊`; hence its
  term depends only on the configuration on links of `Λ₊`.
* `sumPos_local`: `S₊(U) = S₊(U')` whenever `U = U'` on the links of `Λ₊`. So `e^{−S₊}` is an
  observable of the positive half.

**Reflection invariance** (`haarConfig_reflConfig`): `Θ` preserves the product Haar measure.
`ΘU = (inversion on temporal links) ∘ (permutation of the links by θ)`; the permutation
preserves a product of identical factors (`Measure.pi_map_piCongrLeft`), and inversion
preserves `haarSU2` (`haarSU2_inv`, G5-B1).

Not yet: the factorization of the boundary plaquettes into the kernel of C1-D, and the
reflection positivity theorem itself.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B

noncomputable section

namespace YangMillsMassGap.G5C

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "haarSU2" => YangMillsMassGap.G5B.haarG G

local notation "haarConfig" => YangMillsMassGap.G5B.haarConfigG G


variable {L : ℕ} [NeZero L] {N : ℕ}

/-! ## Locality of `S₊` -/

variable (N) in
/-- Links with both endpoints in `Λ₊ = {val t < N}`. -/
def IsPosLink (ℓ : Link (Torus4D L)) : Prop :=
  if ℓ.dir = 0 then (ℓ.site 0).val + 1 < N else (ℓ.site 0).val < N

/-- **Locality of a positive plaquette term.** -/
theorem plaqTerm_local (hLN : L = 2 * N) (hN : 1 ≤ N) {U U' : GaugeConfig G (Torus4D L)}
    (h : ∀ ℓ, IsPosLink N ℓ → U ℓ = U' ℓ) {p : Plaquette (Torus4D L)} (hp : IsPos N p) :
    plaqTerm U p = plaqTerm U' p := by
  obtain ⟨x, μ, ν, hμν⟩ := p
  have hν : ν ≠ 0 := fun h0 => by
    subst h0
    exact absurd hμν (Fin.not_lt_zero μ)
  have hx := ZMod.val_lt (x 0)
  unfold IsPos at hp
  simp only at hp
  by_cases h0 : μ = 0
  · subst h0
    rw [if_pos rfl] at hp
    have h1 : (torusShift x 0 0).val = (x 0).val + 1 := by
      rw [show torusShift x 0 0 = x 0 + 1 by simp [torusShift], val_add_one _ (by omega),
        if_pos (by omega)]
    have e1 := h ⟨x, 0⟩ (by simp [IsPosLink]; omega)
    have e2 := h ⟨torusShift x 0, ν⟩ (by simp [IsPosLink, hν, h1]; omega)
    have e3 := h ⟨torusShift x ν, 0⟩ (by simp [IsPosLink, torusShift, hν.symm]; omega)
    have e4 := h ⟨x, ν⟩ (by simp [IsPosLink, hν]; omega)
    simp only [plaqTerm, plaquetteHolonomy, shift_torus, e1, e2, e3, e4]
  · rw [if_neg h0] at hp
    have e1 := h ⟨x, μ⟩ (by simp [IsPosLink, h0]; omega)
    have e2 := h ⟨torusShift x μ, ν⟩ (by simp [IsPosLink, hν, torusShift, Ne.symm h0]; omega)
    have e3 := h ⟨torusShift x ν, μ⟩ (by simp [IsPosLink, h0, torusShift, Ne.symm hν]; omega)
    have e4 := h ⟨x, ν⟩ (by simp [IsPosLink, hν]; omega)
    simp only [plaqTerm, plaquetteHolonomy, shift_torus, e1, e2, e3, e4]

/-- **`S₊` depends only on the links of `Λ₊`.** -/
theorem sumPos_local (hLN : L = 2 * N) (hN : 1 ≤ N) {U U' : GaugeConfig G (Torus4D L)}
    (h : ∀ ℓ, IsPosLink N ℓ → U ℓ = U' ℓ) :
    ∑ p ∈ Finset.univ.filter (IsPos N), plaqTerm U p =
      ∑ p ∈ Finset.univ.filter (IsPos N), plaqTerm U' p :=
  Finset.sum_congr rfl fun _ hp => plaqTerm_local hLN hN h (Finset.mem_filter.1 hp).2

/-! ## Reflection invariance of the product Haar measure -/

/-- `θ` on links, as an equivalence (an involution). -/
def reflEquiv : Link (Torus4D L) ≃ Link (Torus4D L) :=
  ⟨reflLink, reflLink, reflLink_reflLink, reflLink_reflLink⟩

/-- Permutation of the links by `θ`: `(PU)_ℓ = U_{θℓ}`. -/
def permConfig (U : GaugeConfig G (Torus4D L)) : GaugeConfig G (Torus4D L) := fun ℓ => U (reflLink ℓ)

omit [NeZero L] in
theorem permConfig_eq :
    (permConfig : GaugeConfig G (Torus4D L) → GaugeConfig G (Torus4D L)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Link (Torus4D L) => SU2) reflEquiv) := by
  funext U ℓ
  show U (reflLink ℓ) = _
  conv_rhs => rw [← reflLink_reflLink ℓ]
  exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => SU2) reflEquiv U (reflLink ℓ)).symm

omit [NeZero L] in
theorem measurable_permConfig :
    Measurable (permConfig : GaugeConfig G (Torus4D L) → GaugeConfig G (Torus4D L)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

variable (G) in
/-- Inversion on temporal links, identity on spatial links. -/
def flipLinkG (ℓ : Link (Torus4D L)) (u : SU2) : SU2 := if ℓ.dir = 0 then u⁻¹ else u

local notation "flipLink" => flipLinkG G

omit [NeZero L] in
theorem measurable_flipLink (ℓ : Link (Torus4D L)) : Measurable (flipLink ℓ) := by
  unfold flipLinkG
  by_cases h : ℓ.dir = 0
  · simp only [h, if_true]
    exact measurable_inv
  · simp only [h, if_false]
    exact measurable_id'

omit [NeZero L] in
theorem haarSU2_map_flipLink (ℓ : Link (Torus4D L)) : (haarSU2).map (flipLink ℓ) = haarSU2 := by
  unfold flipLinkG
  by_cases h : ℓ.dir = 0
  · simp only [h, if_true]
    exact Measure.map_inv_eq_self haarSU2
  · simp only [h, if_false]
    exact Measure.map_id'

omit [NeZero L] in
theorem reflConfig_eq_comp :
    (reflConfig : GaugeConfig G (Torus4D L) → GaugeConfig G (Torus4D L)) =
      (fun V ℓ => flipLink ℓ (V ℓ)) ∘ permConfig := by
  funext U ℓ
  rfl

omit [NeZero L] in
theorem measurable_flipConfig :
    Measurable (fun (V : GaugeConfig G (Torus4D L)) (ℓ : Link (Torus4D L)) => flipLink ℓ (V ℓ)) :=
  measurable_pi_lambda _ fun ℓ => (measurable_flipLink ℓ).comp (measurable_pi_apply ℓ)

omit [NeZero L] in
theorem measurable_reflConfig :
    Measurable (reflConfig : GaugeConfig G (Torus4D L) → GaugeConfig G (Torus4D L)) := by
  rw [reflConfig_eq_comp]
  exact measurable_flipConfig.comp measurable_permConfig

/-- **`Θ` preserves the product Haar measure.** -/
theorem haarConfig_reflConfig :
    ((YangMillsMassGap.G5B.haarConfigG G (Site := Torus4D L))).map reflConfig = haarConfig := by
  have hP : ((YangMillsMassGap.G5B.haarConfigG G (Site := Torus4D L))).map permConfig = haarConfig := by
    rw [permConfig_eq]
    exact Measure.pi_map_piCongrLeft reflEquiv (fun _ => haarSU2)
  have hf : ∀ ℓ : Link (Torus4D L), AEMeasurable (flipLink ℓ) haarSU2 :=
    fun ℓ => (measurable_flipLink ℓ).aemeasurable
  rw [reflConfig_eq_comp, ← Measure.map_map measurable_flipConfig measurable_permConfig, hP]
  unfold haarConfigG
  rw [Measure.pi_map_pi hf]
  congr 1
  funext ℓ
  exact haarSU2_map_flipLink ℓ

end YangMillsMassGap.G5C
