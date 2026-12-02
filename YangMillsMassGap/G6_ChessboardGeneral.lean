import YangMillsMassGap.G6_Chessboard

/-!
# G6 (clusters of defects, step 1a): the reflection step for different plaquette sets

Setting: the torus `(ℤ/L)^4`, `L = 2N`, the SU(2) Wilson measure `μ_β`, the reflections
`reflAt κ c` with positive half `posAt N κ c`, and the reflection form `B(F,G)` with its
Cauchy–Schwarz inequality (chessboard, step 3).

For a finite set `S` of plaquettes (any orientations) and a threshold `θ`, let
`Φ(S) = μ_β(plaqTerm U_p ≥ θ for every p ∈ S)` (`badOf`).

* `reflPlaqAt κ c` is the action of the reflection on plaquettes (any orientation); it is an
  involution (`reflPlaqAt_reflPlaqAt`), and `plaqTerm (R U) p = plaqTerm U (r p)`.
* `InHalf N κ c p`: every link of `p` is in the positive half — the explicit support hypothesis.
* **Reflection step** (`chess_step`): if every plaquette of `S₁` is in the positive half and every
  plaquette of `S₂` is mapped by the reflection into the positive half, then
  `Φ(S₁ ∪ S₂)² ≤ Φ(S₁ ∪ r S₁) · Φ(S₂ ∪ r S₂)`.
  Proof: `Φ(S₁ ∪ S₂) = B(1_{bad(r S₂)}, 1_{bad S₁})`, and Cauchy–Schwarz for `B`.

This is the elementary step of the general chessboard inequality (different events in different
cells); the iteration over all cells is not done here.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.G5C5

variable {L : ℕ} [NeZero L] {N : ℕ}

/-! ## Reflection of plaquettes of any orientation -/

/-- The reflection `reflAt κ c` acting on plaquettes. -/
def reflPlaqAt (κ : Fin 4) (c : ZMod L) (p : Plaquette (Torus4D L)) : Plaquette (Torus4D L) :=
  ⟨rbase κ c p.dir1 p.dir2 p.site, p.dir1, p.dir2, p.h_lt⟩

theorem plaqTerm_reflAt_plaq (κ : Fin 4) (c : ZMod L) (U : GaugeConfig (Torus4D L))
    (p : Plaquette (Torus4D L)) : plaqTerm (reflAt κ c U) p = plaqTerm U (reflPlaqAt κ c p) := by
  obtain ⟨x, d1, d2, h⟩ := p
  exact plaqTerm_reflAt κ c U x h

omit [NeZero L] in
theorem rbase_rbase (κ : Fin 4) (c : ZMod L) (d1 d2 : Fin 4) (x : Torus4D L) :
    rbase κ c d1 d2 (rbase κ c d1 d2 x) = x := by
  funext ν
  by_cases hν : ν = κ
  · subst hν
    rw [rbase_self, rbase_self]
    ring
  · rw [rbase_ne _ _ _ _ _ hν, rbase_ne _ _ _ _ _ hν]

omit [NeZero L] in
/-- **The reflection of plaquettes is an involution.** -/
theorem reflPlaqAt_reflPlaqAt (κ : Fin 4) (c : ZMod L) (p : Plaquette (Torus4D L)) :
    reflPlaqAt κ c (reflPlaqAt κ c p) = p := by
  obtain ⟨x, d1, d2, h⟩ := p
  simp only [reflPlaqAt, rbase_rbase]

omit [NeZero L] in
theorem image_image_reflPlaqAt (κ : Fin 4) (c : ZMod L) (S : Finset (Plaquette (Torus4D L))) :
    (S.image (reflPlaqAt κ c)).image (reflPlaqAt κ c) = S := by
  rw [Finset.image_image]
  have h : reflPlaqAt κ c ∘ reflPlaqAt κ c = id := funext fun p => reflPlaqAt_reflPlaqAt κ c p
  rw [h, Finset.image_id]

/-! ## Events "all plaquettes of `S` are bad" -/

/-- All plaquettes of `S` have `plaqTerm ≥ θ`. -/
def badOf (θ : ℝ) (S : Finset (Plaquette (Torus4D L))) : Set (GaugeConfig (Torus4D L)) :=
  ⋂ p ∈ S, {U | θ ≤ plaqTerm U p}

theorem measurableSet_badOf (θ : ℝ) (S : Finset (Plaquette (Torus4D L))) :
    MeasurableSet (badOf θ S) :=
  Finset.measurableSet_biInter S fun p _ =>
    measurableSet_le measurable_const (continuous_plaqTerm p).measurable

theorem badOf_union (θ : ℝ) (A B : Finset (Plaquette (Torus4D L))) :
    badOf θ (A ∪ B) = badOf θ A ∩ badOf θ B := by
  ext U
  simp only [badOf, Set.mem_iInter, Set.mem_inter_iff, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨h1, h2⟩ p (hp | hp)
    · exact h1 p hp
    · exact h2 p hp

theorem reflAt_mem_badOf (κ : Fin 4) (c : ZMod L) (θ : ℝ) (S : Finset (Plaquette (Torus4D L)))
    (U : GaugeConfig (Torus4D L)) :
    reflAt κ c U ∈ badOf θ S ↔ U ∈ badOf θ (S.image (reflPlaqAt κ c)) := by
  simp only [badOf, Set.mem_iInter, Set.mem_setOf_eq, Finset.mem_image]
  constructor
  · rintro h _ ⟨p, hp, rfl⟩
    rw [← plaqTerm_reflAt_plaq]
    exact h p hp
  · intro h p hp
    rw [plaqTerm_reflAt_plaq]
    exact h _ ⟨p, hp, rfl⟩

variable (N) in
/-- **Support hypothesis**: every link of `p` lies in the positive half of `reflAt κ c`. -/
def InHalf (κ : Fin 4) (c : ZMod L) (p : Plaquette (Torus4D L)) : Prop :=
  ∀ ℓ ∈ plaqLinkSet p, posAt N κ c ℓ

theorem abs_indicator_badOf_le (θ : ℝ) (S : Finset (Plaquette (Torus4D L)))
    (U : GaugeConfig (Torus4D L)) : |(badOf θ S).indicator (1 : GaugeConfig (Torus4D L) → ℝ) U| ≤ 1 := by
  by_cases h : U ∈ badOf θ S <;> simp [h]

/-- If every plaquette of `S` is in the positive half, `1_{bad S}` depends only on the links of the
positive half. -/
theorem indicator_badOf_local (κ : Fin 4) (c : ZMod L) (θ : ℝ)
    {S : Finset (Plaquette (Torus4D L))} (hS : ∀ p ∈ S, InHalf N κ c p) :
    ∀ U U' : GaugeConfig (Torus4D L), (∀ ℓ, posAt N κ c ℓ → U ℓ = U' ℓ) →
      (badOf θ S).indicator (1 : GaugeConfig (Torus4D L) → ℝ) U =
        (badOf θ S).indicator 1 U' := by
  intro U U' h
  have hiff : U ∈ badOf θ S ↔ U' ∈ badOf θ S := by
    simp only [badOf, Set.mem_iInter, Set.mem_setOf_eq]
    have he : ∀ p ∈ S, plaqTerm U p = plaqTerm U' p := fun p hp =>
      plaqTerm_congr fun ℓ hℓ => h ℓ (hS p hp ℓ hℓ)
    constructor
    · intro hU p hp
      rw [← he p hp]
      exact hU p hp
    · intro hU p hp
      rw [he p hp]
      exact hU p hp
  by_cases hU : U ∈ badOf θ S
  · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (hiff.1 hU)]
    rfl
  · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem (mt hiff.2 hU)]

/-- `B(1_{bad A}, 1_{bad B}) = Φ(r A ∪ B)`. -/
theorem rpForm_badOf (β : ℝ) (κ : Fin 4) (c : ZMod L) (θ : ℝ)
    (A B : Finset (Plaquette (Torus4D L))) :
    rpForm β κ c ((badOf θ A).indicator 1) ((badOf θ B).indicator 1) =
      (ymMeasure (Site := Torus4D L) β).real (badOf θ (A.image (reflPlaqAt κ c) ∪ B)) := by
  unfold rpForm
  rw [badOf_union, ← integral_indicator_one
    ((measurableSet_badOf θ _).inter (measurableSet_badOf θ _)), Set.inter_indicator_one]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show (badOf θ A).indicator 1 (reflAt κ c U) * (badOf θ B).indicator 1 U = _
  rw [Pi.mul_apply]
  congr 1
  by_cases hU : U ∈ badOf θ (A.image (reflPlaqAt κ c))
  · rw [Set.indicator_of_mem hU, Set.indicator_of_mem ((reflAt_mem_badOf κ c θ A U).2 hU)]
    rfl
  · rw [Set.indicator_of_notMem hU,
      Set.indicator_of_notMem (mt (reflAt_mem_badOf κ c θ A U).1 hU)]

/-! ## The reflection step -/

/-- **Reflection step for different plaquette sets.** If every plaquette of `S₁` lies in the
positive half of `reflAt κ c` and every plaquette of `S₂` is reflected into the positive half, then
`Φ(S₁ ∪ S₂)² ≤ Φ(S₁ ∪ r S₁) · Φ(S₂ ∪ r S₂)`. -/
theorem chess_step (hLN : L = 2 * N) (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (κ : Fin 4) (c : ZMod L)
    (θ : ℝ) {S₁ S₂ : Finset (Plaquette (Torus4D L))} (h1 : ∀ p ∈ S₁, InHalf N κ c p)
    (h2 : ∀ p ∈ S₂, InHalf N κ c (reflPlaqAt κ c p)) :
    (ymMeasure (Site := Torus4D L) β).real (badOf θ (S₁ ∪ S₂)) ^ 2 ≤
      (ymMeasure (Site := Torus4D L) β).real (badOf θ (S₁ ∪ S₁.image (reflPlaqAt κ c))) *
        (ymMeasure (Site := Torus4D L) β).real (badOf θ (S₂ ∪ S₂.image (reflPlaqAt κ c))) := by
  have h2' : ∀ p ∈ S₂.image (reflPlaqAt κ c), InHalf N κ c p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact h2 q hq
  have hcs := rp_cauchy_schwarz hLN hN hβ κ c
    (F := (badOf θ (S₂.image (reflPlaqAt κ c))).indicator 1)
    (G := (badOf θ S₁).indicator 1)
    (measurable_const.indicator (measurableSet_badOf θ _))
    (measurable_const.indicator (measurableSet_badOf θ _)) (C := 1) (D := 1)
    (abs_indicator_badOf_le θ _) (abs_indicator_badOf_le θ _)
    (indicator_badOf_local κ c θ h2') (indicator_badOf_local κ c θ h1)
  rw [rpForm_badOf, rpForm_badOf, rpForm_badOf, image_image_reflPlaqAt] at hcs
  rw [Finset.union_comm S₁ S₂, Finset.union_comm S₁ (S₁.image (reflPlaqAt κ c))]
  exact hcs.trans (le_of_eq (mul_comm _ _))

end YangMillsMassGap.G6
