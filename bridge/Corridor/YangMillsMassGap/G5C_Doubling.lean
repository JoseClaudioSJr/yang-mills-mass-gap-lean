import YangMillsMassGap.G5C_RPCore

/-!
# G5-C1-E (part 4): the doubled configuration

Let `L = 2N`. The links of the torus split into four classes:

* `Λ₊`-links (`IsPosLink N`), with both endpoints at times `< N`;
* crossing links of the plane between `N−1` and `N` (`IsCrossN N`);
* crossing links of the plane between `L−1` and `0` (`IsCrossL`);
* the remaining links, which are exactly the reflections of the `Λ₊`-links.

From two independent Haar configurations `x, y` we build one configuration

  `W(x, y) = Ψ(x, Θy)`,   `Ψ(x, y')_ℓ = ψ_ℓ(x_ℓ, y'_ℓ)`,

where `ψ_ℓ(a, b)` is `a` on `Λ₊`, `a b` on the plane `N`, `(a b)⁻¹` on the plane `L`, and `b`
elsewhere. Since `Θy` inverts the crossing variables, a crossing link carries `x_c y_c⁻¹`
(plane `N`) or `y_c x_c⁻¹` (plane `L`).

Main results:

* `haarConfig_map_doubled`: `W` pushes `haar ⊗ haar` forward to `haar`
  (each `ψ_ℓ` does so, `haarSU2_map_psi`; `Θ` preserves Haar, C1-E part 1);
* `doubled_pos`: on `Λ₊`, `W(x, y) = x`;
* `refl_doubled_pos`: on `Λ₊`, `ΘW(x, y) = y`.

So a function `F` of the `Λ₊`-links satisfies `F(W(x, y)) = F(x)` and `F(ΘW(x, y)) = F(y)`.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B

noncomputable section

namespace YangMillsMassGap.G5C

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "flipLink" => YangMillsMassGap.G5C.flipLinkG G

local notation "haarSU2" => YangMillsMassGap.G5B.haarG G

local notation "haarConfig" => YangMillsMassGap.G5B.haarConfigG G


/-! ## Haar convolution on `SU(2)` -/

/-- **`v w` is Haar distributed** when `v, w` are independent Haar. -/
theorem haarSU2_mul :
    ((haarSU2).prod haarSU2).map (fun p : SU2 × SU2 => p.1 * p.2) = haarSU2 := by
  have hφ : Measurable (fun p : SU2 × SU2 => p.1 * p.2) :=
    (continuous_fst.mul continuous_snd).measurable
  ext s hs
  rw [Measure.map_apply hφ hs, Measure.prod_apply_symm (hφ hs)]
  have hfib : ∀ y : SU2,
      haarSU2 ((fun x => (x, y)) ⁻¹' ((fun p : SU2 × SU2 => p.1 * p.2) ⁻¹' s)) = haarSU2 s := by
    intro y
    have hm : Measurable (fun x : SU2 => x * y) := (continuous_mul_const _).measurable
    show haarSU2 ((fun x : SU2 => x * y) ⁻¹' s) = haarSU2 s
    rw [← Measure.map_apply hm hs, haarSU2_map_mul_right]
  simp_rw [hfib]
  simp

/-- `(v w)⁻¹` is Haar distributed. -/
theorem haarSU2_mul_inv :
    ((haarSU2).prod haarSU2).map (fun p : SU2 × SU2 => (p.1 * p.2)⁻¹) = haarSU2 := by
  have hφ : Measurable (fun p : SU2 × SU2 => p.1 * p.2) :=
    (continuous_fst.mul continuous_snd).measurable
  rw [show (fun p : SU2 × SU2 => (p.1 * p.2)⁻¹) = (fun u : SU2 => u⁻¹) ∘
      (fun p : SU2 × SU2 => p.1 * p.2) from rfl, ← Measure.map_map measurable_inv hφ, haarSU2_mul]
  exact Measure.map_inv_eq_self haarSU2

variable {L : ℕ} [NeZero L] {N : ℕ}

/-! ## The four classes of links -/

instance (ℓ : Link (Torus4D L)) : Decidable (IsPosLink N ℓ) := by
  unfold IsPosLink; infer_instance

variable (N) in
/-- Temporal links crossing the plane between times `N − 1` and `N`. -/
def IsCrossN (ℓ : Link (Torus4D L)) : Prop := ℓ.dir = 0 ∧ (ℓ.site 0).val + 1 = N

/-- Temporal links crossing the plane between times `L − 1` and `0`. -/
def IsCrossL (ℓ : Link (Torus4D L)) : Prop := ℓ.dir = 0 ∧ (ℓ.site 0).val + 1 = L

instance (ℓ : Link (Torus4D L)) : Decidable (IsCrossN N ℓ) := by
  unfold IsCrossN; infer_instance

instance (ℓ : Link (Torus4D L)) : Decidable (IsCrossL ℓ) := by
  unfold IsCrossL; infer_instance

/-- **The reflection of a `Λ₊`-link is in the fourth class.** -/
theorem refl_of_pos (hLN : L = 2 * N) (hN : 1 ≤ N) {ℓ : Link (Torus4D L)} (h : IsPosLink N ℓ) :
    ¬IsPosLink N (reflLink ℓ) ∧ ¬IsCrossN N (reflLink ℓ) ∧ ¬IsCrossL (reflLink ℓ) := by
  obtain ⟨x, μ⟩ := ℓ
  have hx := ZMod.val_lt (x 0)
  by_cases h0 : μ = 0
  · subst h0
    unfold IsPosLink at h
    rw [if_pos rfl] at h
    replace h : (x 0).val + 1 < N := h
    have hd : (reflLink (⟨x, 0⟩ : Link (Torus4D L))).dir = 0 := reflLink_dir _
    have ht : ((reflLink (⟨x, 0⟩ : Link (Torus4D L))).site 0).val =
        L - 1 - ((x 0).val + 1) := by
      have e : (reflLink (⟨x, 0⟩ : Link (Torus4D L))).site 0 = -1 - (x 0 + 1) := by
        simp [reflLink, trefl, torusShift]
      rw [e, val_neg_one_sub, val_add_one _ (by omega), if_pos (by omega)]
    refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
    · unfold IsPosLink at h'
      rw [hd, if_pos rfl, ht] at h'
      omega
    · unfold IsCrossN at h'
      have h2 := h'.2
      rw [ht] at h2
      omega
    · unfold IsCrossL at h'
      have h2 := h'.2
      rw [ht] at h2
      omega
  · unfold IsPosLink at h
    rw [if_neg h0] at h
    replace h : (x 0).val < N := h
    have hd : (reflLink (⟨x, μ⟩ : Link (Torus4D L))).dir = μ := reflLink_dir _
    have ht : ((reflLink (⟨x, μ⟩ : Link (Torus4D L))).site 0).val = L - 1 - (x 0).val := by
      have e : (reflLink (⟨x, μ⟩ : Link (Torus4D L))).site 0 = -1 - x 0 := by
        simp [reflLink, trefl, h0]
      rw [e, val_neg_one_sub]
    refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
    · unfold IsPosLink at h'
      rw [hd, if_neg h0, ht] at h'
      omega
    · unfold IsCrossN at h'
      exact h0 (hd.symm.trans h'.1)
    · unfold IsCrossL at h'
      exact h0 (hd.symm.trans h'.1)

/-! ## The link maps `ψ_ℓ` -/

variable (N) in
variable (G) in
/-- `ψ_ℓ(a, b)`: `a` on `Λ₊`, `a b` on the plane `N`, `(a b)⁻¹` on the plane `L`, `b` else. -/
def psiG (ℓ : Link (Torus4D L)) : SU2 × SU2 → SU2 :=
  if IsPosLink N ℓ then Prod.fst
  else if IsCrossN N ℓ then fun q => q.1 * q.2
  else if IsCrossL ℓ then fun q => (q.1 * q.2)⁻¹
  else Prod.snd

local notation "psi" => psiG G

omit [NeZero L] in
theorem measurable_psi (ℓ : Link (Torus4D L)) : Measurable (psi N ℓ) := by
  unfold psiG
  split_ifs
  · exact measurable_fst
  · exact (continuous_fst.mul continuous_snd).measurable
  · exact (continuous_fst.mul continuous_snd).inv.measurable
  · exact measurable_snd

omit [NeZero L] in
/-- **Each `ψ_ℓ` pushes `haar ⊗ haar` forward to `haar`.** -/
theorem haarSU2_map_psi (ℓ : Link (Torus4D L)) :
    ((haarSU2).prod haarSU2).map (psi N ℓ) = haarSU2 := by
  unfold psiG
  split_ifs
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · exact haarSU2_mul
  · exact haarSU2_mul_inv
  · rw [Measure.map_snd_prod, measure_univ, one_smul]

variable (N) in
variable (G) in
/-- `Ψ(x, y')_ℓ = ψ_ℓ(x_ℓ, y'_ℓ)`. -/
def psiConfigG (z : GaugeConfig G (Torus4D L) × GaugeConfig G (Torus4D L)) :
    GaugeConfig G (Torus4D L) :=
  fun ℓ => psi N ℓ (z.1 ℓ, z.2 ℓ)

local notation "psiConfig" => psiConfigG G

omit [NeZero L] in
theorem measurable_psiConfig : Measurable ((psiConfigG G (L := L)) N) :=
  measurable_pi_lambda _ fun ℓ => (measurable_psi ℓ).comp
    (((measurable_pi_apply ℓ).comp measurable_fst).prodMk
      ((measurable_pi_apply ℓ).comp measurable_snd))

/-- **`Ψ` pushes `haar ⊗ haar` forward to `haar`.** -/
theorem haarConfig_map_psiConfig :
    (((YangMillsMassGap.G5B.haarConfigG G (Site := Torus4D L))).prod haarConfig).map (psiConfig N) = haarConfig := by
  have he := (measurePreserving_arrowProdEquivProdArrow SU2 SU2 (Link (Torus4D L))
    (fun _ => haarSU2) (fun _ => haarSU2)).map_eq
  unfold haarConfigG
  rw [← he, Measure.map_map measurable_psiConfig (MeasurableEquiv.measurable _)]
  have hcomp : psiConfig N ∘ (MeasurableEquiv.arrowProdEquivProdArrow SU2 SU2 (Link (Torus4D L))) =
      fun w ℓ => psi N ℓ (w ℓ) := by
    funext w ℓ
    rfl
  rw [hcomp, Measure.pi_map_pi (fun ℓ => (measurable_psi ℓ).aemeasurable)]
  congr 1
  funext ℓ
  exact haarSU2_map_psi ℓ

/-! ## The doubled configuration `W(x, y) = Ψ(x, Θy)` -/

variable (N) in
variable (G) in
/-- **Doubled configuration** `W(x, y) = Ψ(x, Θy)`. -/
def doubledG (z : GaugeConfig G (Torus4D L) × GaugeConfig G (Torus4D L)) : GaugeConfig G (Torus4D L) :=
  psiConfig N (z.1, reflConfig z.2)

local notation "doubled" => doubledG G

omit [NeZero L] in
theorem measurable_doubled : Measurable ((doubledG G (L := L)) N) :=
  measurable_psiConfig.comp (measurable_fst.prodMk (measurable_reflConfig.comp measurable_snd))

/-- **`W` pushes `haar ⊗ haar` forward to `haar`.** -/
theorem haarConfig_map_doubled :
    (((YangMillsMassGap.G5B.haarConfigG G (Site := Torus4D L))).prod haarConfig).map (doubled N) = haarConfig := by
  have hd : (doubledG G (L := L)) N = psiConfig N ∘ Prod.map id reflConfig := rfl
  rw [hd, ← Measure.map_map measurable_psiConfig (measurable_id.prodMap measurable_reflConfig),
    ← Measure.map_prod_map _ _ measurable_id measurable_reflConfig, Measure.map_id,
    haarConfig_reflConfig, haarConfig_map_psiConfig]

omit [NeZero L] in
/-- On `Λ₊`, `W(x, y) = x`. -/
theorem doubled_pos (z : GaugeConfig G (Torus4D L) × GaugeConfig G (Torus4D L))
    {ℓ : Link (Torus4D L)} (h : IsPosLink N ℓ) : doubled N z ℓ = z.1 ℓ := by
  show psi N ℓ (z.1 ℓ, reflConfig z.2 ℓ) = z.1 ℓ
  unfold psiG
  rw [if_pos h]

omit [NeZero L] in
theorem flipLink_flipLink_refl (ℓ : Link (Torus4D L)) (u : SU2) :
    flipLink ℓ (flipLink (reflLink ℓ) u) = u := by
  unfold flipLinkG
  rw [reflLink_dir]
  by_cases h : ℓ.dir = 0
  · rw [if_pos h, if_pos h, inv_inv]
  · rw [if_neg h, if_neg h]

/-- On `Λ₊`, `ΘW(x, y) = y`. -/
theorem refl_doubled_pos (hLN : L = 2 * N) (hN : 1 ≤ N)
    (z : GaugeConfig G (Torus4D L) × GaugeConfig G (Torus4D L))
    {ℓ : Link (Torus4D L)} (h : IsPosLink N ℓ) : reflConfig (doubled N z) ℓ = z.2 ℓ := by
  obtain ⟨h1, h2, h3⟩ := refl_of_pos hLN hN h
  show flipLink ℓ (psi N (reflLink ℓ) (z.1 (reflLink ℓ), reflConfig z.2 (reflLink ℓ))) = z.2 ℓ
  unfold psiG
  rw [if_neg h1, if_neg h2, if_neg h3]
  show flipLink ℓ (flipLink (reflLink ℓ) (z.2 (reflLink (reflLink ℓ)))) = z.2 ℓ
  rw [reflLink_reflLink, flipLink_flipLink_refl]

end YangMillsMassGap.G5C
