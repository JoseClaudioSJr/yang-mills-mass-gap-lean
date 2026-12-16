import YangMillsMassGap.G5C2_Operator

/-!
# G5-C2 (part 4): the partition function as a cyclic product of transfer kernels

**Theorem** (`partition_eq_cyclic`). For `β ≥ 0`, the partition function of the SU(2) Wilson
measure on the torus `(ℤ/L)^4` equals

  `Z_β = ∫ Π_{t ∈ ℤ/L} K_β(V_t, V_{t+1}) Π_t dV_t`,   `V_L = V_0`,

where `dV_t` is the product Haar measure of a time slice. This is the integral form of
`Z_β = tr T^L`, proved from the definitions (not assumed):

1. **slices** (`sliceV`, `sliceW`): a configuration `U` is the same as the slice configurations
   `V_t(y, k) = U_{(t,y), k+1}` and the temporal links `W_t(y) = U_{(t,y), 0}`;
2. **action** (`plaqSum_slices`): every plaquette is either spatial, inside a slice, or temporal,
   between `t` and `t + 1`, so `S(U) = Σ_t [S_s(V_t) + S_t(V_t, V_{t+1}, W_t)]`
   (`plaqSplit`, an explicit bijection of plaquettes);
3. **measure** (`haarConfig_map_slices`): `U ↦ (V, W)` carries the product Haar measure of the
   links to `(⊗_t sHaar) ⊗ (⊗_t tHaar)` (`linkSplit`, an explicit bijection of links, and the
   currying lemma `map_curry_pi`);
4. Fubini, `∫ Π_t f_t(W_t) = Π_t ∫ f_t`, and `Π_t e^{−β/2 S_s(V_{t+1})} = Π_t e^{−β/2 S_s(V_t)}`
   (a shift of the cyclic index).

Not in this file: `T^L` as an operator and its trace (`T` is Hilbert–Schmidt, `T²` trace class),
the spectral gap of `T`.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C

noncomputable section

namespace YangMillsMassGap.G5C2

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "haarSU2" => YangMillsMassGap.G5B.haarG G

local notation "haarConfig" => YangMillsMassGap.G5B.haarConfigG G

local notation "partition" => YangMillsMassGap.G5B.partitionG G

local notation "SConfig" => YangMillsMassGap.G5C2.SConfigG G

local notation "TConfig" => YangMillsMassGap.G5C2.TConfigG G

local notation "reTr" => YangMillsMassGap.G5C2.reTrG G

local notation "sHaar" => YangMillsMassGap.G5C2.sHaarG G

local notation "tHaar" => YangMillsMassGap.G5C2.tHaarG G


/-! ## Currying a product measure -/

/-- `⊗_{(i,j)} ν` curried is `⊗_i ⊗_j ν`. -/
theorem map_curry_pi {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : ι × κ => ν).map (fun f : ι × κ → X => fun i j => f (i, j)) =
      Measure.pi fun _ : ι => Measure.pi fun _ : κ => ν := by
  have hm : Measurable (fun f : ι × κ → X => fun i j => f (i, j)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => measurable_pi_apply (i, j)
  symm
  refine Measure.pi_eq_generateFrom
    (C := fun _ => Set.pi Set.univ '' Set.pi Set.univ fun _ : κ => {s : Set X | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi) (fun _ => ?_) ?_
  · exact ⟨fun _ => Set.univ,
      fun _ => ⟨fun _ => Set.univ, fun _ _ => MeasurableSet.univ, Set.pi_univ _⟩,
      fun _ => measure_lt_top _ _, Set.iUnion_const _⟩
  · intro s hs
    choose t ht hts using hs
    have hs' : s = fun i => Set.pi Set.univ (t i) := funext fun i => (hts i).symm
    subst hs'
    have htm : ∀ i j, MeasurableSet (t i j) := fun i j => ht i j (Set.mem_univ j)
    rw [Measure.map_apply hm (MeasurableSet.univ_pi fun i => MeasurableSet.univ_pi (htm i))]
    have hpre : (fun f : ι × κ → X => fun i j => f (i, j)) ⁻¹'
        Set.pi Set.univ (fun i => Set.pi Set.univ (t i)) =
          Set.pi Set.univ (fun p : ι × κ => t p.1 p.2) := by
      ext f
      simp [Set.mem_pi]
    rw [hpre, Measure.pi_pi, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Measure.pi_pi]

/-! ## Sites, links and plaquettes of the torus by time slices -/

variable {L : ℕ} [NeZero L]

/-- The site with time `t` and spatial position `y`. -/
def site (t : ZMod L) (y : SSite L) : Torus4D L := Fin.cons t y

omit [NeZero L] in
theorem torusShift_site_succ (t : ZMod L) (y : SSite L) (k : Fin 3) :
    torusShift (site t y) k.succ = site t (sshift y k) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [site, torusShift, (Fin.succ_ne_zero k).symm]
  | succ j => simp [site, torusShift, sshift]

omit [NeZero L] in
theorem torusShift_site_zero (t : ZMod L) (y : SSite L) :
    torusShift (site t y) 0 = site (t + 1) y := by
  funext i
  induction i using Fin.cases with
  | zero => simp [site, torusShift]
  | succ j => simp [site, torusShift]

/-- Spatial links `(t, (y, k)) ↦ ⟨(t, y), k + 1⟩` and temporal links `(t, y) ↦ ⟨(t, y), 0⟩`. -/
def linkSplit : Link (Torus4D L) ≃ (ZMod L × SLink L) ⊕ (ZMod L × SSite L) where
  toFun ℓ := if h0 : ℓ.dir = 0 then .inr (ℓ.site 0, Fin.tail ℓ.site)
    else .inl (ℓ.site 0, (Fin.tail ℓ.site, ℓ.dir.pred h0))
  invFun s := Sum.elim (fun a => ⟨site a.1 a.2.1, a.2.2.succ⟩) (fun b => ⟨site b.1 b.2, 0⟩) s
  left_inv ℓ := by
    obtain ⟨x, μ⟩ := ℓ
    by_cases h0 : μ = 0
    · subst h0
      simp [site]
    · simp [h0, site]
  right_inv s := by
    rcases s with ⟨t, y, k⟩ | ⟨t, y⟩ <;> simp [site]

omit [NeZero L] in
theorem dir2_ne_zero (p : Plaquette (Torus4D L)) : p.dir2 ≠ 0 :=
  ((Fin.zero_le _).trans_lt p.h_lt).ne'

/-- Spatial plaquettes `(t, (y, k < l))` and temporal plaquettes `(t, (y, k))`. -/
def plaqSplit : Plaquette (Torus4D L) ≃ (ZMod L × SPlaq L) ⊕ (ZMod L × SLink L) where
  toFun p := if h0 : p.dir1 = 0 then .inr (p.site 0, (Fin.tail p.site, p.dir2.pred (dir2_ne_zero p)))
    else .inl (p.site 0, (Fin.tail p.site,
      ⟨(p.dir1.pred h0, p.dir2.pred (dir2_ne_zero p)),
        show p.dir1.pred h0 < p.dir2.pred (dir2_ne_zero p) from Fin.pred_lt_pred_iff.mpr p.h_lt⟩))
  invFun s := Sum.elim
    (fun a => ⟨site a.1 a.2.1, a.2.2.1.1.succ, a.2.2.1.2.succ, Fin.succ_lt_succ_iff.mpr a.2.2.2⟩)
    (fun b => ⟨site b.1 b.2.1, 0, b.2.2.succ, Fin.succ_pos _⟩) s
  left_inv p := by
    obtain ⟨x, μ, ν, h⟩ := p
    by_cases h0 : μ = 0
    · subst h0
      simp [site]
    · simp [h0, site]
  right_inv s := by
    rcases s with ⟨t, y, ⟨⟨k, l⟩, hkl⟩⟩ | ⟨t, y, k⟩ <;> simp [site]

/-! ## Slices of a configuration and the action -/

/-- Slice configuration at time `t`: `V_t(y, k) = U_{(t,y), k+1}`. -/
def sliceV (U : GaugeConfig G (Torus4D L)) (t : ZMod L) : SConfig L :=
  fun e => U ⟨site t e.1, e.2.succ⟩

/-- Temporal links leaving the slice `t`: `W_t(y) = U_{(t,y), 0}`. -/
def sliceW (U : GaugeConfig G (Torus4D L)) (t : ZMod L) : TConfig L :=
  fun y => U ⟨site t y, 0⟩

theorem hol_site_spatial (U : GaugeConfig G (Torus4D L)) (t : ZMod L) (y : SSite L) {k l : Fin 3}
    (hkl : k < l) :
    plaquetteHolonomy U ⟨site t y, k.succ, l.succ, Fin.succ_lt_succ_iff.mpr hkl⟩ =
      sHol (sliceV U t) (y, ⟨(k, l), hkl⟩) := by
  simp only [plaquetteHolonomy, sHol, sliceV, shift_torus, torusShift_site_succ]

theorem hol_site_temporal (U : GaugeConfig G (Torus4D L)) (t : ZMod L) (y : SSite L) (k : Fin 3) :
    plaquetteHolonomy U ⟨site t y, 0, k.succ, Fin.succ_pos k⟩ =
      sliceW U t y * sliceV U (t + 1) (y, k) * (sliceW U t (sshift y k))⁻¹ *
        (sliceV U t (y, k))⁻¹ := by
  simp only [plaquetteHolonomy, sliceV, sliceW, shift_torus, torusShift_site_succ,
    torusShift_site_zero]

/-- **The plaquette sum by time slices**:
`Σ_p (1 − (1/d) Re tr U_p) = Σ_t [S_s(V_t) + S_t(V_t, V_{t+1}, W_t)]`. -/
theorem plaqSum_slices (U : GaugeConfig G (Torus4D L)) :
    ∑ p, plaqTerm U p =
      ∑ t, (sAction (sliceV U t) + tAction (sliceV U t) (sliceV U (t + 1)) (sliceW U t)) := by
  rw [← (plaqSplit (L := L)).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold sAction tAction
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨y, ⟨⟨k, l⟩, hkl⟩⟩ := q
    show plaqTerm U ⟨site t y, k.succ, l.succ, Fin.succ_lt_succ_iff.mpr hkl⟩ =
      1 - reTr (sHol (sliceV U t) (y, ⟨(k, l), hkl⟩)) / (d : ℝ)
    unfold plaqTerm reTrG
    rw [hol_site_spatial U t y hkl]
  · refine Finset.sum_congr rfl fun e _ => ?_
    obtain ⟨y, k⟩ := e
    show plaqTerm U ⟨site t y, 0, k.succ, Fin.succ_pos k⟩ =
      1 - reTr (sliceW U t y * sliceV U (t + 1) (y, k) * (sliceW U t (sshift y k))⁻¹ *
        (sliceV U t (y, k))⁻¹) / (d : ℝ)
    unfold plaqTerm reTrG
    rw [hol_site_temporal U t y k]

/-! ## The product Haar measure by time slices -/

variable (G) in
/-- `U ↦ ((V_t)_t, (W_t)_t)`. -/
def slicesG (U : GaugeConfig G (Torus4D L)) : (ZMod L → SConfig L) × (ZMod L → TConfig L) :=
  (sliceV U, sliceW U)

local notation "slices" => slicesG G

omit [NeZero L] in
theorem measurable_slices : Measurable ((slicesG G (L := L))) := by
  show Measurable fun U : GaugeConfig G (Torus4D L) =>
    ((fun t e => U ⟨site t e.1, e.2.succ⟩ : ZMod L → SConfig L),
      (fun t y => U ⟨site t y, 0⟩ : ZMod L → TConfig L))
  exact (measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun e => measurable_pi_apply _).prodMk
    (measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun y => measurable_pi_apply _)

/-- **`U ↦ (V, W)` preserves the product Haar measure.** -/
theorem haarConfig_map_slices :
    ((YangMillsMassGap.G5B.haarConfigG G (Site := Torus4D L))).map slices =
      (Measure.pi fun _ : ZMod L => (YangMillsMassGap.G5C2.sHaarG G (L := L))).prod
        (Measure.pi fun _ : ZMod L => (YangMillsMassGap.G5C2.tHaarG G (L := L))) := by
  have h1 := measurePreserving_piCongrLeft (α := fun _ : (ZMod L × SLink L) ⊕ (ZMod L × SSite L) => SU2)
    (μ := fun _ => haarSU2) (linkSplit (L := L))
  have h2 := measurePreserving_sumPiEquivProdPi
    (fun _ : (ZMod L × SLink L) ⊕ (ZMod L × SSite L) => haarSU2)
  have hc1 : Measurable (fun f : ZMod L × SLink L → SU2 => fun t e => f (t, e)) :=
    measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun e => measurable_pi_apply (t, e)
  have hc2 : Measurable (fun f : ZMod L × SSite L → SU2 => fun t y => f (t, y)) :=
    measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun y => measurable_pi_apply (t, y)
  have hfun : (slices : GaugeConfig G (Torus4D L) → _) =
      Prod.map (fun f : ZMod L × SLink L → SU2 => fun t e => f (t, e))
        (fun f : ZMod L × SSite L → SU2 => fun t y => f (t, y)) ∘
        ((MeasurableEquiv.sumPiEquivProdPi
          (fun _ : (ZMod L × SLink L) ⊕ (ZMod L × SSite L) => SU2)) ∘
        (MeasurableEquiv.piCongrLeft
          (fun _ : (ZMod L × SLink L) ⊕ (ZMod L × SSite L) => SU2) linkSplit)) := by
    funext U
    refine Prod.ext (funext fun t => funext fun e => ?_) (funext fun t => funext fun y => ?_)
    · show U ⟨site t e.1, e.2.succ⟩ =
        MeasurableEquiv.piCongrLeft (fun _ => SU2) linkSplit U (Sum.inl (t, e))
      rw [show (Sum.inl (t, e) : (ZMod L × SLink L) ⊕ (ZMod L × SSite L)) =
        linkSplit ⟨site t e.1, e.2.succ⟩ from (linkSplit.apply_symm_apply _).symm]
      exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => SU2) linkSplit U _).symm
    · show U ⟨site t y, 0⟩ =
        MeasurableEquiv.piCongrLeft (fun _ => SU2) linkSplit U (Sum.inr (t, y))
      rw [show (Sum.inr (t, y) : (ZMod L × SLink L) ⊕ (ZMod L × SSite L)) =
        linkSplit ⟨site t y, 0⟩ from (linkSplit.apply_symm_apply _).symm]
      exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => SU2) linkSplit U _).symm
  rw [hfun, ← Measure.map_map (hc1.prodMap hc2)
      ((MeasurableEquiv.measurable _).comp (MeasurableEquiv.measurable _)),
    ← Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
  unfold haarConfigG
  rw [h1.map_eq, h2.map_eq, ← Measure.map_prod_map _ _ hc1 hc2, map_curry_pi, map_curry_pi]
  rfl

/-! ## The partition function -/

variable (G) in
/-- `e^{−β Σ_t [S_s(V_t) + S_t(V_t, V_{t+1}, W_t)]}`. -/
def sliceWeightG (β : ℝ) (z : (ZMod L → SConfig L) × (ZMod L → TConfig L)) : ℝ :=
  Real.exp (-(β * ∑ t, (sAction (z.1 t) + tAction (z.1 t) (z.1 (t + 1)) (z.2 t))))

local notation "sliceWeight" => sliceWeightG G

theorem continuous_sliceWeight (β : ℝ) : Continuous ((sliceWeightG G (L := L)) β) := by
  have hterm : ∀ t : ZMod L, Continuous fun z : (ZMod L → SConfig L) × (ZMod L → TConfig L) =>
      sAction (z.1 t) + tAction (z.1 t) (z.1 (t + 1)) (z.2 t) := by
    intro t
    have hV : Continuous fun z : (ZMod L → SConfig L) × (ZMod L → TConfig L) => z.1 t :=
      (continuous_apply t).comp continuous_fst
    have hV' : Continuous fun z : (ZMod L → SConfig L) × (ZMod L → TConfig L) => z.1 (t + 1) :=
      (continuous_apply (t + 1)).comp continuous_fst
    have hW : Continuous fun z : (ZMod L → SConfig L) × (ZMod L → TConfig L) => z.2 t :=
      (continuous_apply t).comp continuous_snd
    have hS : Continuous fun z : (ZMod L → SConfig L) × (ZMod L → TConfig L) => sAction (z.1 t) :=
      continuous_sAction.comp hV
    have hT := continuous_tAction_full.comp ((hV.prodMk hV').prodMk hW)
    exact hS.add hT
  have hsum : Continuous fun z : (ZMod L → SConfig L) × (ZMod L → TConfig L) =>
      ∑ t, (sAction (z.1 t) + tAction (z.1 t) (z.1 (t + 1)) (z.2 t)) :=
    continuous_finsetSum _ fun t _ => hterm t
  have h : Continuous fun z : (ZMod L → SConfig L) × (ZMod L → TConfig L) =>
      Real.exp (-(β * ∑ t, (sAction (z.1 t) + tAction (z.1 t) (z.1 (t + 1)) (z.2 t)))) :=
    Real.continuous_exp.comp (continuous_const.mul hsum).neg
  exact h

theorem boltz_eq_sliceWeight (β : ℝ) (U : GaugeConfig G (Torus4D L)) :
    boltz β U = sliceWeight β (slices U) := by
  simp only [boltz, wilsonAction, sliceWeightG, slicesG, plaqSum_slices]

/-- `Π_t K_β(V_t, V_{t+1}) = e^{−β Σ_t S_s(V_t)} Π_t ∫ e^{−β S_t(V_t, V_{t+1}, W)} dW`. -/
theorem prod_kernel_cyclic (β : ℝ) (V : ZMod L → SConfig L) :
    ∏ t, kernel β (V t) (V (t + 1)) =
      (∏ t, Real.exp (-β * sAction (V t))) *
        ∏ t, ∫ W, Real.exp (-β * tAction (V t) (V (t + 1)) W) ∂((YangMillsMassGap.G5C2.tHaarG G (L := L))) := by
  unfold kernel
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hshift : ∏ t : ZMod L, Real.exp (-(β / 2) * sAction (V (t + 1))) =
      ∏ t, Real.exp (-(β / 2) * sAction (V t)) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun t => rfl
  rw [hshift, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem integral_sliceWeight (β : ℝ) (V : ZMod L → SConfig L) :
    ∫ W, sliceWeight β (V, W) ∂(Measure.pi fun _ : ZMod L => (YangMillsMassGap.G5C2.tHaarG G (L := L))) =
      ∏ t, kernel β (V t) (V (t + 1)) := by
  have hsplit : ∀ W : ZMod L → TConfig L, sliceWeight β (V, W) =
      (∏ t, Real.exp (-β * sAction (V t))) *
        ∏ t, Real.exp (-β * tAction (V t) (V (t + 1)) (W t)) := by
    intro W
    unfold sliceWeightG
    rw [← Finset.prod_mul_distrib]
    simp_rw [← Real.exp_add]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit), integral_const_mul,
    integral_fintype_prod_eq_prod (fun t w => Real.exp (-β * tAction (V t) (V (t + 1)) w)),
    prod_kernel_cyclic]

/-- **The partition function as a cyclic product of transfer kernels**:
`Z_β = ∫ Π_{t ∈ ℤ/L} K_β(V_t, V_{t+1}) Π_t dV_t` (with `V_L = V_0`). -/
theorem partition_eq_cyclic {β : ℝ} (hβ : 0 ≤ β) :
    (YangMillsMassGap.G5B.partitionG G (Site := Torus4D L)) β =
      ∫ V, ∏ t : ZMod L, kernel β (V t) (V (t + 1)) ∂(Measure.pi fun _ : ZMod L => (YangMillsMassGap.G5C2.sHaarG G (L := L))) := by
  have hgm : Measurable ((sliceWeightG G (L := L)) β) := (continuous_sliceWeight β).measurable
  have hint : Integrable ((sliceWeightG G (L := L)) β)
      ((Measure.pi fun _ : ZMod L => (YangMillsMassGap.G5C2.sHaarG G (L := L))).prod
        (Measure.pi fun _ : ZMod L => (YangMillsMassGap.G5C2.tHaarG G (L := L)))) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
    unfold sliceWeightG
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (Finset.sum_nonneg fun t _ => ?_)))
    exact add_nonneg (sAction_nonneg _) (tAction_nonneg _ _ _)
  have h := integral_map (μ := (YangMillsMassGap.G5B.haarConfigG G (Site := Torus4D L))) measurable_slices.aemeasurable
    hgm.aestronglyMeasurable
  rw [haarConfig_map_slices] at h
  calc (YangMillsMassGap.G5B.partitionG G (Site := Torus4D L)) β
      = ∫ U, sliceWeight β (slices U) ∂((YangMillsMassGap.G5B.haarConfigG G (Site := Torus4D L))) :=
        integral_congr_ae (Filter.Eventually.of_forall (boltz_eq_sliceWeight β))
    _ = ∫ z, sliceWeight β z ∂((Measure.pi fun _ : ZMod L => (YangMillsMassGap.G5C2.sHaarG G (L := L))).prod
          (Measure.pi fun _ : ZMod L => (YangMillsMassGap.G5C2.tHaarG G (L := L)))) := h.symm
    _ = ∫ V, ∫ W, sliceWeight β (V, W) ∂(Measure.pi fun _ : ZMod L => (YangMillsMassGap.G5C2.tHaarG G (L := L)))
          ∂(Measure.pi fun _ : ZMod L => (YangMillsMassGap.G5C2.sHaarG G (L := L))) := integral_prod _ hint
    _ = ∫ V, ∏ t : ZMod L, kernel β (V t) (V (t + 1))
          ∂(Measure.pi fun _ : ZMod L => (YangMillsMassGap.G5C2.sHaarG G (L := L))) :=
        integral_congr_ae (Filter.Eventually.of_forall (integral_sliceWeight β))

end YangMillsMassGap.G5C2
