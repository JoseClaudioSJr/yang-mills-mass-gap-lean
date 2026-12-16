import YangMillsMassGap.R5_Operator

/-!
**R5 copy** of `G5C2_Partition.lean` for the rectangular torus `RTorus n S = (ℤ/n) × Π_k ℤ/S_k`
(time extent `n`, spatial sides `S`). In the text below `(ℤ/L)^4` reads `RTorus n S`.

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

namespace YangMillsMassGap.R5

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "haarConfig" => YangMillsMassGap.G5B.haarConfigG G

local notation "haarSU2" => YangMillsMassGap.G5B.haarG G

local notation "partition" => YangMillsMassGap.G5B.partitionG G

local notation "SConfig" => YangMillsMassGap.R5.SConfigG G

local notation "TConfig" => YangMillsMassGap.R5.TConfigG G

local notation "reTr" => YangMillsMassGap.R5.reTrG G

local notation "sAction" => YangMillsMassGap.R5.sActionG G

local notation "tHaar" => YangMillsMassGap.R5.tHaarG G

local notation "sHaar" => YangMillsMassGap.R5.sHaarG G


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

/-- The rectangular torus `(ℤ/n) × Π_k ℤ/S_k`: time coordinate first, then the spatial slice. -/
abbrev RTorus (n : ℕ) (S : Fin 3 → ℕ) := ZMod n × SSite S

variable {n : ℕ} [NeZero n] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- Unit shift on the rectangular torus: direction `0` is time, `k.succ` is spatial `k`. -/
def rshift (x : RTorus n S) (μ : Fin 4) : RTorus n S :=
  Fin.cases (x.1 + 1, x.2) (fun k => (x.1, sshift x.2 k)) μ

theorem sshift_comm' (y : SSite S) (k l : Fin 3) :
    sshift (sshift y k) l = sshift (sshift y l) k := by
  funext j
  simp only [sshift]
  abel

instance instLattice4DRTorus : Lattice4D (RTorus n S) where
  shift := rshift
  shift_comm x μ ν := by
    induction μ using Fin.cases <;> induction ν using Fin.cases <;>
      simp [rshift, sshift_comm', add_right_comm]

theorem shift_rtorus (x : RTorus n S) (μ : Fin 4) : Lattice4D.shift x μ = rshift x μ := rfl

/-- The site with time `t` and spatial position `y`. -/
def site (t : ZMod n) (y : SSite S) : RTorus n S := (t, y)

theorem torusShift_site_succ (t : ZMod n) (y : SSite S) (k : Fin 3) :
    rshift (site t y) k.succ = site t (sshift y k) := rfl

theorem torusShift_site_zero (t : ZMod n) (y : SSite S) :
    rshift (site t y) 0 = site (t + 1) y := rfl

/-- Spatial links `(t, (y, k)) ↦ ⟨(t, y), k + 1⟩` and temporal links `(t, y) ↦ ⟨(t, y), 0⟩`. -/
def linkSplit : Link (RTorus n S) ≃ (ZMod n × SLink S) ⊕ (ZMod n × SSite S) where
  toFun ℓ := if h0 : ℓ.dir = 0 then .inr (ℓ.site.1, ℓ.site.2)
    else .inl (ℓ.site.1, (ℓ.site.2, ℓ.dir.pred h0))
  invFun s := Sum.elim (fun a => ⟨site a.1 a.2.1, a.2.2.succ⟩) (fun b => ⟨site b.1 b.2, 0⟩) s
  left_inv ℓ := by
    obtain ⟨x, μ⟩ := ℓ
    by_cases h0 : μ = 0
    · subst h0
      simp [site]
    · simp [h0, site]
  right_inv s := by
    rcases s with ⟨t, y, k⟩ | ⟨t, y⟩ <;> simp [site]

theorem dir2_ne_zero (p : Plaquette (RTorus n S)) : p.dir2 ≠ 0 :=
  ((Fin.zero_le _).trans_lt p.h_lt).ne'

/-- Spatial plaquettes `(t, (y, k < l))` and temporal plaquettes `(t, (y, k))`. -/
def plaqSplit : Plaquette (RTorus n S) ≃ (ZMod n × SPlaq S) ⊕ (ZMod n × SLink S) where
  toFun p := if h0 : p.dir1 = 0 then .inr (p.site.1, (p.site.2, p.dir2.pred (dir2_ne_zero p)))
    else .inl (p.site.1, (p.site.2,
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
def sliceV (U : GaugeConfig G (RTorus n S)) (t : ZMod n) : SConfig S :=
  fun e => U ⟨site t e.1, e.2.succ⟩

/-- Temporal links leaving the slice `t`: `W_t(y) = U_{(t,y), 0}`. -/
def sliceW (U : GaugeConfig G (RTorus n S)) (t : ZMod n) : TConfig S :=
  fun y => U ⟨site t y, 0⟩

theorem hol_site_spatial (U : GaugeConfig G (RTorus n S)) (t : ZMod n) (y : SSite S) {k l : Fin 3}
    (hkl : k < l) :
    plaquetteHolonomy U ⟨site t y, k.succ, l.succ, Fin.succ_lt_succ_iff.mpr hkl⟩ =
      sHol (sliceV U t) (y, ⟨(k, l), hkl⟩) := by
  simp only [plaquetteHolonomy, sHol, sliceV, shift_rtorus, torusShift_site_succ]

theorem hol_site_temporal (U : GaugeConfig G (RTorus n S)) (t : ZMod n) (y : SSite S) (k : Fin 3) :
    plaquetteHolonomy U ⟨site t y, 0, k.succ, Fin.succ_pos k⟩ =
      sliceW U t y * sliceV U (t + 1) (y, k) * (sliceW U t (sshift y k))⁻¹ *
        (sliceV U t (y, k))⁻¹ := by
  simp only [plaquetteHolonomy, sliceV, sliceW, shift_rtorus, torusShift_site_succ,
    torusShift_site_zero]

/-- **The plaquette sum by time slices**:
`Σ_p (1 − (1/d) Re tr U_p) = Σ_t [S_s(V_t) + S_t(V_t, V_{t+1}, W_t)]`. -/
theorem plaqSum_slices (U : GaugeConfig G (RTorus n S)) :
    ∑ p, plaqTerm U p =
      ∑ t, (sAction (sliceV U t) + tAction (sliceV U t) (sliceV U (t + 1)) (sliceW U t)) := by
  rw [← (plaqSplit (n := n) (S := S)).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold sActionG tAction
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
def slicesG (U : GaugeConfig G (RTorus n S)) : (ZMod n → SConfig S) × (ZMod n → TConfig S) :=
  (sliceV U, sliceW U)

local notation "slices" => slicesG G

theorem measurable_slices : Measurable ((slicesG G (n := n) (S := S))) := by
  show Measurable fun U : GaugeConfig G (RTorus n S) =>
    ((fun t e => U ⟨site t e.1, e.2.succ⟩ : ZMod n → SConfig S),
      (fun t y => U ⟨site t y, 0⟩ : ZMod n → TConfig S))
  exact (measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun e => measurable_pi_apply _).prodMk
    (measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun y => measurable_pi_apply _)

/-- **`U ↦ (V, W)` preserves the product Haar measure.** -/
theorem haarConfig_map_slices :
    ((YangMillsMassGap.G5B.haarConfigG G (Site := RTorus n S))).map slices =
      (Measure.pi fun _ : ZMod n => (YangMillsMassGap.R5.sHaarG G (S := S))).prod
        (Measure.pi fun _ : ZMod n => (YangMillsMassGap.R5.tHaarG G (S := S))) := by
  have h1 := measurePreserving_piCongrLeft (α := fun _ : (ZMod n × SLink S) ⊕ (ZMod n × SSite S) => SU2)
    (μ := fun _ => haarSU2) (linkSplit (n := n) (S := S))
  have h2 := measurePreserving_sumPiEquivProdPi
    (fun _ : (ZMod n × SLink S) ⊕ (ZMod n × SSite S) => haarSU2)
  have hc1 : Measurable (fun f : ZMod n × SLink S → SU2 => fun t e => f (t, e)) :=
    measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun e => measurable_pi_apply (t, e)
  have hc2 : Measurable (fun f : ZMod n × SSite S → SU2 => fun t y => f (t, y)) :=
    measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun y => measurable_pi_apply (t, y)
  have hfun : (slices : GaugeConfig G (RTorus n S) → _) =
      Prod.map (fun f : ZMod n × SLink S → SU2 => fun t e => f (t, e))
        (fun f : ZMod n × SSite S → SU2 => fun t y => f (t, y)) ∘
        ((MeasurableEquiv.sumPiEquivProdPi
          (fun _ : (ZMod n × SLink S) ⊕ (ZMod n × SSite S) => SU2)) ∘
        (MeasurableEquiv.piCongrLeft
          (fun _ : (ZMod n × SLink S) ⊕ (ZMod n × SSite S) => SU2) linkSplit)) := by
    funext U
    refine Prod.ext (funext fun t => funext fun e => ?_) (funext fun t => funext fun y => ?_)
    · show U ⟨site t e.1, e.2.succ⟩ =
        MeasurableEquiv.piCongrLeft (fun _ => SU2) linkSplit U (Sum.inl (t, e))
      rw [show (Sum.inl (t, e) : (ZMod n × SLink S) ⊕ (ZMod n × SSite S)) =
        linkSplit ⟨site t e.1, e.2.succ⟩ from (linkSplit.apply_symm_apply _).symm]
      exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => SU2) linkSplit U _).symm
    · show U ⟨site t y, 0⟩ =
        MeasurableEquiv.piCongrLeft (fun _ => SU2) linkSplit U (Sum.inr (t, y))
      rw [show (Sum.inr (t, y) : (ZMod n × SLink S) ⊕ (ZMod n × SSite S)) =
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
def sliceWeightG (β : ℝ) (z : (ZMod n → SConfig S) × (ZMod n → TConfig S)) : ℝ :=
  Real.exp (-(β * ∑ t, (sAction (z.1 t) + tAction (z.1 t) (z.1 (t + 1)) (z.2 t))))

local notation "sliceWeight" => sliceWeightG G

theorem continuous_sliceWeight (β : ℝ) : Continuous ((sliceWeightG G (n := n) (S := S)) β) := by
  have hterm : ∀ t : ZMod n, Continuous fun z : (ZMod n → SConfig S) × (ZMod n → TConfig S) =>
      sAction (z.1 t) + tAction (z.1 t) (z.1 (t + 1)) (z.2 t) := by
    intro t
    have hV : Continuous fun z : (ZMod n → SConfig S) × (ZMod n → TConfig S) => z.1 t :=
      (continuous_apply t).comp continuous_fst
    have hV' : Continuous fun z : (ZMod n → SConfig S) × (ZMod n → TConfig S) => z.1 (t + 1) :=
      (continuous_apply (t + 1)).comp continuous_fst
    have hW : Continuous fun z : (ZMod n → SConfig S) × (ZMod n → TConfig S) => z.2 t :=
      (continuous_apply t).comp continuous_snd
    have hS : Continuous fun z : (ZMod n → SConfig S) × (ZMod n → TConfig S) => sAction (z.1 t) :=
      continuous_sAction.comp hV
    have hT := continuous_tAction_full.comp ((hV.prodMk hV').prodMk hW)
    exact hS.add hT
  have hsum : Continuous fun z : (ZMod n → SConfig S) × (ZMod n → TConfig S) =>
      ∑ t, (sAction (z.1 t) + tAction (z.1 t) (z.1 (t + 1)) (z.2 t)) :=
    continuous_finsetSum _ fun t _ => hterm t
  have h : Continuous fun z : (ZMod n → SConfig S) × (ZMod n → TConfig S) =>
      Real.exp (-(β * ∑ t, (sAction (z.1 t) + tAction (z.1 t) (z.1 (t + 1)) (z.2 t)))) :=
    Real.continuous_exp.comp (continuous_const.mul hsum).neg
  exact h

theorem boltz_eq_sliceWeight (β : ℝ) (U : GaugeConfig G (RTorus n S)) :
    boltz β U = sliceWeight β (slices U) := by
  simp only [boltz, wilsonAction, sliceWeightG, slicesG, plaqSum_slices]

/-- `Π_t K_β(V_t, V_{t+1}) = e^{−β Σ_t S_s(V_t)} Π_t ∫ e^{−β S_t(V_t, V_{t+1}, W)} dW`. -/
theorem prod_kernel_cyclic (β : ℝ) (V : ZMod n → SConfig S) :
    ∏ t, kernel β (V t) (V (t + 1)) =
      (∏ t, Real.exp (-β * sAction (V t))) *
        ∏ t, ∫ W, Real.exp (-β * tAction (V t) (V (t + 1)) W) ∂((YangMillsMassGap.R5.tHaarG G (S := S))) := by
  unfold kernel
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hshift : ∏ t : ZMod n, Real.exp (-(β / 2) * sAction (V (t + 1))) =
      ∏ t, Real.exp (-(β / 2) * sAction (V t)) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun t => rfl
  rw [hshift, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem integral_sliceWeight (β : ℝ) (V : ZMod n → SConfig S) :
    ∫ W, sliceWeight β (V, W) ∂(Measure.pi fun _ : ZMod n => (YangMillsMassGap.R5.tHaarG G (S := S))) =
      ∏ t, kernel β (V t) (V (t + 1)) := by
  have hsplit : ∀ W : ZMod n → TConfig S, sliceWeight β (V, W) =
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
    (YangMillsMassGap.G5B.partitionG G (Site := RTorus n S)) β =
      ∫ V, ∏ t : ZMod n, kernel β (V t) (V (t + 1)) ∂(Measure.pi fun _ : ZMod n => (YangMillsMassGap.R5.sHaarG G (S := S))) := by
  have hgm : Measurable ((sliceWeightG G (n := n) (S := S)) β) := (continuous_sliceWeight β).measurable
  have hint : Integrable ((sliceWeightG G (n := n) (S := S)) β)
      ((Measure.pi fun _ : ZMod n => (YangMillsMassGap.R5.sHaarG G (S := S))).prod
        (Measure.pi fun _ : ZMod n => (YangMillsMassGap.R5.tHaarG G (S := S)))) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
    unfold sliceWeightG
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (Finset.sum_nonneg fun t _ => ?_)))
    exact add_nonneg (sAction_nonneg _) (tAction_nonneg _ _ _)
  have h := integral_map (μ := (YangMillsMassGap.G5B.haarConfigG G (Site := RTorus n S))) measurable_slices.aemeasurable
    hgm.aestronglyMeasurable
  rw [haarConfig_map_slices] at h
  calc (YangMillsMassGap.G5B.partitionG G (Site := RTorus n S)) β
      = ∫ U, sliceWeight β (slices U) ∂((YangMillsMassGap.G5B.haarConfigG G (Site := RTorus n S))) :=
        integral_congr_ae (Filter.Eventually.of_forall (boltz_eq_sliceWeight β))
    _ = ∫ z, sliceWeight β z ∂((Measure.pi fun _ : ZMod n => (YangMillsMassGap.R5.sHaarG G (S := S))).prod
          (Measure.pi fun _ : ZMod n => (YangMillsMassGap.R5.tHaarG G (S := S)))) := h.symm
    _ = ∫ V, ∫ W, sliceWeight β (V, W) ∂(Measure.pi fun _ : ZMod n => (YangMillsMassGap.R5.tHaarG G (S := S)))
          ∂(Measure.pi fun _ : ZMod n => (YangMillsMassGap.R5.sHaarG G (S := S))) := integral_prod _ hint
    _ = ∫ V, ∏ t : ZMod n, kernel β (V t) (V (t + 1))
          ∂(Measure.pi fun _ : ZMod n => (YangMillsMassGap.R5.sHaarG G (S := S))) :=
        integral_congr_ae (Filter.Eventually.of_forall (integral_sliceWeight β))

end YangMillsMassGap.R5
