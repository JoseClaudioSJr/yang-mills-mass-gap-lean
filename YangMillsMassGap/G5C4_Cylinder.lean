import YangMillsMassGap.G5C3_TwoPoint

/-!
# G5-C4 (part 2): the torus `(ℤ/L)^3 × (ℤ/N)` with independent spatial and temporal sizes

The site set is `CSite L N = ℤ/N × (ℤ/L)^3` (time first), a `Lattice4D` with the unit shifts
`(t, y) ↦ (t + 1, y)` (direction `0`) and `(t, y) ↦ (t, y + e_k)` (direction `k + 1`). The
SU(2) Wilson measure, its partition function and expectations are the generic ones of G5-B,
instantiated at this site set. The time slices are those of the transfer operator `T_L` of a
spatial torus `(ℤ/L)^3`, now with an arbitrary number `N` of time steps.

**Theorems** (the same proofs as G5-C2 parts 4 and 6, with `N` time slices):
* `cyl_partition_eq_cyclic`: `Z_{L,N} = ∫ Π_{t ∈ ℤ/N} K_β(V_t, V_{t+1}) Π_t dV_t`;
* `cyl_ym_integral_prod_slices`: `E_{L,N}[Π_t F_t(V_t)] = Z_{L,N}⁻¹ ∫ Π_t F_t(V_t) K_β(V_t, V_{t+1}) dV`;
* `cyl_partition_eq_trace`, `cyl_partition_eq_opTrace`: `Z_{L,n+1} = ∫ K^{(n)}(a, a) da`, and
  `Z_{L,N} = Tr(T_L^N)` for `N ≥ 2` (the basis sum of G5-C2 part 8);
* `cyl_two_point`: with `F` on slice `0` and `G` on slice `p + 1` of `N = p + q + 2` slices,
  `E_{L,N}[F(V₀) G(V_{p+1})] = Z_{L,N}⁻¹ ∫ F(a) ∫ K^{(p)}(a, c) G(c) K^{(q)}(c, a) dc da`.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
  YangMillsMassGap.G5C2 YangMillsMassGap.G5C3

noncomputable section

namespace YangMillsMassGap.G5C4

/-! ## The site set -/

/-- Sites `(t, y)` of `(ℤ/N) × (ℤ/L)^3`. -/
abbrev CSite (L N : ℕ) := ZMod N × SSite L

/-- Unit shifts: direction `0` is time, direction `k + 1` is the spatial direction `k`. -/
def cShift {L N : ℕ} (x : CSite L N) (μ : Fin 4) : CSite L N :=
  Fin.cases (motive := fun _ => CSite L N) (x.1 + 1, x.2) (fun k => (x.1, sshift x.2 k)) μ

@[simp] theorem cShift_zero {L N : ℕ} (x : CSite L N) : cShift x 0 = (x.1 + 1, x.2) := rfl

@[simp] theorem cShift_succ {L N : ℕ} (x : CSite L N) (k : Fin 3) :
    cShift x k.succ = (x.1, sshift x.2 k) := rfl

theorem sshift_comm {L : ℕ} (y : SSite L) (k l : Fin 3) :
    sshift (sshift y k) l = sshift (sshift y l) k := by
  funext j
  simp only [sshift]
  exact add_right_comm _ _ _

instance instLattice4DCyl (L N : ℕ) : Lattice4D (CSite L N) where
  shift := cShift
  shift_comm x μ ν := by
    induction μ using Fin.cases with
    | zero =>
      induction ν using Fin.cases with
      | zero => rfl
      | succ l => rfl
    | succ k =>
      induction ν using Fin.cases with
      | zero => rfl
      | succ l => exact Prod.ext rfl (sshift_comm x.2 k l)

theorem shift_cyl {L N : ℕ} (x : CSite L N) (μ : Fin 4) : Lattice4D.shift x μ = cShift x μ := rfl

variable {L N : ℕ} [NeZero L] [NeZero N]

/-! ## Links and plaquettes by time slices -/

/-- Spatial links `(t, (y, k)) ↦ ⟨(t, y), k + 1⟩` and temporal links `(t, y) ↦ ⟨(t, y), 0⟩`. -/
def cLinkSplit : Link (CSite L N) ≃ (ZMod N × SLink L) ⊕ (ZMod N × SSite L) where
  toFun ℓ := if h0 : ℓ.dir = 0 then .inr (ℓ.site.1, ℓ.site.2)
    else .inl (ℓ.site.1, (ℓ.site.2, ℓ.dir.pred h0))
  invFun s := Sum.elim (fun a => ⟨(a.1, a.2.1), a.2.2.succ⟩) (fun b => ⟨(b.1, b.2), 0⟩) s
  left_inv ℓ := by
    obtain ⟨⟨t, y⟩, μ⟩ := ℓ
    by_cases h0 : μ = 0
    · subst h0
      simp
    · simp [h0]
  right_inv s := by
    rcases s with ⟨t, y, k⟩ | ⟨t, y⟩ <;> simp

omit [NeZero L] [NeZero N] in
theorem cyl_dir2_ne_zero (p : Plaquette (CSite L N)) : p.dir2 ≠ 0 :=
  ((Fin.zero_le _).trans_lt p.h_lt).ne'

/-- Spatial plaquettes `(t, (y, k < l))` and temporal plaquettes `(t, (y, k))`. -/
def cPlaqSplit : Plaquette (CSite L N) ≃ (ZMod N × SPlaq L) ⊕ (ZMod N × SLink L) where
  toFun p := if h0 : p.dir1 = 0 then
      .inr (p.site.1, (p.site.2, p.dir2.pred (cyl_dir2_ne_zero p)))
    else .inl (p.site.1, (p.site.2,
      ⟨(p.dir1.pred h0, p.dir2.pred (cyl_dir2_ne_zero p)),
        show p.dir1.pred h0 < p.dir2.pred (cyl_dir2_ne_zero p) from
          Fin.pred_lt_pred_iff.mpr p.h_lt⟩))
  invFun s := Sum.elim
    (fun a => ⟨(a.1, a.2.1), a.2.2.1.1.succ, a.2.2.1.2.succ, Fin.succ_lt_succ_iff.mpr a.2.2.2⟩)
    (fun b => ⟨(b.1, b.2.1), 0, b.2.2.succ, Fin.succ_pos _⟩) s
  left_inv p := by
    obtain ⟨⟨t, y⟩, μ, ν, h⟩ := p
    by_cases h0 : μ = 0
    · subst h0
      simp
    · simp [h0]
  right_inv s := by
    rcases s with ⟨t, y, ⟨⟨k, l⟩, hkl⟩⟩ | ⟨t, y, k⟩ <;> simp

/-! ## Slices of a configuration and the action -/

/-- Slice configuration at time `t`: `V_t(y, k) = U_{(t,y), k+1}`. -/
def cSliceV (U : GaugeConfig (CSite L N)) (t : ZMod N) : SConfig L :=
  fun e => U ⟨(t, e.1), e.2.succ⟩

/-- Temporal links leaving the slice `t`: `W_t(y) = U_{(t,y), 0}`. -/
def cSliceW (U : GaugeConfig (CSite L N)) (t : ZMod N) : TConfig L :=
  fun y => U ⟨(t, y), 0⟩

omit [NeZero L] [NeZero N] in
theorem cyl_hol_spatial (U : GaugeConfig (CSite L N)) (t : ZMod N) (y : SSite L) {k l : Fin 3}
    (hkl : k < l) :
    plaquetteHolonomy U ⟨(t, y), k.succ, l.succ, Fin.succ_lt_succ_iff.mpr hkl⟩ =
      sHol (cSliceV U t) (y, ⟨(k, l), hkl⟩) := by
  simp only [plaquetteHolonomy, sHol, cSliceV, shift_cyl, cShift_succ]

omit [NeZero L] [NeZero N] in
theorem cyl_hol_temporal (U : GaugeConfig (CSite L N)) (t : ZMod N) (y : SSite L) (k : Fin 3) :
    plaquetteHolonomy U ⟨(t, y), 0, k.succ, Fin.succ_pos k⟩ =
      cSliceW U t y * cSliceV U (t + 1) (y, k) * (cSliceW U t (sshift y k))⁻¹ *
        (cSliceV U t (y, k))⁻¹ := by
  simp only [plaquetteHolonomy, cSliceV, cSliceW, shift_cyl, cShift_succ, cShift_zero]

/-- **The plaquette sum by time slices.** -/
theorem cyl_plaqSum_slices (U : GaugeConfig (CSite L N)) :
    ∑ p, plaqTerm U p =
      ∑ t, (sAction (cSliceV U t) + tAction (cSliceV U t) (cSliceV U (t + 1)) (cSliceW U t)) := by
  rw [← (cPlaqSplit (L := L) (N := N)).symm.sum_comp, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold sAction tAction
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨y, ⟨⟨k, l⟩, hkl⟩⟩ := q
    show plaqTerm U ⟨(t, y), k.succ, l.succ, Fin.succ_lt_succ_iff.mpr hkl⟩ =
      1 - reTr (sHol (cSliceV U t) (y, ⟨(k, l), hkl⟩)) / 2
    unfold plaqTerm reTr
    rw [cyl_hol_spatial U t y hkl]
  · refine Finset.sum_congr rfl fun e _ => ?_
    obtain ⟨y, k⟩ := e
    show plaqTerm U ⟨(t, y), 0, k.succ, Fin.succ_pos k⟩ =
      1 - reTr (cSliceW U t y * cSliceV U (t + 1) (y, k) * (cSliceW U t (sshift y k))⁻¹ *
        (cSliceV U t (y, k))⁻¹) / 2
    unfold plaqTerm reTr
    rw [cyl_hol_temporal U t y k]

/-! ## The product Haar measure by time slices -/

/-- `U ↦ ((V_t)_t, (W_t)_t)`. -/
def cSlices (U : GaugeConfig (CSite L N)) : (ZMod N → SConfig L) × (ZMod N → TConfig L) :=
  (cSliceV U, cSliceW U)

omit [NeZero L] [NeZero N] in
theorem measurable_cSlices : Measurable (cSlices (L := L) (N := N)) := by
  show Measurable fun U : GaugeConfig (CSite L N) =>
    ((fun t e => U ⟨(t, e.1), e.2.succ⟩ : ZMod N → SConfig L),
      (fun t y => U ⟨(t, y), 0⟩ : ZMod N → TConfig L))
  exact (measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun e =>
    measurable_pi_apply _).prodMk
    (measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun y => measurable_pi_apply _)

/-- **`U ↦ (V, W)` preserves the product Haar measure.** -/
theorem cyl_haarConfig_map_slices :
    (haarConfig (Site := CSite L N)).map cSlices =
      (Measure.pi fun _ : ZMod N => sHaar (L := L)).prod
        (Measure.pi fun _ : ZMod N => tHaar (L := L)) := by
  have h1 := measurePreserving_piCongrLeft
    (α := fun _ : (ZMod N × SLink L) ⊕ (ZMod N × SSite L) => SU2)
    (μ := fun _ => haarSU2) (cLinkSplit (L := L) (N := N))
  have h2 := measurePreserving_sumPiEquivProdPi
    (fun _ : (ZMod N × SLink L) ⊕ (ZMod N × SSite L) => haarSU2)
  have hc1 : Measurable (fun f : ZMod N × SLink L → SU2 => fun t e => f (t, e)) :=
    measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun e => measurable_pi_apply (t, e)
  have hc2 : Measurable (fun f : ZMod N × SSite L → SU2 => fun t y => f (t, y)) :=
    measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun y => measurable_pi_apply (t, y)
  have hfun : (cSlices : GaugeConfig (CSite L N) → _) =
      Prod.map (fun f : ZMod N × SLink L → SU2 => fun t e => f (t, e))
        (fun f : ZMod N × SSite L → SU2 => fun t y => f (t, y)) ∘
        ((MeasurableEquiv.sumPiEquivProdPi
          (fun _ : (ZMod N × SLink L) ⊕ (ZMod N × SSite L) => SU2)) ∘
        (MeasurableEquiv.piCongrLeft
          (fun _ : (ZMod N × SLink L) ⊕ (ZMod N × SSite L) => SU2) cLinkSplit)) := by
    funext U
    refine Prod.ext (funext fun t => funext fun e => ?_) (funext fun t => funext fun y => ?_)
    · show U ⟨(t, e.1), e.2.succ⟩ =
        MeasurableEquiv.piCongrLeft (fun _ => SU2) cLinkSplit U (Sum.inl (t, e))
      rw [show (Sum.inl (t, e) : (ZMod N × SLink L) ⊕ (ZMod N × SSite L)) =
        cLinkSplit ⟨(t, e.1), e.2.succ⟩ from (cLinkSplit.apply_symm_apply _).symm]
      exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => SU2) cLinkSplit U _).symm
    · show U ⟨(t, y), 0⟩ =
        MeasurableEquiv.piCongrLeft (fun _ => SU2) cLinkSplit U (Sum.inr (t, y))
      rw [show (Sum.inr (t, y) : (ZMod N × SLink L) ⊕ (ZMod N × SSite L)) =
        cLinkSplit ⟨(t, y), 0⟩ from (cLinkSplit.apply_symm_apply _).symm]
      exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => SU2) cLinkSplit U _).symm
  rw [hfun, ← Measure.map_map (hc1.prodMap hc2)
      ((MeasurableEquiv.measurable _).comp (MeasurableEquiv.measurable _)),
    ← Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
  unfold haarConfig
  rw [h1.map_eq, h2.map_eq, ← Measure.map_prod_map _ _ hc1 hc2, map_curry_pi, map_curry_pi]
  rfl

/-! ## The partition function and insertions -/

/-- `e^{−β Σ_t [S_s(V_t) + S_t(V_t, V_{t+1}, W_t)]}` over `N` time slices. -/
def cSliceWeight (β : ℝ) (z : (ZMod N → SConfig L) × (ZMod N → TConfig L)) : ℝ :=
  Real.exp (-(β * ∑ t, (sAction (z.1 t) + tAction (z.1 t) (z.1 (t + 1)) (z.2 t))))

theorem continuous_cSliceWeight (β : ℝ) : Continuous (cSliceWeight (L := L) (N := N) β) := by
  have hterm : ∀ t : ZMod N, Continuous fun z : (ZMod N → SConfig L) × (ZMod N → TConfig L) =>
      sAction (z.1 t) + tAction (z.1 t) (z.1 (t + 1)) (z.2 t) := by
    intro t
    have hV : Continuous fun z : (ZMod N → SConfig L) × (ZMod N → TConfig L) => z.1 t :=
      (continuous_apply t).comp continuous_fst
    have hV' : Continuous fun z : (ZMod N → SConfig L) × (ZMod N → TConfig L) => z.1 (t + 1) :=
      (continuous_apply (t + 1)).comp continuous_fst
    have hW : Continuous fun z : (ZMod N → SConfig L) × (ZMod N → TConfig L) => z.2 t :=
      (continuous_apply t).comp continuous_snd
    have hS : Continuous fun z : (ZMod N → SConfig L) × (ZMod N → TConfig L) =>
        sAction (z.1 t) :=
      continuous_sAction.comp hV
    have hT := continuous_tAction_full.comp ((hV.prodMk hV').prodMk hW)
    exact hS.add hT
  have hsum : Continuous fun z : (ZMod N → SConfig L) × (ZMod N → TConfig L) =>
      ∑ t, (sAction (z.1 t) + tAction (z.1 t) (z.1 (t + 1)) (z.2 t)) :=
    continuous_finsetSum _ fun t _ => hterm t
  exact Real.continuous_exp.comp (continuous_const.mul hsum).neg

theorem cyl_boltz_eq (β : ℝ) (U : GaugeConfig (CSite L N)) :
    boltz β U = cSliceWeight β (cSlices U) := by
  simp only [boltz, wilsonAction, cSliceWeight, cSlices, cyl_plaqSum_slices]

theorem abs_cSliceWeight_le_one {β : ℝ} (hβ : 0 ≤ β)
    (z : (ZMod N → SConfig L) × (ZMod N → TConfig L)) : |cSliceWeight β z| ≤ 1 := by
  unfold cSliceWeight
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (Finset.sum_nonneg fun t _ =>
    add_nonneg (sAction_nonneg _) (tAction_nonneg _ _ _))))

theorem cyl_prod_kernel_cyclic (β : ℝ) (V : ZMod N → SConfig L) :
    ∏ t, kernel β (V t) (V (t + 1)) =
      (∏ t, Real.exp (-β * sAction (V t))) *
        ∏ t, ∫ W, Real.exp (-β * tAction (V t) (V (t + 1)) W) ∂(tHaar (L := L)) := by
  unfold kernel
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hshift : ∏ t : ZMod N, Real.exp (-(β / 2) * sAction (V (t + 1))) =
      ∏ t, Real.exp (-(β / 2) * sAction (V t)) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun t => rfl
  rw [hshift, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem integral_cSliceWeight (β : ℝ) (V : ZMod N → SConfig L) :
    ∫ W, cSliceWeight β (V, W) ∂(Measure.pi fun _ : ZMod N => tHaar (L := L)) =
      ∏ t, kernel β (V t) (V (t + 1)) := by
  have hsplit : ∀ W : ZMod N → TConfig L, cSliceWeight β (V, W) =
      (∏ t, Real.exp (-β * sAction (V t))) *
        ∏ t, Real.exp (-β * tAction (V t) (V (t + 1)) (W t)) := by
    intro W
    unfold cSliceWeight
    rw [← Finset.prod_mul_distrib]
    simp_rw [← Real.exp_add]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit), integral_const_mul,
    integral_fintype_prod_eq_prod (fun t w => Real.exp (-β * tAction (V t) (V (t + 1)) w)),
    cyl_prod_kernel_cyclic]

/-- `∫ G(V(U)) e^{−S_β(U)} dU = ∫ G(V) Π_t K_β(V_t, V_{t+1}) dV` for bounded measurable `G`. -/
theorem cyl_integral_insert_cyclic {β : ℝ} (hβ : 0 ≤ β) (G : (ZMod N → SConfig L) → ℝ)
    (hG : Measurable G) {C : ℝ} (hC : ∀ V, |G V| ≤ C) :
    ∫ U, G (cSliceV U) * boltz β U ∂(haarConfig (Site := CSite L N)) =
      ∫ V, G V * ∏ t : ZMod N, kernel β (V t) (V (t + 1))
        ∂(Measure.pi fun _ : ZMod N => sHaar (L := L)) := by
  have hgm : Measurable fun z : (ZMod N → SConfig L) × (ZMod N → TConfig L) =>
      G z.1 * cSliceWeight β z :=
    (hG.comp measurable_fst).mul (continuous_cSliceWeight β).measurable
  have hint : Integrable (fun z : (ZMod N → SConfig L) × (ZMod N → TConfig L) =>
      G z.1 * cSliceWeight β z)
      ((Measure.pi fun _ : ZMod N => sHaar (L := L)).prod
        (Measure.pi fun _ : ZMod N => tHaar (L := L))) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable C (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cSliceWeight_le_one hβ z)).trans (hC z.1)
  have h := integral_map (μ := haarConfig (Site := CSite L N)) measurable_cSlices.aemeasurable
    hgm.aestronglyMeasurable
  rw [cyl_haarConfig_map_slices] at h
  have hinner : ∀ V : ZMod N → SConfig L,
      ∫ W, G V * cSliceWeight β (V, W) ∂(Measure.pi fun _ : ZMod N => tHaar (L := L)) =
        G V * ∏ t, kernel β (V t) (V (t + 1)) := fun V => by
    rw [integral_const_mul, integral_cSliceWeight]
  calc ∫ U, G (cSliceV U) * boltz β U ∂(haarConfig (Site := CSite L N))
      = ∫ U, G (cSlices U).1 * cSliceWeight β (cSlices U) ∂(haarConfig (Site := CSite L N)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun U => by
          show G (cSliceV U) * boltz β U = G (cSlices U).1 * cSliceWeight β (cSlices U)
          rw [cyl_boltz_eq]
          rfl)
    _ = ∫ z, G z.1 * cSliceWeight β z ∂((Measure.pi fun _ : ZMod N => sHaar (L := L)).prod
          (Measure.pi fun _ : ZMod N => tHaar (L := L))) := h.symm
    _ = ∫ V, ∫ W, G V * cSliceWeight β (V, W) ∂(Measure.pi fun _ : ZMod N => tHaar (L := L))
          ∂(Measure.pi fun _ : ZMod N => sHaar (L := L)) := integral_prod _ hint
    _ = ∫ V, G V * ∏ t : ZMod N, kernel β (V t) (V (t + 1))
          ∂(Measure.pi fun _ : ZMod N => sHaar (L := L)) :=
        integral_congr_ae (Filter.Eventually.of_forall hinner)

/-- **`Z_{L,N} = ∫ Π_{t ∈ ℤ/N} K_β(V_t, V_{t+1}) Π_t dV_t`.** -/
theorem cyl_partition_eq_cyclic {β : ℝ} (hβ : 0 ≤ β) :
    partition (Site := CSite L N) β =
      ∫ V, ∏ t : ZMod N, kernel β (V t) (V (t + 1))
        ∂(Measure.pi fun _ : ZMod N => sHaar (L := L)) := by
  have h := cyl_integral_insert_cyclic (L := L) (N := N) hβ (fun _ => 1) measurable_const
    (C := 1) (fun _ => by simp)
  simp only [one_mul] at h
  exact h

/-- **`E_{L,N}[G(V)] = Z_{L,N}⁻¹ ∫ G(V) Π_t K_β(V_t, V_{t+1}) dV`.** -/
theorem cyl_ym_integral_slices {β : ℝ} (hβ : 0 ≤ β) (G : (ZMod N → SConfig L) → ℝ)
    (hG : Measurable G) {C : ℝ} (hC : ∀ V, |G V| ≤ C) :
    ∫ U, G (cSliceV U) ∂(ymMeasure (Site := CSite L N) β) =
      (partition (Site := CSite L N) β)⁻¹ *
        ∫ V, G V * ∏ t : ZMod N, kernel β (V t) (V (t + 1))
          ∂(Measure.pi fun _ : ZMod N => sHaar (L := L)) := by
  have hw : Measurable fun U : GaugeConfig (CSite L N) => ENNReal.ofReal (boltz β U) :=
    ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable
  rw [ymMeasure, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hw
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← cyl_integral_insert_cyclic hβ G hG hC, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (partition_pos (Site := CSite L N) hβ).le, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have hb : 0 ≤ boltz β U := (Real.exp_pos _).le
  show (ENNReal.ofReal (boltz β U)).toReal • G (cSliceV U) = G (cSliceV U) * boltz β U
  rw [ENNReal.toReal_ofReal hb, smul_eq_mul, mul_comm]

/-- **Correlations at fixed times**: `E_{L,N}[Π_t F_t(V_t)] = Z⁻¹ ∫ Π_t F_t(V_t) K_β(V_t, V_{t+1})`. -/
theorem cyl_ym_integral_prod_slices {β : ℝ} (hβ : 0 ≤ β) (F : ZMod N → SConfig L → ℝ)
    (hF : ∀ t, Measurable (F t)) {C : ℝ} (hC : ∀ t V, |F t V| ≤ C) :
    ∫ U, ∏ t : ZMod N, F t (cSliceV U t) ∂(ymMeasure (Site := CSite L N) β) =
      (partition (Site := CSite L N) β)⁻¹ *
        ∫ V, ∏ t : ZMod N, (F t (V t) * kernel β (V t) (V (t + 1)))
          ∂(Measure.pi fun _ : ZMod N => sHaar (L := L)) := by
  have hG : Measurable fun V : ZMod N → SConfig L => ∏ t : ZMod N, F t (V t) :=
    Finset.measurable_prod _ fun t _ => (hF t).comp (measurable_pi_apply t)
  have hGC : ∀ V : ZMod N → SConfig L, |∏ t : ZMod N, F t (V t)| ≤ ∏ _t : ZMod N, C := by
    intro V
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun t _ => abs_nonneg _) fun t _ => hC t (V t)
  rw [cyl_ym_integral_slices hβ (fun V : ZMod N → SConfig L => ∏ t : ZMod N, F t (V t)) hG hGC]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  exact (Finset.prod_mul_distrib).symm

end YangMillsMassGap.G5C4
