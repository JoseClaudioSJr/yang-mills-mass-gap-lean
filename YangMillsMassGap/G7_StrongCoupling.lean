import YangMillsMassGap.G7_PairBound
import YangMillsMassGap.G7_AngleCriterion
import YangMillsMassGap.G5C5_Influence

/-!
# G7 — Strong-coupling gap of the heat-bath dynamics, uniform in the volume

Assembly of the strong-coupling argument for the finite-volume SU(2) Wilson measure in d = 4.

* `Angle.heatbath_gap_of_pairs` (abstract): pairwise bounds
  `⟨g − P_i g, g − P_j g⟩ ≥ −(c_ij/2)(‖g − P_i g‖² + ‖g − P_j g‖²)` with off-diagonal row sums
  `≤ S ≤ 1` give `(1 − S)‖f‖² ≤ ⟨H f, f⟩` on the closure of the range of the heat-bath operator
  `H = Σ_ℓ (I − P_ℓ)` (the orthogonal complement of its kernel).
* `condProj_mOut_mOff`: tower property `P_ℓ P_B = P_B` in `L²` for `ℓ ∈ B`.
* `strong_coupling_gap`: with the crude pair constant `c(e,f) = e^{4β k(e,f)} − 1`
  (`pair_condProj_bound`), any lattice whose row sums `Σ_{f ≠ e} c(e,f)` are `≤ S ≤ 1` has
  heat-bath gap `≥ 1 − S`.
* `torus_strong_coupling_gap`: on `(ℤ/L)⁴`, for every `L ≥ 1`, the row sums are
  `≤ 72 β e^{24β}`, so the gap is `≥ 1 − 72 β e^{24β}` whenever this is `≥ 0`;
  `torus_strong_coupling_gap_explicit`: for `0 ≤ β ≤ 1/100` the gap is `≥ 1/20`, uniformly in `L`.

This is the spectral gap of the heat-bath (Glauber) dynamics of the lattice measure, at very
strong coupling. It is not the continuum Yang–Mills mass gap.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace YangMillsMassGap.Angle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Heat-bath gap from pairwise bounds** (the form produced by `pair_bound_of_proj`). -/
theorem heatbath_gap_of_pairs {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → E →L[ℝ] E)
    (hidem : ∀ i, (P i).comp (P i) = P i)
    (hsym : ∀ i u v, inner ℝ (P i u) v = inner ℝ u (P i v))
    (c : ι → ι → ℝ)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ g : E,
      -(c i j / 2) * (‖g - P i g‖ ^ 2 + ‖g - P j g‖ ^ 2) ≤ inner ℝ (g - P i g) (g - P j g))
    (hsymm : ∀ i j, c i j = c j i) (S : ℝ) (hS : S ≤ 1)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, offd c i j ≤ S) {f : E}
    (hf : f ∈ closure (Set.range (heatbathOp s P))) :
    (1 - S) * ‖f‖ ^ 2 ≤ inner ℝ (heatbathOp s P f) f := by
  have hH : ∀ u, heatbathOp s P u = -∑ i ∈ s, (P i u - u) := by
    intro u
    rw [heatbathOp_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (neg_sub _ _).symm
  have hin : ∀ u, inner ℝ (heatbathOp s P u) u = -inner ℝ u (∑ i ∈ s, (P i u - u)) := by
    intro u
    rw [hH, inner_neg_left, real_inner_comm]
  have hHsym : ∀ u v, inner ℝ (heatbathOp s P u) v = inner ℝ u (heatbathOp s P v) := by
    intro u v
    rw [heatbathOp_apply, heatbathOp_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sub_left, inner_sub_right, hsym]
  have hpos : ∀ u, 0 ≤ inner ℝ (heatbathOp s P u) u := by
    intro u
    rw [hin]
    exact Block.dirichlet_nonneg s P hidem hsym u
  have hsq : ∀ u, (1 - S) * inner ℝ (heatbathOp s P u) u ≤ ‖heatbathOp s P u‖ ^ 2 := by
    intro u
    rw [hin, hH, norm_neg]
    exact generator_sq_ge s P hidem hsym c S u (fun i hi j hj hij => hpair i hi j hj hij u)
      hsymm hrow
  exact gap_on_closure_range hHsym hpos (by linarith) hsq hf

end YangMillsMassGap.Angle

namespace YangMillsMassGap.G7

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C5

section General

variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]

/-! ## Tower property in `L²` -/

/-- **`P_ℓ P_B = P_B` for `ℓ ∈ B`**: the range of `P_B` consists of `mOff B`-measurable classes,
which are `mOut ℓ`-measurable and hence fixed by `P_ℓ`. -/
theorem condProj_mOut_mOff {β : ℝ} {B : Finset (Link Site)} {ℓ : Link Site} (hℓ : ℓ ∈ B)
    (u : Lp ℝ 2 (ymMeasure (Site := Site) β)) :
    Gibbs.condProj (μ := ymMeasure β) (mOut_le ℓ)
        (Gibbs.condProj (μ := ymMeasure β) (mOff_le B) u) =
      Gibbs.condProj (μ := ymMeasure β) (mOff_le B) u := by
  have hmem : Gibbs.condProj (μ := ymMeasure β) (mOff_le B) u ∈
      lpMeas ℝ ℝ (mOut ℓ) 2 (ymMeasure β) :=
    mem_lpMeas_iff_aestronglyMeasurable.2
      ((lpMeas.aestronglyMeasurable (condExpL2 ℝ ℝ (mOff_le B) u)).mono (mOff_le_mOut hℓ))
  haveI : Fact (mOut (Site := Site) ℓ ≤ MeasurableSpace.pi) := ⟨mOut_le ℓ⟩
  have h := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    (K := lpMeas ℝ ℝ (mOut ℓ) 2 (ymMeasure β)) ⟨_, hmem⟩
  exact congrArg Subtype.val h

theorem condProj_idem_apply {β : ℝ} {m : MeasurableSpace (GaugeConfig Site)}
    (hm : m ≤ MeasurableSpace.pi) (u : Lp ℝ 2 (ymMeasure (Site := Site) β)) :
    Gibbs.condProj (μ := ymMeasure β) hm (Gibbs.condProj (μ := ymMeasure β) hm u) =
      Gibbs.condProj (μ := ymMeasure β) hm u :=
  DFunLike.congr_fun (Gibbs.condProj_idem (μ := ymMeasure β) hm) u

/-! ## The crude pair constant -/

theorem sharedCard_comm (e f : Link Site) : sharedCard e f = sharedCard f e := by
  unfold sharedCard plaqsAt
  rw [Finset.filter_filter, Finset.filter_filter]
  exact congrArg Finset.card (Finset.filter_congr fun p _ => and_comm)

/-- The crude pair constant `c(e,f) = e^{4β k(e,f)} − 1`. -/
def pairConst (β : ℝ) (e f : Link Site) : ℝ :=
  Real.exp (4 * β * sharedCard e f) - 1

theorem pairConst_nonneg {β : ℝ} (hβ : 0 ≤ β) (e f : Link Site) : 0 ≤ pairConst β e f := by
  unfold pairConst
  have : (1 : ℝ) ≤ Real.exp (4 * β * sharedCard e f) := Real.one_le_exp (by positivity)
  linarith

theorem pairConst_comm (β : ℝ) (e f : Link Site) : pairConst β e f = pairConst β f e := by
  unfold pairConst
  rw [sharedCard_comm]

theorem sum_offd_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ι → ℝ) (i : ι) :
    ∑ j, Angle.offd c i j = ∑ j ∈ Finset.univ.erase i, c i j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  unfold Angle.offd
  rw [if_pos (rfl : i = i), zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [if_neg (Finset.ne_of_mem_erase hj).symm]

/-! ## The gap -/

/-- Single-link conditional expectations as operators on `L²(ymMeasure β)`. -/
abbrev linkProj (β : ℝ) (ℓ : Link Site) :
    Lp ℝ 2 (ymMeasure (Site := Site) β) →L[ℝ] Lp ℝ 2 (ymMeasure (Site := Site) β) :=
  Gibbs.condProj (μ := ymMeasure β) (mOut_le ℓ)

/-- **Strong-coupling gap of the heat-bath dynamics.** If the row sums of the crude pair
constants are `≤ S ≤ 1`, then `(1 − S)‖f‖² ≤ ⟨H f, f⟩` on the closure of the range of
`H = Σ_ℓ (I − P_ℓ)`. The constants depend only on `β` and the local geometry. -/
theorem strong_coupling_gap {β : ℝ} (hβ : 0 ≤ β) (S : ℝ) (hS : S ≤ 1)
    (hrow : ∀ ℓ : Link Site, ∑ ℓ' ∈ Finset.univ.erase ℓ, pairConst β ℓ ℓ' ≤ S)
    {f : Lp ℝ 2 (ymMeasure (Site := Site) β)}
    (hf : f ∈ closure (Set.range (Angle.heatbathOp Finset.univ (linkProj (Site := Site) β)))) :
    (1 - S) * ‖f‖ ^ 2 ≤ inner ℝ (Angle.heatbathOp Finset.univ (linkProj β) f) f := by
  refine Angle.heatbath_gap_of_pairs Finset.univ (linkProj β)
    (fun ℓ => Gibbs.condProj_idem (μ := ymMeasure β) (mOut_le ℓ))
    (fun ℓ => Gibbs.condProj_symm (μ := ymMeasure β) (mOut_le ℓ)) (pairConst β) ?_
    (fun i j => pairConst_comm β i j) S hS (fun i _ => by rw [sum_offd_eq]; exact hrow i) hf
  intro i _ j _ hij g
  have hc1 : pairConst β i j ≤ 1 := by
    have h1 : pairConst β i j ≤ ∑ ℓ' ∈ Finset.univ.erase i, pairConst β i ℓ' :=
      Finset.single_le_sum (fun k _ => pairConst_nonneg hβ i k)
        (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)
    linarith [hrow i]
  exact Angle.pair_bound_of_proj
    (condProj_idem_apply (mOut_le i)) (condProj_idem_apply (mOut_le j))
    (condProj_idem_apply (mOff_le {i, j}))
    (Gibbs.condProj_symm (μ := ymMeasure β) (mOut_le i))
    (Gibbs.condProj_symm (μ := ymMeasure β) (mOut_le j))
    (Gibbs.condProj_symm (μ := ymMeasure β) (mOff_le {i, j}))
    (condProj_mOut_mOff (by simp)) (condProj_mOut_mOff (by simp))
    (pairConst_nonneg hβ i j) hc1 (fun u => pair_condProj_bound hβ hij u) g

end General

/-! ## The periodic torus, uniformly in `L` -/

theorem torus_row_sum_pairConst {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    (ℓ : Link (Torus4D L)) :
    ∑ ℓ' ∈ Finset.univ.erase ℓ, pairConst β ℓ ℓ' ≤ 72 * β * Real.exp (24 * β) := by
  have h := torus_influence_row_sum_le hβ ℓ
  rw [← Finset.sum_div] at h
  have e : ∑ ℓ' ∈ Finset.univ.erase ℓ, pairConst β ℓ ℓ' =
      ∑ ℓ' ∈ Finset.univ.erase ℓ, (Real.exp (4 * β * (sharedPlaqs ℓ ℓ').card) - 1) := rfl
  rw [e]
  linarith

/-- **Heat-bath gap on `(ℤ/L)⁴`, uniform in `L`**: `≥ 1 − 72 β e^{24β}`. -/
theorem torus_strong_coupling_gap {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    (hS : 72 * β * Real.exp (24 * β) ≤ 1)
    {f : Lp ℝ 2 (ymMeasure (Site := Torus4D L) β)}
    (hf : f ∈ closure (Set.range
      (Angle.heatbathOp Finset.univ (linkProj (Site := Torus4D L) β)))) :
    (1 - 72 * β * Real.exp (24 * β)) * ‖f‖ ^ 2 ≤
      inner ℝ (Angle.heatbathOp Finset.univ (linkProj β) f) f :=
  strong_coupling_gap hβ _ hS (torus_row_sum_pairConst hβ) hf

theorem strong_coupling_const_le {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 100) :
    72 * β * Real.exp (24 * β) ≤ 19 / 20 := by
  have hpos := Real.exp_pos (6 / 25 : ℝ)
  have he : Real.exp (24 * β) ≤ Real.exp (6 / 25) := Real.exp_le_exp.2 (by linarith)
  have h1 := Real.add_one_le_exp (-(6 / 25 : ℝ))
  have h2 : Real.exp (6 / 25) * Real.exp (-(6 / 25)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_left h1 hpos.le
  rw [h2] at h3
  have h4 := mul_le_mul_of_nonneg_left he (by linarith : (0 : ℝ) ≤ 72 * β)
  have h5 := mul_le_mul_of_nonneg_right (by linarith : 72 * β ≤ 72 * (1 / 100 : ℝ)) hpos.le
  linarith

/-- **Explicit form**: for `0 ≤ β ≤ 1/100` and every `L ≥ 1`, the heat-bath gap is `≥ 1/20`. -/
theorem torus_strong_coupling_gap_explicit {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β ≤ 1 / 100) {f : Lp ℝ 2 (ymMeasure (Site := Torus4D L) β)}
    (hf : f ∈ closure (Set.range
      (Angle.heatbathOp Finset.univ (linkProj (Site := Torus4D L) β)))) :
    (1 / 20) * ‖f‖ ^ 2 ≤ inner ℝ (Angle.heatbathOp Finset.univ (linkProj β) f) f := by
  have hc := strong_coupling_const_le hβ hβ1
  have h := torus_strong_coupling_gap hβ (by linarith) hf
  have h' : (1 / 20 : ℝ) * ‖f‖ ^ 2 ≤ (1 - 72 * β * Real.exp (24 * β)) * ‖f‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  exact h'.trans h

end YangMillsMassGap.G7
