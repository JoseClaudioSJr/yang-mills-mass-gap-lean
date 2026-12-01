import YangMillsMassGap.G5C4_Cylinder

/-!
# G5-C4 (part 3): `Z_{L,N} = Tr(T_L^N)` and the two-point function on `(ℤ/L)^3 × (ℤ/N)`

* `cyl_partition_eq_trace`: `Z_{L,n+1} = ∫ K^{(n)}(a, a) da` (`K^{(n)}` is the kernel of `T_L^{n+1}`);
* `cyl_partition_eq_opTrace`: `Z_{L,N} = Tr(T_L^N)` for `N ≥ 2`, the basis sum of G5-C2 part 8
  (absolutely convergent and basis independent);
* `cyl_ym_integral_prod_slices_trace`: `E_{L,n+1}[Π_t F_t(V_t)] = Z⁻¹ ∫ F_0(a) W^{(n)}_{F_1…F_n}(a, a) da`;
* `cyl_two_point`: `E_{L,p+q+2}[F(V₀) G(V_{p+1})] = Z⁻¹ ∫ F(a) ∫ K^{(p)}(a, c) G(c) K^{(q)}(c, a) dc da`.

The spatial size `L` and the number of time slices are independent.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
  YangMillsMassGap.G5C2 YangMillsMassGap.G5C3

noncomputable section

namespace YangMillsMassGap.G5C4

variable {L : ℕ} [NeZero L]

/-! ## Traces -/

/-- **`Z_{L,n+1} = ∫ K^{(n)}(a, a) da`.** -/
theorem cyl_partition_eq_trace {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    partition (Site := CSite L (n + 1)) β = ∫ a, kpow β n (a, a) ∂(sHaar (L := L)) := by
  rw [cyl_partition_eq_cyclic hβ]
  have h1 := integral_cyclic_fin (L := L) hβ n (fun _ _ => (1 : ℝ))
    (fun _ => measurable_const) zero_le_one (fun _ _ => by simp)
  simp only [one_mul] at h1
  refine h1.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  exact wk_one β n a a

/-- **`Z_{L,N} = Tr(T_L^N)`** for `N = n + 2 ≥ 2`. -/
theorem cyl_partition_eq_opTrace {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    ((partition (Site := CSite L (n + 2)) β : ℝ) : ℂ) =
      opTrace ((transferOp (L := L) hβ) ^ (n + 2)) := by
  rw [opTrace_transferOp_pow hβ n]
  exact congrArg (fun r : ℝ => (r : ℂ)) (cyl_partition_eq_trace (L := L) (n := n + 1) hβ)

/-- **Correlations as a diagonal integral** on `(ℤ/L)^3 × (ℤ/(n+1))`. -/
theorem cyl_ym_integral_prod_slices_trace {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (F : ZMod (n + 1) → SConfig L → ℝ) (hF : ∀ t, Measurable (F t)) {C : ℝ}
    (hC : ∀ t V, |F t V| ≤ C) :
    ∫ U, ∏ t : ZMod (n + 1), F t (cSliceV U t) ∂(ymMeasure (Site := CSite L (n + 1)) β) =
      (partition (Site := CSite L (n + 1)) β)⁻¹ *
        ∫ a, F 0 a * wk β n (Fin.tail F) a a ∂(sHaar (L := L)) := by
  rw [cyl_ym_integral_prod_slices hβ F hF hC]
  congr 1
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (fun _ => 1))
  exact integral_cyclic_fin hβ n F hF hC0 hC

/-! ## Two insertions -/

/-- Weights `F` at time `0`, `G` at time `t`, `1` elsewhere, on `N` time slices. -/
def cTwoW {N : ℕ} (F G : SConfig L → ℝ) (t : ℕ) : ZMod N → SConfig L → ℝ :=
  fun s => if s.val = 0 then F else if s.val = t then G else fun _ => 1

omit [NeZero L] in
theorem cTwoW_zero {N : ℕ} (F G : SConfig L → ℝ) (t : ℕ) : cTwoW (N := N) F G t 0 = F := by
  simp [cTwoW]

omit [NeZero L] in
theorem cTwoW_t {N : ℕ} (F G : SConfig L → ℝ) {t : ℕ} (ht0 : t ≠ 0) (htN : t < N) :
    cTwoW (N := N) F G t (t : ZMod N) = G := by
  unfold cTwoW
  rw [val_natCast_lt htN, if_neg ht0, if_pos rfl]

omit [NeZero L] in
theorem cTwoW_other {N : ℕ} [NeZero N] (F G : SConfig L → ℝ) {t : ℕ} {c : ZMod N}
    (hc0 : c ≠ 0) (hct : c ≠ (t : ZMod N)) : cTwoW F G t c = fun _ => 1 := by
  have h1 : c.val ≠ 0 := fun h => hc0 ((ZMod.val_eq_zero c).1 h)
  have h2 : c.val ≠ t := fun h => hct (by rw [← ZMod.natCast_zmod_val c, h])
  unfold cTwoW
  rw [if_neg h1, if_neg h2]

omit [NeZero L] in
theorem measurable_cTwoW {N : ℕ} {F G : SConfig L → ℝ} (hF : Measurable F) (hG : Measurable G)
    (t : ℕ) (s : ZMod N) : Measurable (cTwoW F G t s) := by
  unfold cTwoW
  split_ifs
  · exact hF
  · exact hG
  · exact measurable_const

omit [NeZero L] in
theorem abs_cTwoW_le {N : ℕ} {F G : SConfig L → ℝ} {CF CG : ℝ} (hCF : ∀ V, |F V| ≤ CF)
    (hCG : ∀ V, |G V| ≤ CG) (t : ℕ) (s : ZMod N) (V : SConfig L) :
    |cTwoW F G t s V| ≤ CF + CG + 1 := by
  have h0F : 0 ≤ CF := (abs_nonneg _).trans (hCF V)
  have h0G : 0 ≤ CG := (abs_nonneg _).trans (hCG V)
  unfold cTwoW
  split_ifs
  · linarith [hCF V]
  · linarith [hCG V]
  · show |(1 : ℝ)| ≤ CF + CG + 1
    rw [abs_one]
    linarith

omit [NeZero L] in
theorem prod_cTwoW {N : ℕ} [NeZero N] (F G : SConfig L → ℝ) {t : ℕ} (ht0 : t ≠ 0) (htN : t < N)
    (U : GaugeConfig (CSite L N)) :
    ∏ s : ZMod N, cTwoW F G t s (cSliceV U s) =
      F (cSliceV U 0) * G (cSliceV U (t : ZMod N)) := by
  have hne : (0 : ZMod N) ≠ (t : ZMod N) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, val_natCast_lt htN] at hv
    exact ht0 hv.symm
  rw [Finset.prod_eq_mul (s := Finset.univ)
    (f := fun s : ZMod N => cTwoW F G t s (cSliceV U s)) (0 : ZMod N) (t : ZMod N) hne
    (fun c _ hc => by
      show cTwoW F G t c (cSliceV U c) = 1
      rw [cTwoW_other F G hc.1 hc.2])
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
    cTwoW_zero, cTwoW_t F G ht0 htN]

omit [NeZero L] in
theorem tail_cTwoW {n : ℕ} (F G : SConfig L → ℝ) (p : ℕ) :
    Fin.tail (cTwoW (N := n + 1) F G (p + 1)) = single1 G n p := by
  funext i
  have hv : ZMod.val (n := n + 1) (Fin.succ i) = (i : ℕ) + 1 := rfl
  show cTwoW (N := n + 1) F G (p + 1) (Fin.succ i) = single1 G n p i
  unfold cTwoW single1
  rw [hv, if_neg (show ¬ ((i : ℕ) + 1 = 0) by omega)]
  by_cases h : (i : ℕ) = p
  · rw [if_pos (show (i : ℕ) + 1 = p + 1 by omega), if_pos h]
  · rw [if_neg (show ¬ ((i : ℕ) + 1 = p + 1) by omega), if_neg h]

/-- **The two-point function on `(ℤ/L)^3 × (ℤ/(p+q+2))`**:
`E[F(V₀) G(V_{p+1})] = Z⁻¹ ∫ F(a) ∫ K^{(p)}(a, c) G(c) K^{(q)}(c, a) dc da`. -/
theorem cyl_two_point (p q : ℕ) {β : ℝ} (hβ : 0 ≤ β) {F G : SConfig L → ℝ}
    (hF : Measurable F) (hG : Measurable G) {CF CG : ℝ} (hCF : ∀ V, |F V| ≤ CF)
    (hCG : ∀ V, |G V| ≤ CG) :
    ∫ U, F (cSliceV U 0) * G (cSliceV U ((p + 1 : ℕ) : ZMod (p + q + 1 + 1)))
        ∂(ymMeasure (Site := CSite L (p + q + 1 + 1)) β) =
      (partition (Site := CSite L (p + q + 1 + 1)) β)⁻¹ *
        ∫ a, F a * ∫ c, kpow β p (a, c) * G c * kpow β q (c, a) ∂(sHaar (L := L))
          ∂(sHaar (L := L)) := by
  have ht0 : p + 1 ≠ 0 := Nat.succ_ne_zero p
  have htN : p + 1 < p + q + 1 + 1 := by omega
  have h := cyl_ym_integral_prod_slices_trace (L := L) (n := p + q + 1) hβ
    (cTwoW F G (p + 1)) (measurable_cTwoW hF hG _) (abs_cTwoW_le hCF hCG _)
  rw [show (∫ U, ∏ s : ZMod (p + q + 1 + 1), cTwoW F G (p + 1) s (cSliceV U s)
      ∂(ymMeasure (Site := CSite L (p + q + 1 + 1)) β)) =
      ∫ U, F (cSliceV U 0) * G (cSliceV U ((p + 1 : ℕ) : ZMod (p + q + 1 + 1)))
        ∂(ymMeasure (Site := CSite L (p + q + 1 + 1)) β) from
      integral_congr_ae (Filter.Eventually.of_forall fun U => prod_cTwoW F G ht0 htN U)] at h
  rw [h, cTwoW_zero, tail_cTwoW]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  show F a * wk β (p + q + 1) (single1 G (p + q + 1) p) a a = _
  rw [wk_single hβ hG hCG (p + q + 1) p (by omega) a a, show p + q + 1 - 1 - p = q by omega]

end YangMillsMassGap.G5C4
