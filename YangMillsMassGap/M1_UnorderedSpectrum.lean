import YangMillsMassGap.M1_SpectralBridge

/-! M1.5-C2c2: the E8 inequality for an unordered summable family.
Work with the total sums and a maximal term; finite subsets are used
only to establish moment inequalities, never to impose a defect threshold.
This includes the closed endpoint d = 0.07. -/
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped Topology
namespace YangMillsMassGap.M1

theorem aggregate_doubling {S Q R m : ℝ}
    (hm : 0 < m) (hmS : m ≤ S) (hmQ : m^2 ≤ Q) (hmR : m^4 ≤ R)
    (hQS : Q ≤ m*S) (htail : Q-m^2 ≤ (S-m)^2) :
    0 ≤ defect S Q ∧ (defect S Q ≤ 0.07 →
      defect Q R ≤ 0.581 * defect S Q ^ 2) := by
  have hS : 0 < S := lt_of_lt_of_le hm hmS
  have hQ : 0 < Q := lt_of_lt_of_le (pow_pos hm 2) hmQ
  have hR : 0 < R := lt_of_lt_of_le (pow_pos hm 4) hmR
  let q := (S-m)/S
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hmS) hS.le
  have hqm : 1-q = m/S := by
    dsimp [q]
    field_simp
    ring
  have hu : Q/S^2 ≤ m/S := by
    rw [div_le_div_iff₀ (pow_pos hS 2) hS]
    nlinarith [mul_le_mul_of_nonneg_right hQS hS.le]
  have hlog : 1-Q/S^2 ≤ defect S Q := by
    have h := Real.log_le_sub_one_of_pos (div_pos hQ (pow_pos hS 2))
    rw [Real.log_div hQ.ne' (pow_pos hS 2).ne', Real.log_pow] at h
    push_cast at h
    unfold defect
    linarith
  have hqd : q ≤ defect S Q := by linarith
  refine ⟨le_trans hq hqd, fun hd => ?_⟩
  have hb : 2*q*(1-q) ≤ 1-Q/S^2 := by
    rw [hqm]
    have e : 2*q*(m/S) = (2*(S-m)*m)/S^2 := by
      dsimp [q]
      ring
    rw [e, le_sub_iff_add_le, ← add_div, div_le_one (pow_pos hS 2)]
    nlinarith
  have h2q : 2*q*(1-q) ≤ defect S Q := le_trans hb hlog
  have hlogR : 4 * Real.log m ≤ Real.log R := by
    have h := Real.log_le_log (pow_pos hm 4) hmR
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hlogQ : Real.log Q - 2*Real.log m ≤ (Q-m^2)/m^2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hQ (pow_pos hm 2))
    rw [Real.log_div hQ.ne' (pow_pos hm 2).ne', Real.log_pow] at h
    push_cast at h
    rw [sub_div, div_self (pow_pos hm 2).ne']
    linarith
  have hd2a : defect Q R ≤ 2*((Q-m^2)/m^2) := by
    unfold defect
    linarith
  have hdm : defect Q R * m^2 ≤ 2*(S-m)^2 := by
    calc defect Q R * m^2 ≤ (2*((Q-m^2)/m^2))*m^2 :=
          mul_le_mul_of_nonneg_right hd2a (sq_nonneg m)
      _ = 2*(Q-m^2) := by field_simp
      _ ≤ 2*(S-m)^2 := by linarith
  have hd2 : defect Q R * (1-q)^2 ≤ 2*q^2 := by
    rw [hqm]
    calc defect Q R * (m/S)^2 = (defect Q R*m^2)/S^2 := by ring
      _ ≤ (2*(S-m)^2)/S^2 := div_le_div_of_nonneg_right hdm (sq_nonneg S)
      _ = 2*q^2 := by dsimp [q]; ring
  exact E8.core_real hq hqd hd h2q hd2

theorem finite_tail_sq {ι : Type*} [DecidableEq ι] (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (j : ι) (hj : j ∈ s) :
    (∑ i ∈ s, x i^2)-x j^2 ≤ ((∑ i ∈ s, x i)-x j)^2 := by
  have h1 := Finset.add_sum_erase s x hj
  have h2 := Finset.add_sum_erase s (fun i => x i^2) hj
  have hsq : (∑ i ∈ s.erase j, x i^2) ≤ (∑ i ∈ s.erase j, x i)^2 := by
    rw [pow_two]
    calc (∑ i ∈ s.erase j, x i^2) ≤
        ∑ i ∈ s.erase j, x i * (∑ k ∈ s.erase j, x k) :=
          Finset.sum_le_sum fun i hi => by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun k _ => hx k) hi) (hx i)
      _ = _ := by rw [Finset.sum_mul]
  have e1 : (∑ i ∈ s, x i)-x j = ∑ i ∈ s.erase j, x i := by linarith
  have e2 : (∑ i ∈ s, x i^2)-x j^2 = ∑ i ∈ s.erase j, x i^2 := by linarith
  rwa [e1,e2]

theorem unordered_infinite {ι : Type*} (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (j : ι) (hj : 0 < x j) (hmax : ∀ i, x i ≤ x j)
    (h1 : Summable x) (h2 : Summable (fun i => x i^2))
    (h4 : Summable (fun i => x i^4)) :
    let S := ∑' i, x i
    let Q := ∑' i, x i^2
    let R := ∑' i, x i^4
    0 ≤ defect S Q ∧ (defect S Q ≤ 0.07 → defect Q R ≤ 0.581 * defect S Q^2) := by
  classical
  dsimp only
  have l1 : Tendsto (fun s : Finset ι => ∑ i ∈ s, x i) atTop (𝓝 (∑' i, x i)) := h1.hasSum
  have l2 : Tendsto (fun s : Finset ι => ∑ i ∈ s, x i^2) atTop (𝓝 (∑' i, x i^2)) := h2.hasSum
  have l4 : Tendsto (fun s : Finset ι => ∑ i ∈ s, x i^4) atTop (𝓝 (∑' i, x i^4)) := h4.hasSum
  have ev : ∀ᶠ s : Finset ι in atTop, j ∈ s := by
    filter_upwards [eventually_ge_atTop ({j} : Finset ι)] with s hs
    exact hs (by simp)
  have hm1 : x j ≤ ∑' i, x i := by
    apply ge_of_tendsto l1
    filter_upwards [ev] with s hs
    exact Finset.single_le_sum (fun i _ => hx i) hs
  have hm2 : x j^2 ≤ ∑' i, x i^2 := by
    apply ge_of_tendsto l2
    filter_upwards [ev] with s hs
    exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) hs
  have hm4 : x j^4 ≤ ∑' i, x i^4 := by
    apply ge_of_tendsto l4
    filter_upwards [ev] with s hs
    exact Finset.single_le_sum (fun i _ => pow_nonneg (hx i) 4) hs
  have hQS : (∑' i, x i^2) ≤ x j * ∑' i, x i := by
    apply le_of_tendsto_of_tendsto l2 (tendsto_const_nhds.mul l1)
    apply Eventually.of_forall
    intro s
    show ∑ i ∈ s, x i^2 ≤ x j * ∑ i ∈ s, x i
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [hx i, hmax i]
  have htail : (∑' i, x i^2)-x j^2 ≤ ((∑' i, x i)-x j)^2 := by
    apply le_of_tendsto_of_tendsto (l2.sub tendsto_const_nhds)
      ((l1.sub tendsto_const_nhds).pow 2)
    filter_upwards [ev] with s hs
    exact finite_tail_sq x hx s j hs
  exact aggregate_doubling hj hm1 hm2 hm4 hQS htail

end YangMillsMassGap.M1
#print axioms YangMillsMassGap.M1.unordered_infinite
