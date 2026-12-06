import YangMillsMassGap.E8_Machine

/-! M1.3: ordered summable spectra, with the closed E8 threshold. -/
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped Topology
namespace YangMillsMassGap.M1

theorem purity_append {S Q x : ℝ}
    (hS : 0 < S) (hx : 0 ≤ x) (hqx : x * S ≤ Q) :
    (Q + x^2) / (S + x)^2 ≤ Q / S^2 := by
  have hQ : 0 ≤ Q := le_trans (mul_nonneg hx hS.le) hqx
  have hSX : 0 < S + x := add_pos_of_pos_of_nonneg hS hx
  have hA : 0 ≤ x * S * (2 * Q - x * S) :=
    mul_nonneg (mul_nonneg hx hS.le) (by linarith)
  have hB : 0 ≤ Q * x^2 := mul_nonneg hQ (sq_nonneg x)
  apply (div_le_div_iff₀ (pow_pos hSX 2) (pow_pos hS 2)).2
  nlinarith only [hA, hB]

def partialWeight (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n+1), x j
def defect (S Q : ℝ) : ℝ := 2 * Real.log S - Real.log Q

theorem defect_eq_neg_log {S Q : ℝ} (hS : 0 < S) (hQ : 0 < Q) :
    defect S Q = -Real.log (Q / S^2) := by
  unfold defect
  rw [Real.log_div hQ.ne' (pow_ne_zero 2 hS.ne'), Real.log_pow]
  ring

theorem prefix_succ (x : ℕ → ℝ) (n : ℕ) :
    partialWeight x (n+1) = partialWeight x n + x (n+1) := by
  unfold partialWeight
  rw [sum_range_succ]

theorem head_le_prefix {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (n : ℕ) :
    x 0 ≤ partialWeight x n := by
  unfold partialWeight
  exact single_le_sum (f := x) (fun j _ => hx j) (by simp)

theorem prefix_pos {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h0 : 0 < x 0) (n : ℕ) : 0 < partialWeight x n :=
  lt_of_lt_of_le h0 (head_le_prefix hx n)

theorem prefix_tendsto {x : ℕ → ℝ} (hs : Summable x) :
    Tendsto (partialWeight x) atTop (𝓝 (∑' j, x j)) := by
  change Tendsto (fun n : ℕ => ∑ j ∈ range (n+1), x j) atTop (𝓝 (∑' j, x j))
  exact hs.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)

theorem tsum_pos_of_head {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h0 : 0 < x 0) (hs : Summable x) : 0 < ∑' j, x j := by
  exact lt_of_lt_of_le h0 (ge_of_tendsto (prefix_tendsto hs)
    (Eventually.of_forall (head_le_prefix hx)))

theorem summable_pow_succ {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hmax : ∀ j, x j ≤ x 0) (hs : Summable x) (k : ℕ) :
    Summable (fun j => x j ^ (k+1)) := by
  apply Summable.of_nonneg_of_le (f := fun j => x 0 ^ k * x j)
  · exact fun j => pow_nonneg (hx j) _
  · intro j
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hx j) (hmax j) k) (hx j)
  · exact hs.mul_left (x 0 ^ k)

theorem prefix_defect_mono {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h0 : 0 < x 0) (hord : Antitone x) :
    Monotone (fun n => defect (partialWeight x n) (partialWeight (fun j => x j^2) n)) := by
  apply monotone_nat_of_le_succ
  intro n
  have hs := prefix_pos hx h0 n
  have hq := prefix_pos (x := fun j => x j^2)
    (fun j => sq_nonneg (x j)) (pow_pos h0 2) n
  have hs' := prefix_pos hx h0 (n+1)
  have hq' := prefix_pos (x := fun j => x j^2)
    (fun j => sq_nonneg (x j)) (pow_pos h0 2) (n+1)
  have hqx : x (n+1) * partialWeight x n ≤ partialWeight (fun j => x j^2) n := by
    unfold partialWeight
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hj' : j ≤ n+1 := (mem_range.mp hj).le
    have hh := mul_le_mul_of_nonneg_right (hord hj') (hx j)
    simpa [pow_two] using hh
  have hp := purity_append hs (hx (n+1)) hqx
  have hp' : partialWeight (fun j => x j^2) (n+1) / (partialWeight x (n+1))^2 ≤
      partialWeight (fun j => x j^2) n / (partialWeight x n)^2 := by
    simpa only [prefix_succ] using hp
  change defect (partialWeight x n) (partialWeight (fun j => x j^2) n) ≤
    defect (partialWeight x (n+1)) (partialWeight (fun j => x j^2) (n+1))
  rw [defect_eq_neg_log hs hq, defect_eq_neg_log hs' hq']
  have hl := Real.log_le_log (div_pos hq' (pow_pos hs' 2)) hp'
  linarith

theorem defect_tendsto {s q : ℕ → ℝ} {S Q : ℝ}
    (hs : Tendsto s atTop (𝓝 S)) (hq : Tendsto q atTop (𝓝 Q))
    (hS : 0 < S) (hQ : 0 < Q) :
    Tendsto (fun n => defect (s n) (q n)) atTop (𝓝 (defect S Q)) := by
  unfold defect
  exact (tendsto_const_nhds.mul (hs.log hS.ne')).sub (hq.log hQ.ne')

theorem prefix_sub {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h0 : 0 < x 0) (hord : Antitone x) (n : ℕ) :
    0 ≤ defect (partialWeight x n) (partialWeight (fun j => x j^2) n) := by
  classical
  let j0 : Fin (n+1) := ⟨0, Nat.zero_lt_succ n⟩
  have hh := E8.one_dim_sub (fun j : Fin (n+1) => x j)
    (fun j => hx j) j0 (fun j => hord (Nat.zero_le (j : ℕ))) h0
  have e1 : (∑ j : Fin (n+1), x j) = partialWeight x n :=
    Fin.sum_univ_eq_sum_range x (n+1)
  have e2 : (∑ j : Fin (n+1), x j^2) = partialWeight (fun j => x j^2) n :=
    Fin.sum_univ_eq_sum_range (fun j => x j^2) (n+1)
  rw [e1, e2] at hh
  unfold defect
  linarith

theorem prefix_doubling {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h0 : 0 < x 0) (hord : Antitone x) (n : ℕ)
    (hd : defect (partialWeight x n) (partialWeight (fun j => x j^2) n) ≤ 0.07) :
    defect (partialWeight (fun j => x j^2) n) (partialWeight (fun j => x j^4) n) ≤
      0.581 * defect (partialWeight x n) (partialWeight (fun j => x j^2) n)^2 := by
  classical
  let j0 : Fin (n+1) := ⟨0, Nat.zero_lt_succ n⟩
  have e1 : (∑ j : Fin (n+1), x j) = partialWeight x n :=
    Fin.sum_univ_eq_sum_range x (n+1)
  have e2 : (∑ j : Fin (n+1), x j^2) = partialWeight (fun j => x j^2) n :=
    Fin.sum_univ_eq_sum_range (fun j => x j^2) (n+1)
  have e4 : (∑ j : Fin (n+1), x j^4) = partialWeight (fun j => x j^4) n :=
    Fin.sum_univ_eq_sum_range (fun j => x j^4) (n+1)
  have hd' : 2 * Real.log (∑ j : Fin (n+1), x j) -
      Real.log (∑ j : Fin (n+1), x j^2) ≤ 0.07 := by
    rw [e1, e2]
    exact hd
  have hh := E8.one_dim_doubling (fun j : Fin (n+1) => x j)
    (fun j => hx j) j0 (fun j => hord (Nat.zero_le (j : ℕ))) h0 hd'
  rw [e1, e2, e4] at hh
  exact hh

theorem one_dim_infinite {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h0 : 0 < x 0) (hord : Antitone x) (hs : Summable x) :
    let S := ∑' j, x j
    let Q := ∑' j, x j^2
    let R := ∑' j, x j^4
    0 ≤ defect S Q ∧ (defect S Q ≤ 0.07 →
      defect Q R ≤ 0.581 * defect S Q ^ 2) := by
  dsimp only
  have hmax : ∀ j, x j ≤ x 0 := fun j => hord (Nat.zero_le j)
  have hs2 : Summable (fun j => x j^2) := summable_pow_succ hx hmax hs 1
  have hs4 : Summable (fun j => x j^4) := summable_pow_succ hx hmax hs 3
  have hS := tsum_pos_of_head hx h0 hs
  have hQ := tsum_pos_of_head (fun j => sq_nonneg (x j)) (pow_pos h0 2) hs2
  have hR := tsum_pos_of_head (fun j => pow_nonneg (hx j) 4) (pow_pos h0 4) hs4
  have hlim := defect_tendsto (prefix_tendsto hs) (prefix_tendsto hs2) hS hQ
  have hlim2 := defect_tendsto (prefix_tendsto hs2) (prefix_tendsto hs4) hQ hR
  refine ⟨ge_of_tendsto hlim (Eventually.of_forall (prefix_sub hx h0 hord)), ?_⟩
  intro hd
  have hmono := prefix_defect_mono hx h0 hord
  have hbound : ∀ n, defect (partialWeight x n) (partialWeight (fun j => x j^2) n) ≤
      defect (∑' j, x j) (∑' j, x j^2) := by
    intro n
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hmono hm
  have hfinite : ∀ n, defect (partialWeight (fun j => x j^2) n)
      (partialWeight (fun j => x j^4) n) ≤
        0.581 * defect (partialWeight x n) (partialWeight (fun j => x j^2) n)^2 :=
    fun n => prefix_doubling hx h0 hord n (le_trans (hbound n) hd)
  exact le_of_tendsto_of_tendsto hlim2
    (tendsto_const_nhds.mul (hlim.pow 2)) (Eventually.of_forall hfinite)

def Zinf (lam : ℕ → ℝ) (t : ℕ) : ℝ := ∑' j, lam j ^ t

theorem spectral_infinite {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (h0 : 0 < lam 0) (hord : Antitone lam) (t : ℕ) (_ht : 0 < t)
    (hs : Summable (fun j => lam j ^ t)) :
    0 ≤ defect (Zinf lam t) (Zinf lam (2*t)) ∧
    (defect (Zinf lam t) (Zinf lam (2*t)) ≤ 0.07 →
      defect (Zinf lam (2*t)) (Zinf lam (2*(2*t))) ≤
        0.581 * defect (Zinf lam t) (Zinf lam (2*t))^2) := by
  have hh := one_dim_infinite (x := fun j => lam j ^ t)
    (fun j => pow_nonneg (hlam j) t) (pow_pos h0 t)
    (fun i j hij => pow_le_pow_left₀ (hlam j) (hord hij) t) hs
  have e2 : Zinf lam (2*t) = ∑' j, (lam j ^ t)^2 := by
    unfold Zinf
    simp only [show 2*t = t*2 by omega, pow_mul]
  have e4 : Zinf lam (2*(2*t)) = ∑' j, (lam j ^ t)^4 := by
    unfold Zinf
    simp only [show 2*(2*t) = t*4 by omega, pow_mul]
  rw [e2, e4]
  exact hh

end YangMillsMassGap.M1

#print axioms YangMillsMassGap.M1.spectral_infinite
