import SylTime

/-! # SYL-ONEBOX in Lean, part 3: Lemma "time" for a summable spectrum

`Z n = Σᵢ μᵢⁿ` (`n ≥ 2`) with `0 ≤ μᵢ ≤ μ_{j0}`, `μ_{j0} > 0`. The purity at integer time `n` is
`Z(2n)/Z(n)²`. Lemma "time" passes from finite truncations to the limit.

Credit: SYLforge (`papers/one-box.tex`, commit 6235f22), Lemma "time". -/

open Real Finset Set Filter Topology

noncomputable section

namespace Syl

theorem continuous_rho : Continuous rho := by
  unfold rho
  refine (continuous_const.sub ?_).div (continuous_const.add ?_) ?_
  · exact Real.continuous_sqrt.comp ((continuous_const.mul continuous_id).sub continuous_const)
  · exact Real.continuous_sqrt.comp ((continuous_const.mul continuous_id).sub continuous_const)
  · intro x
    have := Real.sqrt_nonneg (2 * x - 1)
    positivity

variable {ι : Type*} [DecidableEq ι]

/-- For a finite positive spectrum, `Pt` at a natural time is `Σ q^{2n} / (Σ qⁿ)²`. -/
theorem Pt_nat {s : Finset ι} {q : ι → ℝ} (hq : ∀ i ∈ s, 0 < q i) (n : ℕ) :
    Pt s q n = (∑ i ∈ s, q i ^ (2 * n)) / (∑ i ∈ s, q i ^ n) ^ 2 := by
  unfold Pt pt S1
  simp only [Real.rpow_natCast]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow, pow_mul']

/-- **Lemma "time"** for a summable spectrum, at integer times `n0 ≤ n1`. -/
theorem time_inf (μ : ι → ℝ) (j0 : ι) (hμ0 : ∀ i, 0 ≤ μ i) (htop : ∀ i, μ i ≤ μ j0)
    (hpos : 0 < μ j0) (Z : ℕ → ℝ) (hZ : ∀ n, 2 ≤ n → HasSum (fun i => μ i ^ n) (Z n))
    {n0 n1 : ℕ} (h2 : 2 ≤ n0) (h01 : n0 ≤ n1) (hP : 1 / 2 < Z (2 * n0) / Z n0 ^ 2) :
    rho (Z (2 * n1) / Z n1 ^ 2) ≤ rho (Z (2 * n0) / Z n0 ^ 2) ^ ((n1 : ℝ) / n0) := by
  -- truncations: positive part of `insert j0 F`
  let sF : Finset ι → Finset ι := fun F => (insert j0 F).filter (fun i => 0 < μ i)
  have hj0F : ∀ F, j0 ∈ sF F := fun F =>
    Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hpos⟩
  have hqF : ∀ F, ∀ i ∈ sF F, 0 < μ i := fun F i hi => (Finset.mem_filter.1 hi).2
  have hsumF : ∀ F (n : ℕ), 1 ≤ n →
      ∑ i ∈ sF F, μ i ^ n = ∑ i ∈ insert j0 F, μ i ^ n := by
    intro F n hn
    refine Finset.sum_filter_of_ne fun i _ hne => ?_
    rcases (hμ0 i).lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← h]; exact zero_pow (by omega)) hne
  have hins : Tendsto (fun F : Finset ι => insert j0 F) atTop atTop :=
    tendsto_atTop_atTop.2 fun F => ⟨F, fun G hG => hG.trans (Finset.subset_insert _ _)⟩
  have hlim : ∀ n, 2 ≤ n → Tendsto (fun F => ∑ i ∈ sF F, μ i ^ n) atTop (𝓝 (Z n)) := by
    intro n hn
    have h := (hZ n hn).comp hins
    refine h.congr fun F => ?_
    simp only [Function.comp]
    exact (hsumF F n (by omega)).symm
  have hZpos : ∀ n, 2 ≤ n → 0 < Z n := by
    intro n hn
    have h0 : ∀ i ∉ ({j0} : Finset ι), 0 ≤ μ i ^ n := fun i _ => pow_nonneg (hμ0 i) n
    have := sum_le_hasSum ({j0} : Finset ι) h0 (hZ n hn)
    simp only [Finset.sum_singleton] at this
    exact lt_of_lt_of_le (pow_pos hpos n) this
  have hPlim : ∀ n : ℕ, 2 ≤ n → Tendsto (fun F => Pt (sF F) μ (n : ℝ)) atTop
      (𝓝 (Z (2 * n) / Z n ^ 2)) := by
    intro n hn
    have h := (hlim (2 * n) (by omega)).div ((hlim n hn).pow 2) (pow_pos (hZpos n hn) 2).ne'
    refine h.congr fun F => ?_
    exact (Pt_nat (hqF F) n).symm
  have hn1 : 2 ≤ n1 := h2.trans h01
  have hn0pos : (0 : ℝ) < n0 := by exact_mod_cast (show 0 < n0 by omega)
  have hu : 1 ≤ (n1 : ℝ) / n0 := by
    rw [le_div_iff₀ hn0pos, one_mul]
    exact_mod_cast h01
  have hev : ∀ᶠ F in atTop, 1 / 2 < Pt (sF F) μ n0 :=
    (hPlim n0 h2).eventually (lt_mem_nhds hP)
  have hfin : ∀ᶠ F in atTop,
      rho (Pt (sF F) μ n1) ≤ rho (Pt (sF F) μ n0) ^ ((n1 : ℝ) / n0) := by
    filter_upwards [hev] with F hF
    have htopF : ∀ i ∈ sF F, μ i ≤ μ j0 := fun i _ => htop i
    have h := time_finite (hqF F) (hj0F F) htopF hn0pos hu hF
    have e : (n1 : ℝ) / n0 * n0 = n1 := by field_simp
    rw [e] at h
    exact h
  refine le_of_tendsto_of_tendsto ?_ ?_ hfin
  · exact (continuous_rho.tendsto _).comp (hPlim n1 hn1)
  · have hc : ContinuousAt (fun x => rho x ^ ((n1 : ℝ) / n0)) (Z (2 * n0) / Z n0 ^ 2) :=
      (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))).comp
        continuous_rho.continuousAt
    exact hc.tendsto.comp (hPlim n0 h2)
