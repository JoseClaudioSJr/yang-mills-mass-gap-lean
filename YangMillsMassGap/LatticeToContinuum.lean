import YangMillsMassGap.Decay

/-!
# A uniform lattice gap survives the continuum limit

Lattice spacings `a n → 0`; at spacing `a n` the transfer matrix has one-step
rate `r n` (`‖T_n‖ ≤ r n` on `Ω^⊥`, e.g. from `OSData.gap_of_clustering` or
`Transfer.norm_pow_le_of_clustering`). Suppose

* **uniform physical gap**: `0 ≤ r n ≤ e^{-Δ a n}` for one `Δ > 0`;
* **lattice decay**: the lattice correlation `S n φ t` (Euclidean time `t`,
  i.e. `⌊t / a n⌋` transfer steps) obeys `S n φ t ≤ C_φ (r n)^⌊t / a n⌋` with
  `C_φ` independent of `n`;
* **convergence**: `S n φ t → heat T φ t = ⟨φ, e^{-tH} φ⟩` for `t > 0`.

Then `heat T φ t ≤ C'_φ e^{-Δ t}` for all `t ≥ 0`, and `energyGap_of_decay`
gives `EnergyGap T Δ` for the continuum theory.

The first two hypotheses are exactly the physical input still missing for
4D Yang–Mills: a gap uniform in physical units along the sequence of
lattices. The third is the identification of the limit (OS reconstruction
and convergence of Schwinger functions for the chosen vectors). No
convergence of operators is needed.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap

open YangMills MeasureTheory Filter Topology

/-- Discretization: `r ≤ e^{-Δ a}` gives `r^⌊t/a⌋ ≤ e^{Δ a} e^{-Δ t}`. -/
theorem pow_floor_le_exp {Δ a t r : ℝ} (hΔ : 0 ≤ Δ) (ha : 0 < a) (ht : 0 ≤ t)
    (hr0 : 0 ≤ r) (hr : r ≤ Real.exp (-(Δ * a))) :
    r ^ ⌊t / a⌋₊ ≤ Real.exp (Δ * a) * Real.exp (-(Δ * t)) := by
  have h1 : r ^ ⌊t / a⌋₊ ≤ Real.exp (-(Δ * a)) ^ ⌊t / a⌋₊ := pow_le_pow_left₀ hr0 hr _
  rw [← Real.exp_nat_mul] at h1
  refine h1.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hfl := Nat.lt_floor_add_one (t / a)
  have h2 : t ≤ a * ((⌊t / a⌋₊ : ℝ) + 1) := by
    have := (div_lt_iff₀ ha).1 hfl
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hΔ]

variable {H : HilbertSpace} {Labels : FieldLabels} {T : WightmanTheory H Labels}

/-- **Uniform lattice decay ⇒ continuum energy gap.** -/
theorem energyGap_of_lattice_decay (hT : T.Axioms) {Δ : ℝ} (hΔ : 0 < Δ)
    (S : Set H.carrier)
    (hdense : ∀ φ : H.carrier, inner ℂ T.fields.vacuum.1 φ = 0 →
      φ ∈ closure (Submodule.span ℂ S : Set H.carrier))
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0))
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr : ∀ n, r n ≤ Real.exp (-(Δ * a n)))
    (Slat : ℕ → H.carrier → ℝ → ℝ)
    (hlat : ∀ φ ∈ S, ∃ C : ℝ, ∀ n t, 0 < t → Slat n φ t ≤ C * r n ^ ⌊t / a n⌋₊)
    (hconv : ∀ φ ∈ S, ∀ t, 0 < t →
      Tendsto (fun n => Slat n φ t) atTop (𝓝 (heat T φ t))) :
    EnergyGap T Δ := by
  apply energyGap_of_decay hT hΔ S hdense
  intro φ hφ
  obtain ⟨C, hC⟩ := hlat φ hφ
  refine ⟨max (max C 0) (heat T φ 0), fun t ht => ?_⟩
  rcases ht.lt_or_eq with htpos | ht0
  · have hbound : ∀ n, Slat n φ t ≤
        max C 0 * (Real.exp (Δ * a n) * Real.exp (-(Δ * t))) := fun n =>
      (hC n t htpos).trans
        ((mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (hr0 n) _)).trans
          (mul_le_mul_of_nonneg_left
            (pow_floor_le_exp hΔ.le (ha n) htpos.le (hr0 n) (hr n)) (le_max_right C 0)))
    have hexp : Tendsto (fun n => Real.exp (Δ * a n)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n => Δ * a n) atTop (𝓝 0) := by
        simpa using ha0.const_mul Δ
      have h2 := (Real.continuous_exp.tendsto 0).comp h1
      simpa [Function.comp_def] using h2
    have hlim : Tendsto (fun n => max C 0 * (Real.exp (Δ * a n) * Real.exp (-(Δ * t))))
        atTop (𝓝 (max C 0 * (1 * Real.exp (-(Δ * t))))) :=
      (hexp.mul_const _).const_mul _
    have hL := le_of_tendsto_of_tendsto' (hconv φ hφ t htpos) hlim hbound
    rw [one_mul] at hL
    exact hL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · subst ht0
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact le_max_right _ _

end YangMillsMassGap
