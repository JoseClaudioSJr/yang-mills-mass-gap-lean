import HB114Hhat
import HB097Limit

/-! # HB-114 (items 7–10), auxiliary lemmas

Split from `HB114Final.lean` without changes, so that `HB114Faithful` does not depend on it.

* `exists_eps_R`, `exists_radius`: the physical window `[ε, R]` of `G` and the stencil radius `k`
  (compactness of `tsupport G ⊆ Good m`, finiteness of the stencils);
* `hBump`: an explicit normalized profile `h` (no hypothesis). -/

set_option autoImplicit false

noncomputable section

namespace HB114

open MeasureTheory Filter Topology YangMills YangMills.Wilson YangMills.Hierarchy MassGapBridge
  MassGapBridge.Public YangMillsMassGap.PublicBridge MassGapBridge.Slab MassGapBridge.Replica
  MassGapBridge.TransferKernel HB097 HB092 YangMillsMassGap MassGapBridge.Tube MassGapBridge.Euclid
  ScratchR4 ScratchR4E R4C R4H R4P R4V R4F R4G R4D R4Final R4Min R4Min.HB088 HB08 Set

section Aux

theorem exists_eps_R {m : ℕ} (G : (Fin (m + 1) → ℝ) → ℂ) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) :
    ∃ ε R : ℝ, 0 < ε ∧ ε ≤ R ∧ ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R := by
  rcases (tsupport G).eq_empty_or_nonempty with h | hne
  · exact ⟨1, 1, one_pos, le_rfl, fun σ hσ => by rw [h] at hσ; exact absurd hσ (Set.notMem_empty _)⟩
  obtain ⟨σ₀, hσ₀, hmin⟩ := hGc.isCompact.exists_isMinOn hne
    (continuous_apply (0 : Fin (m + 1))).continuousOn
  obtain ⟨R', hR'⟩ := hGc.isCompact.isBounded.exists_norm_le
  have hε : 0 < σ₀ 0 := (hGg hσ₀).2
  refine ⟨σ₀ 0, max R' (σ₀ 0), hε, le_max_right _ _, fun σ hσ j => ⟨?_, ?_⟩⟩
  · exact (hmin hσ).trans ((hGg hσ).1.monotone (Fin.zero_le j))
  · refine le_trans ?_ (le_max_left _ _)
    exact (le_abs_self _).trans ((norm_le_pi_norm σ j).trans (hR' σ hσ))

theorem exists_radius {Tok : Type*} (st : Tok → Finset (Axis → ℤ)) {n : ℕ} (lab : Fin n → Tok) :
    ∃ k : ℕ, ∀ i, ∀ z ∈ st (lab i), |z timeAxis| ≤ (k : ℤ) := by
  refine ⟨Finset.univ.sup fun i => (st (lab i)).sup fun z => (z timeAxis).natAbs,
    fun i z hz => ?_⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun z => (z timeAxis).natAbs) hz).trans
    (Finset.le_sup (f := fun i => (st (lab i)).sup fun z => (z timeAxis).natAbs) (Finset.mem_univ i))

/-- The bump of the profile (center `2`, radii `1/2`, `1`). -/
def bump0 : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- **An explicit profile `h`**: smooth, compactly supported in `[1, 3] ⊆ (0, ∞)`, `∫ h = 1`. -/
def hBump : ℝ → ℂ := fun x => ((bump0.normed volume x : ℝ) : ℂ)

theorem contDiff_hBump : ContDiff ℝ (⊤ : ℕ∞) hBump :=
  Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff_normed _)

theorem hasCompactSupport_hBump : HasCompactSupport hBump :=
  (ContDiffBump.hasCompactSupport_normed _).comp_left Complex.ofReal_zero

theorem tsupport_hBump : tsupport hBump ⊆ Ioi 0 := by
  refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
  rw [ContDiffBump.tsupport_normed_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq] at hx
  have : |x - 2| ≤ 1 := hx
  rw [abs_le] at this
  show (0 : ℝ) < x
  linarith [this.1]

theorem integral_hBump : ∫ c, hBump c = 1 := by
  unfold hBump
  rw [integral_complex_ofReal, ContDiffBump.integral_normed, Complex.ofReal_one]

/-- **The arithmetic of the geometry** (isolated: only real/natural numbers in context). -/
theorem geom_arith {R ε ℓ : ℝ} {P Dn A kst c t : ℕ} (hR : 0 < R) (hℓ : 0 < ℓ)
    (hc2 : 2 * R + 2 ≤ (c : ℝ)) (hBk : (2 * ℓ + 2 * R + 2 * t + 2 * c + 6 : ℝ) ≤ P)
    (hDn0 : (0 : ℝ) < Dn) (hA1 : R * (Dn : ℝ) ≤ A) (hA2 : (A : ℝ) < R * Dn + 1)
    (hk1 : (kst : ℝ) + 1 ≤ ε * Dn) (hk2 : (2 * kst + 8 : ℝ) ≤ Dn) :
    2 * (A + kst + 2) + Dn + 1 ≤ c * Dn ∧
    2 * (A + kst + 2) + c * Dn + Dn + 2 ≤ P * Dn ∧
    t * Dn + 2 * (A + kst + 2) + 1 < P * Dn ∧
    2 * ((R + t) * (Dn : ℝ)) < (P : ℝ) * Dn ∧
    2 * (R * (Dn : ℝ)) < (P : ℝ) * Dn ∧
    2 * ((R + (c + 1 : ℕ)) * (Dn : ℝ)) < (P : ℝ) * Dn ∧
    2 * ℓ ≤ (P : ℝ) := by
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hcD : (c : ℝ) * Dn ≥ (2 * R + 2) * Dn := mul_le_mul_of_nonneg_right hc2 hDn0.le
  have hPB : (P : ℝ) * Dn ≥ (2 * ℓ + 2 * R + 2 * t + 2 * c + 6) * Dn :=
    mul_le_mul_of_nonneg_right hBk hDn0.le
  have hℓD : 0 ≤ ℓ * Dn := by positivity
  have htD : 0 ≤ (t : ℝ) * Dn := by positivity
  have hcD0 : 0 ≤ (c : ℝ) * Dn := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by linarith⟩
  · have : ((2 * (A + kst + 2) + Dn + 1 : ℕ) : ℝ) ≤ ((c * Dn : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · have : ((2 * (A + kst + 2) + c * Dn + Dn + 2 : ℕ) : ℝ) ≤ ((P * Dn : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · have : ((t * Dn + 2 * (A + kst + 2) + 1 : ℕ) : ℝ) < ((P * Dn : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · linarith
  · linarith
  · push_cast; linarith

end Aux

end HB114
