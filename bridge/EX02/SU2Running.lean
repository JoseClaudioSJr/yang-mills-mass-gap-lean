import EX02.SU2
import SEM13BTarget

/-!
# The one-loop coefficient of SU(2) and the couplings of a realized construction

For the group `su2Gauge` of this folder and **every** reference `B`, the trace normalization of the
upstream color frame (`Coordinates.traceForm`) forces three colors and
`wilsonOneLoop B = 11/(6π²)`. Hence, by the upstream condition `WilsonData.running`,
`β_{N,p} / log d_N → 11/(3π²)` uniformly in the period `p` on every realized SU(2) construction.

* `su2_wilsonOneLoop`, `su2_running_value`, `su2_running_bounds` (`0.36 < 11/(3π²) < 0.4`).
* `su2_beta_wedge`: for all large `N` and every `p`, `0.36 log d_N ≤ β_{N,p}` and
  `β_{N,p} ≤ 0.4 log (K d_N)` for every `K ≥ 1`.

Only the ratio is controlled. Nothing is said about `β_{N,p} − (11/(3π²)) log d_N`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.EX02.Running

open YangMills.Wilson Matrix Complex

/-- The trace form in the coordinates of `E1, E2, E3`. -/
lemma trace_coords (a b c a' b' c' : ℝ) :
    -(((a • E1 + b • E2 + c • E3) * (a' • E1 + b' • E2 + c' • E3)).trace).re =
      2 * (a * a' + b * b' + c * c') := by
  simp [E1, E2, E3, Matrix.trace, Fin.sum_univ_two, Complex.real_smul]
  ring

/-- The bracket in coordinates: twice the cross product. -/
lemma br_coords (a b c a' b' c' : ℝ) :
    br (a • E1 + b • E2 + c • E3) (a' • E1 + b' • E2 + c' • E3) =
      (2 * (b * c' - c * b')) • E1 + (2 * (c * a' - a * c')) • E2 +
        (2 * (a * b' - b * a')) • E3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [E1, E2, E3, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul] <;>
    apply Complex.ext <;> simp <;> ring

/-- Lagrange's identity for `su(2)`. -/
theorem casimir_term {X Y : M2} (hX : X ∈ su2Lie) (hY : Y ∈ su2Lie) :
    -((br X Y * br X Y).trace).re =
      2 * ((-((X * X).trace).re) * (-((Y * Y).trace).re) - (-((X * Y).trace).re) ^ 2) := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, X = a • E1 + b • E2 + c • E3 := ⟨_, _, _, decomp hX⟩
  obtain ⟨a', b', c', rfl⟩ : ∃ a b c : ℝ, Y = a • E1 + b • E2 + c • E3 := ⟨_, _, _, decomp hY⟩
  rw [br_coords, trace_coords, trace_coords, trace_coords, trace_coords]
  ring

lemma linInd : LinearIndependent ℝ ![E1, E2, E3] := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hw
  have h00 := congrArg Complex.im (congrFun (congrFun hw 0) 0)
  have h01r := congrArg Complex.re (congrFun (congrFun hw 0) 1)
  have h01i := congrArg Complex.im (congrFun (congrFun hw 0) 1)
  simp [E1, E2, E3, Complex.real_smul] at h00 h01r h01i
  intro i; fin_cases i <;> simp_all

lemma span_eq : Submodule.span ℝ (Set.range ![E1, E2, E3]) = su2Lie := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact E1_mem
    · exact E2_mem
    · exact E3_mem
  · intro X hX
    rw [decomp hX]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

lemma finrank_su2Lie : Module.finrank ℝ su2Lie = 3 := by
  rw [← span_eq, finrank_span_eq_card linInd]; rfl

lemma mem_lie (B : Maxwell.Reference su2Gauge) (c : Maxwell.Color B.m) : B.matrix c ∈ su2Lie := by
  have h : B.matrix c ∈ su2Gauge.lieAlgebra := by
    rw [← B.colors]; exact LinearMap.mem_range_self _ c
  exact h

lemma traceForm2 (B : Maxwell.Reference su2Gauge) (c e : Maxwell.Color B.m) :
    -((B.matrix c * B.matrix e).trace).re = 2 * inner ℝ c e := by
  have h := B.traceForm c e
  have h2 : ((su2Gauge.n + 1 : ℕ) : ℝ) = 2 := by norm_num [su2Gauge]
  rw [h2] at h
  exact h

/-- The same trace form, with the matrices seen in the type `M2`. -/
lemma traceForm2' (B : Maxwell.Reference su2Gauge) (c e : Maxwell.Color B.m) (X Y : M2)
    (hX : X = B.matrix c) (hY : Y = B.matrix e) :
    -((X * Y).trace).re = 2 * inner ℝ c e := by
  subst hX hY; exact traceForm2 B c e

lemma matrix_injective (B : Maxwell.Reference su2Gauge) : Function.Injective B.matrix := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h := traceForm2 B c c
  rw [hc] at h
  simp at h
  exact h

/-- A reference for SU(2) has three colors. -/
theorem m_eq_three (B : Maxwell.Reference su2Gauge) : B.m = 3 := by
  have h1 : Module.finrank ℝ (LinearMap.range B.matrix) = B.m := by
    rw [LinearMap.finrank_range_of_inj (matrix_injective B)]
    simp
  have h2 : LinearMap.range B.matrix = su2Lie := B.colors
  rw [h2] at h1
  exact h1.symm.trans finrank_su2Lie

/-- **One-loop coefficient for SU(2)**, for every reference: `wilsonOneLoop B = 11/(6π²)`. -/
theorem su2_wilsonOneLoop (B : Maxwell.Reference su2Gauge) :
    wilsonOneLoop B = 11 / (6 * Real.pi ^ 2) := by
  have hm : (B.m : ℝ) = 3 := by exact_mod_cast m_eq_three B
  have hterm : ∀ i j : Fin B.m,
      -(((B.matrix (EuclideanSpace.single i 1) * B.matrix (EuclideanSpace.single j 1) -
            B.matrix (EuclideanSpace.single j 1) * B.matrix (EuclideanSpace.single i 1)) *
          (B.matrix (EuclideanSpace.single i 1) * B.matrix (EuclideanSpace.single j 1) -
            B.matrix (EuclideanSpace.single j 1) * B.matrix (EuclideanSpace.single i 1))).trace).re
        = 8 - (if i = j then 8 else 0) := by
    intro i j
    have h := casimir_term (mem_lie B (EuclideanSpace.single i 1))
      (mem_lie B (EuclideanSpace.single j 1))
    by_cases hij : i = j
    · subst hij
      have hii := traceForm2' B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) _ _ rfl rfl
      rw [hii] at h
      refine h.trans ?_
      simp; norm_num
    · have hii := traceForm2' B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) _ _ rfl rfl
      have hjj := traceForm2' B (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) _ _ rfl rfl
      have hx := traceForm2' B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) _ _ rfl rfl
      rw [hii, hjj, hx] at h
      refine h.trans ?_
      simp [EuclideanSpace.inner_single_left, hij]; norm_num
  have h0 : wilsonOneLoop B = 11 *
      ((∑ i : Fin B.m, ∑ j : Fin B.m,
        -(((B.matrix (EuclideanSpace.single i 1) * B.matrix (EuclideanSpace.single j 1) -
            B.matrix (EuclideanSpace.single j 1) * B.matrix (EuclideanSpace.single i 1)) *
          (B.matrix (EuclideanSpace.single i 1) * B.matrix (EuclideanSpace.single j 1) -
            B.matrix (EuclideanSpace.single j 1) * B.matrix (EuclideanSpace.single i 1))).trace).re) /
        (((su2Gauge.n + 1 : ℕ) : ℝ) * (B.m : ℝ))) / (48 * Real.pi ^ 2) := rfl
  have h2 : ((su2Gauge.n + 1 : ℕ) : ℝ) = 2 := by norm_num [su2Gauge]
  have hsum : (∑ i : Fin B.m, ∑ j : Fin B.m, ((8 : ℝ) - (if i = j then 8 else 0))) =
      8 * (B.m : ℝ) ^ 2 - 8 * B.m := by
    simp [Finset.sum_sub_distrib]; ring
  rw [h0]
  simp_rw [hterm]
  rw [hsum, h2, hm]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The limit of `β_{N,p} / log d_N` for SU(2): `2 c₁ = 11/(3π²)`. -/
theorem su2_running_value (B : Maxwell.Reference su2Gauge) :
    2 * wilsonOneLoop B = 11 / (3 * Real.pi ^ 2) := by
  rw [su2_wilsonOneLoop]; ring

/-- `0.36 < 11/(3π²) < 0.4`. -/
theorem su2_running_bounds (B : Maxwell.Reference su2Gauge) :
    0.36 < 2 * wilsonOneLoop B ∧ 2 * wilsonOneLoop B < 0.4 := by
  rw [su2_running_value]
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have hp : 0 < 3 * Real.pi ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- **Couplings of a realized SU(2) construction.** For all large `N` and every period `p`:
`0.36 log d_N ≤ β_{N,p}` and, for every `K ≥ 1`, `β_{N,p} ≤ 0.4 log (K d_N)`. -/
theorem su2_beta_wedge {run : Construction su2Gauge} {B : Maxwell.Reference su2Gauge}
    (h : run.Realizes B) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → ∀ p,
      0.36 * Real.log ((run.family.denominator N).val : ℝ) ≤ run.family.beta N p ∧
      ∀ K : ℕ, 0 < K → run.family.beta N p ≤
        0.4 * Real.log ((K * (run.family.denominator N).val : ℕ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := su2_running_bounds B
  obtain ⟨N1, hN1⟩ := SEM13B.beta_window h hhi
  obtain ⟨N2, hN2⟩ := SEM13B.beta_ge_log h (ε := 2 * wilsonOneLoop B - 0.36) (by linarith)
  refine ⟨max N1 N2, fun N hN p => ⟨?_, fun K hK => (hN1 N (le_trans (le_max_left _ _) hN) p K hK).2⟩⟩
  have := hN2 N (le_trans (le_max_right _ _) hN) p
  have e : 2 * wilsonOneLoop B - (2 * wilsonOneLoop B - 0.36) = 0.36 := by ring
  rwa [e] at this

end YangMills.EX02.Running
