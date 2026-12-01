import YangMillsMassGap.G6_Linearize
import YangMillsMassGap.CubeGeometry

/-!
# G6.1c: gauge fixing on a box, and links controlled by plaquettes

Setting: the box `{0, …, n}^(m+1)` of `CubeGeometry.lean` (vertices with natural coordinates,
links `(v, μ)` from `v` to `v + e_μ`, **open boundary**: no periodic identification, so the box
is contractible and there are no global holonomies). An SU(2) configuration is
`U : Vert m → Fin (m+1) → SU(2)`; the plaquette holonomy is
`U_p = U(v,μ) U(v+e_μ,ν) U(v+e_ν,μ)⁻¹ U(v,ν)⁻¹`.

**Complete axial gauge** (`CompleteAxial`): `U(v, μ) = 1` whenever `v_j = 0` for every `j > μ`.
These links form a spanning tree of the box (all links of the last direction, the links of the
next-to-last direction on the face `x_last = 0`, …).

* Frobenius norm facts (`fro2_eq_re_trace`, `norm_star_mul_of_unitary`,
  `norm_mul_star_of_unitary`, `norm_conj_sub_one`): `‖H* X‖_F = ‖X‖_F = ‖X H*‖_F` for unitary
  `H`, hence `‖g H g⁻¹ − 1‖_F = ‖H − 1‖_F` — plaquette deviations are gauge invariant
  (`norm_boxHol_gauge`).
* **Descent** (`link_dev_le`): in the complete axial gauge, if every plaquette of the box has
  `‖U_p − 1‖_F ≤ ε`, then every link of the box has `‖U(v,μ) − 1‖_F ≤ (Σ_i v_i) ε`; in particular
  `≤ (m+1) n ε` (`box_link_dev_le`). Proof: if `v` is not a tree base point, let `i > μ` be the
  largest direction with `v_i > 0`; the plaquette at `v − e_i` in the plane `(μ, i)` has its two
  `i`-links in the tree, so `U(v,μ) = U_p⁻¹ U(v − e_i, μ)`, and
  `‖U(v,μ) − 1‖ ≤ ‖U_p − 1‖ + ‖U(v−e_i,μ) − 1‖` (unitary invariance); induct on `Σ_i v_i`.

* **Gauge fixing** (part A, `exists_completeAxial`): every configuration is gauge equivalent to
  one in the complete axial gauge, with `g = P` the holonomy along the tree path from the origin
  (`pathHol`, `pathHol_shift`: `P(w + e_μ) = P(w) U(w,μ)` on tree links).
* **Combined** (`gauge_fixed_link_dev_le`): plaquette deviations `≤ ε` on the box give a gauge in
  which every link of the box has deviation `≤ (m+1) n ε`.

Scope: deterministic. Box with open boundary only — nothing about the torus (where flat
configurations can have nontrivial Polyakov loops) — and nothing probabilistic (no statement that
the plaquettes are small under the Wilson measure).
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.Cube
open scoped Matrix

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-! ## Unitary invariance of the Frobenius norm -/

theorem fro2_eq_re_trace (M : M2) : fro2 M = (Matrix.trace (Mᴴ * M)).re := by
  simp only [fro2, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem norm_eq_sqrt_fro2 (M : M2) : ‖M‖ = Real.sqrt (fro2 M) := by
  rw [fro2_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- `‖H* X‖_F = ‖X‖_F` for unitary `H`. -/
theorem norm_star_mul_of_unitary {H : M2} (hH : H ∈ Matrix.unitaryGroup (Fin 2) ℂ) (X : M2) :
    ‖star H * X‖ = ‖X‖ := by
  have hHH : H * Hᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 hH
  have h : (star H * X)ᴴ * (star H * X) = Xᴴ * X := by
    rw [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, mul_assoc, ← mul_assoc H, hHH, one_mul]
  rw [norm_eq_sqrt_fro2, norm_eq_sqrt_fro2, fro2_eq_re_trace, fro2_eq_re_trace, h]

/-- `‖X H*‖_F = ‖X‖_F` for unitary `H`. -/
theorem norm_mul_star_of_unitary {H : M2} (hH : H ∈ Matrix.unitaryGroup (Fin 2) ℂ) (X : M2) :
    ‖X * star H‖ = ‖X‖ := by
  have hHH : Hᴴ * H = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hH
  have h : Matrix.trace ((X * star H)ᴴ * (X * star H)) = Matrix.trace (Xᴴ * X) := by
    rw [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, mul_assoc, Matrix.trace_mul_comm H, mul_assoc,
      mul_assoc, hHH, mul_one]
  rw [norm_eq_sqrt_fro2, norm_eq_sqrt_fro2, fro2_eq_re_trace, fro2_eq_re_trace, h]

theorem SU2_unitary (A : SU2) : (A : M2) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (Matrix.mem_specialUnitaryGroup_iff.1 A.prop).1

/-- `‖g H g⁻¹ − 1‖_F = ‖H − 1‖_F` in SU(2). -/
theorem norm_conj_sub_one (g H : SU2) : ‖((g * H * g⁻¹ : SU2) : M2) - 1‖ = ‖(H : M2) - 1‖ := by
  have hg := SU2_unitary g
  have hgg : (g : M2) * star (g : M2) = 1 := Matrix.mem_unitaryGroup_iff.1 hg
  have heq : ((g * H * g⁻¹ : SU2) : M2) - 1 = (g : M2) * ((H : M2) - 1) * star (g : M2) := by
    show (g : M2) * (H : M2) * star (g : M2) - 1 = _
    rw [mul_sub, sub_mul, mul_one, hgg]
  rw [heq, norm_mul_star_of_unitary hg]
  have hgs : star (g : M2) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_star]
    exact Matrix.mem_unitaryGroup_iff'.1 hg
  have := norm_star_mul_of_unitary hgs ((H : M2) - 1)
  rwa [star_star] at this

/-! ## The box: plaquettes, gauge transformations, complete axial gauge -/

variable {m : ℕ}

/-- SU(2) configurations on the box. -/
abbrev BoxConfig (m : ℕ) := Vert m → Fin (m + 1) → SU2

/-- Plaquette holonomy `U(v,μ) U(v+e_μ,ν) U(v+e_ν,μ)⁻¹ U(v,ν)⁻¹`. -/
def boxHol (U : BoxConfig m) (v : Vert m) (μ ν : Fin (m + 1)) : SU2 :=
  U v μ * U (shift v μ) ν * (U (shift v ν) μ)⁻¹ * (U v ν)⁻¹

/-- Gauge action `U^g(v,μ) = g_v U(v,μ) g_{v+e_μ}⁻¹`. -/
def boxGauge (g : Vert m → SU2) (U : BoxConfig m) : BoxConfig m :=
  fun v μ => g v * U v μ * (g (shift v μ))⁻¹

theorem shift_comm' (v : Vert m) (μ ν : Fin (m + 1)) : shift (shift v μ) ν = shift (shift v ν) μ := by
  funext i
  simp only [shift_apply]
  ring

/-- Plaquettes transform by conjugation. -/
theorem boxHol_gauge (g : Vert m → SU2) (U : BoxConfig m) (v : Vert m) (μ ν : Fin (m + 1)) :
    boxHol (boxGauge g U) v μ ν = g v * boxHol U v μ ν * (g v)⁻¹ := by
  simp only [boxHol, boxGauge, shift_comm' v μ ν]
  group

/-- **Plaquette deviations are gauge invariant.** -/
theorem norm_boxHol_gauge (g : Vert m → SU2) (U : BoxConfig m) (v : Vert m)
    (μ ν : Fin (m + 1)) :
    ‖((boxHol (boxGauge g U) v μ ν : SU2) : M2) - 1‖ = ‖((boxHol U v μ ν : SU2) : M2) - 1‖ := by
  rw [boxHol_gauge, norm_conj_sub_one]

/-- **Complete axial gauge**: `U(v, μ) = 1` whenever `v_j = 0` for all `j > μ`. -/
def CompleteAxial (U : BoxConfig m) : Prop :=
  ∀ v μ, (∀ j, μ < j → v j = 0) → U v μ = 1

/-- Sum of the coordinates. -/
def vsum (v : Vert m) : ℕ := ∑ i, v i

/-! ## The descent -/

theorem vsum_update_pred {v : Vert m} {i : Fin (m + 1)} (hv : 0 < v i) :
    vsum (Function.update v i (v i - 1)) + 1 = vsum v := by
  unfold vsum
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) v]
  omega

theorem shift_update_pred {v : Vert m} {i : Fin (m + 1)} (hv : 0 < v i) :
    shift (Function.update v i (v i - 1)) i = v := by
  funext j
  rw [shift_apply]
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, if_pos rfl]
    omega
  · rw [Function.update_of_ne hj, if_neg hj, add_zero]

/-- **Links controlled by plaquettes**, in the complete axial gauge on the box:
`‖U(v,μ) − 1‖_F ≤ (Σ_i v_i) ε` for every link of the box. -/
theorem link_dev_le {n : ℕ} (U : BoxConfig m) (hU : CompleteAxial U) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ w μ ν, IsPlaq n w μ ν → ‖((boxHol U w μ ν : SU2) : M2) - 1‖ ≤ ε)
    (μ : Fin (m + 1)) :
    ∀ N : ℕ, ∀ v : Vert m, vsum v = N → IsLink n v μ → ‖((U v μ : SU2) : M2) - 1‖ ≤ N * ε := by
  intro N
  induction N with
  | zero =>
    intro v hv _
    have hv0 : ∀ i, v i = 0 := fun i => by
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ i)
      unfold vsum at hv
      omega
    rw [hU v μ fun j _ => hv0 j]
    simp
  | succ N ih =>
    intro v hv hl
    by_cases hS : (Finset.univ.filter fun j : Fin (m + 1) => μ < j ∧ v j ≠ 0).Nonempty
    · set i := (Finset.univ.filter fun j : Fin (m + 1) => μ < j ∧ v j ≠ 0).max' hS with hi_def
      have hiS := Finset.max'_mem _ hS
      rw [← hi_def, Finset.mem_filter] at hiS
      obtain ⟨-, hμi, hvi⟩ := hiS
      have hvi' : 0 < v i := Nat.pos_of_ne_zero hvi
      have hmax : ∀ j, i < j → v j = 0 := fun j hij => by
        by_contra hvj
        have hjS : j ∈ (Finset.univ.filter fun j : Fin (m + 1) => μ < j ∧ v j ≠ 0) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ j, hμi.trans hij, hvj⟩
        exact absurd hij (not_lt.2 (Finset.le_max' _ j hjS))
      set w := Function.update v i (v i - 1) with hw_def
      have hwi : shift w i = v := shift_update_pred hvi'
      have hwj : ∀ j, j ≠ i → w j = v j := fun j hj => Function.update_of_ne hj _ _
      -- the two `i`-links of the plaquette are tree links
      have ht1 : U w i = 1 := hU w i fun j hij => by
        rw [hwj j (ne_of_gt hij)]
        exact hmax j hij
      have ht2 : U (shift w μ) i = 1 := hU (shift w μ) i fun j hij => by
        rw [shift_apply, if_neg (ne_of_gt (hμi.trans hij)), add_zero, hwj j (ne_of_gt hij)]
        exact hmax j hij
      have hhol : boxHol U w μ i = U w μ * (U v μ)⁻¹ := by
        rw [boxHol, ht2, ht1, hwi]
        group
      have hUv : U v μ = (boxHol U w μ i)⁻¹ * U w μ := by
        rw [hhol]
        group
      have hmat : ((U v μ : SU2) : M2) - 1 =
          star ((boxHol U w μ i : SU2) : M2) * (((U w μ : SU2) : M2) - 1) +
            (star ((boxHol U w μ i : SU2) : M2) - 1) := by
        rw [hUv]
        show star ((boxHol U w μ i : SU2) : M2) * ((U w μ : SU2) : M2) - 1 = _
        noncomm_ring
      -- geometry of the descent
      have hwv : ∀ j, w j ≤ v j := fun j => by
        by_cases hj : j = i
        · rw [hj, hw_def, Function.update_self]
          omega
        · rw [hwj j hj]
      have hwμ : w μ = v μ := hwj μ (ne_of_lt hμi)
      have hlw : IsLink n w μ := ⟨fun j => (hwv j).trans (hl.1 j), hwμ ▸ hl.2⟩
      have hpw : IsPlaq n w μ i := ⟨hμi, fun j => (hwv j).trans (hl.1 j), hwμ ▸ hl.2, by
        rw [hw_def, Function.update_self]
        have := hl.1 i
        omega⟩
      have hsum : vsum w = N := by
        have := vsum_update_pred hvi'
        rw [← hw_def] at this
        omega
      have h1 := ih w hsum hlw
      have h2 := hε w μ i hpw
      rw [hmat]
      calc _ ≤ ‖star ((boxHol U w μ i : SU2) : M2) * (((U w μ : SU2) : M2) - 1)‖ +
            ‖star ((boxHol U w μ i : SU2) : M2) - 1‖ := norm_add_le _ _
        _ = ‖((U w μ : SU2) : M2) - 1‖ + ‖((boxHol U w μ i : SU2) : M2) - 1‖ := by
            rw [norm_star_mul_of_unitary (SU2_unitary _), norm_star_sub_one]
        _ ≤ N * ε + ε := add_le_add h1 h2
        _ = ((N + 1 : ℕ) : ℝ) * ε := by push_cast; ring
    · have htree : ∀ j, μ < j → v j = 0 := fun j hj => by
        by_contra hvj
        exact hS ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj, hvj⟩⟩
      rw [hU v μ htree]
      simpa using mul_nonneg (Nat.cast_nonneg (N + 1)) hε0

/-- **Box bound**: in the complete axial gauge on `{0,…,n}^(m+1)`, plaquette deviations `≤ ε`
give link deviations `≤ (m+1) n ε`. -/
theorem box_link_dev_le {n : ℕ} (U : BoxConfig m) (hU : CompleteAxial U) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ w μ ν, IsPlaq n w μ ν → ‖((boxHol U w μ ν : SU2) : M2) - 1‖ ≤ ε)
    {v : Vert m} {μ : Fin (m + 1)} (hl : IsLink n v μ) :
    ‖((U v μ : SU2) : M2) - 1‖ ≤ (m + 1) * n * ε := by
  have h := link_dev_le U hU hε0 hε μ (vsum v) v rfl hl
  have hs : (vsum v : ℝ) ≤ (m + 1) * n := by
    have : vsum v ≤ (m + 1) * n := by
      unfold vsum
      calc ∑ i, v i ≤ ∑ _i : Fin (m + 1), n := Finset.sum_le_sum fun i _ => hl.1 i
        _ = (m + 1) * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
    exact_mod_cast this
  exact h.trans (mul_le_mul_of_nonneg_right hs hε0)

/-! ## Part A: every configuration is gauge equivalent to one in the complete axial gauge -/

/-- The largest direction with a positive coordinate. -/
def topIdx (v : Vert m) (h : ∃ i, v i ≠ 0) : Fin (m + 1) :=
  (Finset.univ.filter fun j => v j ≠ 0).max' (by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)

/-- Holonomy along the tree path from the origin (by recursion on `Σ_i v_i`): the last step
enters `v` through the tree link `(v − e_μ, μ)`, `μ = topIdx v`. -/
def pathHolN (U : BoxConfig m) : ℕ → Vert m → SU2
  | 0, _ => 1
  | N + 1, v =>
    if h : ∃ i, v i ≠ 0 then
      pathHolN U N (Function.update v (topIdx v h) (v (topIdx v h) - 1)) *
        U (Function.update v (topIdx v h) (v (topIdx v h) - 1)) (topIdx v h)
    else 1

/-- Tree-path holonomy from the origin to `v`. -/
def pathHol (U : BoxConfig m) (v : Vert m) : SU2 := pathHolN U (vsum v) v

theorem vsum_shift (w : Vert m) (μ : Fin (m + 1)) : vsum (shift w μ) = vsum w + 1 := by
  simp [vsum, shift_apply, Finset.sum_add_distrib]

theorem topIdx_shift {w : Vert m} {μ : Fin (m + 1)} (hw : ∀ j, μ < j → w j = 0)
    (h : ∃ i, shift w μ i ≠ 0) : topIdx (shift w μ) h = μ := by
  have hμS : μ ∈ (Finset.univ.filter fun j => shift w μ j ≠ 0) := by
    rw [Finset.mem_filter, shift_apply, if_pos rfl]
    exact ⟨Finset.mem_univ _, by omega⟩
  have hall : ∀ j ∈ (Finset.univ.filter fun j => shift w μ j ≠ 0), j ≤ μ := by
    intro j hj
    rw [Finset.mem_filter] at hj
    by_contra hlt
    rw [not_le] at hlt
    apply hj.2
    rw [shift_apply, if_neg (ne_of_gt hlt), add_zero, hw j hlt]
  exact le_antisymm (hall _ (Finset.max'_mem _ _)) (Finset.le_max' _ μ hμS)

theorem update_shift_pred (w : Vert m) (μ : Fin (m + 1)) :
    Function.update (shift w μ) μ (shift w μ μ - 1) = w := by
  funext j
  by_cases hj : j = μ
  · subst hj
    rw [Function.update_self, shift_apply, if_pos rfl]
    omega
  · rw [Function.update_of_ne hj, shift_apply, if_neg hj, add_zero]

/-- Along a tree link `(w, μ)`: `P(w + e_μ) = P(w) U(w, μ)`. -/
theorem pathHol_shift (U : BoxConfig m) {w : Vert m} {μ : Fin (m + 1)}
    (hw : ∀ j, μ < j → w j = 0) : pathHol U (shift w μ) = pathHol U w * U w μ := by
  have h : ∃ i, shift w μ i ≠ 0 := ⟨μ, by rw [shift_apply, if_pos rfl]; omega⟩
  unfold pathHol
  rw [vsum_shift, pathHolN, dif_pos h, topIdx_shift hw h, update_shift_pred]

/-- **Part A: gauge fixing.** Every configuration on the box is gauge equivalent (with
`g = P`, the tree-path holonomy) to one in the complete axial gauge. -/
theorem exists_completeAxial (U : BoxConfig m) : ∃ g : Vert m → SU2,
    CompleteAxial (boxGauge g U) :=
  ⟨pathHol U, fun v μ hv => by
    show pathHol U v * U v μ * (pathHol U (shift v μ))⁻¹ = 1
    rw [pathHol_shift U hv]
    group⟩

/-- **G6.1c on the box**: if every plaquette of the box has `‖U_p − 1‖_F ≤ ε`, there is a gauge
transformation `g` such that `U^g` is in the complete axial gauge and every link of the box has
`‖U^g(v,μ) − 1‖_F ≤ (m+1) n ε`. -/
theorem gauge_fixed_link_dev_le {n : ℕ} (U : BoxConfig m) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ w μ ν, IsPlaq n w μ ν → ‖((boxHol U w μ ν : SU2) : M2) - 1‖ ≤ ε) :
    ∃ g : Vert m → SU2, CompleteAxial (boxGauge g U) ∧
      ∀ v μ, IsLink n v μ → ‖((boxGauge g U v μ : SU2) : M2) - 1‖ ≤ (m + 1) * n * ε := by
  obtain ⟨g, hg⟩ := exists_completeAxial U
  refine ⟨g, hg, fun v μ hl => box_link_dev_le (boxGauge g U) hg hε0 (fun w μ ν hp => ?_) hl⟩
  rw [norm_boxHol_gauge]
  exact hε w μ ν hp

end YangMillsMassGap.G6
