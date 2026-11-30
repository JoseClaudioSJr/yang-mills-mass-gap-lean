import YangMillsMassGap.CubeGeometry

/-!
# Lemma A: discrete Poincaré lemma on a sub-box of the cube

A sub-box is described by a finset `S` of *active* directions and a base point
`c`: its vertices are the `v` in the cube with `v i = c i` for every inactive
direction `i ∉ S`. Its links and plaquettes use active directions only.

`exists_potential`: a 1-form that is closed on the plaquettes of the sub-box is a
gradient on its links. The proof is an induction on `S`: adding a direction `κ`,
the potential is extended by integrating along `κ`,

  `φ'(v) = φ(v with v_κ := 0) + ∑_{j < v_κ} A(v with v_κ := j, κ)`,

and closedness on the `(μ, κ)` plaquettes makes the transverse differences
telescope (`Finset.sum_range_sub`).

* whole cube: `S = univ`, `c = 0` — `closed_one_form_is_gradient`;
* a face `x_k = 0` or `x_k = n`: `S = univ \ {k}`, `c = 0` or `c = n e_k`
  (to be used for `BoundaryExact`).
-/

set_option autoImplicit false

namespace YangMillsMassGap.Cube

variable {m n : ℕ}

theorem curl_antisymm (A : Vert m → Fin (m + 1) → ℝ) (v : Vert m) (μ ν : Fin (m + 1)) :
    curl A v ν μ = -curl A v μ ν := by
  unfold curl
  ring

/-- **Lemma A (discrete Poincaré lemma on a sub-box).** -/
theorem exists_potential (A : Vert m → Fin (m + 1) → ℝ) (c : Vert m) :
    ∀ S : Finset (Fin (m + 1)), (∀ i ∈ S, c i = 0) →
      (∀ v μ ν, μ < ν → μ ∈ S → ν ∈ S → InCube n v → (∀ i ∉ S, v i = c i) →
        v μ < n → v ν < n → curl A v μ ν = 0) →
      ∃ φ : Vert m → ℝ, ∀ v μ, InCube n v → (∀ i ∉ S, v i = c i) → μ ∈ S → v μ < n →
        A v μ = φ (shift v μ) - φ v := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    refine ⟨0, fun v μ _ _ hμ _ => ?_⟩
    simp at hμ
  | @insert κ S hκ ih =>
    intro hc hC
    have hcκ : c κ = 0 := hc κ (Finset.mem_insert_self κ S)
    obtain ⟨φ, hφ⟩ := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      (fun v μ ν hμν hμ hν hv hvS hvμ hvν =>
        hC v μ ν hμν (Finset.mem_insert_of_mem hμ) (Finset.mem_insert_of_mem hν) hv
          (fun i hi => hvS i fun h => hi (Finset.mem_insert_of_mem h)) hvμ hvν)
    refine ⟨fun v => φ (Function.update v κ 0)
      + ∑ j ∈ Finset.range (v κ), A (Function.update v κ j) κ, ?_⟩
    intro v μ hv hvS hμ hvμ
    show A v μ = (φ (Function.update (shift v μ) κ 0)
        + ∑ j ∈ Finset.range (shift v μ κ), A (Function.update (shift v μ) κ j) κ)
      - (φ (Function.update v κ 0) + ∑ j ∈ Finset.range (v κ), A (Function.update v κ j) κ)
    rcases Finset.mem_insert.1 hμ with hμκ | hμS
    · -- the new direction
      rw [hμκ]
      have h1 : ∀ t, Function.update (shift v κ) κ t = Function.update v κ t := by
        intro t
        funext i
        by_cases hi : i = κ
        · subst hi
          simp
        · simp [shift_apply, hi]
      have h2 : shift v κ κ = v κ + 1 := by simp [shift_apply]
      simp only [h1]
      rw [h2, Finset.sum_range_succ, Function.update_eq_self]
      ring
    · -- an old direction
      have hμκ : μ ≠ κ := fun h => hκ (h ▸ hμS)
      have e1 : ∀ t, Function.update (shift v μ) κ t = shift (Function.update v κ t) μ := by
        intro t
        funext i
        by_cases hi : i = κ
        · subst hi
          simp [shift_apply, hμκ.symm]
        · simp [Function.update_of_ne hi, shift_apply]
      have e2 : shift v μ κ = v κ := by simp [shift_apply, hμκ.symm]
      have e3 : ∀ t, shift (Function.update v κ t) κ = Function.update v κ (t + 1) := by
        intro t
        funext i
        by_cases hi : i = κ
        · subst hi
          simp [shift_apply]
        · simp [shift_apply, hi]
      -- base point on the face `v_κ = 0`
      have hIH : A (Function.update v κ 0) μ =
          φ (Function.update (shift v μ) κ 0) - φ (Function.update v κ 0) := by
        have h := hφ (Function.update v κ 0) μ
          (by
            intro i
            have := hv i
            rw [Function.update_apply]
            split_ifs <;> omega)
          (by
            intro i hi
            rw [Function.update_apply]
            split_ifs with h
            · rw [h, hcκ]
            · exact hvS i fun h' => (Finset.mem_insert.1 h').elim h hi)
          hμS (by rw [Function.update_of_ne hμκ]; exact hvμ)
        rw [h, e1 0]
      -- one plaquette of the strip in the `(μ, κ)` plane
      have hstep : ∀ j ∈ Finset.range (v κ),
          A (Function.update (shift v μ) κ j) κ - A (Function.update v κ j) κ =
            A (Function.update v κ (j + 1)) μ - A (Function.update v κ j) μ := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hκn := hv κ
        have hxin : InCube n (Function.update v κ j) := by
          intro i
          have := hv i
          rw [Function.update_apply]
          split_ifs <;> omega
        have hxS : ∀ i ∉ insert κ S, Function.update v κ j i = c i := by
          intro i hi
          have hiκ : i ≠ κ := by
            rintro rfl
            exact hi (Finset.mem_insert_self _ S)
          rw [Function.update_of_ne hiκ]
          exact hvS i hi
        have hxμ : Function.update v κ j μ < n := by
          rw [Function.update_of_ne hμκ]
          exact hvμ
        have hxκ : Function.update v κ j κ < n := by
          rw [Function.update_self]
          omega
        have hx : curl A (Function.update v κ j) μ κ = 0 := by
          rcases lt_or_gt_of_ne hμκ with hlt | hgt
          · exact hC _ μ κ hlt hμ (Finset.mem_insert_self κ S) hxin hxS hxμ hxκ
          · rw [curl_antisymm]
            rw [hC _ κ μ hgt (Finset.mem_insert_self κ S) hμ hxin hxS hxκ hxμ, neg_zero]
        unfold curl at hx
        rw [← e1 j, e3 j] at hx
        linarith
      have hsum : ∑ j ∈ Finset.range (v κ), A (Function.update (shift v μ) κ j) κ
          - ∑ j ∈ Finset.range (v κ), A (Function.update v κ j) κ
          = A v μ - A (Function.update v κ 0) μ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hstep,
          Finset.sum_range_sub (fun j => A (Function.update v κ j) μ), Function.update_eq_self]
      rw [e2]
      linarith

/-- **Lemma A on the whole cube:** a closed 1-form is a gradient on every link. -/
theorem closed_one_form_is_gradient {A : Vert m → Fin (m + 1) → ℝ} (hC : Closed n A) :
    ∃ φ : Vert m → ℝ, ∀ v μ, IsLink n v μ → A v μ = φ (shift v μ) - φ v := by
  obtain ⟨φ, hφ⟩ := exists_potential (n := n) A 0 Finset.univ (fun _ _ => rfl)
    (fun v μ ν hμν _ _ hv _ hvμ hvν => hC v μ ν hμν hv hvμ hvν)
  exact ⟨φ, fun v μ hl => hφ v μ hl.1 (fun i hi => absurd (Finset.mem_univ i) hi)
    (Finset.mem_univ μ) hl.2⟩

end YangMillsMassGap.Cube
