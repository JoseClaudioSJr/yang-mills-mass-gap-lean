import YangMillsMassGap.CubePoincare
import YangMillsMassGap.MaxwellBoundaryFlux

/-!
# G2-C: `BoundaryExact` in dimension `d = m + 1 ≥ 3`

A 1-form on the boundary of the cube whose curl vanishes on every boundary
plaquette is a boundary gradient. Proof by gluing face potentials along
intersections, without the nerve of the face covering:

* Lemma A (`exists_potential`) on each face `{x_k = 0}` / `{x_k = n}`
  (`face_potential`);
* Lemma C (`const_of_grad_zero`): zero differences on the edges of a sub-box ⇒
  constant; hence two face potentials agreeing at the corner of the
  intersection of their faces agree on the whole intersection (`agree_on_pair`);
* normalization: bottom faces at the origin, top faces at `n e_k` (matching a
  bottom face); bottom/bottom and top/bottom agree on intersections, and top/top
  agree through a third direction `i ∉ {j, k}` — **this is where `2 ≤ m`
  (`d ≥ 3`) is used**;
* every boundary link lies in a face (`boundary_link_face`), so the glued
  potential (`glue`) reproduces the form on every boundary link
  (`boundary_potential`).

Consequences: `boundaryExact` and `response_factors_of_dim`, the factorization
`R = K D_∂` with no extra hypothesis.
-/

set_option autoImplicit false

open scoped Classical

noncomputable section

namespace YangMillsMassGap.Cube

variable {m n : ℕ}

/-! ## Lemma C -/

/-- **Lemma C:** zero differences on the edges of a sub-box ⇒ constant on it. -/
theorem const_of_grad_zero (ψ : Vert m → ℝ) (c : Vert m) :
    ∀ S : Finset (Fin (m + 1)), (∀ i ∈ S, c i = 0) →
      (∀ v μ, InCube n v → (∀ i ∉ S, v i = c i) → μ ∈ S → v μ < n →
        ψ (shift v μ) = ψ v) →
      ∀ v, InCube n v → (∀ i ∉ S, v i = c i) → ψ v = ψ c := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ v _ hv
    have : v = c := funext fun i => hv i (by simp)
    rw [this]
  | @insert κ S hκ ih =>
    intro hc hgrad v hv hvS
    have hcκ : c κ = 0 := hc κ (Finset.mem_insert_self κ S)
    have hstep : ∀ t, t ≤ v κ → ψ (Function.update v κ t) = ψ (Function.update v κ 0) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t iht =>
        intro ht
        rw [← iht (by omega)]
        have e3 : shift (Function.update v κ t) κ = Function.update v κ (t + 1) := by
          funext i
          by_cases hi : i = κ
          · subst hi
            simp [shift_apply]
          · simp [shift_apply, hi]
        rw [← e3]
        have hκn := hv κ
        refine hgrad _ _ ?_ ?_ (Finset.mem_insert_self κ S) ?_
        · intro i
          have := hv i
          rw [Function.update_apply]
          split_ifs <;> omega
        · intro i hi
          have hiκ : i ≠ κ := by
            rintro rfl
            exact hi (Finset.mem_insert_self _ S)
          rw [Function.update_of_ne hiκ]
          exact hvS i hi
        · rw [Function.update_self]
          omega
    have h0 := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      (fun w μ hw hwS hμ hwμ => hgrad w μ hw (fun i hi => hwS i fun h => hi (Finset.mem_insert_of_mem h))
        (Finset.mem_insert_of_mem hμ) hwμ)
      (Function.update v κ 0)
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
    have h1 := hstep (v κ) le_rfl
    rw [Function.update_eq_self] at h1
    rw [h1, h0]

/-! ## Face potentials and their agreement -/

/-- Lemma A on the face `x_k = t`. -/
theorem face_potential (A : Vert m → Fin (m + 1) → ℝ) (k : Fin (m + 1)) (t : ℕ)
    (hC : ∀ v μ ν, μ < ν → μ ≠ k → ν ≠ k → InCube n v → v k = t → v μ < n → v ν < n →
      curl A v μ ν = 0) :
    ∃ φ : Vert m → ℝ, ∀ v μ, InCube n v → v k = t → μ ≠ k → v μ < n →
      A v μ = φ (shift v μ) - φ v := by
  obtain ⟨φ, hφ⟩ := exists_potential (n := n) A (Function.update 0 k t) (Finset.univ.erase k)
    (fun i hi => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    (fun v μ ν hμν hμ hν hv hvS hvμ hvν =>
      hC v μ ν hμν (Finset.ne_of_mem_erase hμ) (Finset.ne_of_mem_erase hν) hv
        (by have := hvS k (by simp); rwa [Function.update_self] at this) hvμ hvν)
  refine ⟨φ, fun v μ hv hvk hμ hvμ => hφ v μ hv ?_ (Finset.mem_erase.2 ⟨hμ, Finset.mem_univ _⟩) hvμ⟩
  intro i hi
  have hik : i = k := by
    by_contra h
    exact hi (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)
  rw [hik, Function.update_self]
  exact hvk

/-- Two face potentials agreeing at the corner of the intersection of their faces
agree on the whole intersection. -/
theorem agree_on_pair {A : Vert m → Fin (m + 1) → ℝ} {j k : Fin (m + 1)} (hjk : j ≠ k)
    {t t' : ℕ} (ψ1 ψ2 : Vert m → ℝ)
    (h1 : ∀ v μ, InCube n v → v k = t → μ ≠ k → v μ < n → A v μ = ψ1 (shift v μ) - ψ1 v)
    (h2 : ∀ v μ, InCube n v → v j = t' → μ ≠ j → v μ < n → A v μ = ψ2 (shift v μ) - ψ2 v)
    (h0 : ψ1 (Function.update (Function.update 0 k t) j t') =
      ψ2 (Function.update (Function.update 0 k t) j t'))
    {v : Vert m} (hv : InCube n v) (hvk : v k = t) (hvj : v j = t') : ψ1 v = ψ2 v := by
  set c : Vert m := Function.update (Function.update 0 k t) j t' with hcdef
  have hck : c k = t := by rw [hcdef, Function.update_of_ne hjk.symm, Function.update_self]
  have hcj : c j = t' := by rw [hcdef, Function.update_self]
  have hbox : ∀ w : Vert m,
      (∀ i ∉ (Finset.univ.erase k).erase j, w i = c i) ↔ (w k = t ∧ w j = t') := by
    intro w
    constructor
    · intro h
      exact ⟨(h k (by simp)).trans hck, (h j (by simp)).trans hcj⟩
    · rintro ⟨hwk, hwj⟩ i hi
      by_cases hij : i = j
      · rw [hij, hwj, hcj]
      · by_cases hik : i = k
        · rw [hik, hwk, hck]
        · exact (hi (by simp [hij, hik])).elim
  have hmem : ∀ μ, μ ∈ (Finset.univ.erase k).erase j ↔ (μ ≠ j ∧ μ ≠ k) := fun μ => by simp
  have key : ψ1 v - ψ2 v = ψ1 c - ψ2 c :=
    const_of_grad_zero (n := n) (fun w => ψ1 w - ψ2 w) c ((Finset.univ.erase k).erase j)
      (fun i hi => by
        rw [hmem] at hi
        simp [hcdef, Function.update_of_ne hi.1, Function.update_of_ne hi.2])
      (fun w μ hw hwS hμ hwμ => by
        rw [hbox] at hwS
        rw [hmem] at hμ
        have a1 := h1 w μ hw hwS.1 hμ.2 hwμ
        have a2 := h2 w μ hw hwS.2 hμ.1 hwμ
        show ψ1 (shift w μ) - ψ2 (shift w μ) = ψ1 w - ψ2 w
        linarith)
      v hv ((hbox v).2 ⟨hvk, hvj⟩)
  linarith

theorem exists_ne_fin (hm : 1 ≤ m) (k : Fin (m + 1)) : ∃ j : Fin (m + 1), j ≠ k := by
  have : ∃ x, x < 2 ∧ x ≠ k.val := by
    by_cases h0 : 0 ≠ k.val
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, by omega⟩
  obtain ⟨x, hx, hxk⟩ := this
  exact ⟨⟨x, by omega⟩, fun h => hxk (by subst h; rfl)⟩

theorem exists_third (hm : 2 ≤ m) (j k : Fin (m + 1)) : ∃ i : Fin (m + 1), i ≠ j ∧ i ≠ k := by
  have : ∃ x, x < 3 ∧ x ≠ j.val ∧ x ≠ k.val := by
    by_cases h0 : 0 ≠ j.val ∧ 0 ≠ k.val
    · exact ⟨0, by omega, h0⟩
    by_cases h1 : 1 ≠ j.val ∧ 1 ≠ k.val
    · exact ⟨1, by omega, h1⟩
    exact ⟨2, by omega, by omega, by omega⟩
  obtain ⟨x, hx, hxj, hxk⟩ := this
  exact ⟨⟨x, by omega⟩, fun h => hxj (by subst h; rfl), fun h => hxk (by subst h; rfl)⟩

/-- Every boundary link lies in a coordinate face `x_k ∈ {0, n}` with `k ≠ μ`. -/
theorem boundary_link_face (hm : 1 ≤ m) {v : Vert m} {μ : Fin (m + 1)} (hl : IsLink n v μ)
    (hb : IsBoundary n v μ) : ∃ k, k ≠ μ ∧ (v k = 0 ∨ v k = n) := by
  by_contra h
  push Not at h
  have htr : ∀ i, i ≠ μ → 0 < v i ∧ v i < n := fun i hi => by
    have := h i hi
    have := hl.1 i
    omega
  obtain ⟨k', hk'⟩ := exists_ne_fin hm μ
  have hn2 := htr k' hk'
  by_cases h0 : v μ = 0
  · apply hb.2
    intro i
    by_cases hi : i = μ
    · rw [hi, shift_apply, if_pos rfl]
      omega
    · rw [shift_apply, if_neg hi, add_zero]
      exact htr i hi
  · apply hb.1
    intro i
    by_cases hi : i = μ
    · rw [hi]
      exact ⟨by omega, hl.2⟩
    · exact htr i hi

/-! ## Gluing -/

variable (n) in
/-- Glued boundary potential. -/
def glue (φL φU : Fin (m + 1) → Vert m → ℝ) (v : Vert m) : ℝ :=
  if h : ∃ k, v k = 0 then φL h.choose v
  else if h' : ∃ k, v k = n then φU h'.choose v else 0

theorem glue_zero {φL φU : Fin (m + 1) → Vert m → ℝ}
    (hLL : ∀ j k (v : Vert m), InCube n v → v j = 0 → v k = 0 → φL j v = φL k v)
    {v : Vert m} {k : Fin (m + 1)} (hv : InCube n v) (hvk : v k = 0) :
    glue n φL φU v = φL k v := by
  have h : ∃ k, v k = 0 := ⟨k, hvk⟩
  unfold glue
  rw [dif_pos h]
  exact hLL _ _ _ hv h.choose_spec hvk

theorem glue_top {φL φU : Fin (m + 1) → Vert m → ℝ}
    (hUL : ∀ k j (v : Vert m), j ≠ k → InCube n v → v k = n → v j = 0 → φU k v = φL j v)
    (hUU : ∀ j k (v : Vert m), j ≠ k → InCube n v → v k = n → v j = n → φU k v = φU j v)
    {v : Vert m} {k : Fin (m + 1)} (hn : 1 ≤ n) (hv : InCube n v) (hvk : v k = n) :
    glue n φL φU v = φU k v := by
  unfold glue
  by_cases h : ∃ k, v k = 0
  · rw [dif_pos h]
    have hne : h.choose ≠ k := fun he => by
      have := h.choose_spec
      rw [he] at this
      omega
    exact (hUL k h.choose v hne hv hvk h.choose_spec).symm
  · rw [dif_neg h]
    have h' : ∃ k, v k = n := ⟨k, hvk⟩
    rw [dif_pos h']
    by_cases hk : h'.choose = k
    · rw [hk]
    · exact (hUU h'.choose k v hk hv hvk h'.choose_spec).symm

/-- **Boundary potential** (`d ≥ 3`): a 1-form closed on the plaquettes lying in
the faces of the cube is a gradient on every boundary link. -/
theorem boundary_potential (hm : 2 ≤ m) (A : Vert m → Fin (m + 1) → ℝ)
    (hB : ∀ v μ ν, μ < ν → InCube n v → v μ < n → v ν < n →
      (∃ k, k ≠ μ ∧ k ≠ ν ∧ (v k = 0 ∨ v k = n)) → curl A v μ ν = 0) :
    ∃ Φ : Vert m → ℝ, ∀ v μ, IsLink n v μ → IsBoundary n v μ →
      A v μ = Φ (shift v μ) - Φ v := by
  have hm1 : 1 ≤ m := by omega
  have hL : ∀ k : Fin (m + 1), ∃ φ : Vert m → ℝ, ∀ v μ, InCube n v → v k = 0 → μ ≠ k →
      v μ < n → A v μ = φ (shift v μ) - φ v := fun k =>
    face_potential A k 0 fun v μ ν hμν hμk hνk hv hvk hvμ hvν =>
      hB v μ ν hμν hv hvμ hvν ⟨k, hμk.symm, hνk.symm, Or.inl hvk⟩
  have hU : ∀ k : Fin (m + 1), ∃ φ : Vert m → ℝ, ∀ v μ, InCube n v → v k = n → μ ≠ k →
      v μ < n → A v μ = φ (shift v μ) - φ v := fun k =>
    face_potential A k n fun v μ ν hμν hμk hνk hv hvk hvμ hvν =>
      hB v μ ν hμν hv hvμ hvν ⟨k, hμk.symm, hνk.symm, Or.inr hvk⟩
  choose pL hpL using hL
  choose pU hpU using hU
  choose j0 hj0 using exists_ne_fin hm1
  -- bottom faces, normalized at the origin
  obtain ⟨φL, hφL, hφL0⟩ : ∃ φL : Fin (m + 1) → Vert m → ℝ,
      (∀ k v μ, InCube n v → v k = 0 → μ ≠ k → v μ < n →
        A v μ = φL k (shift v μ) - φL k v) ∧ ∀ k, φL k 0 = 0 :=
    ⟨fun k v => pL k v - pL k 0, fun k v μ hv hvk hμ hvμ => by
      show A v μ = (pL k (shift v μ) - pL k 0) - (pL k v - pL k 0)
      rw [hpL k v μ hv hvk hμ hvμ]
      ring, fun k => sub_self _⟩
  have hLL : ∀ j k (v : Vert m), InCube n v → v j = 0 → v k = 0 → φL j v = φL k v := by
    intro j k v hv hvj hvk
    by_cases hjk : j = k
    · rw [hjk]
    · have hpt : Function.update (Function.update (0 : Vert m) k 0) j 0 = 0 := by
        funext i
        simp [Function.update_apply]
      have h0 : φL k (Function.update (Function.update 0 k 0) j 0) =
          φL j (Function.update (Function.update 0 k 0) j 0) := by
        rw [hpt, hφL0, hφL0]
      exact (agree_on_pair hjk (φL k) (φL j) (hφL k) (hφL j) h0 hv hvk hvj).symm
  have ek_j : ∀ k j : Fin (m + 1), j ≠ k → Function.update (0 : Vert m) k n j = 0 :=
    fun k j h => by simp [Function.update_of_ne h]
  have ek_in : ∀ k : Fin (m + 1), InCube n (Function.update (0 : Vert m) k n) := fun k i => by
    rw [Function.update_apply]
    split_ifs <;> simp
  -- top faces, normalized at `n e_k` against a bottom face
  obtain ⟨φU, hφU, hφU0⟩ : ∃ φU : Fin (m + 1) → Vert m → ℝ,
      (∀ k v μ, InCube n v → v k = n → μ ≠ k → v μ < n →
        A v μ = φU k (shift v μ) - φU k v) ∧
      ∀ k, φU k (Function.update 0 k n) = φL (j0 k) (Function.update 0 k n) :=
    ⟨fun k v => pU k v - pU k (Function.update 0 k n) + φL (j0 k) (Function.update 0 k n),
      fun k v μ hv hvk hμ hvμ => by
        show A v μ = (pU k (shift v μ) - pU k (Function.update 0 k n)
            + φL (j0 k) (Function.update 0 k n))
          - (pU k v - pU k (Function.update 0 k n) + φL (j0 k) (Function.update 0 k n))
        rw [hpU k v μ hv hvk hμ hvμ]
        ring,
      fun k => by
        show pU k _ - pU k _ + _ = _
        ring⟩
  have hUL : ∀ k j (v : Vert m), j ≠ k → InCube n v → v k = n → v j = 0 →
      φU k v = φL j v := by
    intro k j v hjk hv hvk hvj
    have hpt : Function.update (Function.update (0 : Vert m) k n) j 0 =
        Function.update (0 : Vert m) k n := by
      funext i
      by_cases hij : i = j
      · subst hij
        simp [Function.update_of_ne hjk]
      · rw [Function.update_of_ne hij]
    have h0 : φU k (Function.update (Function.update 0 k n) j 0) =
        φL j (Function.update (Function.update 0 k n) j 0) := by
      rw [hpt, hφU0]
      exact hLL _ _ _ (ek_in k) (ek_j k _ (hj0 k)) (ek_j k j hjk)
    exact agree_on_pair hjk (φU k) (φL j) (hφU k) (hφL j) h0 hv hvk hvj
  have hUU : ∀ j k (v : Vert m), j ≠ k → InCube n v → v k = n → v j = n →
      φU k v = φU j v := by
    intro j k v hjk hv hvk hvj
    obtain ⟨i, hij, hik⟩ := exists_third hm j k
    obtain ⟨q, hq⟩ : ∃ q : Vert m, q = Function.update (Function.update (0 : Vert m) k n) j n :=
      ⟨_, rfl⟩
    have hqk : q k = n := by rw [hq, Function.update_of_ne hjk.symm, Function.update_self]
    have hqj : q j = n := by rw [hq, Function.update_self]
    have hqi : q i = 0 := by simp [hq, Function.update_of_ne hij, Function.update_of_ne hik]
    have hqin : InCube n q := by
      intro l
      rw [hq, Function.update_apply, Function.update_apply]
      split_ifs <;> simp
    have h0 : φU k q = φU j q := by
      rw [hUL k i q hik hqin hqk hqi, hUL j i q hij hqin hqj hqi]
    rw [hq] at h0
    exact agree_on_pair hjk (φU k) (φU j) (hφU k) (hφU j) h0 hv hvk hvj
  -- glue
  refine ⟨glue n φL φU, fun v μ hl hb => ?_⟩
  obtain ⟨k, hkμ, hk⟩ := boundary_link_face hm1 hl hb
  have hn : 1 ≤ n := by
    have := hl.2
    omega
  have hsk : shift v μ k = v k := by simp [shift_apply, hkμ]
  have hsin := inCube_shift hl.1 hl.2
  rcases hk with hk0 | hkn
  · rw [glue_zero hLL hsin (hsk.trans hk0), glue_zero hLL hl.1 hk0]
    exact hφL k v μ hl.1 hk0 hkμ.symm hl.2
  · rw [glue_top hUL hUU hn hsin (hsk.trans hkn), glue_top hUL hUU hn hl.1 hkn]
    exact hφU k v μ hl.1 hkn hkμ.symm hl.2

/-! ## `BoundaryExact` and the unconditional factorization -/

theorem extendB_bdry (b : BLink m n → ℝ) (l : BLink m n) :
    extendB b (toNat l.1.1) l.1.2 = b l := by
  have h : InCube n (toNat l.1.1) ∧ (IsLink n (toNat l.1.1) l.1.2 ∧
      IsBoundary n (toNat l.1.1) l.1.2) := ⟨toNat_inCube _, l.2⟩
  simp only [extendB, dif_pos h]
  all_goals exact congrArg b (Subtype.ext (Prod.ext (funext fun i => Fin.ext rfl) rfl))

/-- **Discrete `H¹(∂ cube) = 0` for `d ≥ 3`:** zero boundary flux means boundary gauge. -/
theorem boundaryExact (hm : 2 ≤ m) : BoundaryExact m n := by
  intro b hb
  rw [LinearMap.mem_ker] at hb
  have hB : ∀ v μ ν, μ < ν → InCube n v → v μ < n → v ν < n →
      (∃ k, k ≠ μ ∧ k ≠ ν ∧ (v k = 0 ∨ v k = n)) → curl (extendB b) v μ ν = 0 := by
    rintro v μ ν hμν hv hvμ hvν ⟨k, hkμ, hkν, hk⟩
    have hsμ : shift v μ k = v k := by simp [shift_apply, hkμ]
    have hsν : shift v ν k = v k := by simp [shift_apply, hkν]
    have b1 : IsBoundary n v μ := isBoundary_of_coord hkμ.symm hk
    have b2 : IsBoundary n (shift v μ) ν := isBoundary_of_coord hkν.symm (by rw [hsμ]; exact hk)
    have b3 : IsBoundary n (shift v ν) μ := isBoundary_of_coord hkμ.symm (by rw [hsν]; exact hk)
    have b4 : IsBoundary n v ν := isBoundary_of_coord hkν.symm hk
    exact congrFun hb ⟨⟨(fun i => ⟨v i, Nat.lt_succ_of_le (hv i)⟩, μ, ν), hμν, hvμ, hvν⟩,
      b1, b2, b3, b4⟩
  obtain ⟨Φ, hΦ⟩ := boundary_potential hm (extendB b) hB
  refine LinearMap.mem_range.2 ⟨Φ, ?_⟩
  funext l
  show grad Φ (toNat l.1.1) l.1.2 = b l
  rw [grad, ← hΦ _ _ l.2.1 l.2.2, extendB_bdry]

/-- **The Maxwell response factors through the boundary fluxes** (`d ≥ 3`), with
no extra hypothesis. -/
theorem response_factors_of_dim (hm : 2 ≤ m) :
    ∃ K : (BPlaq m n → ℝ) →ₗ[ℝ] (Plaq m n → ℝ), K ∘ₗ Dpartial = Matrix.toLin' (R m n) :=
  response_factors (by omega) (boundaryExact hm)

end YangMillsMassGap.Cube
