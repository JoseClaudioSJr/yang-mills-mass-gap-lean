import YangMillsMassGap.MaxwellUniformField

/-!
# G2-B: the uniform field is the Maxwell minimizer for its own boundary data

Cube `{0, …, n}^(m+1)`, Maxwell energy `E(A) = ∑_{plaquettes} (curl A)²`.
For every 1-form `A` agreeing with the linear potential `A_ν = x_μ` on the
boundary links,

  `E(A) = E(linPot) + E(A − linPot)`                        (`energy_eq`)

because the cross term `∑_p curl(linPot)_p · curl(B)_p = ∑_{(μν)-plaquettes} curl B`
vanishes when `B` vanishes on boundary links (`sum_curl_eq_zero`): this is the
discrete Euler–Lagrange equation `d*F = 0`, summed by parts (`telescope`).

Consequences, with no gauge fixing:
* `energy_linPot_le`: the linear potential minimizes the energy;
* `minimizer_curl`: **every** minimizer with these boundary links has exactly the
  uniform field `F_{μν} = 1` on every plaquette of the cube.

The Gaussian (Maxwell) conditional mean given the boundary links is such a
minimizer; this identification of the mean with the minimizer of the quadratic
form is standard but not formalized here. With it, `minimizer_curl` is the
`hmode` hypothesis of `SignedKernel.no_positive_drift_of_witness`.
-/

set_option autoImplicit false

namespace YangMillsMassGap.Cube

variable {m : ℕ} {n : ℕ}

/-- The vertices of the cube, as a finset. -/
def box (n : ℕ) : Finset (Vert m) := Fintype.piFinset fun _ => Finset.range (n + 1)

theorem mem_box {v : Vert m} : v ∈ box n ↔ InCube n v := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_range, InCube, Nat.lt_succ_iff]

/-- Sum of a plaquette function over the plaquettes `(v, α, β)`, `α < β`, of the cube. -/
def plaqSum (n : ℕ) (F : Vert m → Fin (m + 1) → Fin (m + 1) → ℝ) : ℝ :=
  ∑ v ∈ box n, ∑ α, ∑ β, if α < β ∧ v α < n ∧ v β < n then F v α β else 0

/-- Maxwell energy on the cube. -/
def energy (n : ℕ) (A : Vert m → Fin (m + 1) → ℝ) : ℝ :=
  plaqSum n fun v α β => (curl A v α β) ^ 2

theorem plaqSum_add (F G : Vert m → Fin (m + 1) → Fin (m + 1) → ℝ) :
    plaqSum n (fun v α β => F v α β + G v α β) = plaqSum n F + plaqSum n G := by
  unfold plaqSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> ring

theorem plaqSum_mul_left (c : ℝ) (F : Vert m → Fin (m + 1) → Fin (m + 1) → ℝ) :
    plaqSum n (fun v α β => c * F v α β) = c * plaqSum n F := by
  unfold plaqSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> ring

theorem energy_nonneg (A : Vert m → Fin (m + 1) → ℝ) : 0 ≤ energy n A := by
  unfold energy plaqSum
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity

theorem inCube_shift {v : Vert m} {β : Fin (m + 1)} (hv : InCube n v) (h : v β < n) :
    InCube n (shift v β) := by
  intro i
  have := hv i
  rw [shift_apply]
  split_ifs with hi
  · subst hi
    omega
  · omega

/-- A link in direction `α` whose base has `β`-coordinate `0` or `n` is a boundary link. -/
theorem isBoundary_of_coord {v : Vert m} {α β : Fin (m + 1)} (hαβ : α ≠ β)
    (h : v β = 0 ∨ v β = n) : IsBoundary n v α := by
  have hs : shift v α β = v β := by simp [shift_apply, hαβ.symm]
  constructor
  · intro hI
    have := hI β
    omega
  · intro hI
    have := hI β
    rw [hs] at this
    omega

/-- **Summation by parts in direction `β`.** -/
theorem telescope {α β : Fin (m + 1)} (hαβ : α ≠ β) (g : Vert m → ℝ)
    (h0 : ∀ v, InCube n v → v α < n → v β = 0 → g v = 0)
    (hn : ∀ v, InCube n v → v α < n → v β = n → g v = 0) :
    ∑ v ∈ box n, (if v α < n ∧ v β < n then g (shift v β) else 0) =
      ∑ v ∈ box n, (if v α < n ∧ v β < n then g v else 0) := by
  have e1 : ∀ v : Vert m, shift v β α = v α := fun v => by simp [shift_apply, hαβ]
  have e2 : ∀ v : Vert m, shift v β β = v β + 1 := fun v => by simp [shift_apply]
  refine Finset.sum_bij_ne_zero (fun v _ _ => shift v β) ?_ ?_ ?_ ?_
  · intro v hv hf
    have hP : v α < n ∧ v β < n := by
      by_contra h
      exact hf (if_neg h)
    exact mem_box.2 (inCube_shift (mem_box.1 hv) hP.2)
  · intro v₁ _ _ v₂ _ _ h
    funext i
    have := congrFun h i
    simp only [shift_apply] at this
    split_ifs at this <;> omega
  · intro w hw hg
    have hP : w α < n ∧ w β < n := by
      by_contra h
      exact hg (if_neg h)
    have hgw : g w ≠ 0 := fun h => hg (by rw [if_pos hP, h])
    have hw' := mem_box.1 hw
    have hβ : w β ≠ 0 := fun h => hgw (h0 w hw' hP.1 h)
    have hshift : shift (Function.update w β (w β - 1)) β = w := by
      funext i
      simp only [shift_apply, Function.update_apply]
      split_ifs with h1
      · rw [h1]
        omega
      · omega
    have hua : Function.update w β (w β - 1) α = w α := Function.update_of_ne hαβ _ _
    have hub : Function.update w β (w β - 1) β = w β - 1 := Function.update_self _ _ _
    have c1 : Function.update w β (w β - 1) α < n := by rw [hua]; exact hP.1
    have c2 : Function.update w β (w β - 1) β < n := by rw [hub]; omega
    refine ⟨Function.update w β (w β - 1), ?_, ?_, hshift⟩
    · rw [mem_box]
      intro i
      have := hw' i
      rw [Function.update_apply]
      split_ifs with h1
      · subst h1
        omega
      · omega
    · rw [hshift, if_pos (And.intro c1 c2)]
      exact hgw
  · intro v hv hf
    have hP : v α < n ∧ v β < n := by
      by_contra h
      exact hf (if_neg h)
    rw [if_pos hP]
    have c1 : shift v β α < n := by rw [e1]; exact hP.1
    by_cases hl : v β + 1 < n
    · have c2 : shift v β β < n := by rw [e2]; exact hl
      rw [if_pos (And.intro c1 c2)]
    · have c2 : ¬(shift v β α < n ∧ shift v β β < n) := by
        rintro ⟨-, h⟩
        rw [e2] at h
        exact hl h
      rw [if_neg c2]
      exact hn _ (inCube_shift (mem_box.1 hv) hP.2) c1 (by rw [e2]; omega)

/-- **Discrete Euler–Lagrange equation, summed:** for `B` vanishing on boundary
links, the total curl over the `(μ, ν)`-plaquettes vanishes. -/
theorem sum_curl_eq_zero {μ ν : Fin (m + 1)} (hμν : μ < ν) (B : Vert m → Fin (m + 1) → ℝ)
    (hB : ∀ v κ, IsLink n v κ → IsBoundary n v κ → B v κ = 0) :
    ∑ v ∈ box n, (if v μ < n ∧ v ν < n then curl B v μ ν else 0) = 0 := by
  have hne : μ ≠ ν := hμν.ne
  have hsplit : ∀ v : Vert m, (if v μ < n ∧ v ν < n then curl B v μ ν else 0) =
      (if v μ < n ∧ v ν < n then B v μ else 0)
        + (if v ν < n ∧ v μ < n then B (shift v μ) ν else 0)
        - (if v μ < n ∧ v ν < n then B (shift v ν) μ else 0)
        - (if v ν < n ∧ v μ < n then B v ν else 0) := by
    intro v
    unfold curl
    by_cases h1 : v μ < n <;> by_cases h2 : v ν < n <;> simp [h1, h2]
  have t1 := telescope (n := n) hne (fun v => B v μ)
    (fun v hv hvα hvβ => hB v μ ⟨hv, hvα⟩ (isBoundary_of_coord hne (Or.inl hvβ)))
    (fun v hv hvα hvβ => hB v μ ⟨hv, hvα⟩ (isBoundary_of_coord hne (Or.inr hvβ)))
  have t2 := telescope (n := n) hne.symm (fun v => B v ν)
    (fun v hv hvα hvβ => hB v ν ⟨hv, hvα⟩ (isBoundary_of_coord hne.symm (Or.inl hvβ)))
    (fun v hv hvα hvβ => hB v ν ⟨hv, hvα⟩ (isBoundary_of_coord hne.symm (Or.inr hvβ)))
  rw [Finset.sum_congr rfl fun v _ => hsplit v, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, t1, t2]
  ring

/-- The cross term reduces to the total curl over the `(μ, ν)`-plaquettes. -/
theorem plaqSum_linPot_mul {μ ν : Fin (m + 1)} (hμν : μ < ν) (B : Vert m → Fin (m + 1) → ℝ) :
    plaqSum n (fun v α β => curl (linPot μ ν) v α β * curl B v α β) =
      ∑ v ∈ box n, (if v μ < n ∧ v ν < n then curl B v μ ν else 0) := by
  unfold plaqSum
  beta_reduce
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_eq_single μ]
  · rw [Fintype.sum_eq_single ν]
    · rw [curl_linPot_self hμν, one_mul]
      by_cases h : v μ < n ∧ v ν < n
      · rw [if_pos (And.intro hμν h), if_pos h]
      · have h' : ¬(μ < ν ∧ v μ < n ∧ v ν < n) := fun h' => h h'.2
        rw [if_neg h', if_neg h]
    · intro β hβ
      by_cases h : μ < β ∧ v μ < n ∧ v β < n
      · have h' : ¬(μ = μ ∧ β = ν) := fun h' => hβ h'.2
        rw [if_pos h, curl_linPot hμν h.1, if_neg h', zero_mul]
      · rw [if_neg h]
  · intro α hα
    refine Finset.sum_eq_zero fun β _ => ?_
    by_cases h : α < β ∧ v α < n ∧ v β < n
    · have h' : ¬(α = μ ∧ β = ν) := fun h' => hα h'.1
      rw [if_pos h, curl_linPot hμν h.1, if_neg h', zero_mul]
    · rw [if_neg h]

theorem curl_split (μ ν : Fin (m + 1)) (A : Vert m → Fin (m + 1) → ℝ) (v : Vert m)
    (α β : Fin (m + 1)) :
    curl A v α β =
      curl (linPot μ ν) v α β + curl (fun w κ => A w κ - linPot μ ν w κ) v α β := by
  simp only [curl]
  ring

/-- **Energy splitting** around the linear potential. -/
theorem energy_eq {μ ν : Fin (m + 1)} (hμν : μ < ν) (A : Vert m → Fin (m + 1) → ℝ)
    (hA : ∀ v κ, IsLink n v κ → IsBoundary n v κ → A v κ = linPot μ ν v κ) :
    energy n A = energy n (linPot μ ν) + energy n (fun w κ => A w κ - linPot μ ν w κ) := by
  have hB : ∀ v κ, IsLink n v κ → IsBoundary n v κ →
      (fun w κ => A w κ - linPot μ ν w κ) v κ = 0 := fun v κ hl hb => by
    show A v κ - linPot μ ν v κ = 0
    rw [hA v κ hl hb, sub_self]
  unfold energy
  calc plaqSum n (fun v α β => (curl A v α β) ^ 2)
      = plaqSum n (fun v α β =>
          ((curl (linPot μ ν) v α β) ^ 2
            + (curl (fun w κ => A w κ - linPot μ ν w κ) v α β) ^ 2)
          + 2 * (curl (linPot μ ν) v α β
            * curl (fun w κ => A w κ - linPot μ ν w κ) v α β)) := by
        congr 1
        funext v α β
        rw [curl_split μ ν A v α β]
        ring
    _ = (plaqSum n (fun v α β => (curl (linPot μ ν) v α β) ^ 2)
          + plaqSum n (fun v α β => (curl (fun w κ => A w κ - linPot μ ν w κ) v α β) ^ 2))
          + 2 * plaqSum n (fun v α β => curl (linPot μ ν) v α β
            * curl (fun w κ => A w κ - linPot μ ν w κ) v α β) := by
        rw [plaqSum_add, plaqSum_add, plaqSum_mul_left]
    _ = plaqSum n (fun v α β => (curl (linPot μ ν) v α β) ^ 2)
          + plaqSum n (fun v α β => (curl (fun w κ => A w κ - linPot μ ν w κ) v α β) ^ 2) := by
        rw [plaqSum_linPot_mul hμν, sum_curl_eq_zero hμν _ hB, mul_zero, add_zero]

/-- **The linear potential minimizes the Maxwell energy for its boundary links.** -/
theorem energy_linPot_le {μ ν : Fin (m + 1)} (hμν : μ < ν) (A : Vert m → Fin (m + 1) → ℝ)
    (hA : ∀ v κ, IsLink n v κ → IsBoundary n v κ → A v κ = linPot μ ν v κ) :
    energy n (linPot μ ν) ≤ energy n A := by
  rw [energy_eq hμν A hA]
  linarith [energy_nonneg (n := n) (fun w κ => A w κ - linPot μ ν w κ)]

/-- Equal energy forces the uniform field on every plaquette. -/
theorem curl_eq_of_energy_eq {μ ν : Fin (m + 1)} (hμν : μ < ν) (A : Vert m → Fin (m + 1) → ℝ)
    (hA : ∀ v κ, IsLink n v κ → IsBoundary n v κ → A v κ = linPot μ ν v κ)
    (hE : energy n A = energy n (linPot μ ν)) {v : Vert m} {α β : Fin (m + 1)}
    (hv : InCube n v) (hαβ : α < β) (hvα : v α < n) (hvβ : v β < n) :
    curl A v α β = if α = μ ∧ β = ν then 1 else 0 := by
  have h0 : energy n (fun w κ => A w κ - linPot μ ν w κ) = 0 := by
    have := energy_eq hμν A hA
    linarith
  unfold energy plaqSum at h0
  have nn3 : ∀ (w : Vert m) (a b : Fin (m + 1)), 0 ≤ (if a < b ∧ w a < n ∧ w b < n then
      (curl (fun w κ => A w κ - linPot μ ν w κ) w a b) ^ 2 else 0) := fun w a b => by
    split_ifs <;> positivity
  have nn2 : ∀ (w : Vert m) (a : Fin (m + 1)), 0 ≤ ∑ b, (if a < b ∧ w a < n ∧ w b < n then
      (curl (fun w κ => A w κ - linPot μ ν w κ) w a b) ^ 2 else 0) := fun w a =>
    Finset.sum_nonneg fun b _ => nn3 w a b
  have nn1 : ∀ w : Vert m, 0 ≤ ∑ a, ∑ b, (if a < b ∧ w a < n ∧ w b < n then
      (curl (fun w κ => A w κ - linPot μ ν w κ) w a b) ^ 2 else 0) := fun w =>
    Finset.sum_nonneg fun a _ => nn2 w a
  have t1 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => nn1 w).1 h0 v (mem_box.2 hv)
  have t2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => nn2 v a).1 t1 α (Finset.mem_univ _)
  have t3 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => nn3 v α b).1 t2 β (Finset.mem_univ _)
  rw [if_pos ⟨hαβ, hvα, hvβ⟩] at t3
  have hc := (pow_eq_zero_iff two_ne_zero).1 t3
  rw [curl_split μ ν A v α β, hc, add_zero, curl_linPot hμν hαβ]

/-- **Every energy minimizer with the boundary links of the uniform field has
exactly the uniform field** `F_{μν} = 1` on every plaquette of the cube. -/
theorem minimizer_curl {μ ν : Fin (m + 1)} (hμν : μ < ν) (A : Vert m → Fin (m + 1) → ℝ)
    (hA : ∀ v κ, IsLink n v κ → IsBoundary n v κ → A v κ = linPot μ ν v κ)
    (hmin : ∀ A' : Vert m → Fin (m + 1) → ℝ,
      (∀ v κ, IsLink n v κ → IsBoundary n v κ → A' v κ = linPot μ ν v κ) →
        energy n A ≤ energy n A')
    {v : Vert m} {α β : Fin (m + 1)} (hv : InCube n v) (hαβ : α < β) (hvα : v α < n)
    (hvβ : v β < n) :
    curl A v α β = if α = μ ∧ β = ν then 1 else 0 :=
  curl_eq_of_energy_eq hμν A hA
    (le_antisymm (hmin _ fun _ _ _ _ => rfl) (energy_linPot_le hμν A hA)) hv hαβ hvα hvβ

end YangMillsMassGap.Cube
