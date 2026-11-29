import Mathlib

/-!
# Combinatorics of the cube `{0, …, n}^(m+1)`

Vertices (natural coordinates), oriented links `(v, μ)`, plaquettes
`(v, μ, ν)` with `μ < ν`, and the partition of links into

* `B` — boundary links (neither endpoint interior),
* `T` — the axial forest (vertical trees rooted on the face `x_last = 0`),
* `I` — free links: all the other links of the cube.

`forest_not_boundary` shows `T ∩ B = ∅`; `link_trichotomy` shows every link
lies in `B`, `T` or `I`. The axial direction is `Fin.last m`.
-/

set_option autoImplicit false

namespace YangMillsMassGap.Cube

variable {m : ℕ}

/-- Vertices with natural coordinates. -/
abbrev Vert (m : ℕ) := Fin (m + 1) → ℕ

/-- `v + e_μ`. -/
def shift (v : Vert m) (μ : Fin (m + 1)) : Vert m := v + Pi.single μ 1

@[simp] theorem shift_apply (v : Vert m) (μ i : Fin (m + 1)) :
    shift v μ i = v i + if i = μ then 1 else 0 := by
  simp [shift, Pi.single_apply]

def InCube (n : ℕ) (v : Vert m) : Prop := ∀ i, v i ≤ n

def Interior (n : ℕ) (v : Vert m) : Prop := ∀ i, 0 < v i ∧ v i < n

/-- `(v, μ)` is a link of the cube. -/
def IsLink (n : ℕ) (v : Vert m) (μ : Fin (m + 1)) : Prop := InCube n v ∧ v μ < n

/-- Boundary link: neither endpoint is interior. -/
def IsBoundary (n : ℕ) (v : Vert m) (μ : Fin (m + 1)) : Prop :=
  ¬ Interior n v ∧ ¬ Interior n (shift v μ)

/-- Axial forest link. -/
def IsForest (n : ℕ) (v : Vert m) (μ : Fin (m + 1)) : Prop :=
  μ = Fin.last m ∧ (∀ i, i ≠ Fin.last m → 0 < v i ∧ v i < n) ∧ v (Fin.last m) + 1 < n

/-- Curl of a 1-form on the plaquette at `v` in the `(μ, ν)` plane. -/
def curl (A : Vert m → Fin (m + 1) → ℝ) (v : Vert m) (μ ν : Fin (m + 1)) : ℝ :=
  A v μ + A (shift v μ) ν - A (shift v ν) μ - A v ν

/-- Closed 1-form on the cube. -/
def Closed (n : ℕ) (A : Vert m → Fin (m + 1) → ℝ) : Prop :=
  ∀ v μ ν, μ < ν → InCube n v → v μ < n → v ν < n → curl A v μ ν = 0

/-- Free link: a link of the cube that is neither in `B` nor in `T`. -/
def IsFree (n : ℕ) (v : Vert m) (μ : Fin (m + 1)) : Prop :=
  IsLink n v μ ∧ ¬ IsBoundary n v μ ∧ ¬ IsForest n v μ

/-- Plaquette of the cube: base vertex `v`, plane `μ < ν`. -/
def IsPlaq (n : ℕ) (v : Vert m) (μ ν : Fin (m + 1)) : Prop :=
  μ < ν ∧ InCube n v ∧ v μ < n ∧ v ν < n

variable {n : ℕ}

/-- Forest links are not boundary links: their upper endpoint is interior. -/
theorem forest_not_boundary {v : Vert m} {μ : Fin (m + 1)} (hf : IsForest n v μ) :
    ¬ IsBoundary n v μ := by
  obtain ⟨rfl, htr, hlt⟩ := hf
  rintro ⟨-, hs⟩
  apply hs
  intro i
  by_cases hi : i = Fin.last m
  · subst hi
    rw [shift_apply, if_pos rfl]
    omega
  · rw [shift_apply, if_neg hi, add_zero]
    exact htr i hi

/-- Every link lies in `B`, `T` or `I`. -/
theorem link_trichotomy {v : Vert m} {μ : Fin (m + 1)} (hl : IsLink n v μ) :
    IsBoundary n v μ ∨ IsForest n v μ ∨ IsFree n v μ := by
  by_cases hb : IsBoundary n v μ
  · exact Or.inl hb
  by_cases hf : IsForest n v μ
  · exact Or.inr (Or.inl hf)
  exact Or.inr (Or.inr ⟨hl, hb, hf⟩)

end YangMillsMassGap.Cube
