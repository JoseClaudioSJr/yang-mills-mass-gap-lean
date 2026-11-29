import Mathlib

/-!
# Axial gauge on the cube: a closed 1-form vanishing on `B ∪ T` vanishes

Cube `{0, …, n}^(m+1)` (dimension `d = m + 1 ≥ 2`), vertices with natural
coordinates, last direction `Fin.last m` (the axial direction).

* boundary links `B`: both endpoints are not interior;
* axial forest `T`: axial links `(x', k) → (x', k+1)` with `x'` interior and
  `k + 1 < n` (vertical trees rooted on the face `x_last = 0`);
* a 1-form `A` is closed if its curl vanishes on every plaquette of the cube.

`eq_zero_of_closed`: a closed 1-form vanishing on `B ∪ T` vanishes on every link.
Proof by two inductions, no cohomology:
1. transverse links vanish, height by height in the axial coordinate (only axial
   links below the top are used, and these lie in `T ∪ B`);
2. the top axial links `(x', n-1) → (x', n)`, which are free, vanish by
   induction along the direction `0`, starting from the face `x_0 = 0 ⊂ ∂V`.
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

section Proof

variable {n : ℕ} {A : Vert m → Fin (m + 1) → ℝ}
  (hB : ∀ v μ, IsLink n v μ → IsBoundary n v μ → A v μ = 0)
  (hT : ∀ v μ, IsLink n v μ → IsForest n v μ → A v μ = 0)
  (hC : Closed n A)
include hB

/-- An axial link whose transverse coordinate `i` is on the boundary is in `B`. -/
theorem axial_zero_of_face {v : Vert m} (hv : InCube n v) (hlt : v (Fin.last m) < n)
    {i : Fin (m + 1)} (hi : i ≠ Fin.last m) (hface : ¬ (0 < v i ∧ v i < n)) :
    A v (Fin.last m) = 0 := by
  refine hB v _ ⟨hv, hlt⟩ ⟨fun hI => hface (hI i), fun hI => hface ?_⟩
  have h := hI i
  simpa [shift_apply, hi] using h

include hT

/-- Axial links below the top lie in `T ∪ B`. -/
theorem axial_zero_below_top {v : Vert m} (hv : InCube n v)
    (hlt : v (Fin.last m) + 1 < n) : A v (Fin.last m) = 0 := by
  by_cases h : ∀ i, i ≠ Fin.last m → 0 < v i ∧ v i < n
  · exact hT v _ ⟨hv, by omega⟩ ⟨rfl, h, hlt⟩
  · simp only [not_forall, not_imp] at h
    obtain ⟨i, hi, hface⟩ := h
    exact axial_zero_of_face hB hv (by omega) hi hface

include hC

/-- **First induction:** transverse links vanish at every height. -/
theorem transverse_zero (h : ℕ) :
    ∀ (v : Vert m) (μ : Fin (m + 1)), μ < Fin.last m → v (Fin.last m) = h →
      InCube n v → v μ < n → A v μ = 0 := by
  induction h with
  | zero =>
    intro v μ hμ hvh hv hvμ
    have hne : Fin.last m ≠ μ := (ne_of_lt hμ).symm
    refine hB v μ ⟨hv, hvμ⟩ ⟨fun hI => ?_, fun hI => ?_⟩
    · have := (hI (Fin.last m)).1
      omega
    · have := (hI (Fin.last m)).1
      simp [shift_apply, hne] at this
      omega
  | succ h ih =>
    intro v μ hμ hvh hv hvμ
    have hne : Fin.last m ≠ μ := (ne_of_lt hμ).symm
    by_cases htop : h + 1 = n
    · refine hB v μ ⟨hv, hvμ⟩ ⟨fun hI => ?_, fun hI => ?_⟩
      · have := (hI (Fin.last m)).2
        omega
      · have := (hI (Fin.last m)).2
        simp [shift_apply, hne] at this
        omega
    · have hlast := hv (Fin.last m)
      set w : Vert m := Function.update v (Fin.last m) h with hw
      have hwl : w (Fin.last m) = h := by simp [hw]
      have hwμ : w μ = v μ := by simp [hw, (ne_of_lt hμ)]
      have hwin : InCube n w := by
        intro i
        have := hv i
        simp only [hw, Function.update_apply]
        split_ifs <;> omega
      have hshift : shift w (Fin.last m) = v := by
        funext i
        have := hv i
        simp only [shift_apply, hw, Function.update_apply]
        split_ifs with h1
        · rw [h1]; omega
        · omega
      have hcurl := hC w μ (Fin.last m) hμ hwin (by omega) (by omega)
      unfold curl at hcurl
      rw [hshift] at hcurl
      have h1 : A w μ = 0 := ih w μ hμ hwl hwin (by omega)
      have hsμin : InCube n (shift w μ) := by
        intro i
        have := hwin i
        simp only [shift_apply]
        split_ifs with hiμ
        · rw [hiμ] at this ⊢; omega
        · omega
      have h2 : A (shift w μ) (Fin.last m) = 0 :=
        axial_zero_below_top hB hT hsμin (by simp [shift_apply, hne]; omega)
      have h3 : A w (Fin.last m) = 0 := axial_zero_below_top hB hT hwin (by omega)
      linarith

/-- **Second induction:** the top axial links vanish, by induction along the
direction `0` starting from the face `x_0 = 0`. -/
theorem top_axial_zero (hm : 1 ≤ m) (k : ℕ) :
    ∀ v : Vert m, v ⟨0, by omega⟩ = k → InCube n v → v (Fin.last m) + 1 = n →
      A v (Fin.last m) = 0 := by
  have h0lt : (⟨0, by omega⟩ : Fin (m + 1)) < Fin.last m := by
    rw [Fin.lt_def]
    show 0 < m
    omega
  have h0ne : (⟨0, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := ne_of_lt h0lt
  induction k with
  | zero =>
    intro v hv0 hv htop
    exact axial_zero_of_face hB hv (by omega) h0ne (by omega)
  | succ k ih =>
    intro v hv0 hv htop
    set μ0 : Fin (m + 1) := ⟨0, by omega⟩ with hμ0
    set u : Vert m := Function.update v μ0 k with hu
    have hu0 : u μ0 = k := by simp [hu]
    have hul : u (Fin.last m) = v (Fin.last m) := by simp [hu, h0ne.symm]
    have hk : k < n := by have := hv μ0; omega
    have huin : InCube n u := by
      intro i
      have := hv i
      simp only [hu, Function.update_apply]
      split_ifs <;> omega
    have hshift : shift u μ0 = v := by
      funext i
      have := hv i
      simp only [shift_apply, hu, Function.update_apply]
      split_ifs with h1
      · rw [h1]; omega
      · omega
    have hcurl := hC u μ0 (Fin.last m) h0lt huin (by omega) (by omega)
    unfold curl at hcurl
    rw [hshift] at hcurl
    have h1 : A u μ0 = 0 :=
      transverse_zero hB hT hC (u (Fin.last m)) u μ0 h0lt rfl huin (by omega)
    have hsin : InCube n (shift u (Fin.last m)) := by
      intro i
      have := huin i
      simp only [shift_apply]
      split_ifs with hil
      · rw [hil]; omega
      · omega
    have h2 : A (shift u (Fin.last m)) μ0 = 0 :=
      transverse_zero hB hT hC _ (shift u (Fin.last m)) μ0 h0lt rfl hsin (by simp [shift_apply, h0ne]; omega)
    have h3 : A u (Fin.last m) = 0 := ih u hu0 huin (by omega)
    linarith

/-- **A closed 1-form vanishing on `B ∪ T` vanishes on every link.** -/
theorem eq_zero_of_closed (hm : 1 ≤ m) {v : Vert m} {μ : Fin (m + 1)} (hl : IsLink n v μ) :
    A v μ = 0 := by
  obtain ⟨hv, hvμ⟩ := hl
  by_cases hμ : μ = Fin.last m
  · subst hμ
    by_cases hbelow : v (Fin.last m) + 1 < n
    · exact axial_zero_below_top hB hT hv hbelow
    · exact top_axial_zero hB hT hC hm _ v rfl hv (by omega)
  · exact transverse_zero hB hT hC _ v μ (Fin.lt_last_iff_ne_last.2 hμ) rfl hv hvμ

end Proof

end YangMillsMassGap.Cube
