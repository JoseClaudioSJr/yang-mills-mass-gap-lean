import YangMillsMassGap.CubeGeometry

/-!
# G2-B (Maxwell part): the uniform field

The linear potential `A_ν(x) = x_μ` (all other components zero) has curl

  `curl A v α β = 1` if `(α, β) = (μ, ν)`, and `0` otherwise   (`α < β`, `μ < ν`),

on every plaquette of the lattice: it is the uniform field `F_{μν} = 1`. It solves
the discrete Maxwell equations, so a conditional Gaussian (Maxwell) measure with
these boundary links reproduces it in the mean. That gives the mode needed in
`SignedKernel.no_positive_drift_of_witness`, with `mode` the boundary fluxes of
the uniform field (`|mode| ≤ 1` by `abs_curl_linPot_le_one`). Hence
gauge-invariant plaquette influences cannot satisfy the weighted column
contraction with `ω > 0` (`d ≥ 3`, where the boundary fluxes are inputs).

Proved here: the curl computation and the bound. `MaxwellEulerLagrange` proves
that every energy minimizer with these boundary links has exactly this field.
Not proved (checked numerically in `scripts/maxwell/uniform_field.py`): that the
response, written through the gauge-invariant boundary fluxes, is well defined
(`d ≥ 3`).
-/

set_option autoImplicit false

namespace YangMillsMassGap.Cube

variable {m : ℕ}

/-- Linear potential `A_ν(x) = x_μ`, other components `0`. -/
def linPot (μ ν : Fin (m + 1)) (v : Vert m) (κ : Fin (m + 1)) : ℝ :=
  if κ = ν then (v μ : ℝ) else 0

/-- Curl of the linear potential, for arbitrary directions. -/
theorem curl_linPot_eq (μ ν α β : Fin (m + 1)) (v : Vert m) :
    curl (linPot μ ν) v α β =
      (if β = ν then (1 : ℝ) else 0) * (if μ = α then 1 else 0)
        - (if α = ν then (1 : ℝ) else 0) * (if μ = β then 1 else 0) := by
  simp only [curl, linPot, shift_apply, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  split_ifs <;> ring

/-- **The linear potential is the uniform field `F_{μν} = 1`.** -/
theorem curl_linPot {μ ν α β : Fin (m + 1)} (hμν : μ < ν) (hαβ : α < β) (v : Vert m) :
    curl (linPot μ ν) v α β = if α = μ ∧ β = ν then 1 else 0 := by
  have hno : ¬(α = ν ∧ μ = β) := by
    rintro ⟨rfl, rfl⟩
    exact lt_asymm hμν hαβ
  rw [curl_linPot_eq, ite_zero_mul_ite_zero, ite_zero_mul_ite_zero, if_neg hno, sub_zero,
    mul_one]
  by_cases h : α = μ ∧ β = ν
  · rw [if_pos ⟨h.2, h.1.symm⟩, if_pos h]
  · rw [if_neg fun h' => h ⟨h'.2.symm, h'.1⟩, if_neg h]

/-- The fluxes of the uniform field are bounded by `1`. -/
theorem abs_curl_linPot_le_one {μ ν α β : Fin (m + 1)} (hμν : μ < ν) (hαβ : α < β)
    (v : Vert m) : |curl (linPot μ ν) v α β| ≤ 1 := by
  rw [curl_linPot hμν hαβ]
  split_ifs <;> simp

/-- Value `1` on every `(μ, ν)`-plaquette: the response required in `hmode`. -/
theorem curl_linPot_self {μ ν : Fin (m + 1)} (hμν : μ < ν) (v : Vert m) :
    curl (linPot μ ν) v μ ν = 1 := by
  rw [curl_linPot hμν hμν, if_pos ⟨rfl, rfl⟩]

end YangMillsMassGap.Cube
