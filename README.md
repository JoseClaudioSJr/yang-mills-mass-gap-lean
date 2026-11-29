# Yang–Mills mass gap: spectral interface in Lean 4

[![CI](https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean/actions/workflows/ci.yml)

Lean 4 / Mathlib statements and proofs about the **mass gap**, written directly against the public
Wightman API (`PublicTheory.lean`) of OpenAI's construction of four-dimensional quantum Yang–Mills
theory ([yang-mills-group/OpenAI-YM-20261028](https://github.com/yang-mills-group/OpenAI-YM-20261028),
commit `3456e5e`). That construction proves existence (Wightman axioms W0–W3 in a selected phase)
but **not** a mass gap. This project does not prove one either: it builds the spectral interface a
future proof would plug into, and keeps a strict record of what is proved.

## Status

| Result | Statement | Status |
|---|---|---|
| `Spectral.projection_eq_zero_iff` | `P(A) = 0 ↔ ∀ ψ, μ_ψ(A) = 0` | proved |
| `MassGap.energyGap` | W0 → `MassGap T Δ → EnergyGap T Δ` | proved |
| `diagonal_onStates` | W0 → `μ_{U(g)ψ} = ((Λ⁻¹)†)_* μ_ψ` (Poincaré covariance, public axioms only) | proved |
| `EnergyGapToMassGap` | W0–W3 → `EnergyGap T Δ → MassGap T Δ` | open (stated as a `Prop`) |
| `projection_zero_eq_zero_of_orthogonal` | W0 → `ψ ⊥ Ω → P({0}) ψ = 0` (the zero-momentum sector is `ℂΩ`) | proved |
| gap ⇔ exponential decay | `μ_ψ([0,Δ)) = 0 ↔ ⟨ψ, e^{-tH} ψ⟩ ≤ ‖ψ‖² e^{-Δt}` | planned |
| `Δ > 0` for 4D Yang–Mills | Clay problem | **open** |

Definitions (`YangMillsMassGap/Gap.lean`):

- `EnergyGap T Δ` — `0 < Δ` and `P({p ≠ 0, p⁰ < Δ}) = 0` (Jaffe–Witten form).
- `MassGap T Δ` — `0 < Δ` and `P({p ≠ 0, p² < Δ²}) = 0` (Lorentz-invariant form).

The repository contains no `sorry` and no `axiom`. CI builds the library and fails unless every
listed theorem depends only on `propext`, `Classical.choice` and `Quot.sound`
(`scripts/check_axioms.sh`).

## Plan for `EnergyGapToMassGap`

1. ✅ Lorentz covariance of the diagonal measures, `μ_{U(g)ψ} = ((Λ⁻¹)†)_* μ_ψ`
   (`YangMillsMassGap/Covariance.lean`), re-derived from the public fields only. The internal
   construction proves the analogue for its own structure (`YM.Boundary.Action.placed`).
2. A countable family of boosts `Λₙ` with `massLowRegion Δ ∩ cone ⊆ ⋃ₙ Λₙ⁻¹(energyLowRegion Δ)`
   (rest frame for `p² > 0`, strong boosts for lightlike `p ≠ 0`).
3. Conclude `μ_ψ(massLowRegion Δ) ≤ Σₙ μ_{U(Λₙ)ψ}(energyLowRegion Δ) = 0`.

## Build

```sh
lake exe cache get
lake build
bash scripts/check_axioms.sh
```

Lean 4.32.0 and Mathlib `81a5d257`, the same pins as the upstream construction.

## Licence

Project code: MIT (see `LICENSE`). `PublicTheory.lean` is a verbatim copy from
OpenAI-YM-20261028 under Apache-2.0; its licence and notice are in `third_party/OpenAI-YM-20261028/`.
