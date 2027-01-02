# Yang–Mills mass gap: spectral interface in Lean 4

[![CI](https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25263851.svg)](https://doi.org/10.5281/zenodo.25263851)

*Cite as:* J. C. da Silva Junior, *Yang–Mills mass gap: a Lean 4 reduction to one finite-volume inequality*, Zenodo, [doi:10.5281/zenodo.25263851](https://doi.org/10.5281/zenodo.25263851) (all versions; v0.2.1 is [doi:10.5281/zenodo.25508176](https://doi.org/10.5281/zenodo.25508176)). This is a conditional reduction, not a solution of the problem.
**What this is.** A Lean 4 / Mathlib project that reduces the mass gap of four-dimensional
Yang–Mills theory to an explicit finite-volume condition on the lattice, the **seed**: one
inequality on a ratio of partition functions, required for a family of lattices along the continuum
trajectory (the quantifiers are spelled out below). The reduction is formally verified. The seed is **open**, and **no proof of the mass gap is claimed**.

| | |
|---|---|
| **Proved in Lean** | The bridge "seed ⇒ mass gap": a conditional theorem about the selected phase of the continuum theory, with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). |
| **Open** | The seed on the coupling trajectory of the continuum construction. We believe it contains the core difficulty of the problem. |
| **Not ours** | The existence of the continuum theory (OpenAI's construction, which has no mass gap), the purity theorem behind the current threshold (SYLforge), and the seed idea itself. See [`docs/RELATED_WORK.md`](docs/RELATED_WORK.md). |

## The open inequality

Take Wilson lattice gauge theory with gauge group SU(2) on the periodic box `L × (2L)³`
(time × space). Let `T` be the transfer matrix on the gauge-invariant Hilbert space of the spatial
torus and `Z(t) = Tr Tᵗ`. The defect is

```
D_ret(L) = 2 log Z(L) − log Z(2L) = −log Tr(ρ_L²),    ρ_L = T^L / Tr T^L.
```

**Seed.** On the relevant coupling trajectory, at a scale bounded in physical units, there is an
`L ≥ 256` with

```
D_ret(L) ≤ 0.058
```

(or an `L ≥ 64` with `D_ret(L) ≤ 0.055`).

In words: at temperature `1/L`, in a spatial box of side `2L`, at most about 2.9% of the thermal
weight may sit in excited states.

**The formal hypothesis is a family of such inequalities, not a single one.** For one construction
realizing the upstream specification, `E7SYL.RelaxedSeedG` asks for one `δ ≤ 0.058`, one physical
length `ℓ` and an infinite set of periods such that, for each of these periods and every
sufficiently fine lattice, all four rectangular defects (one for each choice of the short axis) are
`≤ δ` at some lattice scale `b₀ ≥ 256` with `(mesh)·b₀ ≤ ℓ`. The coupling changes with the lattice,
so these are inequalities at infinitely many couplings. The title of the Zenodo record says "one
finite-volume inequality"; it should be read in this sense. The controls and the approaches already
examined are in [`docs/SEED_CHALLENGE.md`](docs/SEED_CHALLENGE.md).

What is known about it:

- **It is hard for a structural reason.** A massless theory has a scale-invariant `D_ret` of
  order 1 (about 1.946 for the free lattice photon). The seed can only hold at a scale where the
  theory has already developed a gap.
- **It holds at very strong coupling, in Lean** (`β ≤ 1/100`, `L = 512`, every gauge group;
  [`bridge/Dob`](bridge/Dob)). This is at fixed lattice spacing and says nothing about the
  continuum trajectory, where the seed is open.
- **The threshold was 0.008 and is now 0.058.** This uses SYLforge's purity theorem, which is
  their result. The Lean formalization is in [`bridge/Purity`](bridge/Purity).
- **Under an external doubling law, 0.15 would suffice.** The law is a theorem of E. Boston III's
  separate Lean development. Here it is only an explicit hypothesis
  (`bridge/Purity/MirrorDoubling.lean`), so the threshold above is unchanged. See
  [`docs/SEED_CHALLENGE.md`](docs/SEED_CHALLENGE.md), §2.

The first two Lean items were compiled from scratch on GitHub's machines. `MirrorDoubling` has been
compiled on the author's machine only. An independent reading of the proofs is still pending.

## Where to read more

- [`docs/STATUS.md`](docs/STATUS.md): what is proved, what is pending audit and what is open, with
  strict labels. This is the up-to-date record.
- [`docs/SEED_CHALLENGE.md`](docs/SEED_CHALLENGE.md): self-contained statement of the open
  inequality. **Contributions on the seed are the most valuable help.**
- [`docs/RELATED_WORK.md`](docs/RELATED_WORK.md): closely related work that predates ours: the
  OpenAI O(4) paper and purity bootstrap, Ursachi's O(3) seed, the 4Y-M programme, Grover,
  rStation, Rajabu and SYLforge. The seed idea is **not** original to this project.
- [`bridge/`](bridge/README.md): formal sources of the bridge, with the verification record in
  [`bridge/VERIFICATION.md`](bridge/VERIFICATION.md).
- [`docs/HISTORY.md`](docs/HISTORY.md): theorem-by-theorem record of the earlier phases of this
  repository (up to 2026-12-01), including the SU(2) strong-coupling chain G5.

## The spectral interface

The top-level library (`YangMillsMassGap/`) is written directly against the public Wightman API
(`PublicTheory.lean`) of OpenAI's construction of four-dimensional quantum Yang–Mills theory
([yang-mills-group/OpenAI-YM-20261028](https://github.com/yang-mills-group/OpenAI-YM-20261028),
commit `3456e5e`). That construction proves existence (Wightman axioms W0–W3 in a selected phase)
but **not** a mass gap. This library does not prove one either: it builds the spectral interface a
proof would plug into.

**Two upstream submissions.** This top-level library uses the submission that the Yang–Mills group
received on 27 October 2026 (archive `OpenAI-YM-20261028`). That is the submission covered by the
group's assessment of 10 November 2026. The bridge in [`bridge/`](bridge/README.md) is stated over
the later submission of 4 November 2026
([yang-mills-group/OpenAI-YM-20261104](https://github.com/yang-mills-group/OpenAI-YM-20261104),
commit `c1bb5a5`), for which the group's index lists a separate summary dated 25 November 2026.
The two public specifications are not identical. One difference that matters here is recorded in
[`docs/STATUS.md`](docs/STATUS.md), limitation 6.

Definitions (`YangMillsMassGap/Gap.lean`):

- `EnergyGap T Δ` — `0 < Δ` and `P({p ≠ 0, p⁰ < Δ}) = 0` (Jaffe–Witten form).
- `MassGap T Δ` — `0 < Δ` and `P({p ≠ 0, p² < Δ²}) = 0` (Lorentz-invariant form).

The repository contains no `sorry` and no `axiom`. CI builds the library and fails unless every
listed theorem depends only on (a subset of) `propext`, `Classical.choice` and `Quot.sound`
(`scripts/check_axioms.sh`, which self-tests that a `sorryAx` dependency is caught).

## How `EnergyGap → MassGap` is proved

1. **Covariance** (`Covariance.lean`): `μ_{U(g)ψ} = ((Λ⁻¹)†)_* μ_ψ`, derived from the public fields
   only (`spectralRepresentation`, `translationCompatibility`, `PoincareAction.composition`,
   `unitary`, `productCoordinates`, `translationCoordinates`). The internal construction proves the
   analogue for its own structure (`YM.Boundary.Action.placed`).
2. **Boosts** (`Boost.lean`): `boostL e t` for a unit spatial direction `e`, built as an element of
   the public `ProperLorentz`. The determinant is `1` because `D(t) = D(t/2)²` and, conjugating by
   the spatial reflection, `D(−t) = D(t)`. Boosts are self-adjoint for the Euclidean inner product.
   `exists_boost_time_lt`: every `p ≠ 0` in the forward cone with `p² < Δ²` is boosted to energy
   `< Δ` (rest frame for timelike `p`, a strong boost for lightlike `p`).
3. **Support argument** (`Equivalence.lean`): `μ_ψ` vanishes off the cone (spectrum condition) and
   off its support. A support point in the cone with `p ≠ 0, p² < Δ²` is boosted into the open set
   `{q ≠ 0, q⁰ < Δ}`, which carries positive `B_*μ_ψ = μ_{U(g)ψ}` mass, contradicting the energy gap.

## Interface for a proof of `Δ > 0`

`energyGap_of_decay` is the hypothesis a constructive argument has to deliver: a family `S` of
vectors whose closed span contains `Ω^⊥`, each with `⟨φ, e^{-tH} φ⟩ ≤ A_φ e^{-Δt}` at one common
rate `Δ > 0` (constants may depend on `φ`). Here `⟨φ, e^{-tH} φ⟩` is written through the spectral
measure (`heat`), since the public API has no operator `e^{-tH}`. Two-point functions of single local
fields are not total in general; on the Euclidean side `S` should come from products of local
observables. Linking `heat` to the Euclidean correlations of the construction (OS reconstruction,
selected phase) is a separate, still open, interface step.

## Lattice side: clustering ⇒ transfer-matrix gap

`ClusteringToGap.lean` is independent of the continuum API. For a bounded self-adjoint `T` (the
reflection-positivity transfer matrix) and a family `D` whose closed span contains `Ω^⊥`, decay
`‖Tⁿ v‖ ≤ C_v rⁿ` (or `⟨v, Tⁿ v⟩ ≤ C_v rⁿ`) at one rate `r` gives `‖T w‖ ≤ r‖w‖` on `Ω^⊥`. Mathlib
has no spectral measure for general bounded self-adjoint operators, so the proof uses
`‖Tv‖^(2^k) ≤ ‖v‖^(2^k-1) ‖T^(2^k) v‖` instead. This is a gap at fixed lattice spacing; it feeds
`EnergyGap` of a continuum theory only through bounds uniform in the spacing and the volume.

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
`YangMillsMassGap/Boost.lean` adapts the boost construction and determinant argument of
`YM/Mink/Boost.lean` from the same source (Apache-2.0), rewritten against the public definitions.
