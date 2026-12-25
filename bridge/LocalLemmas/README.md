# LocalLemmas: (B*) version 1 versus the seed, NA-03, and the end of the local NA line

Research branch `research/bstar-na-local-lemmas`. Not merged. `main`, the frozen modules and the
hypotheses of the main bridge are unchanged. **The seed on the continuum trajectory is still open.**
Scoreboard: **00 · 01 · 01** (unchanged).

No claim of scientific novelty is made for anything here. No literature review was done for these lemmas.

## Unconditional results (Lean 4)

"Unconditional" means that the theorem has no unproved mathematical hypothesis. An implication
between two open statements can be an unconditional theorem; its two sides stay open.

| Theorem | Statement |
|---|---|
| `BStar.defect_rect_le_dyadic_sum` | If the free energy per site is non-increasing in each side, `T ≥ 2`, `m ≥ 1` and `b, c, d ∈ [T, 2^m T]`, then `2F(T,b,c,d) − F(2T,b,c,d) ≤ (bcd/8T³) Σ_{j<m} D(2^j T)/16^j`, with `D(L) = 16F(L⁴) − F((2L)⁴)`. For the Wilson theory the monotonicity is a theorem (`ordSpectralRep_wilson`, `monoSite_of_spectral`). |
| `BStar.logZnorm_le_defect_le` | `log Z_s(T) ≤ 2F(T,s) − F(2T,s) ≤ 2 log Z_s(T)`, where `Z_s(T) = Z(s×T)/λ₀(s)^T` and `λ₀` is the norm of the transfer operator |
| `BStar.bstar_v1_implies_seed` | (B*) at `T ≥ 2` ⇒ the four rectangular defects at `T` are `≤ 0.008` (in fact `≤ 8/(20·96³) < 4.6·10⁻⁷`) |
| `BStar.seed_implies_bstar_v1_scale32` | defects `≤ 0.008` at `L ≥ 2` ⇒ (B*) at `32 L` |
| `BStar.relaxed_seed_implies_bstar_v1` | defects `≤ 0.058` at `L ≥ 256` ⇒ (B*) at `17920 L = 32·560·L`. Uses SYLforge's purity theorem (`bridge/Purity`), credited to SYLforge |
| `NA03.one_link_law`, `NA03.norm_of_le` | given all other links, one SU(2) link has density `e^{p·s}/∫e^{p·s}` on `S³`, with `|p| ≤ 6β` |
| `NA03.one_link_lower` | if `p·s ≤ κ` on `S³`, then `|w|² ∫e^{p·s} ≤ (κ+4) ∫(w·s)² e^{p·s}` |
| `NA03.kernel_indep`, `NA03.no_common_plaquette` | links without a common plaquette are conditionally independent; example `(x,0)` and `(x+e₂,3)` |
| `NA03.na03` | SU(2), torus with all sides `≥ 3`, `β ≥ 0`: `E[1 − ½Re tr(U_pU_qU_p⁻¹U_q⁻¹)] ≥ 3/(3β+2)²` for `p=(x;0,1)`, `q=(x;2,3)` |

The BStar theorems hold for every gauge group `G : UGroup d` and every `β ≥ 0`.

## Conditional reading, and what stays open

- (B*) holds at some scale **if** the seed holds, and conversely. Neither is proved at weak coupling.
- The two statements are equivalent **up to the change of scale** 32 (or 17920), at one fixed coupling.
  They are not equivalent at the same scale.
- Nothing here changes the hypotheses, or the conclusion, of the bridge "seed ⇒ mass gap".

## Conventions of (B*), version 1

Read in the PDF committed by the authors on 12 Nov 2026 (`anaxia-research/4Y-M`, commit `857591f`,
157 pages, sha256 `8b35a46342434bbe4abfcfbc65a9dcea94f93044fac8962a96d37b08ee9ad81b`), Section 1.4,
Theorem 7.56 and Proposition 7.57: integer `T₀ ≥ 3`; spatial sides in `[2T₀, 48T₀)`;
`log Z_s(T₀) ≤ γV(s)`; `y₀ = 2γ(96T₀)³ ≤ 1/20`; `Z_s(T)` divided by the `T`-th power of the leading
eigenvalue of the transfer matrix. The same constants were read in the HTML page of version 1 at
Preprints.org. **Not verified:** that this PDF is byte for byte the PDF of version 1 at Preprints.org,
which we could not download. The authors' repository labels that commit "v5.0.0"; this is their
release number, not version 5 of the preprint. Version 5 of the preprint is not covered here.

Differences of `BStarV1` from the source: `T₀ ≥ 3` and `γ ≥ 0` are not part of the definition (the
converse implication produces both); the coupling is normalised differently, which is immaterial at
one fixed coupling.

## NA-03: which ingredients were needed

- **Bessel inequality.** Mathlib at the pinned revision `81a5d25` has no modified Bessel functions
  `I_ν` (its "Bessel" entries are Bessel's inequality in Hilbert spaces and the Bessel potential). That
  is the exact missing dependency if one wants the statement `I₂(κ)/(κ I₁(κ)) ≥ 1/(κ+4)`. It is not
  assumed: `one_link_lower` proves the integral inequality directly, from the invariance of Haar
  measure. The identification of the integrals with `I₁, I₂` is **not** formalized.
- **Conditional independence.** Proved as a separate theorem, but not used by `na03`, which resamples
  the links `(x,0)` and `(x,2)` one after the other. (Those two links share the plaquette `(x;0,2)`,
  so they are not conditionally independent.)
- **Sides.** `na03` states `≥ 3`, as specified. The proof needs only `≥ 2` (`na03_of_two_le`).

## End of the local NA line

1. **NA-03 also holds in five dimensions, with the constant adapted.** A link lies in at most
   `2(d−1) = 8` plaquettes instead of 6, so the same argument gives
   `E[Q] ≥ 12/(8β+4)² = 3/(4(2β+1)²)`. On paper only: the Lean lattice interface is four-dimensional.
   So NA-03 uses nothing specific to four dimensions.
2. **NA-04 gives statistical concentration, but does not distinguish the relevant physical phases.**
3. **NA-05 does not control colour-singlet states.**
4. **None of these results produces the seed.** NA-03 bounds the expectation of one local observable
   from below. The seed is an upper bound on a ratio of partition functions of large boxes.

Items 2 and 3 record the author's conclusions. NA-04 and NA-05 are not formalized, and their proofs
were not audited in the work on this branch.

## Verification

`.github/workflows/local-lemmas.yml` runs only on this branch. It compiles the two modules and the 52
modules of this repository that they import, with Lean 4.32.0 and the pinned Mathlib. It then checks
forbidden words (`sorry`, `admit`, `axiom`, `native_decide`, …), `#print axioms`
(`bridge/scripts/LocalLemmasAxioms.lean`, 11 theorems) and `leanchecker`. The full `Bridge` workflow
was not run on this branch, and nobody has reviewed these files independently.
