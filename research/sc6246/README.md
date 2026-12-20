# SC6246: explicit strong-coupling bound on the thermal doubling defect (4D periodic SU(2) Wilson LGT)

Version 1.1, 16 December 2026. DOI: [10.5281/zenodo.25303933](https://doi.org/10.5281/zenodo.25303933).

**Statement.** Use the Wilson action exp[-β Σ_p (1 - ½ Re tr U_p)] with β = 4/g² and probability Haar measure, on periodic tori. Define

    D(β, L) = 2 log Z(L × (2L)³) − log Z((2L)⁴).

For 0 ≤ β ≤ 0.6246 and every integer L ≥ 8,

    |D(β, L)| ≤ 983 370 240 · L⁴ · exp(−(⌊L/4⌋ − 1)/10⁵).

Consequences:
- |D(β, L)| < 10⁻⁴ for every L ≥ 4·10⁷, and |D(β, L)| < 8.34·10⁻¹⁵⁹ for every L ≥ 2²⁸.
- **Lattice gap on large cubes.** The Wilson transfer matrix on the periodic spatial torus (2L)³ has a simple top eigenvalue and spectral gap ≥ 2.1·10⁻⁶ (lattice units) for every L ≥ 2²⁸, with liminf ≥ 2.5·10⁻⁶.

**Scope.**
- This is a finite-volume thermal quantity at fixed strong coupling.
- The gap bound holds only for even cubic spatial tori of side ≥ 2²⁹. It is a lattice gap, not a continuum gap.
- It says nothing about weak coupling or the continuum limit.
- It is not a claim about the Yang–Mills mass gap problem.
- It is not peer reviewed. It was developed with extensive AI assistance and has had only an internal audit.

## Contents

| Path | What it is |
|---|---|
| `paper/sc6246.tex`, `paper/sc6246.pdf` | Self-contained article: statement, full proof, literature, limitations |
| `certificates/` | The load-bearing programs and their recorded outputs (exact rational arithmetic, walk counts) |
| `independent_checks/` | Independent recounts by different algorithms (no Boost needed), CRT post-processing, float cross-check |
| `consequences/` | Exact checks of Corollaries 1.3 (size 4·10⁷) and 1.4 (gap) |
| `reproduce.sh` | Runs every check that needs only Python 3 and a C++17 compiler |
| `MANIFEST.sha256` | SHA-256 of every file |

## Reproduce

    sha256sum -c MANIFEST.sha256        # macOS: shasum -a 256 -c MANIFEST.sha256
    ./reproduce.sh

The Python scripts use only the standard library and are run with `python3 -I`.

The full certificate run (`sc6246.py`) takes under a second, and the transport interval check about 30 s. The independent recount up to walk length 60 takes about 2 minutes on a laptop; `reproduce.sh` takes about 3 minutes in total.

`count44_torus16.cpp` and `count60_torus16.cpp` need the header-only Boost library (`uint256_t`). Their outputs (`counts44.txt`, `counts60.txt`, `moments*.txt`) are reproduced exactly, without Boost, by `independent_checks/c60.cpp` and `n60_all_labels.cpp` together with the CRT scripts.

## Where to look hardest

See §12 of the paper.
1. Margins. The cavity positivity has 2.1·10⁻⁴ relative slack, and Q = 0.99436 < 0.999.
2. The response inequality (Prop. 6.6). A fallback certifies β ≤ 0.6243 (`sc6246.py --fallback`).
3. Exactness of the loop-gas representation (Prop. 5.2).
4. Identity of the reference measure for both tori.
5. Covering majorants for walk lengths 30–60.

## Relation to prior work

The same quantity, the derivative identity and the local-box reduction appear in Bhattacharjee et al. (Preprints.org 202611.1282), with a bound for β_W < 0.3609. Rajabu (12 Dec 2026) bounds log R_t = D for β ≤ 0.45. No priority is claimed for the quantity or the reduction. The new ingredient is the contraction mechanism, which reaches β ≤ 0.6246 for L ≥ 2²⁸.

## License

- Article (`paper/`): CC-BY-4.0, see `LICENSE-CC-BY-4.0.txt`.
- Code (`certificates/`, `independent_checks/`, `consequences/`, `reproduce.sh`): MIT, see `LICENSE-MIT.txt`.
