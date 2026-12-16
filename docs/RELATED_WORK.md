# Related work and priority

*Last updated 2026-12-16 (second revision).*

The finite-volume "seed" strategy used in this repository is **not original to this project**. The mechanism, and the idea of applying it to lattice gauge theory, appeared publicly before our work. This page lists the closest work we know of. We make **no priority claim** for the seed idea or for its mechanism.

## Closest work, in chronological order

| Date (2026) | Work | What it contains |
|---|---|---|
| 24 Sep (released 6 Oct) | OpenAI Math Release, family 268, *The periodic spin-one Haldane gap* ([openai/math](https://github.com/openai/math), commit `adc7f12`) | A uniform spectral gap from **two initial purities**: ratios of finite-volume partition functions, propagated by a quadratic recursion. The analytic part was re-derived in expository notes by H. Tasaki ([arXiv:2610.34330](https://arxiv.org/abs/2610.34330)). See also [arXiv:2610.17090](https://arxiv.org/abs/2610.17090). |
| from 17 Oct | D. Bhattacharjee et al., [anaxia-research/4Y-M](https://github.com/anaxia-research/4Y-M) (Lean 4) and Preprints [202611.1282](https://www.preprints.org/manuscript/202611.1282) (v4, 8 Dec) | For four-dimensional SU(2) Yang–Mills, a mass gap in every Wightman continuum limit along the asymptotic-freedom tuning, *given* one finite-volume pressure bound on a box of fixed physical size. That bound is proved at strong coupling. The Lean files cover the finite, algebraic and numerical parts. By the authors' own statement, the continuum limit, reflection positivity and the cluster expansions are not formalized. |
| 21 Oct | A. Ursachi, *The two-dimensional O(3) sigma model: a volume-uniform mass-gap certificate and the one inequality that remains* ([Research Square rs-11440706](https://www.researchsquare.com/article/rs-11440706/v1)) | Applies the family-268 bootstrap to the 2D O(3) model. It reduces the gap to a doubling defect 4 log Z_{L×L} − log Z_{2L×2L} < 0.2239 at some finite L, and requires the criterion to fail for the gapless controls. Section 14 proposes the gauge-theory analogue: a seed computed on small tori, which must fail for the abelian control. |
| from 27 Oct | H. T. Rajabu, series on four-dimensional SU(2) Wilson theory at strong coupling (Zenodo [10.5281/zenodo.24436616](https://doi.org/10.5281/zenodo.24436616), concept DOI 10.5281/zenodo.23691338; Preprint 3, [10.5281/zenodo.24436258](https://doi.org/10.5281/zenodo.24436258)) | Explicit, computer-assisted strong-coupling windows for the Wilson action, in the same normalization β = 4/g² (free boundary or infinite volume): a transfer-matrix gap for β ≤ 0.419 (Preprint 1) and, by a fibre–base decimation, up to β ≤ 0.711 (Part XI). Preprint 3 proves, on paper, that for a Schwinger table with listed properties a mass gap is equivalent to decay of the truncated reflection form. It points out (§6.3, as a heuristic) that a uniform transfer gap on tori leaves the thermal terms uncontrolled. Partial Lean certificates. The author states that the work used AI assistance (Claude) and has not been refereed by a human reader. A further paper on periodic boundary conditions, reportedly defining Z((2t)³,t)²/Z((2t)³,2t), is on Academia.edu; we have not been able to read it. |

Our corresponding steps came later:
- the four-direction doubling recursion D(2L) ≤ 78 D(L)² (5–6 Dec 2026);
- the rectangular seed D_ret ≤ 0.008 (13–14 Dec 2026);
- the formal bridge.

## Background

The general idea is a **finite-size criterion**: a condition checked in a finite box that propagates to a gap in every larger box. It is classical. Examples:
- S. Knabe, J. Stat. Phys. 52 (1988);
- R. L. Dobrushin and S. B. Shlosman (complete analyticity, 1985–87);
- F. Martinelli and E. Olivieri (1994).

For gauge theories, the vortex free energy of G. 't Hooft and of E. T. Tomboulis and L. G. Yaffe is a closely related ratio of partition functions. E. T. Tomboulis ([arXiv:0707.2179](https://arxiv.org/abs/0707.2179)) argued, with an order parameter given by a ratio of two partition functions, that approximate decimations carry SU(2) to strong coupling. K. R. Ito and E. Seiler ([arXiv:0711.4930](https://arxiv.org/abs/0711.4930)) pointed to a missing step. Tomboulis replied in [arXiv:0712.2620](https://arxiv.org/abs/0712.2620). The argument is not generally accepted as a proof.

References for this section:
- S. Knabe, J. Stat. Phys. 52 (1988) 627–638.
- R. L. Dobrushin and S. B. Shlosman, J. Stat. Phys. 46 (1987) 983–1014, and earlier papers (1985).
- F. Martinelli and E. Olivieri, Commun. Math. Phys. 161 (1994) 447–486 and 487–514.
- G. 't Hooft, Nucl. Phys. B 138 (1978) 1.
- E. T. Tomboulis and L. G. Yaffe, Commun. Math. Phys. 100 (1985) 313.
- K. R. Ito and E. Seiler, [arXiv:0901.4246](https://arxiv.org/abs/0901.4246) (PoS Confinement8:034, 2008), a later discussion of the Tomboulis approach.

## How this repository relates to that work

These are observations that have **not been externally reviewed**.

- **The quantities are the same kind of object.** Our D_ret(L) = 2 log Z(L×(2L)³) − log Z((2L)⁴) equals −log Tr ρ², a family-268-type purity in one direction. The 4Y-M pressure bound and Ursachi's doubling defect measure the same thing: the weight of excited states in a finite box.
- **Their hypothesis appears to imply our seed.** Take the cubic window of the 4Y-M hypothesis (B*), and use the elementary bound log Ẑ ≤ D_ret ≤ 2 log Ẑ, where Ẑ is the normalized thermal partition function. Together they give D_ret ≲ 5·10⁻⁷ < 0.008 on the same box. This is a paper argument. Conventions and boundary conditions still have to be checked. The converse holds only after a change of scale and does not cover all the aspect ratios that (B*) needs.
- **The formal coverage differs.** In this repository, the implication "seed ⇒ mass gap of the Wightman theory" is a Lean theorem. It is stated over the continuum construction published by yang-mills-group (commit `c1bb5a5`) and uses only the standard axioms (see `bridge/`). The strong-coupling results here are on paper only.
- **Strong coupling.** Our paper result, D_ret < 0.008 for Wilson SU(2) at β ≤ 0.6246 and large L, concerns a range that 4Y-M lists as open for their criterion. That result has not been reviewed by third parties. We have not checked whether it supplies what their argument needs.
- **The Rajabu ratio.** If Rajabu's periodic ratio is Z((2t)³,t)²/Z((2t)³,2t) on tori periodic in all four directions, its logarithm equals D_ret(t) exactly. Two facts give this: the hypercubic symmetry of the torus, and the fact that numerator and denominator have the same numbers of sites, links and plaquettes, so constant normalizations cancel. We have not read his definition in the original.
- **Strong-coupling windows are not comparable as a single number.** Rajabu's windows, up to 0.711 for free boundary conditions, are larger than our 0.6246, which is not a record. Our result concerns a different quantity: the ratio D_ret on **periodic** tori, thermal terms included, where the line gauge used for free-boundary windows is not available. This is the gap that Rajabu's Preprint 3 (§6.3 and item I5) describes.

None of these works, and not this repository, proves the seed on the weak-coupling trajectory. That is the open problem stated in [SEED_CHALLENGE.md](SEED_CHALLENGE.md).

Corrections to this page are welcome.
