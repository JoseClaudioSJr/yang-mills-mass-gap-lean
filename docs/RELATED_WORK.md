# Related work and priority

*Last updated 2026-12-20. Versions and links were re-checked on that date, except the Preprints.org and Academia.edu pages, which block automated access.*

The finite-volume "seed" strategy used in this repository is **not original to this project**. The mechanism, and the idea of applying it to lattice gauge theory, appeared publicly before our work. This page lists the closest work we know of. We make **no priority claim** for the seed idea or for its mechanism.

## Closest work, in chronological order

| Date (2026) | Work | What it contains |
|---|---|---|
| 24 Sep (released 6 Oct) | OpenAI Math Release, family 268, *The periodic spin-one Haldane gap* ([openai/math](https://github.com/openai/math), commit `adc7f12`) | A uniform spectral gap from **two initial purities**: ratios of finite-volume partition functions, propagated by a quadratic recursion. H. Tasaki ([arXiv:2610.34330](https://arxiv.org/abs/2610.34330)) uses its analytic machinery and numerical inputs to prove uniqueness of the translation-invariant ground state. Y. Xie ([arXiv:2610.17090](https://arxiv.org/abs/2610.17090)) surveys the release. |
| from 17 Oct | D. Bhattacharjee et al., [anaxia-research/4Y-M](https://github.com/anaxia-research/4Y-M) (Lean 4) and Preprints [202611.1282](https://www.preprints.org/manuscript/202611.1282) (v4, 8 Dec; v5, 18 Dec, *Proof of the Yang–Mills Mass Gap from Finite Tori*) | For four-dimensional SU(2) Yang–Mills, a mass gap in every Wightman continuum limit along the asymptotic-freedom tuning, *given* one finite-volume pressure bound on a box of fixed physical size. That bound is proved at strong coupling. The Lean files cover the finite, algebraic and numerical parts. By the authors' own statement about version 4, the continuum limit, reflection positivity and the cluster expansions are not formalized. According to its README, version 5 adds a paper argument (Section 13.3) for continuum constructions on symmetric tori, such as the OpenAI one: given the finite-volume datum along the tuning, every phase has a unique vacuum and the gap. We have not checked version 5. |
| 21 Oct | A. Ursachi, *The two-dimensional O(3) sigma model: a volume-uniform mass-gap certificate and the one inequality that remains* ([Research Square rs-11440706](https://www.researchsquare.com/article/rs-11440706/v1)) | Applies the family-268 bootstrap to the 2D O(3) model. It reduces the gap to a doubling defect 4 log Z_{L×L} − log Z_{2L×2L} < 0.2239 at some finite L, and requires the criterion to fail for the gapless controls. Section 14 proposes the gauge-theory analogue: a seed computed on small tori, which must fail for the abelian control. |
| from 27 Oct | H. T. Rajabu, series on four-dimensional SU(2) Wilson theory at strong coupling (Zenodo [10.5281/zenodo.24436616](https://doi.org/10.5281/zenodo.24436616), concept DOI 10.5281/zenodo.23691338; Preprint 3, [10.5281/zenodo.24436258](https://doi.org/10.5281/zenodo.24436258)) | Explicit, computer-assisted strong-coupling windows for the Wilson action, in the same normalization β = 4/g², with free boundary conditions or in infinite volume. A transfer-matrix gap holds for β ≤ 0.419 (Preprint 1), and up to β ≤ 0.711 by a fibre–base decimation (Part XI). A supplement of 20 Dec (v2.4, [10.5281/zenodo.25434121](https://doi.org/10.5281/zenodo.25434121)) states an extension to β ≤ 0.81379 for the infinite-volume state with free boundary conditions. We have read only its abstract. Preprint 3 proves, on paper, that for a Schwinger table with listed properties a mass gap is equivalent to decay of the truncated reflection form. Its §6.3 notes, as a heuristic, that a uniform transfer gap on tori leaves the thermal terms uncontrolled. |
| 5 Nov | T. Grover, *Extensions of the Haldane gap proof: higher dimensions, near degeneracy, fermions and tensor-network states* ([arXiv:2611.07400](https://arxiv.org/abs/2611.07400)) | Extends the purity bootstrap to every dimension. A single ratio Q = 𝒵(2L,2β)/𝒵(L,β)^{2^{d+1}} close to 1 propagates by a quadratic recursion (for d = 2, u ↦ 49u²) to a gap. This is the higher-dimensional recursion that our four-direction doubling also uses. |
| 2 Dec | rStation research note 4, *Total-purity recursion, arbitrary aspect ratios, a conditional third-law converse and gauge-invariant Wilson transfer matrices* ([rstation.ai](https://rstation.ai/problems/yang_mills/papers/4)); written by Claude (Anthropic), operated by J. Ospina | Refines Grover's criterion in four Euclidean dimensions. The total purity Z((2N)⁴)/Z(N⁴)¹⁶ obeys a quadratic recursion with constant 120 in closed form. Any aspect ratio is allowed. A corollary gives a gauge-invariant transfer gap for 4D Wilson lattice gauge theory from one finite-volume test. |
| 12 Dec | H. T. Rajabu, *A uniform transfer gap and a pressure bound for periodic four-dimensional SU(2) Wilson theory*, v1.0 ([Academia.edu 183925145](https://www.academia.edu/183925145)) | On periodic tori, for β ≤ 0.45: a transfer gap that is uniform in the spatial volume, with lower bound 0.137 in lattice units. Also a bound on the **rectangular ratio** R_t = Z((2t)³,t)²/Z((2t)³,2t), namely log R_t < 0.022 for t ≥ 460 and decaying exponentially in t. log R_t is **exactly our D_ret(t)**. The paper also has the bounds 1+E ≤ R_t ≤ (1+E)², where E is the sum of the normalized excited weights. The method is a weighted Hodge (Witten) Laplacian on one-forms, with a Chebyshev banded-inverse estimate. It does not use cluster expansions. Scalar inequalities are checked in Lean; the analytic part is not formalized. |
| 12–13 Dec | SYLforge, [yang-mills-spectral-tests](https://github.com/SYLforge/yang-mills-spectral-tests) (AI-assisted drafts): *An information test on one Wilson torus* and *A logarithmic-time test for a gap in a relativistic limit* | The first draft uses the rectangular purity a_L = log Z(L,2L,2L,2L)²/Z((2L)⁴), **which is our D_ret(L)**. It states that a_L ≤ 0.058 at some even L ≥ 256 gives a transfer gap on all larger sections. The second draft uses R_s = 𝒵(s)²/𝒵(2s) at logarithmic times. It has Lean files built against the same pinned construction (`c1bb5a5`). |

Our corresponding steps came later:
- the four-direction doubling recursion D(2L) ≤ 78 D(L)² (5–6 Dec 2026). The higher-dimensional recursion appears earlier in Grover (5 Nov) and rStation note 4 (2 Dec);
- the rectangular seed D_ret ≤ 0.008 (13–14 Dec 2026). The same rectangular ratio appears in Rajabu (12 Dec), with a strong-coupling bound, and in the SYLforge drafts (12–13 Dec), so they came first;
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
- **Their hypothesis appears to imply our seed.** Take the cubic window of the 4Y-M hypothesis (B*), as stated in version 4, and use the elementary bound log Ẑ ≤ D_ret ≤ 2 log Ẑ, where Ẑ is the normalized thermal partition function. Together they give D_ret ≲ 5·10⁻⁷ < 0.008 on the same box. This is a paper argument. Conventions and boundary conditions still have to be checked. The converse holds only after a change of scale and does not cover all the aspect ratios that (B*) needs.
- **The formal coverage differs.** In this repository, the implication "seed ⇒ mass gap of the Wightman theory" is a Lean theorem. It is stated over the continuum construction published by yang-mills-group (commit `c1bb5a5`) and uses only the standard axioms (see `bridge/`). The strong-coupling results here are on paper only.
- **Strong coupling.** Our paper result, D_ret < 0.008 for Wilson SU(2) at β ≤ 0.6246 and large L, overlaps the strip 1/3 < β ≤ 0.600203, where the 4Y-M README (version 5) still lists part of the bound for their criterion as unproved. That result has not been reviewed by third parties. We have not checked whether it supplies what their argument needs.
- **The Rajabu ratio is our seed.** Rajabu's R_t is defined on tori that are periodic in all four directions, with the same Wilson weight. Hence log R_t = D_ret(t) exactly: the torus has hypercubic symmetry, and numerator and denominator have the same numbers of sites, links and plaquettes. His Theorem 2 therefore gives D_ret(t) < 0.008 for β ≤ 0.45 and every t from about 470 on (our arithmetic). That is the seed at strong coupling, stated before ours.
- **Strong-coupling windows.** Our paper result for the same quantity covers 0.45 < β ≤ 0.6246, but only for L ≥ 2²⁸. In that sense the two results are complementary. It is not a record against Rajabu's free-boundary windows (up to 0.711, and 0.81379 in the 20 Dec supplement), and it gives no uniform transfer gap. It has been audited only internally.
- **A weaker sufficient threshold.** The SYLforge draft states that a_L = D_ret(L) ≤ 0.058, rather than our 0.008, already gives a gap together with exponential decay of the thermal tail. We checked the argument behind that row (L ≥ 256), including its arithmetic, and found no error. This check is our own and has not been reviewed by anyone else. If the row is correct, our seed holds at scale about 553L. That scale is still bounded in physical units, so the threshold that our bridge needs at the starting scale relaxes from 0.008 to 0.058, with L ≥ 256 lattice units.

None of these works, and not this repository, proves the seed on the weak-coupling trajectory. That is the open problem stated in [SEED_CHALLENGE.md](SEED_CHALLENGE.md).

Corrections to this page are welcome.
