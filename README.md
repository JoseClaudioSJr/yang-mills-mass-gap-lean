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
| `boostLorentz` | boosts as elements of the public `ProperLorentz` (det 1, preserve `p²` and the cone) | proved |
| `energyGap_iff_massGap` | W0 → `EnergyGap T Δ ↔ MassGap T Δ` | proved |
| `projection_zero_eq_zero_of_orthogonal` | W0 → `ψ ⊥ Ω → P({0}) ψ = 0` (the zero-momentum sector is `ℂΩ`) | proved |
| `energyGap_of_decay` | W0–W2 → decay `⟨φ, e^{-tH} φ⟩ ≤ A_φ e^{-Δt}` on a set whose closed span contains `Ω^⊥` → `EnergyGap T Δ` | proved |
| `Transfer.norm_pow_le_of_clustering` | lattice: self-adjoint `T`, `TΩ = Ω`, `‖Tⁿv‖ ≤ C_v rⁿ` on a family total in `Ω^⊥` → `‖Tⁿw‖ ≤ rⁿ‖w‖` on `Ω^⊥` | proved |
| `RG.cov_eq_cov_condExp_add_integral_condCov` | law of total covariance in `L²`: `Cov(X,Y) = Cov(X_G,Y_G) + ∫ C_G(X,Y)` | proved |
| `RG.abs_cov_le_of_RG_bounds` | IR bound on `Cov(X_G,Y_G)` + integrated UV bound on `∫|C_G|` → clustering at rate `min m₁ m₂` | proved |
| `OSData.contraction`, `null_preserved`, `gap_of_clustering` | reflection positivity on the semi-definite OS form: `‖T‖ ≤ 1`, `T` descends to the quotient, `B(x,τⁿx) ≤ C rⁿ` → `‖T[x]‖ ≤ r‖[x]‖` | proved |
| `energyGap_of_lattice_decay` | uniform lattice rate `rₙ ≤ e^{-Δaₙ}`, lattice decay with `C_φ` independent of `n`, convergence to `⟨φ,e^{-tH}φ⟩` → continuum `EnergyGap T Δ` | proved |
| `Dobrushin.decay_of_influence` | weighted Dobrushin `∑_y c_xy e^{α d(x,y)} ≤ 1−ε` and `δ ≤ cδ + b`, `b` localized at `x₀` → `δ_x ≤ (b_{x₀}/ε) e^{-α d(x,x₀)}` (deterministic core) | proved |
| `RG.ratio_lower_bound` | `ρ_{k+1} ≥ ρ_k(1−x_k)`, `0 ≤ x_k ≤ 1/2`, `∑x_k < ∞` → `ρ_n ≥ ρ_0 e^{-2∑x_k} > 0` | proved |
| `Block.dirichlet_identity`, `Block.drift_le_uniform` | `−⟨f, L_block f⟩ = ∑ₓ‖f − Pₓf‖²` for orthogonal `Pₓ`; weighted column condition → drift `≤ −ω m_min D_w` (algebra only: no coupling, no BP₀) | proved |
| `Gibbs.IsGibbsKernel.condExp_indicator_ae_eq`, `stationary` | DLR kernel ⇒ `K(·,B)` is a version of `μ[1_B | F_out]`, and `μK = μ` | proved |
| `Gibbs.dirichlet_condExp` | block Dirichlet identity for the `L²` conditional expectations (idempotent, self-adjoint) | proved |
| `Gibbs.isClosed_neutralCentered` | center action on `L²` (`f ↦ f(g⁻¹·)`), closed neutral mean-zero subspace | proved |
| `Gibbs.condProj_centerL2_comm`, `condProj_mem_neutralCentered` | local, measure-preserving center action ⇒ `Pₓ U_g = U_g Pₓ`; with `Pₓ1 = 1`, each `Pₓ` preserves `L²_{0,neutral}` | proved |
| `Maxwell.treeGauge_positiveDefinite`, `D2_gram_det` | tree (axial) gauge: `D_I` injective ⇒ `D_Iᵀ D_I` positive definite and invertible; exact `d=2, n=2` check (`det = 4`) | proved |
| `Cube.link_trichotomy`, `Cube.forest_not_boundary` | cube `{0,…,n}^d`: links split into boundary `B`, axial forest `T`, free `I` (`T ∩ B = ∅`) | proved |
| `Cube.eq_zero_of_closed` | axial gauge, `d ≥ 2`: a closed 1-form vanishing on `B ∪ T` vanishes on every link (two inductions) | proved |
| `Cube.DI_mulVec_eq_zero_iff`, `Cube.DI_injective`, `Cube.DI_gram_posDef` | free-link incidence matrix `D_I` (extend by zero, then curl): kernel = closed forms vanishing on `B ∪ T`, hence `D_I` injective and `D_Iᵀ D_I ≻ 0` for every `n` and every `d ≥ 2` | proved |
| `GaussianScalarBenchmark.no_positive_weighted_contraction_of_gaussian` | **Proposition G1** (scalar Gaussian benchmark): for a nonnegative harmonic kernel with unit row sums on translated cubes `V_x = x + I` of a finite periodic lattice, the column sums of the synchronous influences equal `Block.mult = |I|`, so the weighted column contraction forces `ω̄ ≤ 0`. Scope: algebraic consequences of the kernel hypotheses only; the conditional Gaussian measure is not constructed | proved |
| `SignedKernel.no_positive_drift_of_row_ge_one`, `SignedKernel.no_positive_drift_of_witness` | **G2-B (abstract)**: if every row has total influence `≥ 1` — in particular if the influences are `|K|` for a signed linear response `K` that reproduces a mode with `|mode| ≤ 1` — then the weighted column condition of `Block.drift_le` forces `ω ≤ 0`; no translation invariance or positivity of `K` needed (G1 is the case of the constant mode) | proved |
| `Cube.curl_linPot`, `Cube.abs_curl_linPot_le_one` | **G2-B (Maxwell)**: the potential `A_ν = x_μ` has curl `1` on `(μ,ν)`-plaquettes and `0` elsewhere (uniform field), fluxes bounded by `1` | proved |
| `Cube.sum_curl_eq_zero`, `Cube.energy_eq`, `Cube.minimizer_curl` | **G2-B (Euler–Lagrange)**: on the cube, `E(A) = E(linPot) + E(A − linPot)` for every `A` with the boundary links of the linear potential (discrete `d*F = 0`, summed by parts; no gauge fixing), so every Maxwell energy minimizer with these boundary links has exactly the uniform field. Not formalized: that the Gaussian conditional mean is this minimizer (standard) | proved |
| `Cube.response_kills_boundaryGradient`, `Cube.response_factors`, `Cube.one_le_l1_of_response` | **G2-C**: the axial-gauge response `R = D_B − D_I (D_IᵀD_I)⁻¹ D_IᵀD_B` vanishes on boundary gauge transformations (flattened potential, zero on the forest); given `BoundaryExact`, `R = K D_∂` with `K` linear, and any boundary data with fluxes `≤ 1` and response `1` at `p` gives `∑_q |K(p,q)| ≥ 1` | proved |
| `Cube.exists_potential`, `Cube.closed_one_form_is_gradient` | **Lemma A** (discrete Poincaré lemma): on any sub-box of the cube (active directions `S`, inactive coordinates fixed at a base point), a 1-form closed on the sub-box plaquettes is a gradient on its links; in particular on the whole cube. First step towards `BoundaryExact` (the faces are sub-boxes with one inactive direction) | proved |
| `Cube.boundaryExact`, `Cube.response_factors_of_dim` | **`BoundaryExact` for `d ≥ 3`** (discrete `H¹(∂ cube) = 0`): face potentials from Lemma A, glued along intersections (Lemma C: zero edge differences ⇒ constant on a sub-box; bottom faces normalized at the origin, top faces at `n e_k`, top/top through a third direction), every boundary link lies in a face. Hence `R = K D_∂` unconditionally for `d ≥ 3` | proved |
| `Cube.linPot_decompose`, `Cube.linPot_stationary_free`, `Cube.response_eq_uniform_field`, `Cube.maxwell_l1_obstruction` | **G2-D**: for non-axial `μ < ν`, `D_I x₀ + D_B b₀ = F₀` (the linear potential vanishes on the forest), `D_Iᵀ F₀ = 0` (Euler–Lagrange, `plaqSum` ↔ sums over `Plaq`), hence `R b₀ = F₀`; the boundary fluxes of `b₀` are bounded by `1`, so for `d ≥ 3` **every** factorization `R = K D_∂` has `∑_q |K(p,q)| ≥ 1` on every `(μ,ν)`-plaquette. Scope: a property of the matrix response; its identification with the Gaussian conditional mean is not formalized | proved |
| `Massive.max_principle`, `Massive.Amat_isUnit`, `Massive.Hmat_nonneg`, `Massive.Hmat_row_sum_le` | **G3-A** (massive scalar benchmark, `−Δ + m²` on the cube, `m² > 0`): discrete maximum/minimum principle; the interior operator `A_m` is invertible (trivial kernel by the maximum principle); the boundary response `H_m = A_m⁻¹ C` is nonnegative with row sums `≤ q = 2d/(2d+m²) < 1`, i.e. `ω = m²/(2d+m²) > 0`. Not proved here: an energy identity or an `ℓ²` bound for `A_m⁻¹` | proved |
| `Massive.response_decay`, `Massive.Hmat_row_sum_le_pow` | **G3-C**: at depth `R` from the boundary the rows are `≤ q^R` (induction on `R`: maximum principle, then the equation at an interior point) | proved |
| `Massive.massive_column_le`, `Massive.massive_drift` | **G3-D (abstract)**: on a finite abelian group, all translates `x + I` of a block whose rows are `≤ 1 − ω` give column sums `≤ (1 − ω)·mult` with `mult = |I|`, hence the hypothesis of `Block.drift_le_uniform` (no boundary counting, no polynomial prefactor). Deterministic response only; no Gaussian conditional measure, nothing about Yang–Mills | proved (abstract) |
| `Massive.HT_row_le`, `Massive.massive_drift_torus` | **G3-D (concrete)**: the cube kernel `H_m` transported to the torus `(ZMod N)^d` (`N ≥ n + 1`), with the core of depth `≥ R ≥ 1` as block, has rows `≤ q^R`; all translates then satisfy `Block.drift_le_uniform` with rate `(1 − q^R)·|core| > 0` | proved |
| `GaussianCond.indep_residual`, `GaussianCond.condExp_interior`, `GaussianCond.condCov_interior` | **G4-A** (finite Gaussian conditioning): for `X ∼ N(0, Q⁻¹)` (Mathlib's `multivariateGaussian`, `Q` positive definite on `I ⊕ B`), the residual `X_I + K X_B`, `K = Q_II⁻¹ Q_IB`, is jointly Gaussian with and uncorrelated to `X_B`, hence independent of it; therefore `𝔼[X_I \| σ(X_B)] = −K X_B` and the conditional covariance is `Q_II⁻¹` (a.e.). Derived, not assumed | proved |
| `MassiveGauss.Qf_posDef`, `MassiveGauss.block11_eq`, `MassiveGauss.block12_eq`, `MassiveGauss.massive_condExp`, `MassiveGauss.massive_condCov` | **G4-B**: the precision `(2d+m²)[u=v] − N(u,v)` of the massive scalar on the cube is positive definite (`xᵀQx ≥ m²‖x‖²`); along interior ⊕ boundary its blocks are `Q_II = A_m` and `Q_IB = −C`, identified entrywise from the G3 operators; hence `𝔼[φ_I \| σ(φ_B)] = H_m φ_B` and the conditional covariance is `A_m⁻¹`, for the Gaussian `N(0, Q⁻¹)` | proved |
| `MaxwellGauss.Qmax_posDef`, `MaxwellGauss.Qmax_block11`, `MaxwellGauss.Qmax_block12`, `MaxwellGauss.maxwell_condExp_field` | **G4-C** (Maxwell, axial gauge: forest links fixed to `0`, no residual gauge mode since `D_I` is injective, G2-A): the precision `DᵀD + diag(0, P)` (`P > 0` regularizes the boundary links, whose energy is degenerate) is positive definite; `Q_II = D_IᵀD_I`, `Q_IB = D_IᵀD_B` do not depend on `P`, so neither does the conditional law of the free links; the plaquette field `F = D_I x + D_B b` has `𝔼[F \| σ(b)] = R b`, the response matrix of G2. Not proved here: that every configuration is gauge equivalent to one vanishing on the forest | proved |
| `GaussianCond.law_residual`, `GaussianCond.hasLaw_residual`, `GaussianCond.resid_adjoint` | **G4-D1**: for `X ∼ N(0, Q⁻¹)` the residual `Y = X_I + K X_B` (a continuous linear map `resid Q`) has law exactly `N(0, Q_II⁻¹)` (`multivariateGaussian 0 Q_II⁻¹`): the image is Gaussian, its mean is `0`, and its covariance form is `Q_II⁻¹` via `resid† e_i = yvec i` and G4-A; a Gaussian measure is determined by mean and covariance (`IsGaussian.ext`). Together with `indep_residual` these are the two ingredients of the conditional law of `X_I` given `X_B` in finite volume; that law is not yet stated as a Markov kernel, and there is no DLR equation or compatibility between volumes yet (D2–D3) | proved |
| `GaussianCond.gibbsKernel_isGibbs`, `GaussianCond.gibbsKernel_condExp`, `GaussianCond.gibbsKernel_bdry` | **G4-D2** (one finite volume): the kernel `γ(x, ·)` that keeps the boundary values `x_B` and draws the interior from `N(−K x_B, Q_II⁻¹)` is a Markov kernel satisfying the DLR equation `∫_A γ(x, S) dμ = μ(A ∩ S)` for `A ∈ σ(X_B)`, i.e. the existing `Gibbs.IsGibbsKernel`; hence `γ(·, S)` is a version of `μ[1_S \| σ(X_B)]` (reused from `IsGibbsKernel.condExp_indicator_ae_eq`). Proof: `x = recon(X_B, Y)`, `Y ⟂ X_B` (G4-A), `Y ∼ N(0, Q_II⁻¹)` (G4-D1), Tonelli on the product law. Not a specification: no family of volumes and no compatibility between volumes (D3); nothing about infinite volume | proved |
| `Gibbs.IsGibbsKernel.comp_apply_ae_eq`, `Gibbs.IsGibbsKernel.comp_ae_eq`, `Gibbs.IsGibbsKernel.compat_ae`, `Gibbs.ae_kernel_eq_of_forall_measurableSet` | **G4-D3a** (abstract compatibility): if `γ_Δ`, `γ_Λ` are Gibbs kernels for the same probability `μ` with outside σ-algebras `F_Δ ≤ F_Λ` (`Λ ⊆ Δ`), then `γ_Λ ∘ₖ γ_Δ = γ_Δ` as measures for `μ`-a.e. `ω`, with one null set for all events (a countable generating π-system, `piGen`, is a determining class; `Ω` countably generated). Convention: `(Γ_Δ Γ_Λ) f(ω) = ∫ Γ_Λ f(η) γ_Δ(ω, dη)` — first resample `Δ`, then `Λ` (`compat_ae`, all measurable `f ≥ 0` at once). Only `μ`-a.e.: off the support of `μ` DLR says nothing | proved |
| `Gibbs.IsGibbsKernel.transport`, `GaussianSpec.map_reidx`, `GaussianSpec.regionKernel_isGibbs`, `GaussianSpec.region_compat`, `GaussianSpec.region_compat_op` | **G4-D3b** (Gaussian instance): for `Q > 0` on a finite `V` and every region `Λ ⊆ V`, the D2 kernel in the coordinates `Λ ⊕ Λᶜ` (reindexed `N(0, Q⁻¹)` is `N(0, (Q.submatrix split split)⁻¹)`, `IsGaussian.ext`) is a Gibbs kernel for `N(0, Q⁻¹)` relative to `σ(x_v : v ∉ Λ)`; for `Λ ⊆ Δ`, `γ_Λ ∘ₖ γ_Δ = γ_Δ` outside one null set. One fixed finite `V`, one fixed `Q`: a consistent family of finite-volume kernels, not an infinite-volume specification; no thermodynamic or continuum limit | proved |
| `MassiveGauss.massive_region_isGibbs`, `MassiveGauss.massive_region_compat` | **G4-D4** (massive scalar): with `Q = (2d+m²)I − N` on the cube vertices (`m² > 0`, G4-B), every region has a Gibbs kernel for `N(0, Q⁻¹)` and nested regions are compatible a.e. Only `Q > 0` is used; the compatibility is the general Gaussian fact of D3 | proved |
| `MaxwellGauss.maxwell_region_isGibbs`, `MaxwellGauss.maxwell_region_compat`, `MaxwellGauss.maxwell_regionKernel_P_indep`, `MaxwellGauss.maxwell_block11_bdry` | **G4-D4** (Maxwell): in the axial-gauge slice (forest links are not variables; `D_I` injective, `d ≥ 2`) with regularized precision `DᵀD + diag(0, P)`, `P > 0`: DLR in every region and compatibility of nested regions, for each fixed `P`. **`P`-independence only for regions made of free links**: there the kernel is the same for all `P` (exact equality), because free-link rows of `Q` do not contain `P`. For a region containing a boundary link `c`, the precision entry is `(D_Bᵀ D_B)_cc + P_cc`, so `P` enters; no claim is made there. Not proved: that every configuration is gauge equivalent to one vanishing on the forest. The compatibility itself uses no gauge property, only `Q > 0` | proved |
| `G5A.gaugeAction_one`, `gaugeAction_comp`, `plaquette_gauge_covariant`, `trace_gauge_invariant` | **G5-A** (cinemática SU(2) em rede finita): transformações locais agem nas ligações; a holonomia da plaqueta transforma por conjugação e seu traço é invariante. Inclui o toro periódico `(ZMod L)^4`. Não constrói medida de Haar, ação de Wilson, limite infinito ou limite contínuo | proved |
| `G5B.isCompact_SU2`, `G5B.haarSU2_univ`, `G5B.haarSU2_map_mul_left`, `G5B.haarSU2_map_mul_right`, `G5B.haarSU2_inv`, `G5B.eq_haarSU2` | **G5-B1** (single-link measure): SU(2) with the entrywise topology is a compact topological group (closed: `UUᴴ = 1`, `det U = 1`; entries of modulus `≤ 1`). Its Haar measure `haarMeasure ⊤` is a probability measure, invariant under left and right multiplication and under inversion; right and inversion invariance are derived from uniqueness of Haar measure on compact groups plus normalization. No product measure over links, no Wilson action, no Yang–Mills measure yet | proved |
| `G5B.card_link`, `G5B.card_plaquette`, `G5B.shift_bijective`, `G5B.torusShift_ne_self`, `G5B.plaquette_links_pairwise_ne` | **G5-B2** (finite lattice): `Link ≃ Site × Fin 4`, `Plaquette ≃ Site × {μ < ν}`, both finite (`4·#sites` links, `6·#sites` plaquettes); `Lattice4DInv` adds inverse shifts, so every shift is a bijection, with the torus `(ZMod L)^4` as instance; for `L ≥ 2` the four links of every plaquette are pairwise distinct (false for `L = 1`). Combinatorics only, no measure on configurations | proved |
| `G5B.haarConfig_gauge_invariant`, `G5B.integral_gaugeAction`, `G5B.haarSU2_map_mul_mul` | **G5-B3** (product Haar measure): on a finite lattice, `haarConfig = ⊗_ℓ haarSU2` (independent Haar links) is a probability measure, and every local gauge transformation `U^g_{x,μ} = g_x U_{x,μ} g_{x+μ}⁻¹` preserves it (coordinatewise action, `u ↦ a u b` preserves Haar); expectations of gauge-transformed observables are unchanged. No Wilson action, no Boltzmann weight: this is the non-interacting measure, not the Yang–Mills measure | proved |
| `G5B.wilsonAction_gauge`, `G5B.partition_bounds`, `G5B.isProbabilityMeasure_ymMeasure`, `G5B.ymMeasure_gauge_invariant`, `G5B.integral_ymMeasure_gaugeAction` | **G5-B4** (finite-volume SU(2) Yang–Mills measure): on a finite lattice, over all `|P| = 6·#sites` plaquettes and for `β ≥ 0`, the Wilson action `S_β = β Σ_p (1 − ½ Re tr U_p)` satisfies `0 ≤ S_β ≤ 2β|P|` and is gauge invariant; `e^{−2β|P|} ≤ Z_β ≤ 1`; `μ_β = Z_β⁻¹ e^{−S_β} · haarConfig` is a probability measure and is itself gauge invariant (not only the action), so are its expectations. One finite lattice, one `β`: no infinite-volume or continuum limit, no reflection positivity, no transfer matrix, nothing about a mass gap | proved |
| `G5C.reflConfig_reflConfig`, `G5C.hol_refl_spatial`, `G5C.hol_refl_temporal`, `G5C.plaqTerm_refl`, `G5C.plaq_classes`, `G5C.plaqSum_decomp`, `G5C.sumNeg_eq_sumPos_refl` | **G5-C1 (A–C)** (time reflection, torus `L = 2N`): `θ: t ↦ −1 − t` (planes between sites, at `−½` and `N − ½`) exchanges `Λ₊ = {t < N}` and `Λ₋`; on configurations `(ΘU)_ℓ = U_{θℓ}` (spatial) and `(U_{θℓ})⁻¹` (temporal), an involution; reflected holonomies are `U_p` (spatial) and `a⁻¹ U_p⁻¹ a` (temporal), so `plaqTerm(ΘU, θp) = plaqTerm(U, p)`. Every plaquette is in exactly one of `Pos`/`Neg`/`Bdry` (crossing temporal plaquettes), `Σ_p = Σ_Pos + Σ_Neg + Σ_Bdry`, and `S₋(U) = S₊(ΘU)`. Not yet: locality of `S₊`, the form of the boundary terms, reflection positivity | proved |
| `G5C.frob_gram_posSemidef`, `G5C.hpow_posSemidef`, `G5C.expKernel_posSemidef`, `G5C.su2Kernel_posSemidef`, `G5C.complex_form_re_nonneg`, `G5C.half_swap` | **G5-C1-D** (kernel lemma, isolated): for `β ≥ 0` and any `U₁,…,Uₙ ∈ SU(2)`, the matrix `exp(β/2 · Re tr(U_i U_j⁻¹))` is positive semidefinite (more generally `exp(γ Re tr(A_i A_jᴴ))`, `γ ≥ 0`, any 2×2 complex matrices). Proof: `Re tr(A Bᴴ)` is a real inner product on `ℝ⁸` (Gram matrix = sum of rank-one `v vᵀ`), entrywise powers stay PSD by the Schur product theorem (Mathlib), and the exponential series has non-negative terms; complex coefficients: `Re Σ c̄_i c_j K_ij ≥ 0`. Also `t < N ↔ θt ≥ N`. Not yet: connection with the boundary plaquettes, positivity of the Yang–Mills measure | proved |
| `G5C.complex_form_im_eq_zero`, `G5C.plaqTerm_local`, `G5C.sumPos_local`, `G5C.haarConfig_reflConfig` | **G5-C1-E (part 1)**: for a real symmetric `K`, `Im Σ c̄_i c_j K_ij = 0` (with C1-D: the form is a nonnegative real); `S₊` depends only on the links of `Λ₊` (spatial links at times `< N`, temporal links with both ends at times `< N`), so `e^{−S₊}` is an observable of the positive half; `Θ` preserves the product Haar measure (permutation of identical factors + inversion invariance of Haar on temporal links). Not yet: factorization of the boundary plaquettes, reflection positivity of `μ_β` | proved |
| `G5C2.kernel_symm`, `G5C2.kernel_pos`, `G5C2.kernel_le_one`, `G5C2.tTerm_inv`, `G5C2.tHaar_map_inv` | **G5-C2 (part 1)** (branch `g5c2-transfer`): time slice of the torus (spatial links `(ZMod L)³ × 3`, slice Hilbert space `L²(Haar)`); transfer kernel `K_β(V,V') = e^{−β/2 S_s(V)} e^{−β/2 S_s(V')} ∫ e^{−β S_t(V,V',W)} dW` (spatial action split between neighbouring slices, temporal links integrated, holonomy orientation of the 4D action). Proved independently of reflection positivity: `K_β` is symmetric (substitution `W ↦ W⁻¹`, Haar inversion invariance) and `0 < K_β ≤ 1` for `β ≥ 0`. Not yet: the operator on `L²`, `Z_β` as iterated integral of kernels, and positivity `T ≥ 0` (depends on C1-E) | proved |
| `G5C.reflLink_crossing`, `G5C.reflConfig_crossing`, `G5C.reflConfig_spatial_crossing`, `G5C.haarSU2_doubling`, `G5C.bdry_identity` | **G5-C1-E (part 2)**: a temporal link crossing a reflection plane (`t + 1 = N` or `L`) is fixed by `θ` and its variable is inverted by `Θ`; at a crossing site `θx = x + e₀`, so the link below the plane reflects to the one above. Doubling: `v w⁻¹` is Haar when `v, w` are independent Haar. Boundary identity: with `c = v w⁻¹`, `c' = v' w'⁻¹`, `Re tr(c b c'⁻¹ a⁻¹) = Re tr(X Yᴴ)`, `X = v'⁻¹ a⁻¹ v`, `Y = w'⁻¹ b⁻¹ w` (the form of the C1-D kernel). Not yet: the doubled measure on whole configurations, product of boundary kernels, reflection positivity of `μ_β` | proved |
| `G5C.integral_exp_inner_nonneg`, `G5C.sum_mul_pow_eq` | **G5-C1-E (part 3)**: integral form of the kernel lemma. For a probability `ν`, bounded measurable `u_i` (finitely many), `γ ≥ 0` and bounded measurable `G`: `∫∫ G(x) G(y) exp(γ Σ_i u_i(x) u_i(y)) dν dν ≥ 0`. Proof: term-by-term integration of the exponential series (dominated convergence), each term is `γ^k/k! · Σ_f (∫ G Π_j u_{f j})² ≥ 0` (Fubini for products) | proved |
| `G5C.haarSU2_mul`, `G5C.haarSU2_map_psi`, `G5C.haarConfig_map_psiConfig`, `G5C.haarConfig_map_doubled`, `G5C.doubled_pos`, `G5C.refl_doubled_pos`, `G5C.refl_of_pos` | **G5-C1-E (part 4)**: the doubled configuration `W(x, y)`: equal to `x` on `Λ₊`, to `Θy` on `Λ₋`, and `x_c y_c⁻¹` / `y_c x_c⁻¹` on the crossing links of the planes `N` / `L`. If `x, y` are independent product-Haar configurations, `W(x, y)` is product-Haar (`v w` and `(v w)⁻¹` are Haar, coordinatewise pushforward, `Θ` preserves Haar); `W = x` on `Λ₊` and `ΘW = y` on `Λ₊` | proved |
| `G5C.plaqTerm_doubled_bdry`, `G5C.sumBdry_doubled`, `G5C.integral_exp_frob_nonneg`, `G5C.reflection_positivity` | **G5-C1-E (part 5) — reflection positivity of the finite-volume Wilson measure**: for `L = 2N`, `β ≥ 0` and every bounded measurable real `F` depending only on the links of `Λ₊ = {0 ≤ t < N}`, `∫ F(ΘU) F(U) dμ_β(U) ≥ 0`. Proof: under `U = W(x, y)`, `F(U) = F(x)`, `F(ΘU) = F(y)`, `S₊(U) = S₊(x)`, `S₋(U) = S₊(y)`, each boundary plaquette gives `Re tr(X_p(x) X_p(y)ᴴ)`, so the integrand is `e^{−β|B|} G(x) G(y) exp((β/2) Σ_p Re tr(X_p(x) X_p(y)ᴴ))`, `G = F e^{−βS₊}`, and part 3 applies. Limitations: one finite periodic lattice, SU(2), Wilson action, real-valued `F`, reflection in the time direction through planes between sites (link reflection); no transfer matrix on `L²` yet (C2), no infinite-volume or continuum limit, and this is **not** a proof of Yang–Mills existence or of the mass gap | proved |
| `Δ > 0` for 4D Yang–Mills | Clay problem | **open** |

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
