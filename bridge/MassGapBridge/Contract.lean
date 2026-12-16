import YangMills.Existence

/-!
# MassGapBridge.Contract — Phase 1 contract

This file fixes, as ordinary Lean definitions over the **unmodified** public construction
(`yang-mills-group/OpenAI-YM-20261104` at `c1bb5a5566b2bad9d593980d470439f815895317`):

* the rectangular periodic Wilson lattice, its plaquette (upstream orientation), its energy,
  its product Haar measure and its **concrete** partition function;
* the free energy `F = log Z`, the rectangular seed defect `Dret`, the cubic defect `D`
  and the directional defect `d_S`;
* the open seed `RectangularSeedAt C ℓStar` / `RectangularSeed C` (S(G)), stated for the
  real coupling `C.beta N p` with the ordered quantifiers `∀ᶠ p, ∀ᶠ N`;
* the spectral regions, `HasEnergyGapAt`, `HasMassGapAt` and the quantitative target
  `gapTarget ℓStar = -log(78 · 8/1000) / ℓStar`;
* the intended conditional bridge propositions `ConditionalBridge` and
  `ConditionalBridgeStrong`, and the corollary shape `ExistenceCorollary`.

**Defining `ConditionalBridge` does not prove it.** No theorem in this file asserts the
bridge or the seed. The only theorems proved here are elementary consistency facts
(cubic compatibility by definitional unfolding, positivity of the target, the light-cone
membership test, the relation between the two seed formulations and the logical reduction
of `ExistenceCorollary` to `ConditionalBridge`) and, since Phase 1.1 (§6), the
integrability, two-sided bounds and strict positivity of `partition` for every real `β`,
so that `freeEnergy` is always the logarithm of a strictly positive number.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge

open MeasureTheory Filter
open YangMills YangMills.Wilson

/-! ## 1. Rectangular periodic lattice -/

/-- Sites of the rectangular periodic lattice with side lengths `s i` (`i : Axis`). -/
abbrev RectangularSite (s : Axis → ℕ+) := (i : Axis) → ZMod (s i).val

/-- Configurations: one group element per positively oriented link `(x, i)`. -/
abbrev RectangularConfiguration (g : GaugeGroup) (s : Axis → ℕ+) :=
  (RectangularSite s × Axis) → g.image

/-- Unit lattice step in direction `i`. -/
def step (s : Axis → ℕ+) (i : Axis) : RectangularSite s := Pi.single i 1

/-- The plaquette, with exactly the upstream orientation
`U(x,i) U(x+i,j) U(x+j,i)⁻¹ U(x,j)⁻¹` (`YangMills.plaquette`). -/
def rectPlaquette {g : GaugeGroup} {s : Axis → ℕ+} (U : RectangularConfiguration g s)
    (x : RectangularSite s) (i j : Axis) : g.image :=
  U (x, i) * (U (x + step s i, j) * ((U (x + step s j, i))⁻¹ * (U (x, j))⁻¹))

/-- Rectangular Wilson energy: one term `1 - Re Tr(U_p)/(n+1)` per site and positively
ordered direction pair, as in `YangMills.wilsonEnergy`. -/
def rectEnergy {g : GaugeGroup} {s : Axis → ℕ+} (U : RectangularConfiguration g s) : ℝ :=
  ∑ p : RectangularSite s × Directions,
    (1 - ((rectPlaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ))

/-- Product Haar measure over all positively oriented links. -/
def productHaar {g : GaugeGroup} (s : Axis → ℕ+) (haar : Measure g.image) :
    Measure (RectangularConfiguration g s) :=
  Measure.pi fun _ => haar

/-- **The concrete rectangular Wilson partition function**
`Z(g, haar, β; s) = ∫ exp(-β E(U)) d(⊗ haar)(U)`. -/
def partition (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (s : Axis → ℕ+) : ℝ :=
  ∫ U, Real.exp (-β * rectEnergy U) ∂(productHaar (g := g) s haar)

/-- Free energy `F_β(s) = log Z_β(s)`. -/
def freeEnergy (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (s : Axis → ℕ+) : ℝ :=
  Real.log (partition g haar β s)

/-- The cube of side `L`. -/
def cube (L : ℕ+) : Axis → ℕ+ := fun _ => L

/-- The box `(L, 2L, 2L, 2L)`: side `L` along axis `0`, `2L` along the other three. -/
def seedBox (L : ℕ+) : Axis → ℕ+ := Function.update (cube (2 * L)) 0 L

/-- Rectangular seed defect `Dret_β(L) = 2 F_β(L,2L,2L,2L) - F_β(2L,2L,2L,2L)`. -/
def rectDefect (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (L : ℕ+) : ℝ :=
  2 * freeEnergy g haar β (seedBox L) - freeEnergy g haar β (cube (2 * L))

/-- Cubic defect `D_β(L) = 16 F_β(L,L,L,L) - F_β(2L,2L,2L,2L)`. -/
def cubicDefect (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (L : ℕ+) : ℝ :=
  16 * freeEnergy g haar β (cube L) - freeEnergy g haar β (cube (2 * L))

/-- Directional defect `d_S(t) = 2 F_β(t,S) - F_β(2t,S)`, the side along axis `i` being
`t` (resp. `2t`) and the other sides those of `S`. -/
def directionalDefect (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (i : Axis)
    (S : Axis → ℕ+) (t : ℕ+) : ℝ :=
  2 * freeEnergy g haar β (Function.update S i t) -
    freeEnergy g haar β (Function.update S i (2 * t))

/-- The rectangular defect is the directional defect along axis `0` over the spatial
box `2L`. -/
theorem rectDefect_eq_directional (g : GaugeGroup) (haar : Measure g.image) (β : ℝ)
    (L : ℕ+) :
    rectDefect g haar β L = directionalDefect g haar β 0 (cube (2 * L)) L := by
  have h : Function.update (cube (2 * L)) 0 (2 * L) = cube (2 * L) := by
    funext i; by_cases hi : i = 0
    · subst hi; simp [cube]
    · simp [Function.update_of_ne hi, cube]
  simp only [rectDefect, directionalDefect, seedBox, h]

/-! ## 2. Cubic compatibility with the upstream action (definitional) -/

/-- On a cube, rectangular configurations are upstream configurations. -/
example (g : GaugeGroup) (l : ℕ+) :
    RectangularConfiguration g (cube l) = Configuration g l := rfl

/-- On a cube, the rectangular energy *is* `YangMills.wilsonEnergy`. -/
theorem rectEnergy_cube {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) :
    rectEnergy (s := cube l) U = wilsonEnergy U := rfl

/-- On a cube, the partition function is the normalizer of `YangMills.wilsonLaw`. -/
theorem partition_cube (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (l : ℕ+) :
    partition g haar β (cube l) =
      ∫ U : Configuration g l, Real.exp (-β * wilsonEnergy U) ∂(Measure.pi fun _ => haar) :=
  rfl

/-! ## 3. The open seed S(G) -/

variable {g : GaugeGroup}

/-- The rectangular defect of the public family at `(N, p)`, with the **actual**
coupling `C.beta N p` and the family's Haar measure. -/
def concreteRectangularDefect (C : WilsonFamily g) (N p : ℕ) (L : ℕ+) : ℝ :=
  rectDefect g C.haar (C.beta N p) L

/-- **Seed at scale `ℓStar` (baseline).** There is `L₀ : ℕ → ℕ+` with `L₀ N ≥ 2`,
`a_N · L₀ N ≤ ℓStar`, and, eventually in the volume index `p` and then eventually in the
cutoff index `N` (threshold depending on `p`), `Dret_{β_{N,p}}(L₀ N) ≤ 8/1000`. -/
def RectangularSeedAt (C : WilsonFamily g) (ℓStar : ℝ) : Prop :=
  ∃ L₀ : ℕ → ℕ+,
    (∀ N, 2 ≤ (L₀ N : ℕ)) ∧
    (∀ N, C.mesh N * ((L₀ N : ℕ) : ℝ) ≤ ℓStar) ∧
    ∀ᶠ p in atTop, ∀ᶠ N in atTop, concreteRectangularDefect C N p (L₀ N) ≤ (8 : ℝ) / 1000

/-- The seed S(G) for the family `C`: some finite physical scale works. -/
def RectangularSeed (C : WilsonFamily g) : Prop :=
  ∃ ℓStar : ℝ, 0 < ℓStar ∧ RectangularSeedAt C ℓStar

/-- Weaker (more general) formulation: `L₀` may depend on `(N, p)`; same bounds and the
same ordered eventual quantifiers. -/
def RectangularSeedAtNP (C : WilsonFamily g) (ℓStar : ℝ) : Prop :=
  ∃ L₀ : ℕ → ℕ → ℕ+,
    (∀ N p, 2 ≤ (L₀ N p : ℕ)) ∧
    (∀ N p, C.mesh N * ((L₀ N p : ℕ) : ℝ) ≤ ℓStar) ∧
    ∀ᶠ p in atTop, ∀ᶠ N in atTop, concreteRectangularDefect C N p (L₀ N p) ≤ (8 : ℝ) / 1000

/-- The baseline seed implies the `(N, p)`-dependent formulation. (The converse is not
claimed.) -/
theorem RectangularSeedAt.toNP {C : WilsonFamily g} {ℓStar : ℝ}
    (h : RectangularSeedAt C ℓStar) : RectangularSeedAtNP C ℓStar := by
  obtain ⟨L₀, h2, hmesh, hev⟩ := h
  exact ⟨fun N _ => L₀ N, fun N _ => h2 N, fun N _ => hmesh N, hev⟩

/-! ## 4. Spectral regions and gap propositions -/

/-- `{q | 0 < q⁰ < Δ}`. -/
def lowEnergyRegion (Δ : ℝ) : Set Spacetime := {q | 0 < time q ∧ time q < Δ}

/-- `{q ∈ V̄₊ | q ≠ 0, q² < Δ²}` — deliberately includes nonzero lightlike momenta. -/
def lowMassRegion (Δ : ℝ) : Set Spacetime :=
  {q | q ∈ forwardCone ∧ q ≠ 0 ∧ minkowskiSquare q < Δ ^ 2}

/-- `{q | 0 ≤ q⁰ < Δ}` (low energies including zero). -/
def lowEnergyRegionWithZero (Δ : ℝ) : Set Spacetime := {q | 0 ≤ time q ∧ time q < Δ}

section Gaps

variable {H : HilbertSpace} {Labels : FieldLabels}

/-- Energy gap at `Δ`. -/
def HasEnergyGapAt (A : WightmanTheory H Labels) (Δ : ℝ) : Prop :=
  0 < Δ ∧ A.energyMomentum.projection (lowEnergyRegion Δ) = 0

/-- Invariant-mass gap at `Δ` (lightlike momenta included). -/
def HasMassGapAt (A : WightmanTheory H Labels) (Δ : ℝ) : Prop :=
  0 < Δ ∧ A.energyMomentum.projection (lowMassRegion Δ) = 0

/-- The spectral projection of `{0 ≤ q⁰ < Δ}` is the projection onto the vacuum. -/
def LowEnergyIsVacuum (A : WightmanTheory H Labels) (Δ : ℝ) : Prop :=
  ∀ ψ : H.carrier, A.energyMomentum.projection (lowEnergyRegionWithZero Δ) ψ =
    (inner ℂ A.fields.vacuum.1 ψ) • A.fields.vacuum.1

end Gaps

/-- Test G: a nonzero lightlike vector of the forward cone lies in `lowMassRegion Δ`
for every `Δ ≠ 0`. -/
theorem lightlike_mem_lowMassRegion {Δ : ℝ} (hΔ : 0 < Δ) {q : Spacetime}
    (hcone : q ∈ forwardCone) (hq : q ≠ 0) (hnull : minkowskiSquare q = 0) :
    q ∈ lowMassRegion Δ :=
  ⟨hcone, hq, by rw [hnull]; positivity⟩

/-- Quantitative target `Δ(ℓStar) = -log(78 · 8/1000) / ℓStar` (`≈ 0.4716049 / ℓStar`). -/
def gapTarget (ℓStar : ℝ) : ℝ := -Real.log ((78 : ℝ) * (8 / 1000)) / ℓStar

theorem gapTarget_pos {ℓStar : ℝ} (h : 0 < ℓStar) : 0 < gapTarget ℓStar := by
  unfold gapTarget
  apply div_pos _ h
  have : Real.log ((78 : ℝ) * (8 / 1000)) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-! ## 5. The intended conditional bridge (defined, **not** proved) -/

/-- **Intended conditional bridge (mass gap).** For every realizing run and every scale
`ℓStar > 0` at which the concrete rectangular seed holds for `run.family`, every refined
hierarchy `(run.refine p hp).hierarchy` — the one selected by the construction itself —
has an invariant-mass gap at `gapTarget ℓStar`.

This is a `Prop`; its definition establishes nothing. -/
def ConditionalBridge : Prop :=
  ∀ (g : GaugeGroup) (B : Maxwell.Reference g) (run : Construction g) (ℓStar : ℝ),
    run.Realizes B → 0 < ℓStar → RectangularSeedAt run.family ℓStar →
      ∀ (p : ℕ → ℕ) (hp : StrictMono p),
        HasMassGapAt (run.refine p hp).hierarchy.theory (gapTarget ℓStar)

/-- **Intended strong form**: energy gap, mass gap, vacuum low-energy projection, a single
phase, and the phase measure is the Dirac mass at the selected character. Not proved. -/
def ConditionalBridgeStrong : Prop :=
  ∀ (g : GaugeGroup) (B : Maxwell.Reference g) (run : Construction g) (ℓStar : ℝ),
    run.Realizes B → 0 < ℓStar → RectangularSeedAt run.family ℓStar →
      ∀ (p : ℕ → ℕ) (hp : StrictMono p),
        let T := (run.refine p hp).hierarchy
        HasEnergyGapAt T.theory (gapTarget ℓStar) ∧
        HasMassGapAt T.theory (gapTarget ℓStar) ∧
        LowEnergyIsVacuum T.theory (gapTarget ℓStar) ∧
        Subsingleton T.Character ∧
        T.phaseMeasure = Measure.dirac T.selected

/-- The strong form implies the mass-gap form. -/
theorem ConditionalBridgeStrong.toBridge (h : ConditionalBridgeStrong) : ConditionalBridge :=
  fun g B run ℓStar hR hℓ hS p hp => (h g B run ℓStar hR hℓ hS p hp).2.1

/-- **Corollary shape.** If, for given `g` and `B`, *some realizing run* also satisfies
the seed, then *that* run has the mass gap along every refinement. The seed is required
for a realizing witness: `YangMills.jointExistence` alone supplies a realizing run but no
seed, and the two existentials `∃ run, run.Realizes B` and `∃ run, RectangularSeed
run.family` are **not** merged. -/
def ExistenceCorollary : Prop :=
  ∀ (g : GaugeGroup) (B : Maxwell.Reference g),
    (∃ run : Construction g, run.Realizes B ∧ RectangularSeed run.family) →
      ∃ (run : Construction g) (ℓStar : ℝ), run.Realizes B ∧ 0 < ℓStar ∧
        ∀ (p : ℕ → ℕ) (hp : StrictMono p),
          HasMassGapAt (run.refine p hp).hierarchy.theory (gapTarget ℓStar)

/-- The corollary is a purely logical consequence of the bridge. -/
theorem ConditionalBridge.toCorollary (h : ConditionalBridge) : ExistenceCorollary := by
  rintro g B ⟨run, hR, ℓStar, hℓ, hS⟩
  exact ⟨run, ℓStar, hR, hℓ, fun p hp => h g B run ℓStar hR hℓ hS p hp⟩

/-! ## 6. Phase 1.1 hardening: the partition function is a genuine positive integral

Everything below is derived from the concrete definitions above and from upstream facts
(`g.image ⊆ U(n+1)`, `WilsonFamily.probability`). No hypothesis is added to the contract:
the Bochner integral in `partition` is never the junk value, and `freeEnergy` is the
logarithm of a strictly positive number, for **every** real `β`. -/

section Hardening

open TopologicalSpace

/-- Second countability of complex matrices (via the `Pi` topology they carry). -/
scoped instance secondCountableMatrix (k : ℕ) : SecondCountableTopology (Matrix (Fin k) (Fin k) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℂ))

scoped instance secondCountableUnitary (k : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin k) ℂ) :=
  TopologicalSpace.Subtype.secondCountableTopology _

scoped instance secondCountableImage (g : GaugeGroup) : SecondCountableTopology g.image :=
  TopologicalSpace.Subtype.secondCountableTopology _

variable {s : Axis → ℕ+}

/-- Number of plaquettes `card(P)` of the rectangular lattice. -/
def plaquetteCount (s : Axis → ℕ+) : ℕ := Fintype.card (RectangularSite s × Directions)

/-! ### 6.1 Continuity and measurability of the energy -/

theorem continuous_rectPlaquette (x : RectangularSite s) (i j : Axis) :
    Continuous fun U : RectangularConfiguration g s => rectPlaquette U x i j := by
  unfold rectPlaquette; fun_prop

theorem continuous_rectEnergy : Continuous (rectEnergy (g := g) (s := s)) := by
  unfold rectEnergy
  refine continuous_finsetSum _ fun p _ => ?_
  have h1 : Continuous fun U : RectangularConfiguration g s =>
      (rectPlaquette U p.1 p.2.val.1 p.2.val.2).val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_rectPlaquette _ _ _))
  exact continuous_const.sub ((Complex.continuous_re.comp h1.matrix_trace).div_const _)

theorem measurable_rectEnergy : Measurable (rectEnergy (g := g) (s := s)) :=
  continuous_rectEnergy.measurable

/-! ### 6.2 Plaquette and energy bounds (unitarity) -/

/-- `|Re Tr u| ≤ n+1` for every `u` in the gauge group (entries of a unitary matrix have
modulus `≤ 1`). -/
theorem abs_re_trace_le (u : g.image) : |(u.val.val.trace).re| ≤ ((g.n + 1 : ℕ) : ℝ) := by
  have hu : u.val.val ∈ Matrix.unitaryGroup (Fin (g.n + 1)) ℂ := u.val.2
  calc |(u.val.val.trace).re| ≤ ‖u.val.val.trace‖ := Complex.abs_re_le_norm _
    _ = ‖∑ i, u.val.val i i‖ := rfl
    _ ≤ ∑ i, ‖u.val.val i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (g.n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hu i i
    _ = ((g.n + 1 : ℕ) : ℝ) := by simp

/-- Per-plaquette bound `0 ≤ 1 - Re Tr(u)/(n+1) ≤ 2`. -/
theorem plaquetteTerm_bounds (u : g.image) :
    0 ≤ 1 - (u.val.val.trace).re / ((g.n + 1 : ℕ) : ℝ) ∧
      1 - (u.val.val.trace).re / ((g.n + 1 : ℕ) : ℝ) ≤ 2 := by
  have hd : (0 : ℝ) < ((g.n + 1 : ℕ) : ℝ) := by positivity
  have h := abs_le.mp (abs_re_trace_le u)
  constructor
  · rw [sub_nonneg, div_le_one hd]; exact h.2
  · have : -1 ≤ (u.val.val.trace).re / ((g.n + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hd]; linarith [h.1]
    linarith

theorem rectEnergy_nonneg (U : RectangularConfiguration g s) : 0 ≤ rectEnergy U :=
  Finset.sum_nonneg fun _ _ => (plaquetteTerm_bounds _).1

/-- Global bound `E(U) ≤ 2 card(P)`. -/
theorem rectEnergy_le (U : RectangularConfiguration g s) :
    rectEnergy U ≤ 2 * (plaquetteCount s : ℝ) := by
  unfold rectEnergy plaquetteCount
  calc _ ≤ ∑ _p : RectangularSite s × Directions, (2 : ℝ) :=
        Finset.sum_le_sum fun _ _ => (plaquetteTerm_bounds _).2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-! ### 6.3 The Boltzmann density -/

theorem abs_beta_mul_rectEnergy_le (β : ℝ) (U : RectangularConfiguration g s) :
    |β * rectEnergy U| ≤ 2 * |β| * (plaquetteCount s : ℝ) := by
  rw [abs_mul, abs_of_nonneg (rectEnergy_nonneg U)]
  calc |β| * rectEnergy U ≤ |β| * (2 * (plaquetteCount s : ℝ)) :=
        mul_le_mul_of_nonneg_left (rectEnergy_le U) (abs_nonneg β)
    _ = 2 * |β| * (plaquetteCount s : ℝ) := by ring

/-- `exp(-2|β| card P) ≤ exp(-β E(U)) ≤ exp(2|β| card P)` for every real `β`. -/
theorem density_bounds (β : ℝ) (U : RectangularConfiguration g s) :
    Real.exp (-(2 * |β| * (plaquetteCount s : ℝ))) ≤ Real.exp (-β * rectEnergy U) ∧
      Real.exp (-β * rectEnergy U) ≤ Real.exp (2 * |β| * (plaquetteCount s : ℝ)) := by
  have h := abs_le.mp (abs_beta_mul_rectEnergy_le (g := g) β U)
  have e : -β * rectEnergy U = -(β * rectEnergy U) := by ring
  rw [e]
  exact ⟨Real.exp_le_exp.mpr (by linarith [h.2]), Real.exp_le_exp.mpr (by linarith [h.1])⟩

/-- For `β ≥ 0`, `exp(-β E(U)) ≤ 1`. -/
theorem density_le_one {β : ℝ} (hβ : 0 ≤ β) (U : RectangularConfiguration g s) :
    Real.exp (-β * rectEnergy U) ≤ 1 := by
  have := mul_nonneg hβ (rectEnergy_nonneg U)
  calc Real.exp (-β * rectEnergy U) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

theorem continuous_density (β : ℝ) :
    Continuous fun U : RectangularConfiguration g s => Real.exp (-β * rectEnergy U) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_rectEnergy)

/-! ### 6.4 Probability, integrability, bounds and positivity of `partition` -/

variable (haar : Measure g.image) [IsProbabilityMeasure haar]

/-- The product Haar measure is a probability measure. -/
instance productHaar.isProbabilityMeasure :
    IsProbabilityMeasure (productHaar (g := g) s haar) := by
  unfold productHaar; infer_instance

theorem integrable_density (β : ℝ) :
    Integrable (fun U : RectangularConfiguration g s => Real.exp (-β * rectEnergy U))
      (productHaar s haar) := by
  refine Integrable.of_bound (continuous_density β).aestronglyMeasurable
    (Real.exp (2 * |β| * (plaquetteCount s : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (density_bounds β U).2

/-- For every real `β`: `exp(-2|β| card P) ≤ Z_β(s) ≤ exp(2|β| card P)`. -/
theorem partition_bounds (β : ℝ) :
    Real.exp (-(2 * |β| * (plaquetteCount s : ℝ))) ≤ partition g haar β s ∧
      partition g haar β s ≤ Real.exp (2 * |β| * (plaquetteCount s : ℝ)) := by
  have hint := integrable_density (s := s) haar β
  constructor
  · calc Real.exp (-(2 * |β| * (plaquetteCount s : ℝ)))
          = ∫ _U, Real.exp (-(2 * |β| * (plaquetteCount s : ℝ))) ∂(productHaar (g := g) s haar) := by
            simp
      _ ≤ partition g haar β s :=
            integral_mono (integrable_const _) hint fun U => (density_bounds β U).1
  · calc partition g haar β s
          ≤ ∫ _U, Real.exp (2 * |β| * (plaquetteCount s : ℝ)) ∂(productHaar (g := g) s haar) :=
            integral_mono hint (integrable_const _) fun U => (density_bounds β U).2
      _ = _ := by simp

/-- **Positivity for every real `β`.** -/
theorem partition_pos (β : ℝ) : 0 < partition g haar β s :=
  lt_of_lt_of_le (Real.exp_pos _) (partition_bounds haar β).1

/-- **For `β ≥ 0`: `0 < exp(-2β card P) ≤ Z_β(s) ≤ 1`.** -/
theorem partition_bounds_of_nonneg {β : ℝ} (hβ : 0 ≤ β) :
    0 < Real.exp (-(2 * β * (plaquetteCount s : ℝ))) ∧
      Real.exp (-(2 * β * (plaquetteCount s : ℝ))) ≤ partition g haar β s ∧
      partition g haar β s ≤ 1 := by
  refine ⟨Real.exp_pos _, by simpa [abs_of_nonneg hβ] using (partition_bounds (s := s) haar β).1, ?_⟩
  calc partition g haar β s ≤ ∫ _U, (1 : ℝ) ∂(productHaar (g := g) s haar) :=
        integral_mono (integrable_density haar β) (integrable_const _) fun U => density_le_one hβ U
    _ = 1 := by simp

/-- **The logarithm acts on a strictly positive quantity:** `exp(F_β(s)) = Z_β(s)`. -/
theorem exp_freeEnergy (β : ℝ) : Real.exp (freeEnergy g haar β s) = partition g haar β s :=
  Real.exp_log (partition_pos haar β)

/-- `|F_β(s)| ≤ 2|β| card P`. -/
theorem abs_freeEnergy_le (β : ℝ) :
    |freeEnergy g haar β s| ≤ 2 * |β| * (plaquetteCount s : ℝ) := by
  have hb := partition_bounds (s := s) haar β
  have hpos := partition_pos (s := s) haar β
  unfold freeEnergy
  rw [abs_le]
  constructor
  · have := Real.log_le_log (Real.exp_pos _) hb.1
    rwa [Real.log_exp] at this
  · have := Real.log_le_log hpos hb.2
    rwa [Real.log_exp] at this

end Hardening

/-! ### 6.5 Specialization to the public family (no extra hypothesis) -/

/-- For the public family, every partition function entering the seed is a genuine
positive integral: `C.haar` is a probability measure by `WilsonFamily.probability`. -/
theorem family_partition_pos (C : WilsonFamily g) (N p : ℕ) (s : Axis → ℕ+) :
    0 < partition g C.haar (C.beta N p) s := by
  haveI := C.probability
  exact partition_pos C.haar (C.beta N p)

theorem family_exp_freeEnergy (C : WilsonFamily g) (N p : ℕ) (s : Axis → ℕ+) :
    Real.exp (freeEnergy g C.haar (C.beta N p) s) = partition g C.haar (C.beta N p) s := by
  haveI := C.probability
  exact exp_freeEnergy C.haar (C.beta N p)

/-- The concrete defect of the seed is a difference of logarithms of strictly positive
integrals: `Dret = 2 log Z(L,2L,2L,2L) - log Z(2L,…)` with both `Z > 0`. -/
theorem concreteRectangularDefect_spec (C : WilsonFamily g) (N p : ℕ) (L : ℕ+) :
    0 < partition g C.haar (C.beta N p) (seedBox L) ∧
      0 < partition g C.haar (C.beta N p) (cube (2 * L)) ∧
      concreteRectangularDefect C N p L =
        2 * Real.log (partition g C.haar (C.beta N p) (seedBox L)) -
          Real.log (partition g C.haar (C.beta N p) (cube (2 * L))) :=
  ⟨family_partition_pos C N p _, family_partition_pos C N p _, rfl⟩

end MassGapBridge
