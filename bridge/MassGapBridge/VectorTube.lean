import MassGapBridge.RegionGlue

/-!
# Vector tube (Block 9), first layer: density of centered word vectors

The corridor's `energyGap_of_decay` asks for heat decay on a set `S` whose closed span
contains `Ω^⊥` (inventory caveat §6.2). For a theory satisfying the public Wightman
axioms, W1 gives a dense common domain spanned by the word vectors
`fields.vector w = φ(f₁)…φ(fₖ)Ω` (`DomainAxioms.denseDomain`, `cyclicVacuum`).

Here we prove that the **centered** word vectors `ψ_w = vector w − ⟨Ω, vector w⟩ Ω`
satisfy that density hypothesis. Hence heat decay at rate `Δ` on every centered word
vector already gives the contract gaps (`hasGapsAt_of_wordDecay`).

This removes the abstract density hypothesis. It does **not** prove the decay: relating
`heat T ψ_w t` to Euclidean correlations (tube, boundary values, lattice limits) is the
rest of Block 9 and remains open.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Tube

open YangMills MeasureTheory Filter Topology YangMillsMassGap

variable {H : HilbertSpace} {Labels : FieldLabels}

/-- Projection onto `Ω^⊥`: `x ↦ x − ⟨Ω, x⟩ Ω`. -/
def centerL (Ω : H.carrier) : H.carrier →L[ℂ] H.carrier :=
  ContinuousLinearMap.id ℂ H.carrier - (innerSL ℂ Ω).smulRight Ω

theorem centerL_apply (Ω x : H.carrier) : centerL Ω x = x - inner ℂ Ω x • Ω := by
  simp [centerL]

/-- `centerL` fixes vectors orthogonal to `Ω`. -/
theorem centerL_of_orth {Ω x : H.carrier} (h : inner ℂ Ω x = 0) : centerL Ω x = x := by
  rw [centerL_apply, h, zero_smul, sub_zero]

/-- The centered word vectors of a Wightman field system. -/
def centeredWords (T : WightmanTheory H Labels) : Set H.carrier :=
  Set.range fun w : List (Labels.carrier × TestFunction) =>
    centerL T.fields.vacuum.1 (T.fields.vector w).1

/-- **Density.** Under W1, every vector orthogonal to the vacuum lies in the closed span
of the centered word vectors. -/
theorem orth_mem_closure_span_centeredWords {T : WightmanTheory H Labels} (hT : T.W1)
    (φ : H.carrier) (hφ : inner ℂ T.fields.vacuum.1 φ = 0) :
    φ ∈ closure (Submodule.span ℂ (centeredWords T) : Set H.carrier) := by
  set P := centerL T.fields.vacuum.1
  set W : Set H.carrier := Set.range fun w : List (Labels.carrier × TestFunction) =>
    (T.fields.vector w).1
  -- the domain, as a set of `H`, is the span of the word vectors
  have hdom : (T.fields.domain : Set H.carrier) ⊆ Submodule.span ℂ W := by
    intro x hx
    have hcyc := hT.domain.cyclicVacuum
    rw [SetLike.mem_coe, hcyc] at hx
    exact hx
  -- `P` maps the span of the words into the span of the centered words
  have hmap : ∀ x ∈ Submodule.span ℂ W, P x ∈ Submodule.span ℂ (centeredWords T) := by
    intro x hx
    have : Submodule.map (P : H.carrier →ₗ[ℂ] H.carrier) (Submodule.span ℂ W) ≤
        Submodule.span ℂ (centeredWords T) := by
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, rfl⟩
    exact this ⟨x, hx, rfl⟩
  have hφd : φ ∈ closure (T.fields.domain : Set H.carrier) := by
    rw [hT.domain.denseDomain.closure_eq]; trivial
  have hcl : P φ ∈ closure (P '' (T.fields.domain : Set H.carrier)) :=
    mem_closure_image P.continuous.continuousAt hφd
  rw [centerL_of_orth hφ] at hcl
  refine closure_mono ?_ hcl
  rintro _ ⟨x, hx, rfl⟩
  exact hmap x (hdom hx)

/-- **Gap from decay on centered word vectors.** Under the Wightman axioms, heat decay at
rate `Δ` on every centered word vector gives the contract energy and mass gaps. -/
theorem hasGapsAt_of_wordDecay {T : WightmanTheory H Labels} (hT : T.Axioms) {Δ : ℝ}
    (hΔ : 0 < Δ)
    (hdecay : ∀ w : List (Labels.carrier × TestFunction), ∃ A : ℝ, ∀ t : ℝ, 0 ≤ t →
      heat T (centerL T.fields.vacuum.1 (T.fields.vector w).1) t ≤ A * Real.exp (-(Δ * t))) :
    HasEnergyGapAt T Δ ∧ HasMassGapAt T Δ :=
  RegionGlue.hasGapsAt_of_decay hT hΔ (centeredWords T)
    (orth_mem_closure_span_centeredWords hT.w1)
    (by rintro _ ⟨w, rfl⟩; exact hdecay w)

/-- Same, at the quantitative target. -/
theorem hasMassGapAt_gapTarget_of_wordDecay {T : WightmanTheory H Labels} (hT : T.Axioms)
    {ℓStar : ℝ} (hℓ : 0 < ℓStar)
    (hdecay : ∀ w : List (Labels.carrier × TestFunction), ∃ A : ℝ, ∀ t : ℝ, 0 ≤ t →
      heat T (centerL T.fields.vacuum.1 (T.fields.vector w).1) t ≤
        A * Real.exp (-(gapTarget ℓStar * t))) :
    HasMassGapAt T (gapTarget ℓStar) :=
  (hasGapsAt_of_wordDecay hT (gapTarget_pos hℓ) hdecay).2

/-! ## 2. Fourier–Laplace function of a state (Block 9C, one time variable)

For `ψ ∈ H` put `F_ψ(z) = ∫ exp(i z p⁰) dμ_ψ(p)`. Under W0 the spectral measure lives on
the forward cone (so `p⁰ ≥ 0` a.e.), hence:

* on the real axis `F_ψ(t) = ⟨ψ, U(t e₀) ψ⟩` (`tubeFun_real`, spectral representation);
* on the imaginary axis `F_ψ(i s) = heat T ψ s` (`tubeFun_imag`);
* `|F_ψ(z)| ≤ μ_ψ(ℝ⁴)` for `Im z ≥ 0`, `F_ψ` is continuous on the closed upper half-plane
  and holomorphic on the open one. -/

section Laplace

variable {T : WightmanTheory H Labels}

/-- `F_ψ(z) = ∫ exp(i z p⁰) dμ_ψ(p)`. -/
def tubeFun (T : WightmanTheory H Labels) (ψ : H.carrier) (z : ℂ) : ℂ :=
  ∫ p, Complex.exp (z * (time p : ℂ) * Complex.I) ∂(T.energyMomentum.diagonal ψ)

/-- Under W0, `p⁰ ≥ 0` for `μ_ψ`-a.e. `p`. -/
theorem ae_time_nonneg (hT : T.W0) (ψ : H.carrier) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal ψ), 0 ≤ time p := by
  have hC := (Spectral.projection_eq_zero_iff _ measurableSet_forwardCone.compl).1
    hT.positiveEnergy ψ
  have hae : ∀ᵐ p ∂(T.energyMomentum.diagonal ψ), p ∈ forwardCone :=
    measure_eq_zero_iff_ae_notMem.1 hC |>.mono fun p hp => by simpa using hp
  filter_upwards [hae] with p hp
  exact (norm_nonneg _).trans hp

theorem norm_exp_tube (z : ℂ) (τ : ℝ) :
    ‖Complex.exp (z * (τ : ℂ) * Complex.I)‖ = Real.exp (-(z.im * τ)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_exp_tube_le {z : ℂ} (hz : 0 ≤ z.im) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖Complex.exp (z * (τ : ℂ) * Complex.I)‖ ≤ 1 := by
  rw [norm_exp_tube, Real.exp_le_one_iff]
  have := mul_nonneg hz hτ
  linarith

theorem continuous_time' : Continuous (time : Spacetime → ℝ) := continuous_time

theorem aestronglyMeasurable_exp_tube (ψ : H.carrier) (z : ℂ) :
    AEStronglyMeasurable (fun p : Spacetime => Complex.exp (z * (time p : ℂ) * Complex.I))
      (T.energyMomentum.diagonal ψ) :=
  (Complex.continuous_exp.comp ((continuous_const.mul
    (Complex.continuous_ofReal.comp continuous_time)).mul continuous_const)).aestronglyMeasurable

theorem integrable_exp_tube (hT : T.W0) (ψ : H.carrier) {z : ℂ} (hz : 0 ≤ z.im) :
    Integrable (fun p : Spacetime => Complex.exp (z * (time p : ℂ) * Complex.I))
      (T.energyMomentum.diagonal ψ) :=
  (integrable_const (1 : ℝ)).mono' (aestronglyMeasurable_exp_tube ψ z)
    ((ae_time_nonneg hT ψ).mono fun _ hp => norm_exp_tube_le hz hp)

/-- On the real axis: `F_ψ(t) = ⟨ψ, U(t e₀) ψ⟩`. -/
theorem tubeFun_real (hT : T.W0) (ψ : H.carrier) (t : ℝ) :
    tubeFun T ψ t = inner ℂ ψ
      (T.translations.operator (EuclideanSpace.single timeAxis t) ψ) := by
  rw [← hT.spectralRepresentation, charFun_apply]
  unfold tubeFun
  congr 1
  funext p
  congr 1
  rw [EuclideanSpace.inner_single_right]
  simp [time]

/-- On the imaginary axis: `F_ψ(i s) = heat T ψ s`. -/
theorem tubeFun_imag (ψ : H.carrier) (s : ℝ) :
    tubeFun T ψ ((s : ℂ) * Complex.I) = (heat T ψ s : ℂ) := by
  unfold tubeFun heat
  rw [← integral_complex_ofReal]
  congr 1
  funext p
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `|F_ψ(z)| ≤ μ_ψ(ℝ⁴)` on the closed upper half-plane. -/
theorem norm_tubeFun_le (hT : T.W0) (ψ : H.carrier) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖tubeFun T ψ z‖ ≤ (T.energyMomentum.diagonal ψ).real Set.univ := by
  unfold tubeFun
  have h := norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
    ((ae_time_nonneg hT ψ).mono fun _ hp => norm_exp_tube_le hz hp)
  simpa using h

/-- `F_ψ` is continuous on the closed upper half-plane. -/
theorem continuousOn_tubeFun (hT : T.W0) (ψ : H.carrier) :
    ContinuousOn (tubeFun T ψ) {z : ℂ | 0 ≤ z.im} := by
  refine continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
    (fun z _ => aestronglyMeasurable_exp_tube ψ z) ?_ (integrable_const _) ?_
  · intro z hz
    exact (ae_time_nonneg hT ψ).mono fun _ hp => norm_exp_tube_le hz hp
  · exact Eventually.of_forall fun p => (Complex.continuous_exp.comp
      ((continuous_id.mul continuous_const).mul continuous_const)).continuousOn

/-- `τ e^{-δ τ} ≤ δ⁻¹` for `δ > 0`. -/
theorem mul_exp_neg_le {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    τ * Real.exp (-(δ * τ)) ≤ δ⁻¹ := by
  have h1 : δ * τ + 1 ≤ Real.exp (δ * τ) := Real.add_one_le_exp _
  have h2 : 0 < Real.exp (δ * τ) := Real.exp_pos _
  have h3 : δ⁻¹ * (δ * τ + 1) ≤ δ⁻¹ * Real.exp (δ * τ) :=
    mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hδ.le)
  have h4 : δ⁻¹ * (δ * τ + 1) = τ + δ⁻¹ := by field_simp
  have h5 : τ ≤ δ⁻¹ * Real.exp (δ * τ) := by linarith [inv_pos.2 hδ]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ h2]
  linarith

/-- `F_ψ` is holomorphic on the open upper half-plane. -/
theorem differentiableOn_tubeFun (hT : T.W0) (ψ : H.carrier) :
    DifferentiableOn ℂ (tubeFun T ψ) {z : ℂ | 0 < z.im} := by
  intro z₀ hz₀
  have hz₀' : 0 < z₀.im := hz₀
  set δ : ℝ := z₀.im / 2 with hδdef
  have hδ : 0 < δ := half_pos hz₀'
  have him : ∀ z ∈ Metric.ball z₀ δ, δ ≤ z.im := by
    intro z hz
    have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have h2 : ‖z - z₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    have := neg_abs_le (z.im - z₀.im)
    linarith
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := T.energyMomentum.diagonal ψ)
    (F := fun z p => Complex.exp (z * (time p : ℂ) * Complex.I))
    (F' := fun z p => Complex.exp (z * (time p : ℂ) * Complex.I) * ((time p : ℂ) * Complex.I))
    (bound := fun _ => δ⁻¹) (x₀ := z₀) (Metric.ball_mem_nhds z₀ hδ)
    (Eventually.of_forall fun z => aestronglyMeasurable_exp_tube ψ z)
    (integrable_exp_tube hT ψ hz₀'.le)
    ((aestronglyMeasurable_exp_tube ψ z₀).mul
      ((Complex.continuous_ofReal.comp continuous_time).mul
        continuous_const).aestronglyMeasurable)
    ((ae_time_nonneg hT ψ).mono fun p hp z hz => by
      rw [norm_mul, norm_exp_tube, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hp]
      have hz' := him z hz
      have e1 : Real.exp (-(z.im * time p)) ≤ Real.exp (-(δ * time p)) := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_right hz' hp
        linarith
      calc Real.exp (-(z.im * time p)) * time p
          ≤ Real.exp (-(δ * time p)) * time p := mul_le_mul_of_nonneg_right e1 hp
        _ = time p * Real.exp (-(δ * time p)) := mul_comm _ _
        _ ≤ δ⁻¹ := mul_exp_neg_le hδ _)
    (integrable_const _)
    (Eventually.of_forall fun p z _ => by
      have := ((hasDerivAt_id z).mul_const ((time p : ℂ))).mul_const Complex.I |>.cexp
      simpa using this)
  exact hd.2.differentiableAt.differentiableWithinAt

end Laplace

/-! ## 3. Word vectors: adjoints and translations (Block 9A, algebraic part)

`vecFrom w b` applies the letters of `w` to the domain vector `b` (`vector w = vecFrom w Ω`).
W1 (adjoint axiom) moves a word across the inner product; W2 (field covariance, vacuum
invariance) moves a translation through a word. Combined:

`⟨vector w, U(x) vector w'⟩ = ⟨Ω, vector ((adj w)ʳᵉᵛ ++ τₓ w')⟩`,

i.e. the real-axis value `F_ψ(t)` of a word vector is a Wightman vacuum expectation. -/

section Words

open WightmanTheory FieldSystem

variable (T : WightmanTheory H Labels)

/-- Apply the letters of a word to a domain vector. -/
def vecFrom : List (Labels.carrier × TestFunction) → T.fields.domain → T.fields.domain
  | [], b => b
  | a :: w, b => T.fields.field a.1 a.2 (vecFrom w b)

theorem vector_eq_vecFrom (w : List (Labels.carrier × TestFunction)) :
    T.fields.vector w = vecFrom T w T.fields.vacuum := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [FieldSystem.vector, vecFrom, ih]

theorem vecFrom_append (u w : List (Labels.carrier × TestFunction)) (b : T.fields.domain) :
    vecFrom T (u ++ w) b = vecFrom T u (vecFrom T w b) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [vecFrom, ih]

/-- Adjoint letters. -/
def adjWord (w : List (Labels.carrier × TestFunction)) : List (Labels.carrier × TestFunction) :=
  w.map fun a => (T.adjointLabel a.1, conjugateTest a.2)

/-- W1 moves a word across the inner product. -/
theorem inner_vecFrom (hT : T.W1) (w : List (Labels.carrier × TestFunction))
    (a y : T.fields.domain) :
    inner ℂ (vecFrom T w a).1 y.1 = inner ℂ a.1 (vecFrom T (adjWord T w).reverse y).1 := by
  induction w generalizing y with
  | nil => rfl
  | cons l w ih =>
    show inner ℂ (T.fields.field l.1 l.2 (vecFrom T w a)).1 y.1 = _
    rw [hT.adjoint, ih]
    simp [adjWord, List.reverse_cons, vecFrom_append, vecFrom]

/-- Translated letters (by the pure translation `x`). -/
def transWord (x : Spacetime) (w : List (Labels.carrier × TestFunction)) :
    List (Labels.carrier × TestFunction) :=
  w.map fun a => (T.poincare.onLabels (T.poincare.pureTranslation x) a.1,
    T.poincare.onTests (T.poincare.pureTranslation x) a.2)

/-- W2 moves a translation through a word applied to the vacuum. -/
theorem translate_vector (hT : T.W2) (x : Spacetime) (w : List (Labels.carrier × TestFunction)) :
    T.translations.operator x (T.fields.vector w).1 = (T.fields.vector (transWord T x w)).1 := by
  rw [← T.translationCompatibility]
  induction w with
  | nil => exact hT.vacuumInvariant _
  | cons l w ih =>
    show T.poincare.onStates _ (T.fields.field l.1 l.2 (T.fields.vector w)).1 = _
    rw [hT.fieldCovariance]
    simp only [transWord, List.map_cons, FieldSystem.vector]
    congr 2
    exact Subtype.ext ih

/-- **Wightman form of the real-axis values.** -/
theorem inner_vector_translate (hT : T.Axioms) (x : Spacetime)
    (w w' : List (Labels.carrier × TestFunction)) :
    inner ℂ (T.fields.vector w).1 (T.translations.operator x (T.fields.vector w').1) =
      inner ℂ T.fields.vacuum.1
        (T.fields.vector ((adjWord T w).reverse ++ transWord T x w')).1 := by
  rw [translate_vector T hT.w2, vector_eq_vecFrom T w, vector_eq_vecFrom T (_ ++ _),
    vecFrom_append, ← vector_eq_vecFrom T (transWord T x w')]
  exact inner_vecFrom T hT.w1 w _ _

/-- Translations fix the vacuum (W2). -/
theorem translate_vacuum (hT : T.W2) (x : Spacetime) :
    T.translations.operator x T.fields.vacuum.1 = T.fields.vacuum.1 := by
  rw [← T.translationCompatibility]; exact hT.vacuumInvariant _

/-- Translations preserve inner products. -/
theorem inner_translate (x : Spacetime) (a b : H.carrier) :
    inner ℂ (T.translations.operator x a) (T.translations.operator x b) = inner ℂ a b := by
  let L : H.carrier →ₗᵢ[ℂ] H.carrier :=
    { toLinearMap := (T.translations.operator x).toLinearMap
      norm_map' := T.translations.unitary x }
  exact L.inner_map_map a b

/-- **Truncated Wightman form.** For the centered word vector `ψ_w`,
`F_{ψ_w}(t) = ⟨vector w, U(t e₀) vector w⟩ − |⟨Ω, vector w⟩|²`. -/
theorem tubeFun_centered_real (hT : T.Axioms) (w : List (Labels.carrier × TestFunction))
    (t : ℝ) :
    tubeFun T (centerL T.fields.vacuum.1 (T.fields.vector w).1) t =
      inner ℂ T.fields.vacuum.1 (T.fields.vector
        ((adjWord T w).reverse ++ transWord T (EuclideanSpace.single timeAxis t) w)).1 -
      (starRingEnd ℂ) (inner ℂ T.fields.vacuum.1 (T.fields.vector w).1) *
        inner ℂ T.fields.vacuum.1 (T.fields.vector w).1 := by
  rw [tubeFun_real hT.w0, ← inner_vector_translate T hT]
  set Ω := T.fields.vacuum.1
  set v := (T.fields.vector w).1
  set U := T.translations.operator (EuclideanSpace.single timeAxis t)
  set c : ℂ := inner ℂ Ω v
  have hUΩ : U Ω = Ω := translate_vacuum T hT.w2 _
  have hΩUv : inner ℂ Ω (U v) = c := by
    rw [← hUΩ, inner_translate]
  have hvΩ : inner ℂ v Ω = (starRingEnd ℂ) c := by rw [inner_conj_symm]
  have hΩΩ : inner ℂ Ω Ω = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hT.w1.domain.normalizedVacuum]; simp
  rw [centerL_apply, map_sub, map_smul, hUΩ]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hΩUv, hvΩ,
    hΩΩ]
  ring

end Words

/-! ## 4. Boundary uniqueness, continuous version (Block 9D, part 1)

Phragmén–Lindelöf on the upper half-plane (by rotation from Mathlib's right half-plane
version): a bounded function, holomorphic on `Im z > 0`, continuous on `Im z ≥ 0` and zero
on `ℝ`, vanishes. Consequently `heat T ψ s = G(i s)` for **any** bounded holomorphic `G`
on the upper half-plane, continuous up to `ℝ`, whose real-axis values are
`⟨ψ, U(t e₀) ψ⟩`. For word vectors these real-axis values are truncated Wightman functions
(`tubeFun_centered_real`).

The public continuation has **distributional** boundary values (`Reconstructed.boundary`);
the distributional version of this uniqueness is not proved here. -/

section Uniqueness

open Complex

/-- **Phragmén–Lindelöf, upper half-plane.** -/
theorem eq_zero_upper_of_bounded {f : ℂ → ℂ} (hd : DiffContOnCl ℂ f {z : ℂ | 0 < z.im})
    {M : ℝ} (hb : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ M) (h0 : ∀ t : ℝ, f t = 0) {z : ℂ}
    (hz : 0 ≤ z.im) : f z = 0 := by
  set g : ℂ → ℂ := fun w => f (w * I)
  have hmap : Set.MapsTo (fun w : ℂ => w * I) {w : ℂ | 0 < w.re} {z : ℂ | 0 < z.im} := by
    intro w hw; simpa using hw
  have hg : DiffContOnCl ℂ g {w : ℂ | 0 < w.re} :=
    hd.comp (differentiable_id.mul_const I).diffContOnCl hmap
  have hgb : ∀ w : ℂ, 0 ≤ w.re → ‖g w‖ ≤ M := fun w hw => hb _ (by simpa using hw)
  have key : ‖g (-(z * I))‖ ≤ 0 := by
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real hg ?_ ?_ ?_ (by simpa using hz)
    · refine ⟨1, by norm_num, 0, ?_⟩
      refine Asymptotics.IsBigO.of_bound M ?_
      refine Filter.eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_)
      simpa using hgb w (le_of_lt hw)
    · refine ⟨M, Filter.eventually_map.2 ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      exact hgb x (by simpa using hx)
    · intro x
      have : g (x * I) = 0 := by
        show f (x * I * I) = 0
        rw [mul_assoc, I_mul_I, mul_neg_one, ← ofReal_neg]
        exact h0 _
      rw [this, norm_zero]
  have hgz : g (-(z * I)) = f z := by
    show f (-(z * I) * I) = f z
    congr 1
    rw [neg_mul, mul_assoc, I_mul_I]; ring
  rw [← hgz]
  exact norm_le_zero_iff.1 key

/-- Two bounded holomorphic functions on the upper half-plane, continuous up to `ℝ`,
that agree on `ℝ` agree on the closed upper half-plane. -/
theorem eqOn_upper_of_bounded {f g : ℂ → ℂ} (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.im})
    (hg : DiffContOnCl ℂ g {z : ℂ | 0 < z.im}) {M N : ℝ}
    (hfb : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ M) (hgb : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ N)
    (heq : ∀ t : ℝ, f t = g t) {z : ℂ} (hz : 0 ≤ z.im) : f z = g z := by
  have h := eq_zero_upper_of_bounded (f := fun w => f w - g w) (hf.sub hg) (M := M + N)
    (fun w hw => (norm_sub_le _ _).trans (add_le_add (hfb w hw) (hgb w hw)))
    (fun t => sub_eq_zero.2 (heq t)) hz
  exact sub_eq_zero.1 h

variable {T : WightmanTheory H Labels}

theorem closure_upper : closure {z : ℂ | 0 < z.im} = {z : ℂ | 0 ≤ z.im} := by
  exact closure_setOf_lt_im 0

theorem diffContOnCl_tubeFun (hT : T.W0) (ψ : H.carrier) :
    DiffContOnCl ℂ (tubeFun T ψ) {z : ℂ | 0 < z.im} :=
  ⟨differentiableOn_tubeFun hT ψ, by rw [closure_upper]; exact continuousOn_tubeFun hT ψ⟩

/-- **Heat from any bounded holomorphic extension of the real-axis values.** -/
theorem heat_eq_of_extension (hT : T.W0) (ψ : H.carrier) {G : ℂ → ℂ}
    (hG : DiffContOnCl ℂ G {z : ℂ | 0 < z.im}) {N : ℝ} (hGb : ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ N)
    (hreal : ∀ t : ℝ, G t = inner ℂ ψ
      (T.translations.operator (EuclideanSpace.single timeAxis t) ψ))
    {s : ℝ} (hs : 0 ≤ s) : (heat T ψ s : ℂ) = G ((s : ℂ) * I) := by
  rw [← tubeFun_imag]
  exact eqOn_upper_of_bounded (diffContOnCl_tubeFun hT ψ) hG
    (fun z hz => norm_tubeFun_le hT ψ hz) hGb
    (fun t => (tubeFun_real hT ψ t).trans (hreal t).symm) (by simpa using hs)

/-- Truncated Wightman function of a word in the time translation `t e₀`. -/
def truncW (T : WightmanTheory H Labels) (w : List (Labels.carrier × TestFunction)) (t : ℝ) : ℂ :=
  inner ℂ T.fields.vacuum.1 (T.fields.vector
      ((adjWord T w).reverse ++ transWord T (EuclideanSpace.single timeAxis t) w)).1 -
    (starRingEnd ℂ) (inner ℂ T.fields.vacuum.1 (T.fields.vector w).1) *
      inner ℂ T.fields.vacuum.1 (T.fields.vector w).1

/-- **Reduction of the gap to holomorphic extensions of truncated Wightman functions.**
If every word's truncated Wightman function `truncW T w` extends to a bounded holomorphic
function `G_w` on the upper half-plane (continuous up to `ℝ`) with
`‖G_w(i s)‖ ≤ A_w e^{-Δ s}`, the theory has the contract energy and mass gaps at `Δ`. -/
theorem hasGapsAt_of_extensions (hT : T.Axioms) {Δ : ℝ} (hΔ : 0 < Δ)
    (hext : ∀ w : List (Labels.carrier × TestFunction), ∃ G : ℂ → ℂ,
      DiffContOnCl ℂ G {z : ℂ | 0 < z.im} ∧ (∃ N : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ N) ∧
      (∀ t : ℝ, G t = truncW T w t) ∧
      ∃ A : ℝ, ∀ s : ℝ, 0 ≤ s → ‖G ((s : ℂ) * I)‖ ≤ A * Real.exp (-(Δ * s))) :
    HasEnergyGapAt T Δ ∧ HasMassGapAt T Δ := by
  refine hasGapsAt_of_wordDecay hT hΔ fun w => ?_
  obtain ⟨G, hG, ⟨N, hGb⟩, hreal, A, hA⟩ := hext w
  refine ⟨A, fun s hs => ?_⟩
  have h := heat_eq_of_extension hT.w0 _ hG hGb (fun t => by
      rw [hreal t, ← tubeFun_real hT.w0, tubeFun_centered_real T hT]; rfl) hs
  have hre : heat T (centerL T.fields.vacuum.1 (T.fields.vector w).1) s ≤
      ‖G ((s : ℂ) * I)‖ := by
    rw [← h, Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
  exact hre.trans (hA s hs)

end Uniqueness

end MassGapBridge.Tube
