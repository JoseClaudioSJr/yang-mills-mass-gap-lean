import YangMillsMassGap.Gap

/-!
# The zero-momentum sector is the vacuum

For a public `WightmanTheory` satisfying W0, the spectral subspace of the
point `p = 0` is spanned by the vacuum. Consequently a state orthogonal to the
vacuum carries no spectral mass at `p = 0`, so a gap statement only has to
control nonzero momenta (as in `EnergyGap` and `MassGap`).

Proof: `φ = P({0}) ψ` has its diagonal measure concentrated at `0`, so the
spectral representation gives `⟨φ, U(x) φ⟩ = ‖φ‖²`; with unitarity this forces
`U(x) φ = φ`, and uniqueness of the vacuum makes `φ` a multiple of `Ω`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap

open YangMills MeasureTheory Set

/-- A vector `χ` of the same norm as `φ` with `⟨φ, χ⟩ = ‖φ‖²` equals `φ`. -/
theorem eq_of_inner_eq_norm_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {φ χ : F} (hn : ‖χ‖ = ‖φ‖) (hi : inner ℂ φ χ = ((‖φ‖ ^ 2 : ℝ) : ℂ)) : χ = φ := by
  have hre : RCLike.re (inner ℂ χ φ) = ‖φ‖ ^ 2 := by
    rw [← inner_conj_symm, hi]
    simp only [Complex.conj_ofReal, RCLike.re_to_complex]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have h : ‖χ - φ‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hn, hre]
    ring
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h))

variable {H : HilbertSpace} {Labels : FieldLabels} {T : WightmanTheory H Labels}

/-- The zero-momentum component of any state is translation invariant in the
weak sense `⟨φ, U(x) φ⟩ = ‖φ‖²`. -/
theorem inner_translation_zeroSector (hT : T.W0) (ψ : H.carrier) (x : Spacetime) :
    inner ℂ (T.energyMomentum.projection {0} ψ)
        (T.translations.operator x (T.energyMomentum.projection {0} ψ)) =
      ((‖T.energyMomentum.projection {0} ψ‖ ^ 2 : ℝ) : ℂ) := by
  have hnull : T.energyMomentum.diagonal (T.energyMomentum.projection {0} ψ) ({0}ᶜ) = 0 :=
    Spectral.diagonal_projection_null _ (measurableSet_singleton 0).compl
      (measurableSet_singleton 0) (by simp) ψ
  rw [← hT.spectralRepresentation, charFun_apply,
    integral_congr_ae (g := fun _ : Spacetime => (1 : ℂ))]
  · rw [integral_const]
    simp only [Complex.real_smul, mul_one]
    rw [Spectral.diagonal_real_eq _ MeasurableSet.univ, T.energyMomentum.univ]
    rfl
  · rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ hnull
    intro p hp
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    apply hp
    simp

/-- The zero-momentum component of any state is translation invariant. -/
theorem translation_zeroSector (hT : T.W0) (ψ : H.carrier) (x : Spacetime) :
    T.translations.operator x (T.energyMomentum.projection {0} ψ) =
      T.energyMomentum.projection {0} ψ :=
  eq_of_inner_eq_norm_sq (T.translations.unitary x _) (inner_translation_zeroSector hT ψ x)

/-- **States orthogonal to the vacuum have no zero-momentum component.** -/
theorem projection_zero_eq_zero_of_orthogonal (hT : T.W0) (ψ : H.carrier)
    (hψ : inner ℂ T.fields.vacuum.1 ψ = 0) :
    T.energyMomentum.projection {0} ψ = 0 := by
  obtain ⟨c, hc⟩ := hT.uniqueVacuum _ (translation_zeroSector hT ψ)
  have h1 := Spectral.inner_projection_self T.energyMomentum (measurableSet_singleton 0) ψ
  rw [← hc] at h1 ⊢
  rw [inner_smul_right, ← inner_conj_symm, hψ, map_zero, mul_zero] at h1
  have h2 : ‖c • T.fields.vacuum.1‖ ^ 2 = 0 := by exact_mod_cast h1.symm
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

/-- Diagonal form: `μ_ψ({0}) = 0` for `ψ ⊥ Ω`. -/
theorem diagonal_zero_eq_zero_of_orthogonal (hT : T.W0) (ψ : H.carrier)
    (hψ : inner ℂ T.fields.vacuum.1 ψ = 0) :
    T.energyMomentum.diagonal ψ {0} = 0 := by
  have h := Spectral.diagonal_real_eq T.energyMomentum (measurableSet_singleton 0) ψ
  rw [projection_zero_eq_zero_of_orthogonal hT ψ hψ, norm_zero] at h
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (by simpa using h)

end YangMillsMassGap
