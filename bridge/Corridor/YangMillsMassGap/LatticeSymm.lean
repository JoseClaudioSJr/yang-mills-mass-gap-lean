import YangMillsMassGap.G5C_Reflection

/-!
# Lattice isomorphisms preserve the Wilson partition function

Let `φ : X ≃ Y` be a bijection of sites and `π` a permutation of the four directions with
`φ(x + e_μ) = φ(x) + e_{π μ}`. Then `Z_β(X) = Z_β(Y)` (`partition_eq_of_iso`).

The plaquette orientation may be reversed by `π` (e.g. a swap of two axes); this is handled by the
unordered plaquette term `pterm U x μ ν`, symmetric in `(μ, ν)` because `Re tr u⁻¹ = Re tr u` on
`SU(2)`, and by `2 Σ_{μ<ν} = Σ_{μ≠ν}` (`two_plaqSum`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C

namespace YangMillsMassGap.LSymm

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "haarSU2" => YangMillsMassGap.G5B.haarG G

local notation "haarConfig" => YangMillsMassGap.G5B.haarConfigG G

local notation "partition" => YangMillsMassGap.G5B.partitionG G


variable {X : Type} [Lattice4D X]

/-- Plaquette term for an arbitrary (ordered) pair of directions. -/
def pterm (U : GaugeConfig G X) (x : X) (μ ν : Fin 4) : ℝ :=
  1 - (Matrix.trace ((U ⟨x, μ⟩ * U ⟨Lattice4D.shift x μ, ν⟩ * (U ⟨Lattice4D.shift x ν, μ⟩)⁻¹ *
    (U ⟨x, ν⟩)⁻¹ : SU2) : Matrix (Fin d) (Fin d) ℂ)).re / (d : ℝ)

theorem pterm_symm (U : GaugeConfig G X) (x : X) (μ ν : Fin 4) : pterm U x μ ν = pterm U x ν μ := by
  unfold pterm
  have e : U ⟨x, ν⟩ * U ⟨Lattice4D.shift x ν, μ⟩ * (U ⟨Lattice4D.shift x μ, ν⟩)⁻¹ * (U ⟨x, μ⟩)⁻¹ =
      (U ⟨x, μ⟩ * U ⟨Lattice4D.shift x μ, ν⟩ * (U ⟨Lattice4D.shift x ν, μ⟩)⁻¹ * (U ⟨x, ν⟩)⁻¹)⁻¹ := by
    group
  rw [e, re_trace_inv]

theorem plaqTerm_eq_pterm (U : GaugeConfig G X) (p : Plaquette X) :
    plaqTerm U p = pterm U p.site p.dir1 p.dir2 := rfl

theorem pair_sum (f : Fin 4 → Fin 4 → ℝ) (hf : ∀ μ ν, f μ ν = f ν μ) :
    2 * ∑ d : Fin 4 × Fin 4, (if d.1 < d.2 then f d.1 d.2 else 0) =
      ∑ μ, ∑ ν, if μ = ν then 0 else f μ ν := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp (config := { decide := true })
  rw [hf 1 0, hf 2 0, hf 3 0, hf 2 1, hf 3 1, hf 3 2]
  ring

theorem sum_lt_pairs (g : Fin 4 × Fin 4 → ℝ) :
    ∑ d : {d : Fin 4 × Fin 4 // d.1 < d.2}, g d.1 =
      ∑ d : Fin 4 × Fin 4, if d.1 < d.2 then g d else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) g).symm

variable [Fintype X]

/-- `2 Σ_p (1 − (1/d) Re tr U_p) = Σ_x Σ_{μ ≠ ν} pterm`. -/
theorem two_plaqSum (U : GaugeConfig G X) :
    2 * ∑ p : Plaquette X, plaqTerm U p =
      ∑ x, ∑ μ, ∑ ν, if μ = ν then 0 else pterm U x μ ν := by
  rw [← (plaqEquiv X).symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← pair_sum (pterm U x) (pterm_symm U x)]
  congr 1
  exact sum_lt_pairs (fun d => pterm U x d.1 d.2)

variable {Y : Type} [Lattice4D Y] [Fintype Y]

/-- The link bijection induced by `(φ, π)`. -/
def linkMap (φ : X ≃ Y) (π : Equiv.Perm (Fin 4)) : Link X ≃ Link Y where
  toFun ℓ := ⟨φ ℓ.site, π ℓ.dir⟩
  invFun m := ⟨φ.symm m.site, π.symm m.dir⟩
  left_inv ℓ := by cases ℓ; simp
  right_inv m := by cases m; simp

/-- **The Wilson action is invariant** under a lattice isomorphism. -/
theorem wilsonAction_iso (φ : X ≃ Y) (π : Equiv.Perm (Fin 4))
    (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) (π μ)) (β : ℝ)
    (V : GaugeConfig G Y) :
    wilsonAction β (fun ℓ => V (linkMap φ π ℓ)) = wilsonAction β V := by
  unfold wilsonAction
  congr 1
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h2
  rw [two_plaqSum, two_plaqSum]
  have hp : ∀ x μ ν, pterm (fun ℓ => V (linkMap φ π ℓ)) x μ ν = pterm V (φ x) (π μ) (π ν) := by
    intro x μ ν
    simp only [pterm, linkMap, Equiv.coe_fn_mk, hφ]
  simp_rw [hp]
  rw [← φ.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hin : ∀ μ, (∑ ν, if μ = ν then (0 : ℝ) else pterm V (φ x) (π μ) (π ν)) =
      ∑ ν, if π μ = ν then (0 : ℝ) else pterm V (φ x) (π μ) ν := by
    intro μ
    rw [← Equiv.sum_comp π (fun ν => if π μ = ν then (0 : ℝ) else pterm V (φ x) (π μ) ν)]
    simp only [π.injective.eq_iff]
  simp_rw [hin]
  exact Equiv.sum_comp π (fun μ => ∑ ν, if μ = ν then (0 : ℝ) else pterm V (φ x) μ ν)

/-- **Lattice isomorphisms preserve the partition function.** -/
theorem partition_eq_of_iso (φ : X ≃ Y) (π : Equiv.Perm (Fin 4))
    (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) (π μ)) (β : ℝ) :
    (YangMillsMassGap.G5B.partitionG G (Site := X)) β = (YangMillsMassGap.G5B.partitionG G (Site := Y)) β := by
  have hmp := measurePreserving_piCongrLeft (fun _ : Link Y => haarSU2) (linkMap φ π)
  have h := hmp.integral_comp' (g := fun V : GaugeConfig G Y => boltz β V)
  unfold partitionG haarConfigG
  refine Eq.trans ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show boltz β U = boltz β (MeasurableEquiv.piCongrLeft (fun _ => SU2) (linkMap φ π) U)
  unfold boltz
  rw [← wilsonAction_iso φ π hφ β]
  congr 3
  funext ℓ
  exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => SU2) (linkMap φ π) U ℓ).symm

end YangMillsMassGap.LSymm
