import YangMillsMassGap.G5C_Locality

/-!
# G5-C1-E (part 2): crossing links, the doubling `c = v w⁻¹`, and the boundary identity

Torus `(ZMod L)^4`, `L = 2N`. A temporal link `⟨x, 0⟩` **crosses a reflection plane** when
`val(x₀) + 1 = N` or `= L` (from time `N − 1` to `N`, or from `L − 1` to `0`).

**Geometry** (`trefl_crossing`, `reflLink_crossing`, `reflConfig_crossing`): a crossing link
is fixed by `θ` *as a link* and `Θ` inverts its variable, `(ΘU)_c = U_c⁻¹`; it belongs to
neither half. At a crossing site `θx = x + e₀`, so for a spatial link at the lower end,
`(ΘU)_{⟨x,k⟩} = U_{⟨x+e₀,k⟩}` (`reflConfig_spatial_crossing`): the reflection of the link
below the plane is the link above it.

**Doubling** (`haarSU2_doubling`): if `v, w` are independent and Haar distributed, then
`v w⁻¹` is Haar distributed (Fubini + right invariance). So each crossing variable `c` can
be replaced by `v w⁻¹` without changing the measure, and `c ↦ c⁻¹` becomes `v ↔ w`.

**Boundary identity** (`bdry_identity`): for a crossing plaquette with lower spatial link
`a = U_{⟨x,k⟩}`, upper spatial link `b = U_{⟨x+e₀,k⟩}` and crossing links `c = v w⁻¹`,
`c' = v' w'⁻¹` (at `x` and `x + e_k`),

  `Re tr(c b c'⁻¹ a⁻¹) = Re tr(X · Yᴴ)`,  `X = v'⁻¹ a⁻¹ v`,  `Y = w'⁻¹ b⁻¹ w`.

`X` involves only the lower link and the `v`'s; `Y` is the same expression with `a ↦ b` (the
reflected link) and `v ↦ w`. The left side is exactly the holonomy of the plaquette
(`holonomy_crossing`). This is the form `Re tr(A Bᴴ)` of the kernel lemma (C1-D), with
coefficient `γ = β/2 ≥ 0`.

Not yet: the doubled measure on whole configurations, the product of the boundary kernels,
and the integration giving reflection positivity of `μ_β`.
-/

set_option autoImplicit false

open MeasureTheory Matrix YangMillsMassGap.G5A YangMillsMassGap.G5B

noncomputable section

namespace YangMillsMassGap.G5C

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "haarSU2" => YangMillsMassGap.G5B.haarG G


variable {L : ℕ} [NeZero L] {N : ℕ}

/-! ## Geometry of the crossing links -/

/-- At a crossing time, `2(x₀ + 1) = 0` in `ZMod L`. -/
theorem two_mul_succ_crossing (hLN : L = 2 * N) (x : Torus4D L)
    (hx : (x 0).val + 1 = N ∨ (x 0).val + 1 = L) : 2 * (x 0 + 1) = 0 := by
  have hd : L ∣ 2 * ((x 0).val + 1) := by
    rcases hx with h | h
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩
  have hz := (ZMod.natCast_eq_zero_iff (2 * ((x 0).val + 1)) L).2 hd
  push_cast at hz
  rwa [ZMod.natCast_zmod_val] at hz

/-- **A crossing site is reflected one step up**: `θx = x + e₀`. -/
theorem trefl_crossing (hLN : L = 2 * N) (x : Torus4D L)
    (hx : (x 0).val + 1 = N ∨ (x 0).val + 1 = L) : trefl x = torusShift x 0 := by
  have h2 := two_mul_succ_crossing hLN x hx
  funext ν
  by_cases h : ν = 0
  · subst h
    simp only [trefl, torusShift, ↓reduceIte]
    linear_combination -h2
  · simp [trefl, torusShift, h]

/-- `θ(x + e₀) = x` at a crossing site. -/
theorem trefl_shift0_crossing (hLN : L = 2 * N) (x : Torus4D L)
    (hx : (x 0).val + 1 = N ∨ (x 0).val + 1 = L) : trefl (torusShift x 0) = x := by
  rw [← trefl_crossing hLN x hx, trefl_trefl]

/-- **A crossing link is fixed by `θ`.** -/
theorem reflLink_crossing (hLN : L = 2 * N) (x : Torus4D L)
    (hx : (x 0).val + 1 = N ∨ (x 0).val + 1 = L) : reflLink (⟨x, 0⟩ : Link (Torus4D L)) = ⟨x, 0⟩ := by
  simp only [reflLink, ↓reduceIte, trefl_shift0_crossing hLN x hx]

/-- **`Θ` inverts a crossing variable.** -/
theorem reflConfig_crossing (hLN : L = 2 * N) (U : GaugeConfig G (Torus4D L)) (x : Torus4D L)
    (hx : (x 0).val + 1 = N ∨ (x 0).val + 1 = L) :
    reflConfig U ⟨x, 0⟩ = (U ⟨x, 0⟩)⁻¹ := by
  simp only [reflConfig, ↓reduceIte, reflLink_crossing hLN x hx]

/-- The reflection of the spatial link below the plane is the link above it. -/
theorem reflConfig_spatial_crossing (hLN : L = 2 * N) (U : GaugeConfig G (Torus4D L))
    (x : Torus4D L) (hx : (x 0).val + 1 = N ∨ (x 0).val + 1 = L) {k : Fin 4} (hk : k ≠ 0) :
    reflConfig U ⟨x, k⟩ = U ⟨torusShift x 0, k⟩ := by
  simp only [reflConfig, reflLink, hk, ↓reduceIte, trefl_crossing hLN x hx]

/-! ## Doubling -/

/-- **`v w⁻¹` is Haar distributed** when `v, w` are independent Haar. -/
theorem haarSU2_doubling :
    ((haarSU2).prod haarSU2).map (fun p : SU2 × SU2 => p.1 * p.2⁻¹) = haarSU2 := by
  have hφ : Measurable (fun p : SU2 × SU2 => p.1 * p.2⁻¹) :=
    (continuous_fst.mul continuous_snd.inv).measurable
  ext s hs
  rw [Measure.map_apply hφ hs, Measure.prod_apply_symm (hφ hs)]
  have hfib : ∀ y : SU2,
      haarSU2 ((fun x => (x, y)) ⁻¹' ((fun p : SU2 × SU2 => p.1 * p.2⁻¹) ⁻¹' s)) = haarSU2 s := by
    intro y
    have hm : Measurable (fun x : SU2 => x * y⁻¹) := (continuous_mul_const _).measurable
    show haarSU2 ((fun x : SU2 => x * y⁻¹) ⁻¹' s) = haarSU2 s
    rw [← Measure.map_apply hm hs, haarSU2_map_mul_right]
  simp_rw [hfib]
  simp

/-! ## The boundary identity -/

/-- **Boundary identity**: `Re tr(c b c'⁻¹ a⁻¹) = Re tr(X Yᴴ)` with `c = v w⁻¹`, `c' = v' w'⁻¹`,
`X = v'⁻¹ a⁻¹ v`, `Y = w'⁻¹ b⁻¹ w`. -/
theorem bdry_identity (a b v v' w w' : SU2) :
    (Matrix.trace (((v * w⁻¹) * b * (v' * w'⁻¹)⁻¹ * a⁻¹ : SU2) :
      Matrix (Fin d) (Fin d) ℂ)).re =
      frob ((v'⁻¹ * a⁻¹ * v : SU2) : Matrix (Fin d) (Fin d) ℂ)
        ((w'⁻¹ * b⁻¹ * w : SU2) : Matrix (Fin d) (Fin d) ℂ) := by
  unfold frob
  rw [← star_eq_conjTranspose, ← coe_inv_SU2, ← Submonoid.coe_mul]
  have h1 : (v * w⁻¹) * b * (v' * w'⁻¹)⁻¹ * a⁻¹ = (v * w⁻¹ * b * w') * (v'⁻¹ * a⁻¹) := by group
  have h2 : (v'⁻¹ * a⁻¹ * v) * (w'⁻¹ * b⁻¹ * w)⁻¹ = (v'⁻¹ * a⁻¹) * (v * w⁻¹ * b * w') := by group
  rw [h1, h2]
  simp only [Submonoid.coe_mul]
  congr 1
  exact (Matrix.trace_mul_comm _ _).trans (by simp only [Matrix.mul_assoc])

/-- The holonomy of the temporal plaquette at `x` in direction `k` is `c b c'⁻¹ a⁻¹`. -/
theorem holonomy_crossing (U : GaugeConfig G (Torus4D L)) (x : Torus4D L) {k : Fin 4}
    (h0k : (0 : Fin 4) < k) :
    plaquetteHolonomy U ⟨x, 0, k, h0k⟩ =
      U ⟨x, 0⟩ * U ⟨torusShift x 0, k⟩ * (U ⟨torusShift x k, 0⟩)⁻¹ * (U ⟨x, k⟩)⁻¹ :=
  rfl

end YangMillsMassGap.G5C
