import YangMillsMassGap.G5B_Wilson

/-!
# G6 (chessboard, step 1): translation and coordinate-permutation invariance of the Wilson measure

Setting: the periodic torus `(ℤ/L)^4` (`Torus4D L`), the product Haar measure `haarConfig` and the
finite-volume SU(2) Wilson measure `ymMeasure β = Z_β⁻¹ e^{−S_β} haarConfig` of G5-B4.

* **General principle** (`ymMeasure_map_of_invariant`): a measurable map of configurations that
  preserves the product Haar measure and the Wilson action preserves the Wilson measure.
  Relabelling the links by any bijection preserves the product Haar measure
  (`haarConfig_map_relabel`).
* **Translations** (`ymMeasure_trans`): for `a ∈ (ℤ/L)^4`, `(T_a U)_{(x,μ)} = U_{(x+a,μ)}`. The
  holonomy of `T_a U` at `p` is the holonomy of `U` at `p + a` (`hol_trans`), and `p ↦ p + a` is a
  bijection of plaquettes, so `S_β(T_a U) = S_β(U)`.
* **Permutations of coordinates** (`ymMeasure_dirPerm`): for `σ ∈ S₄`, sites are relabelled by
  `(s_σ x)_ν = x_{σ⁻¹ν}` (so `s_σ(x + e_μ) = s_σ x + e_{σμ}`) and
  `(P_σ U)_{(x,μ)} = U_{(s_σ x, σμ)}`. A permutation can reverse the orientation of a plaquette
  (`σμ > σν`), which inverts its holonomy; `1 − ½ Re tr` is invariant under inversion
  (`trTerm_inv`). The action is rewritten as half the sum over *ordered* pairs `μ ≠ ν`
  (`sum_plaqTerm_eq_half_sumNe`), which is manifestly invariant under `σ`.

Scope: symmetries of one finite periodic lattice; these are the inputs for transporting the
time-direction reflection positivity of G5-C1 to every direction and every position of the
reflection planes. Nothing here is a chessboard estimate yet.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B

/-! ## General principle -/

section General

variable {Site : Type*} [Lattice4D Site] [Fintype Site]

omit [Lattice4D Site] in
/-- Relabelling the links by a bijection preserves the product Haar measure. -/
theorem haarConfig_map_relabel (e : Link Site ≃ Link Site) :
    (haarConfig (Site := Site)).map (fun U : GaugeConfig Site => fun ℓ => U (e ℓ)) =
      haarConfig := by
  have h : (fun U : GaugeConfig Site => fun ℓ => U (e ℓ)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Link Site => SU2) e.symm) := by
    funext U ℓ
    show U (e ℓ) = _
    conv_rhs => rw [← e.symm_apply_apply ℓ]
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => SU2) e.symm U (e ℓ)).symm
  rw [h]
  exact Measure.pi_map_piCongrLeft e.symm (fun _ => haarSU2)

omit [Lattice4D Site] [Fintype Site] in
theorem measurable_relabel (e : Link Site → Link Site) :
    Measurable (fun U : GaugeConfig Site => fun ℓ => U (e ℓ)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

/-- **A measurable map preserving the product Haar measure and the Wilson action preserves the
Wilson measure.** -/
theorem ymMeasure_map_of_invariant (β : ℝ) {T : GaugeConfig Site → GaugeConfig Site}
    (hT : Measurable T) (hH : (haarConfig (Site := Site)).map T = haarConfig)
    (hS : ∀ U, wilsonAction β (T U) = wilsonAction β U) :
    (ymMeasure (Site := Site) β).map T = ymMeasure β := by
  have hb : ∀ U, boltz β (T U) = boltz β U := fun U => by
    unfold boltz
    rw [hS]
  have hw : Measurable fun U : GaugeConfig Site => ENNReal.ofReal (boltz β U) :=
    ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable
  ext s hs
  rw [Measure.map_apply hT hs]
  simp only [ymMeasure, Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ (hT hs), withDensity_apply _ hs]
  congr 1
  calc ∫⁻ U in T ⁻¹' s, ENNReal.ofReal (boltz β U) ∂haarConfig
      = ∫⁻ U in T ⁻¹' s, ENNReal.ofReal (boltz β (T U)) ∂haarConfig := by simp_rw [hb]
    _ = ∫⁻ V in s, ENNReal.ofReal (boltz β V) ∂((haarConfig (Site := Site)).map T) :=
        (setLIntegral_map hs hw hT).symm
    _ = ∫⁻ V in s, ENNReal.ofReal (boltz β V) ∂haarConfig := by rw [hH]

end General

/-! ## Translations of the torus -/

section Translations

variable {L : ℕ} [NeZero L]

theorem shift_add (x a : Torus4D L) (μ : Fin 4) :
    Lattice4D.shift (x + a) μ = Lattice4D.shift x μ + a := by
  funext ν
  show (x + a) ν + (if ν = μ then 1 else 0) = (x ν + (if ν = μ then 1 else 0)) + a ν
  simp only [Pi.add_apply]
  ring

/-- Translation of links, `(x, μ) ↦ (x + a, μ)`. -/
def transLink (a : Torus4D L) (ℓ : Link (Torus4D L)) : Link (Torus4D L) := ⟨ℓ.site + a, ℓ.dir⟩

/-- Translation of plaquettes, `p ↦ p + a`. -/
def transPlaq (a : Torus4D L) (p : Plaquette (Torus4D L)) : Plaquette (Torus4D L) :=
  ⟨p.site + a, p.dir1, p.dir2, p.h_lt⟩

def transLinkEquiv (a : Torus4D L) : Link (Torus4D L) ≃ Link (Torus4D L) where
  toFun := transLink a
  invFun := transLink (-a)
  left_inv ℓ := by
    cases ℓ
    simp [transLink]
  right_inv ℓ := by
    cases ℓ
    simp [transLink]

def transPlaqEquiv (a : Torus4D L) : Plaquette (Torus4D L) ≃ Plaquette (Torus4D L) where
  toFun := transPlaq a
  invFun := transPlaq (-a)
  left_inv p := by
    cases p
    simp [transPlaq]
  right_inv p := by
    cases p
    simp [transPlaq]

/-- Translated configuration `(T_a U)_ℓ = U_{ℓ + a}`. -/
def transConfig (a : Torus4D L) (U : GaugeConfig (Torus4D L)) : GaugeConfig (Torus4D L) :=
  fun ℓ => U (transLink a ℓ)

/-- The holonomy of `T_a U` at `p` is the holonomy of `U` at `p + a`. -/
theorem hol_trans (a : Torus4D L) (U : GaugeConfig (Torus4D L)) (p : Plaquette (Torus4D L)) :
    plaquetteHolonomy (transConfig a U) p = plaquetteHolonomy U (transPlaq a p) := by
  simp only [plaquetteHolonomy, transConfig, transLink, transPlaq, shift_add]

theorem plaqTerm_trans (a : Torus4D L) (U : GaugeConfig (Torus4D L))
    (p : Plaquette (Torus4D L)) : plaqTerm (transConfig a U) p = plaqTerm U (transPlaq a p) := by
  unfold plaqTerm
  rw [hol_trans]

theorem wilsonAction_trans (β : ℝ) (a : Torus4D L) (U : GaugeConfig (Torus4D L)) :
    wilsonAction β (transConfig a U) = wilsonAction β U := by
  unfold wilsonAction
  simp only [plaqTerm_trans]
  exact congrArg (β * ·)
    (Fintype.sum_equiv (transPlaqEquiv a) _ (fun p => plaqTerm U p) fun _ => rfl)

omit [NeZero L] in
theorem measurable_transConfig (a : Torus4D L) :
    Measurable (transConfig (L := L) a) :=
  measurable_relabel (transLink a)

theorem haarConfig_trans (a : Torus4D L) :
    (haarConfig (Site := Torus4D L)).map (transConfig a) = haarConfig :=
  haarConfig_map_relabel (transLinkEquiv a)

/-- **Translation invariance of the Wilson measure.** -/
theorem ymMeasure_trans (β : ℝ) (a : Torus4D L) :
    (ymMeasure (Site := Torus4D L) β).map (transConfig a) = ymMeasure β :=
  ymMeasure_map_of_invariant β (measurable_transConfig a) (haarConfig_trans a)
    (wilsonAction_trans β a)

end Translations

/-! ## Holonomy along an ordered pair of directions -/

section Ordered

variable {Site : Type*} [Lattice4D Site]

/-- Holonomy at `x` in the ordered pair of directions `(μ, ν)` (any `μ, ν`). -/
def holDir (U : GaugeConfig Site) (x : Site) (μ ν : Fin 4) : SU2 :=
  U ⟨x, μ⟩ * U ⟨Lattice4D.shift x μ, ν⟩ * (U ⟨Lattice4D.shift x ν, μ⟩)⁻¹ * (U ⟨x, ν⟩)⁻¹

/-- `1 − ½ Re tr V`. -/
def trTerm (V : SU2) : ℝ := 1 - (Matrix.trace (V : Matrix (Fin 2) (Fin 2) ℂ)).re / 2

theorem plaqTerm_eq_trTerm (U : GaugeConfig Site) (p : Plaquette Site) :
    plaqTerm U p = trTerm (holDir U p.site p.dir1 p.dir2) := rfl

theorem holDir_swap (U : GaugeConfig Site) (x : Site) (μ ν : Fin 4) :
    holDir U x ν μ = (holDir U x μ ν)⁻¹ := by
  simp only [holDir]
  group

theorem trTerm_inv (V : SU2) : trTerm V⁻¹ = trTerm V := by
  unfold trTerm
  have h : ((V⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = star (V : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [h, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def,
    Complex.conj_re]

theorem trTerm_holDir_swap (U : GaugeConfig Site) (x : Site) (μ ν : Fin 4) :
    trTerm (holDir U x ν μ) = trTerm (holDir U x μ ν) := by
  rw [holDir_swap, trTerm_inv]

/-- Over ordered pairs `μ ≠ ν`, each plaquette is counted twice. -/
theorem sumNe_eq_two_mul (U : GaugeConfig Site) (x : Site) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, (if μ ≠ ν then trTerm (holDir U x μ ν) else 0) =
      2 * ∑ μ : Fin 4, ∑ ν : Fin 4, (if μ < ν then trTerm (holDir U x μ ν) else 0) := by
  have hsplit : ∀ μ ν : Fin 4, (if μ ≠ ν then trTerm (holDir U x μ ν) else 0) =
      (if μ < ν then trTerm (holDir U x μ ν) else 0) +
        (if ν < μ then trTerm (holDir U x ν μ) else 0) := by
    intro μ ν
    rcases lt_trichotomy μ ν with h | h | h
    · rw [if_pos h.ne, if_pos h, if_neg (not_lt.2 h.le), add_zero]
    · subst h
      simp
    · rw [if_pos h.ne', if_neg (not_lt.2 h.le), if_pos h, zero_add, trTerm_holDir_swap]
  simp only [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun μ ν : Fin 4 => if ν < μ then trTerm (holDir U x ν μ) else 0)]
  ring

/-- Canonical plaquettes as pairs (site, increasing pair of directions). -/
def plaqEquiv : Plaquette Site ≃ Site × {q : Fin 4 × Fin 4 // q.1 < q.2} where
  toFun p := (p.site, ⟨(p.dir1, p.dir2), p.h_lt⟩)
  invFun z := ⟨z.1, z.2.1.1, z.2.1.2, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype Site]

theorem sum_plaqTerm_eq (U : GaugeConfig Site) :
    ∑ p : Plaquette Site, plaqTerm U p =
      ∑ x : Site, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (if μ < ν then trTerm (holDir U x μ ν) else 0) := by
  rw [Fintype.sum_equiv plaqEquiv (fun p => plaqTerm U p)
    (fun z => trTerm (holDir U z.1 z.2.1.1 z.2.1.2)) fun _ => rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [← Finset.sum_subtype (Finset.univ.filter fun q : Fin 4 × Fin 4 => q.1 < q.2) (by simp)
    (fun q => trTerm (holDir U x q.1 q.2)), Finset.sum_filter, Fintype.sum_prod_type]

/-- **The action as half the sum over ordered pairs** `μ ≠ ν`. -/
theorem sum_plaqTerm_eq_half_sumNe (U : GaugeConfig Site) :
    ∑ p : Plaquette Site, plaqTerm U p =
      (∑ x : Site, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (if μ ≠ ν then trTerm (holDir U x μ ν) else 0)) / 2 := by
  rw [sum_plaqTerm_eq]
  simp_rw [sumNe_eq_two_mul]
  rw [← Finset.mul_sum]
  ring

end Ordered

/-! ## Permutations of the coordinates -/

section Permutations

variable {L : ℕ} [NeZero L]

/-- Relabelled site, `(s_σ x)_ν = x_{σ⁻¹ ν}`. -/
def permSite (σ : Equiv.Perm (Fin 4)) (x : Torus4D L) : Torus4D L := fun ν => x (σ.symm ν)

theorem permSite_shift (σ : Equiv.Perm (Fin 4)) (x : Torus4D L) (μ : Fin 4) :
    permSite σ (Lattice4D.shift x μ) = Lattice4D.shift (permSite σ x) (σ μ) := by
  funext ν
  show x (σ.symm ν) + (if σ.symm ν = μ then 1 else 0) =
    x (σ.symm ν) + (if ν = σ μ then 1 else 0)
  by_cases h : ν = σ μ
  · have h' : σ.symm ν = μ := by rw [h, Equiv.symm_apply_apply]
    rw [if_pos h', if_pos h]
  · have h' : σ.symm ν ≠ μ := fun h'' => h (by rw [← h'', Equiv.apply_symm_apply])
    rw [if_neg h', if_neg h]

def permSiteEquiv (σ : Equiv.Perm (Fin 4)) : Torus4D L ≃ Torus4D L where
  toFun := permSite σ
  invFun := permSite σ.symm
  left_inv x := by
    funext ν
    simp [permSite]
  right_inv x := by
    funext ν
    simp [permSite]

/-- Relabelled link, `(x, μ) ↦ (s_σ x, σμ)`. -/
def permLink (σ : Equiv.Perm (Fin 4)) (ℓ : Link (Torus4D L)) : Link (Torus4D L) :=
  ⟨permSite σ ℓ.site, σ ℓ.dir⟩

def permLinkEquiv (σ : Equiv.Perm (Fin 4)) : Link (Torus4D L) ≃ Link (Torus4D L) where
  toFun := permLink σ
  invFun := permLink σ.symm
  left_inv ℓ := by
    cases ℓ
    simp only [permLink, Link.mk.injEq]
    exact ⟨(permSiteEquiv σ).left_inv _, σ.symm_apply_apply _⟩
  right_inv ℓ := by
    cases ℓ
    simp only [permLink, Link.mk.injEq]
    exact ⟨(permSiteEquiv σ).right_inv _, σ.apply_symm_apply _⟩

/-- Configuration with relabelled coordinates, `(P_σ U)_ℓ = U_{(s_σ x, σμ)}`. -/
def dirPermConfig (σ : Equiv.Perm (Fin 4)) (U : GaugeConfig (Torus4D L)) :
    GaugeConfig (Torus4D L) :=
  fun ℓ => U (permLink σ ℓ)

theorem holDir_dirPerm (σ : Equiv.Perm (Fin 4)) (U : GaugeConfig (Torus4D L)) (x : Torus4D L)
    (μ ν : Fin 4) :
    holDir (dirPermConfig σ U) x μ ν = holDir U (permSite σ x) (σ μ) (σ ν) := by
  simp only [holDir, dirPermConfig, permLink, permSite_shift]

theorem sum_ne_perm (σ : Equiv.Perm (Fin 4)) (h : Fin 4 → Fin 4 → ℝ) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, (if μ ≠ ν then h (σ μ) (σ ν) else 0) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, (if μ ≠ ν then h μ ν else 0) := by
  refine Fintype.sum_equiv σ _ _ fun μ => ?_
  refine Fintype.sum_equiv σ _ _ fun ν => ?_
  simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]

theorem sumNe_dirPerm (σ : Equiv.Perm (Fin 4)) (U : GaugeConfig (Torus4D L)) :
    ∑ x : Torus4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (if μ ≠ ν then trTerm (holDir (dirPermConfig σ U) x μ ν) else 0) =
      ∑ x : Torus4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (if μ ≠ ν then trTerm (holDir U x μ ν) else 0) := by
  simp only [holDir_dirPerm]
  refine Fintype.sum_equiv (permSiteEquiv σ) _ _ fun x => ?_
  exact sum_ne_perm σ (fun μ ν => trTerm (holDir U (permSite σ x) μ ν))

theorem wilsonAction_dirPerm (β : ℝ) (σ : Equiv.Perm (Fin 4)) (U : GaugeConfig (Torus4D L)) :
    wilsonAction β (dirPermConfig σ U) = wilsonAction β U := by
  unfold wilsonAction
  rw [sum_plaqTerm_eq_half_sumNe, sum_plaqTerm_eq_half_sumNe, sumNe_dirPerm]

omit [NeZero L] in
theorem measurable_dirPermConfig (σ : Equiv.Perm (Fin 4)) :
    Measurable (dirPermConfig (L := L) σ) :=
  measurable_relabel (permLink σ)

theorem haarConfig_dirPerm (σ : Equiv.Perm (Fin 4)) :
    (haarConfig (Site := Torus4D L)).map (dirPermConfig σ) = haarConfig :=
  haarConfig_map_relabel (permLinkEquiv σ)

/-- **Coordinate-permutation invariance of the Wilson measure.** -/
theorem ymMeasure_dirPerm (β : ℝ) (σ : Equiv.Perm (Fin 4)) :
    (ymMeasure (Site := Torus4D L) β).map (dirPermConfig σ) = ymMeasure β :=
  ymMeasure_map_of_invariant β (measurable_dirPermConfig σ) (haarConfig_dirPerm σ)
    (wilsonAction_dirPerm β σ)

end Permutations

end YangMillsMassGap.G6
