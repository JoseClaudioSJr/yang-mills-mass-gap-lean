import YangMillsMassGap.G6_Chessboard
import YangMillsMassGap.G6_Concentration

/-!
# G6 (chessboard, step 4): a one-plaquette large-field bound uniform in the volume

Setting: the torus `(ℤ/L)^4` with `L = 2N`, `N = 2^k`, the SU(2) Wilson measure `μ_β`, `β ≥ 0`.

* **Many bad plaquettes are costly** (`ym_many_bad_le`, any finite lattice): if `m` distinct
  plaquettes have `1 − ½ Re tr U_q ≥ θ`, then `S_β ≥ βmθ`; with the good set
  `G_ρ = {all links within ρ of 1}`, where `S_β ≤ β|P|·4ρ²`,
  `μ_β(all m plaquettes bad) ≤ e^{−βmθ} e^{4β|P|ρ²} / ν(G_ρ)`.
* **Chessboard + root** (`plaq_bad_le_chessboard`): with `M = N^4` copies (step 3),
  `|P| = 96M`, `|E| = 64M` and `ν(G_ρ) = ν₁(B_ρ)^{|E|}`,
  `μ_β(A_p)^M ≤ μ_β(Ã_p) ≤ (e^{−βθ} e^{384βρ²} / ν₁(B_ρ)^{64})^M`, hence
  `μ_β(A_p) ≤ e^{−βθ} e^{384βρ²} / ν₁(B_ρ)^{64}`.
* **Final bound** (`plaq_bad_le_uniform`): for `ε` and `ρ > 0` with `384ρ² ≤ ε²/8`
  (e.g. `ρ² = ε²/(32·96)`), for every plaquette `p`,
  `μ_β(‖U_p − 1‖²_F ≥ ε²) ≤ e^{−βε²/8} / ν₁(B_ρ)^{64}`.
  **No quantity depending on `L` appears** in the constant; `ν₁(B_ρ)` is the Haar measure of the
  ball of radius `ρ` around `1` in SU(2).

Scope and limits: dyadic tori `L = 2^{k+1}` only (the sequence is unbounded, but other `L` are not
covered); the constant `ν₁(B_ρ)^{−64}` is very large for small `ε` (`ν₁(B_ρ) ≈ cρ³`, so roughly
`ε^{−192}`), so the bound is informative only when `βε²` is large compared with `log(1/ε)`; one
plaquette at a time; nothing uniform across scales; not the continuum limit; not the mass gap.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.G5C5
open scoped Matrix

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-! ## Many bad plaquettes on any finite lattice -/

section General

variable {Site : Type*} [Lattice4D Site] [Fintype Site] [DecidableEq Site]

omit [DecidableEq Site] in
/-- On the good set, `S_β ≤ β |P| · 4ρ²`. -/
theorem wilsonAction_le_on_good {β : ℝ} (hβ : 0 ≤ β) {ρ : ℝ} (hρ0 : 0 < ρ)
    {U : GaugeConfig Site} (hU : U ∈ goodSet ρ) :
    wilsonAction β U ≤ β * ((Fintype.card (Plaquette Site) : ℝ) * (4 * ρ ^ 2)) := by
  have hl : ∀ ℓ, ‖((U ℓ : SU2) : M2) - 1‖ ≤ ρ := fun ℓ => by
    have h := (Set.mem_univ_pi.1 hU) ℓ
    change fro2 (((U ℓ : SU2) : M2) - 1) < ρ ^ 2 at h
    rw [fro2_eq_norm_sq] at h
    exact (lt_of_pow_lt_pow_left₀ 2 hρ0.le h).le
  have hsum : ∑ q : Plaquette Site, plaqTerm U q ≤
      (Fintype.card (Plaquette Site) : ℝ) * (4 * ρ ^ 2) := by
    calc ∑ q : Plaquette Site, plaqTerm U q ≤ ∑ _q : Plaquette Site, 4 * ρ ^ 2 :=
          Finset.sum_le_sum fun q _ => plaqTerm_le_of_links U q hl
      _ = (Fintype.card (Plaquette Site) : ℝ) * (4 * ρ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold wilsonAction
  exact mul_le_mul_of_nonneg_left hsum hβ

/-- `m` distinct bad plaquettes force `S_β ≥ βmθ`. -/
theorem wilsonAction_ge_of_many {β : ℝ} (hβ : 0 ≤ β) {ι : Type*} (I : Finset ι)
    (f : ι → Plaquette Site) (hf : Set.InjOn f I) (θ : ℝ) {U : GaugeConfig Site}
    (hU : ∀ i ∈ I, θ ≤ plaqTerm U (f i)) : β * (I.card * θ) ≤ wilsonAction β U := by
  have h1 : (I.card : ℝ) * θ ≤ ∑ i ∈ I, plaqTerm U (f i) := by
    calc (I.card : ℝ) * θ = ∑ _i ∈ I, θ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I, plaqTerm U (f i) := Finset.sum_le_sum hU
  have h2 : ∑ i ∈ I, plaqTerm U (f i) ≤ ∑ q : Plaquette Site, plaqTerm U q := by
    rw [← Finset.sum_image hf]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun q _ _ => plaqTerm_nonneg U q
  unfold wilsonAction
  exact mul_le_mul_of_nonneg_left (h1.trans h2) hβ

/-- **Many bad plaquettes are exponentially rare** (any finite lattice):
`μ_β(all of m distinct plaquettes have plaqTerm ≥ θ) ≤ e^{−βmθ} e^{4β|P|ρ²} / ν(G_ρ)`. -/
theorem ym_many_bad_le {β : ℝ} (hβ : 0 ≤ β) {ι : Type*} (I : Finset ι)
    (f : ι → Plaquette Site) (hf : Set.InjOn f I) (θ : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) :
    (ymMeasure (Site := Site) β).real (⋂ i ∈ I, {U : GaugeConfig Site | θ ≤ plaqTerm U (f i)}) ≤
      Real.exp (-(β * (I.card * θ))) *
          Real.exp (β * ((Fintype.card (Plaquette Site) : ℝ) * (4 * ρ ^ 2))) /
        (haarConfig (Site := Site)).real (goodSet ρ) := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Site) hβ
  obtain ⟨E, hE⟩ : ∃ E : Set (GaugeConfig Site),
      E = ⋂ i ∈ I, {U : GaugeConfig Site | θ ≤ plaqTerm U (f i)} := ⟨_, rfl⟩
  rw [← hE]
  have hEm : MeasurableSet E := by
    rw [hE]
    exact Finset.measurableSet_biInter I fun i _ =>
      measurableSet_le measurable_const (continuous_plaqTerm _).measurable
  have hmemE : ∀ U, U ∈ E → ∀ i ∈ I, θ ≤ plaqTerm U (f i) := fun U h i hi => by
    rw [hE] at h
    exact Set.mem_iInter₂.1 h i hi
  have hGm := measurableSet_goodSet (Site := Site) ρ
  have hνA := haarConfig_goodSet_pos (Site := Site) hρ0
  have hZ0 : 0 < partition (Site := Site) β := partition_pos hβ
  have hmw : Measurable fun U : GaugeConfig Site => boltz β U := (continuous_boltz β).measurable
  -- numerator
  have hX : ∫ U, E.indicator (fun _ => (1 : ℝ)) U * boltz β U ∂(haarConfig (Site := Site)) ≤
      Real.exp (-(β * (I.card * θ))) := by
    have hint : Integrable (fun U => E.indicator (fun _ => (1 : ℝ)) U * boltz β U)
        (haarConfig (Site := Site)) :=
      Integrable.of_bound ((measurable_const.indicator hEm).mul hmw).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun U => by
          rw [Real.norm_eq_abs, abs_mul]
          have hb : |boltz β U| ≤ 1 := by
            rw [abs_of_pos (show (0 : ℝ) < boltz β U from Real.exp_pos _)]
            exact boltz_le_one hβ U
          have hi : |E.indicator (fun _ => (1 : ℝ)) U| ≤ 1 := by
            by_cases h : U ∈ E <;> simp [h]
          nlinarith [abs_nonneg (E.indicator (fun _ => (1 : ℝ)) U), abs_nonneg (boltz β U)])
    calc ∫ U, E.indicator (fun _ => (1 : ℝ)) U * boltz β U ∂(haarConfig (Site := Site))
        ≤ ∫ _U, Real.exp (-(β * (I.card * θ))) ∂(haarConfig (Site := Site)) :=
          integral_mono hint (integrable_const _) fun U => by
            by_cases h : U ∈ E
            · rw [Set.indicator_of_mem h, one_mul]
              exact Real.exp_le_exp.2
                (neg_le_neg (wilsonAction_ge_of_many hβ I f hf θ (hmemE U h)))
            · rw [Set.indicator_of_notMem h, zero_mul]
              exact (Real.exp_pos _).le
      _ = Real.exp (-(β * (I.card * θ))) := by simp
  -- denominator
  have hi : ∫ U, (goodSet ρ).indicator
      (fun _ => Real.exp (-(β * ((Fintype.card (Plaquette Site) : ℝ) * (4 * ρ ^ 2))))) U
        ∂(haarConfig (Site := Site)) =
      (haarConfig (Site := Site)).real (goodSet ρ) *
        Real.exp (-(β * ((Fintype.card (Plaquette Site) : ℝ) * (4 * ρ ^ 2)))) := by
    rw [integral_indicator_const _ hGm, smul_eq_mul]
  have hZ : (haarConfig (Site := Site)).real (goodSet ρ) *
      Real.exp (-(β * ((Fintype.card (Plaquette Site) : ℝ) * (4 * ρ ^ 2)))) ≤
      partition (Site := Site) β := by
    rw [← hi, partition]
    exact integral_mono ((integrable_const _).indicator hGm) (integrable_boltz hβ) fun U => by
      by_cases h : U ∈ goodSet ρ
      · rw [Set.indicator_of_mem h]
        exact Real.exp_le_exp.2 (neg_le_neg (wilsonAction_le_on_good hβ hρ0 h))
      · rw [Set.indicator_of_notMem h]
        exact (Real.exp_pos _).le
  -- assemble
  have hμ : (ymMeasure (Site := Site) β).real E = (partition (Site := Site) β)⁻¹ *
      ∫ U, E.indicator (fun _ => (1 : ℝ)) U * boltz β U ∂(haarConfig (Site := Site)) := by
    rw [← integral_indicator_one hEm]
    exact G5C5.integral_ymMeasure_eq hβ _
  have hνe : 0 < (haarConfig (Site := Site)).real (goodSet ρ) *
      Real.exp (-(β * ((Fintype.card (Plaquette Site) : ℝ) * (4 * ρ ^ 2)))) :=
    mul_pos hνA (Real.exp_pos _)
  have hZinv := inv_anti₀ hνe hZ
  have hinv : ((haarConfig (Site := Site)).real (goodSet ρ) *
      Real.exp (-(β * ((Fintype.card (Plaquette Site) : ℝ) * (4 * ρ ^ 2)))))⁻¹ =
      Real.exp (β * ((Fintype.card (Plaquette Site) : ℝ) * (4 * ρ ^ 2))) /
        (haarConfig (Site := Site)).real (goodSet ρ) := by
    rw [Real.exp_neg, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  rw [hμ]
  calc (partition (Site := Site) β)⁻¹ *
        ∫ U, E.indicator (fun _ => (1 : ℝ)) U * boltz β U ∂(haarConfig (Site := Site))
      ≤ (partition (Site := Site) β)⁻¹ * Real.exp (-(β * (I.card * θ))) :=
        mul_le_mul_of_nonneg_left hX (inv_nonneg.2 hZ0.le)
    _ ≤ ((haarConfig (Site := Site)).real (goodSet ρ) *
          Real.exp (-(β * ((Fintype.card (Plaquette Site) : ℝ) * (4 * ρ ^ 2)))))⁻¹ *
          Real.exp (-(β * (I.card * θ))) :=
        mul_le_mul_of_nonneg_right hZinv (Real.exp_pos _).le
    _ = Real.exp (-(β * (I.card * θ))) *
          Real.exp (β * ((Fintype.card (Plaquette Site) : ℝ) * (4 * ρ ^ 2))) /
        (haarConfig (Site := Site)).real (goodSet ρ) := by
        rw [hinv]
        ring

end General

/-! ## The chessboard bound on dyadic tori -/

variable {L : ℕ} [NeZero L] {N : ℕ}

theorem card_torus : Fintype.card (Torus4D L) = L ^ 4 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem card_plaquette_torus (hLN : L = 2 * N) :
    Fintype.card (Plaquette (Torus4D L)) = 96 * N ^ 4 := by
  rw [card_plaquette, card_torus, hLN]
  ring

theorem card_link_torus (hLN : L = 2 * N) : Fintype.card (Link (Torus4D L)) = 64 * N ^ 4 := by
  rw [card_link, card_torus, hLN]
  ring

theorem haarSU2_real_linkBall_pos' {ρ : ℝ} (hρ : 0 < ρ) : 0 < haarSU2.real (linkBall ρ) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (haarSU2_linkBall_pos hρ).ne' (measure_ne_top _ _)

/-- **Chessboard bound with a general threshold.** For every plaquette `p`, threshold `θ` and
`ρ > 0`: `μ_β(plaqTerm_p ≥ θ) ≤ e^{−βθ} e^{384βρ²} / ν₁(B_ρ)^{64}`. -/
theorem plaq_bad_le_chessboard (hLN : L = 2 * N) {k : ℕ} (hNk : N = 2 ^ k) {β : ℝ}
    (hβ : 0 ≤ β) (p : Plaquette (Torus4D L)) (θ : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) :
    (ymMeasure (Site := Torus4D L) β).real {U | θ ≤ plaqTerm U p} ≤
      Real.exp (-(β * θ)) * Real.exp (384 * β * ρ ^ 2) / haarSU2.real (linkBall ρ) ^ 64 := by
  obtain ⟨x, d1, d2, h12⟩ := p
  obtain ⟨hcard, hineq⟩ := chessboard_at hLN hNk hβ h12 θ x
  set Q := chessQ (d1 := d1) (d2 := d2) (L := L) N k with hQ
  have hM : N ^ 4 ≠ 0 := by
    rw [hNk]
    positivity
  have hν := haarSU2_real_linkBall_pos' hρ0
  -- the replicated event, as `m = M` distinct plaquettes
  have hinj : Set.InjOn (fun b : Torus4D L => (⟨b + x, d1, d2, h12⟩ : Plaquette (Torus4D L)))
      (Q : Set (Torus4D L)) := by
    intro b _ b' _ h
    have := congrArg Plaquette.site h
    simpa using this
  have hmany := ym_many_bad_le hβ Q (fun b => (⟨b + x, d1, d2, h12⟩ : Plaquette (Torus4D L)))
    hinj θ hρ0
  have hG : (haarConfig (Site := Torus4D L)).real (goodSet ρ) =
      haarSU2.real (linkBall ρ) ^ (64 * N ^ 4) := by
    rw [measureReal_def, haarConfig_goodSet, ENNReal.toReal_pow, card_link_torus hLN,
      ← measureReal_def]
  rw [hcard, card_plaquette_torus hLN, hG] at hmany
  -- the bound on the replicated event is a perfect `M`-th power
  have hpow : Real.exp (-(β * ((N ^ 4 : ℕ) * θ))) *
        Real.exp (β * (((96 * N ^ 4 : ℕ) : ℝ) * (4 * ρ ^ 2))) /
        haarSU2.real (linkBall ρ) ^ (64 * N ^ 4) =
      (Real.exp (-(β * θ)) * Real.exp (384 * β * ρ ^ 2) / haarSU2.real (linkBall ρ) ^ 64) ^
        (N ^ 4) := by
    rw [div_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← pow_mul]
    congr 2
    · congr 1
      ring
    · congr 1
      push_cast
      ring
  rw [hpow] at hmany
  have hA0 : 0 ≤ (ymMeasure (Site := Torus4D L) β).real
      {U | θ ≤ plaqTerm U (⟨x, d1, d2, h12⟩ : Plaquette (Torus4D L))} := measureReal_nonneg
  have hc0 : 0 ≤ Real.exp (-(β * θ)) * Real.exp (384 * β * ρ ^ 2) /
      haarSU2.real (linkBall ρ) ^ 64 :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (pow_pos hν _).le
  exact (pow_le_pow_iff_left₀ hA0 hc0 hM).1 (hineq.trans hmany)

/-- **Volume-uniform large-field bound for one plaquette.** On the dyadic torus `(ℤ/L)^4`,
`L = 2N`, `N = 2^k`, for `β ≥ 0`, every plaquette `p`, every `ε`, and every `ρ > 0` with
`384ρ² ≤ ε²/8` (e.g. `ρ² = ε²/(32·96)`):
`μ_β(‖U_p − 1‖²_F ≥ ε²) ≤ e^{−βε²/8} / ν₁(B_ρ)^{64}`.
The right-hand side does not depend on `L`. -/
theorem plaq_bad_le_uniform (hLN : L = 2 * N) {k : ℕ} (hNk : N = 2 ^ k) {β : ℝ}
    (hβ : 0 ≤ β) (p : Plaquette (Torus4D L)) {ε ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8) :
    (ymMeasure (Site := Torus4D L) β).real
        {U | ε ^ 2 ≤ fro2 (((plaquetteHolonomy U p : SU2) : M2) - 1)} ≤
      Real.exp (-(β * (ε ^ 2 / 8))) / haarSU2.real (linkBall ρ) ^ 64 := by
  have hset : {U : GaugeConfig (Torus4D L) | ε ^ 2 ≤ fro2 (((plaquetteHolonomy U p : SU2) : M2) - 1)} =
      {U | ε ^ 2 / 4 ≤ plaqTerm U p} := by
    ext U
    simp only [Set.mem_setOf_eq, plaqTerm_eq_fro2]
    constructor <;> intro h <;> linarith
  rw [hset]
  have hν := haarSU2_real_linkBall_pos' hρ0
  refine (plaq_bad_le_chessboard hLN hNk hβ p (ε ^ 2 / 4) hρ0).trans ?_
  rw [← Real.exp_add]
  refine (div_le_div_iff_of_pos_right (pow_pos hν _)).2 (Real.exp_le_exp.2 ?_)
  nlinarith [mul_le_mul_of_nonneg_left hρ hβ]

end YangMillsMassGap.G6
