import HB114Final
import HB114SeedX

/-! # HB-114 errata, item 3: the bridge faithful to `SeedG`

* `feed_seedData`: `feed_HB114` with the spectral input taken pointwise from `SeedData`
  (`smear_phi_seedData_X`) on volumes `p_k ∈ Π` with `2ℓ_* ≤ P_{p_k}`; no `RectangularSeedAt`.
* `bridge_seedData`: `HasEnergyGapAt ∧ HasMassGapAt` at `gapTarget ℓ_*` along such volumes.
* `bridge_of_realizes`: from `run.Realizes B` and `SeedData run.family`, the volumes are chosen
  by `lemma_P` (no continuum limit fixed in advance), and the limit along them has the gaps.
* `bridge_of_SeedG`: the same from `SeedG g`.

The previous `bridge_HB114` (under `RectangularSeedAt`) is kept unchanged as the corollary under
the stronger hypothesis. -/

set_option autoImplicit false

noncomputable section

namespace HB114

open MeasureTheory Filter Topology YangMills YangMills.Wilson YangMills.Hierarchy MassGapBridge
  MassGapBridge.Public YangMillsMassGap.PublicBridge MassGapBridge.Slab MassGapBridge.Replica
  MassGapBridge.TransferKernel HB097 HB092 YangMillsMassGap MassGapBridge.Tube MassGapBridge.Euclid
  ScratchR4 ScratchR4E R4C R4H R4P R4V R4F R4G R4D R4Final R4Min R4Min.HB088 HB08 Set

section FeedSeedData

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

set_option maxHeartbeats 8000000 in
/-- **Errata item 3 (feed)**: `feed_HB114` with `SeedData` pointwise on the chosen volumes. -/
theorem feed_seedData (hT : WilsonTrajectory B C) (Sd : SeedPublic.SeedData C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val) (L : ContinuumLimit lattice values volumes T)
    (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
    (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) :
    ∃ (b : ℕ → ℕ → ℂ) (row : ℕ → ℂ) (J : ℂ),
      (∀ᶠ k in atTop, Tendsto (b k) atTop (𝓝 (row k))) ∧ Tendsto row atTop (𝓝 J) ∧
      ∀ (s t : ℕ), 1 ≤ s → s ≤ t → ∃ Th : ℕ → ℕ → ℝ,
        (∀ᶠ k in atTop, ∀ᶠ N in atTop,
          (C.smear N (volumes k) (tokR L.reconstruction lattice w hl)
              (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
                (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg s))).re -
            (C.smear N (volumes k) (tokR L.reconstruction lattice w hl)
              (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
                (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg t))).re ≤
            Real.exp (-(gapTarget Sd.ell * ((s : ℝ) - 1))) * ‖b k N‖ + Th k N) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop, Th k N ≤ ε := by
  classical
  have hreg := lattice.regular
  obtain ⟨st, hst, -⟩ := exists_slab_finiteMoment_translate.{0} g lattice hreg
  set lL := labL L.reconstruction lattice w hl with hlL
  set lR := labR L.reconstruction w hl with hlR
  have hlab : ∀ i, lL i = lattice.starToken (lR (Fin.rev i)) := fun i => rfl
  obtain ⟨kL, hkL⟩ := exists_radius st lL
  obtain ⟨kR, hkR⟩ := exists_radius st lR
  set kst := max kL kR with hkst
  have hkL' : ∀ i, ∀ z ∈ st (lL i), |z timeAxis| ≤ (kst : ℤ) := fun i z hz =>
    (hkL i z hz).trans (by exact_mod_cast le_max_left _ _)
  have hkR' : ∀ j, ∀ z ∈ st (lR j), |z timeAxis| ≤ (kst : ℤ) := fun j z hz =>
    (hkR j z hz).trans (by exact_mod_cast le_max_right _ _)
  obtain ⟨ε, R, hε, hεR, hb⟩ := exists_eps_R G hGc hGg
  have hR0 : 0 < R := lt_of_lt_of_le hε hεR
  set c : ℕ := ⌈2 * R⌉₊ + 2 with hcdef
  have hc2 : 2 * R + 2 ≤ (c : ℝ) := by
    rw [hcdef]; push_cast; linarith [Nat.le_ceil (2 * R)]
  have hc : 1 + 2 * R < (c : ℝ) := by linarith
  have hF : ContDiff ℝ (⊤ : ℕ∞) (Fj w hl (T := T)) := contDiff_Fj w hl
  have hFc : HasCompactSupport (Fj w hl (T := T)) := hasCompactSupport_Fj w hl hw
  set Ψ := Psi G hG hGc hGg (Fj w hl (T := T)) hF hFc hε hb c hc with hΨ
  set tok := tokR L.reconstruction lattice w hl with htokdef
  have htok : Fin.append lL lR = tok := rfl
  obtain ⟨row, h11, h12⟩ := exists_doubleLimit L.smeared tok
    (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg 1))
  obtain ⟨rowΨ, hΨ1, hΨ2⟩ := exists_doubleLimit L.smeared (Fin.append tok tok) Ψ
  have hΨb := HB091.eventually_norm_le_of_doubleLimit hΨ1 hΨ2
  have hvol := converges_volumes_tendsto L.smeared (tok ⟨0, by omega⟩)
  have hPt : Tendsto (fun k => (((C.period (volumes k) : ℕ+) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (C.periodStrict.tendsto_atTop.comp hvol)
  have hDt : Tendsto (fun N => ((C.denominator N : ℕ+) : ℕ)) atTop atTop :=
    C.denominatorStrict.tendsto_atTop
  refine ⟨fun k N => C.smear N (volumes k) tok (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg 1)),
    row, _, h11, h12, fun s t hs hst' => ?_⟩
  refine ⟨fun k N => √((1 / 39 * Real.exp (-(gapTarget Sd.ell *
    (((C.period (volumes k) : ℕ+) : ℕ) : ℝ)))) * ‖C.smear N (volumes k) (Fin.append tok tok) Ψ‖),
    ?_, ?_⟩
  · -- the one-sided inequality
    have hadjE := left_adjoint_eq_right lattice hreg st hst lL lR hlab G (fJ w hl) (fJ_left w hl)
      hε hb
    have hB : ∀ᶠ k in atTop, (2 * Sd.ell + 2 * R + 2 * t + 2 * c + 6 : ℝ) ≤
        (((C.period (volumes k) : ℕ+) : ℕ) : ℝ) := hPt.eventually (eventually_ge_atTop _)
    have hDr : Tendsto (fun N => ε * (((C.denominator N : ℕ+) : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hDt).const_mul_atTop hε
    have hDE : ∀ᶠ N in atTop, ((kst : ℝ) + 1 ≤ ε * (((C.denominator N : ℕ+) : ℕ) : ℝ)) ∧
        2 * kst + 8 ≤ ((C.denominator N : ℕ+) : ℕ) := by
      filter_upwards [hDr.eventually (eventually_ge_atTop ((kst : ℝ) + 1)),
        hDt.eventually (eventually_ge_atTop (2 * kst + 8))] with N h1 h2 using ⟨h1, h2⟩
    filter_upwards [hB] with k hBk
    set p := volumes k with hp
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hQ := smear_phi_seedData_X hT Sd (hvolS k).1 (hvolS k).2 lattice hreg st hst lL lR hlab kst
      hkL' hkR' G hG hGc hGg (Fj w hl (T := T)) hF hFc (fJ w hl) (Fj_eq_tensor w hl) (fJ_left w hl) hε hb
    filter_upwards [hQ, hadjE, hDE] with N hN hadjN hDN
    have hβ : 0 ≤ C.beta N p := (SeedPublic.beta_pos hT N p).le
    set P : ℕ := ((C.period p : ℕ+) : ℕ) with hPdef
    set Dn : ℕ := ((C.denominator N : ℕ+) : ℕ) with hDndef
    have hPD : ((C.period p * C.denominator N : ℕ+) : ℕ) = P * Dn := PNat.mul_coe _ _
    have hDn0 : (0 : ℝ) < Dn := by rw [hDndef]; exact_mod_cast (C.denominator N).pos
    set A : ℕ := ⌈R * (Dn : ℝ)⌉₊ with hAdef
    have hA1 : R * (Dn : ℝ) ≤ A := Nat.le_ceil _
    have hA2 : (A : ℝ) < R * Dn + 1 := Nat.ceil_lt_add_one (by positivity)
    have hk1 : (kst : ℝ) + 1 ≤ ε * Dn := hDN.1
    have hk2 : ((2 * kst + 8 : ℕ) : ℝ) ≤ Dn := by exact_mod_cast hDN.2
    push_cast at hk2
    obtain ⟨n1, n2, n3, hwrapR, hwRR, hw'R, -⟩ := geom_arith (t := t) hR0 Sd.ell_pos hc2 hBk hDn0 hA1 hA2 hk1 hk2
    generalize hK0def : A + kst + 2 = K0 at n1 n2 n3
    generalize hM1def : A + kst = M1
    generalize hr₀def : P * Dn - (2 * K0 + 1) = r₀
    generalize hevdef : c * Dn - (2 * K0 + Dn + 1) = ev
    generalize hrdef : P * Dn - (2 * K0 + c * Dn + Dn + 1) = r
    have hlg : C.period p * C.denominator N = lw r₀ (M1 + ((1 + (M1 + 1)) + 1)) := by
      apply PNat.eq
      rw [hPD]
      show P * Dn = r₀ + ((M1 + ((1 + (M1 + 1)) + 1)) + 2)
      omega
    have hr₀ : 1 ≤ r₀ := by omega
    have hsym : 2 * K0 = 2 * M1 + 1 + 3 := by omega
    have hK0 : R * (Dn : ℝ) + kst ≤ K0 := by simp only [← hK0def, ← hM1def]; push_cast; linarith
    have hM1 : (K0 : ℝ) + kst ≤ M1 + 1 + ε * Dn := by simp only [← hK0def, ← hM1def]; push_cast; linarith
    have hm0 : ((M1 + 1 + 2 + kst : ℕ) : ℝ) ≤ K0 + ε * Dn := by
      simp only [← hK0def, ← hM1def]; push_cast; linarith
    have hup : (K0 : ℝ) + R * Dn + kst ≤ ((2 * M1 + 1 + 3 : ℕ) : ℝ) := by
      simp only [← hK0def, ← hM1def]; push_cast; linarith
    have hwrap : 2 * ((R + t) * (Dn : ℝ)) < (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
      rw [hPD]; push_cast; exact hwrapR
    have hS : t * Dn < r₀ := by omega
    obtain ⟨ι, b, lam, j0, X, hK, h1, hlam, hX, -, hone, hZ0, hZ1, hth⟩ :=
      hN hβ (M1 := M1) (m₀ := 1) (r₀ := r₀) (K0 := K0) (S := t) hr₀ hlg hsym hK0 hM1 hm0 hup
        hwrap hS
    obtain ⟨KL, hKL⟩ := exists_bound_sobs C hreg N p lL
      (fun x => psiL G (fJ w hl) (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))
    obtain ⟨KR, hKR⟩ := exists_bound_sobs C hreg N p lR
      (fun x => psiR G (fJ w hl) 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))
    have hXe := hX KR hKR
    subst hXe
    obtain ⟨hsL, hsR⟩ := sites_LR st lL lR kst hkL' hkR' G (fJ w hl) hε hb N p hlg hK0 hM1 hm0 hup
    have hwR : 2 * (R * (Dn : ℝ)) < (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
      rw [hPD]; push_cast; exact hwRR
    have hadj := hadjN p hβ hr₀ hlg hsym hwR hsL hKL hKR
    have hl4 : C.period p * C.denominator N = lw r
        (((M1 + ((1 + Dn) + 1)) + (M1 + 1)) + ((ev + (((M1 + ((1 + Dn) + 1)) + (M1 + 1)) + 1)) + 1)) := by
      apply PNat.eq
      rw [hPD]
      show P * Dn = r + ((((M1 + ((1 + Dn) + 1)) + (M1 + 1)) +
        ((ev + (((M1 + ((1 + Dn) + 1)) + (M1 + 1)) + 1)) + 1)) + 2)
      omega
    have hcDe : ((M1 + ((1 + Dn) + 1)) + (M1 + 1)) + 1 + (ev + 1) = c * Dn := by omega
    have hr : 1 ≤ r := by omega
    have hw' : 2 * ((R + (c + 1 : ℕ)) * (Dn : ℝ)) <
        (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
      rw [hPD]; push_cast at hw'R ⊢; exact hw'R
    have hH := Hhat_eq_smear lattice hreg st hst lL lR G hG hGc hGg (Fj w hl (T := T)) hF hFc (fJ w hl)
      (Fj_eq_tensor w hl) hε hb c hc N p hβ hlg hl4 hcDe hr hsL hsR hw' hKL hKR hadj b lam hK h1 hlam
    have hthm := hth (by omega) (2 * (M1 + 1) + (1 + 1) + (r₀ + 1)) (r + 1) (ev + 1)
      (by omega) le_rfl (by omega)
    rw [hH] at hthm
    have hs1 := hone s t hs hst' le_rfl (Nat.cast_nonneg s) (Nat.cast_nonneg t) (Nat.cast_nonneg 1)
    rw [htok] at hs1 hthm
    rw [← hΨ] at hthm
    have e1 := Complex.re_le_norm (C.smear N p tok (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg 1)))
    have e3 := mul_le_mul_of_nonneg_left e1
      (Real.exp_pos (-(gapTarget Sd.ell * ((s : ℝ) - 1)))).le
    have e2 : √((Zs lam (2 * (M1 + 1) + (1 + 1) + (r₀ + 1)) - 1) *
        (C.smear N p (Fin.append tok tok) Ψ).re) ≤
        √((1 / 39 * Real.exp (-(gapTarget Sd.ell * (P : ℝ)))) *
          ‖C.smear N p (Fin.append tok tok) Ψ‖) := by
      apply Real.sqrt_le_sqrt
      calc (Zs lam (2 * (M1 + 1) + (1 + 1) + (r₀ + 1)) - 1) * (C.smear N p (Fin.append tok tok) Ψ).re
          ≤ (Zs lam (2 * (M1 + 1) + (1 + 1) + (r₀ + 1)) - 1) *
              ‖C.smear N p (Fin.append tok tok) Ψ‖ :=
            mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hZ0
        _ ≤ _ := mul_le_mul_of_nonneg_right hZ1 (norm_nonneg _)
    have key : (C.smear N p tok (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc
          (Nat.cast_nonneg s))).re -
        (C.smear N p tok (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg t))).re ≤
        Real.exp (-(gapTarget Sd.ell * ((s : ℝ) - 1))) *
          ‖C.smear N p tok (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg 1))‖ +
        √((1 / 39 * Real.exp (-(gapTarget Sd.ell * (P : ℝ)))) *
          ‖C.smear N p (Fin.append tok tok) Ψ‖) :=
      hs1.trans (add_le_add e3 (hthm.trans e2))
    exact key
  · -- the thermal remainder vanishes in the ordered limit
    intro ε' hε'
    have hexp0 : Tendsto (fun k => Real.exp (-(gapTarget Sd.ell *
        (((C.period (volumes k) : ℕ+) : ℕ) : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (hPt.const_mul_atTop (gapTarget_pos Sd.ell_pos)))
    have hexp : Tendsto (fun k => 1 / 39 * Real.exp (-(gapTarget Sd.ell *
        (((C.period (volumes k) : ℕ+) : ℕ) : ℝ))) *
          (‖∫ x, Ψ x * T.correlation none (T.project ∘ Fin.append tok tok) x‖ + 1)) atTop (𝓝 0) := by
      have h := (hexp0.const_mul (1 / 39)).mul_const
        (‖∫ x, Ψ x * T.correlation none (T.project ∘ Fin.append tok tok) x‖ + 1)
      rw [mul_zero, zero_mul] at h
      exact h
    filter_upwards [hΨb, hexp (Iic_mem_nhds (by positivity : (0 : ℝ) < ε' ^ 2))] with k hk1 hk2
    filter_upwards [hk1] with N hN
    have ha : 0 ≤ 1 / 39 * Real.exp (-(gapTarget Sd.ell * (((C.period (volumes k) : ℕ+) : ℕ) : ℝ))) := by
      positivity
    calc √((1 / 39 * Real.exp (-(gapTarget Sd.ell * (((C.period (volumes k) : ℕ+) : ℕ) : ℝ)))) *
          ‖C.smear N (volumes k) (Fin.append tok tok) Ψ‖)
        ≤ √(ε' ^ 2) := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hN ha).trans hk2)
      _ = ε' := Real.sqrt_sq hε'.le

/-- **Bridge from `SeedData`** along volumes in `Π` with `2ℓ_* ≤ P`. -/
theorem bridge_seedData (hT : WilsonTrajectory B C) (Sd : SeedPublic.SeedData C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val) (L : ContinuumLimit lattice values volumes T) :
    HasEnergyGapAt T.theory (gapTarget Sd.ell) ∧ HasMassGapAt T.theory (gapTarget Sd.ell) :=
  bridge_oneSided L (gapTarget_pos Sd.ell_pos) hBump contDiff_hBump hasCompactSupport_hBump tsupport_hBump
    integral_hBump fun w m hl hw G hG hGc hGg => feed_seedData hT Sd hvolS L w m hl hw G hG hGc hGg

end FeedSeedData

section Faithful

/-- **Errata item 3: the bridge faithful to 𝐒(g, run).** For a realized construction with seed
data, `lemma_P` chooses the volumes `p_k ∈ Π` (`2ℓ_* ≤ P_{p_k}`) and the public continuum limit
along them; that limit has the energy and mass gaps at `gapTarget ℓ_* > 0`. -/
theorem bridge_of_realizes {g : GaugeGroup} {run : Construction g} {B : Maxwell.Reference g}
    (hR : run.Realizes B) (S : SeedPublic.SeedData run.family) :
    ∃ (p : ℕ → ℕ) (hp : StrictMono p) (lattice : WilsonData B run.family)
      (values : PeriodPointTable run.family)
      (_ : ContinuumLimit lattice values (p ∘ (run.refine p hp).indices)
        (run.refine p hp).hierarchy),
      0 < gapTarget S.ell ∧
      HasEnergyGapAt (run.refine p hp).hierarchy.theory (gapTarget S.ell) ∧
      HasMassGapAt (run.refine p hp).hierarchy.theory (gapTarget S.ell) := by
  obtain ⟨p, hp, hpS, lattice, values, L⟩ := SeedPublic.lemma_P hR S
  exact ⟨p, hp, lattice, values, L, gapTarget_pos S.ell_pos,
    bridge_seedData hR.1 S (fun k => hpS _) L⟩

/-- **Errata item 3, from 𝐒(G).** -/
theorem bridge_of_SeedG {g : GaugeGroup} (h : SeedPublic.SeedG g) :
    ∃ (run : Construction g) (B : Maxwell.Reference g) (_ : run.Realizes B)
      (S : SeedPublic.SeedData run.family) (p : ℕ → ℕ) (hp : StrictMono p)
      (lattice : WilsonData B run.family) (values : PeriodPointTable run.family)
      (_ : ContinuumLimit lattice values (p ∘ (run.refine p hp).indices)
        (run.refine p hp).hierarchy),
      0 < gapTarget S.ell ∧
      HasEnergyGapAt (run.refine p hp).hierarchy.theory (gapTarget S.ell) ∧
      HasMassGapAt (run.refine p hp).hierarchy.theory (gapTarget S.ell) := by
  obtain ⟨run, B, hR, ⟨S⟩⟩ := h
  obtain ⟨p, hp, lattice, values, L, h0, hE, hM⟩ := bridge_of_realizes hR S
  exact ⟨run, B, hR, S, p, hp, lattice, values, L, h0, hE, hM⟩

end Faithful

end HB114
