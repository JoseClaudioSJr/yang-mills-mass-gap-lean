import HB114Hhat
import HB097Limit

/-! # HB-114 (items 7–10): geometric wrapper, eventualities and the bridge

* `exists_eps_R`, `exists_radius`: the physical window `[ε, R]` of `G` and the stencil radius `k`
  (compactness of `tsupport G ⊆ Good m`, finiteness of the stencils);
* `hBump`: an explicit normalized profile `h` (no hypothesis);
* `feed_HB114`: for every paired word, the one-sided feed of `oneSided_phi_imp_minNat` with
  `b = smear(φ₁)` (independent of `s`, `t`) and `Th = √(e^{−ΔP}/39 · ‖smear(Ψ)‖)`, from the seed
  (`smear_phi_seed_X`), the explicit witness (`Hhat_eq_smear`) and the geometry chosen per `(N, p)`:
  `S = t`, `K₀ = ⌈RD⌉ + k + 2`, `M₁ = K₀ − 2`, `m₀ = 1`, `e = m₀ + D`, `e_v + 1 = cD − W − 1`;
* `bridge_HB114`: `HasEnergyGapAt ∧ HasMassGapAt` at `Δ = gapTarget ℓ`. -/

set_option autoImplicit false

noncomputable section

namespace HB114

open MeasureTheory Filter Topology YangMills YangMills.Wilson YangMills.Hierarchy MassGapBridge
  MassGapBridge.Public YangMillsMassGap.PublicBridge MassGapBridge.Slab MassGapBridge.Replica
  MassGapBridge.TransferKernel HB097 HB092 YangMillsMassGap MassGapBridge.Tube MassGapBridge.Euclid
  ScratchR4 ScratchR4E R4C R4H R4P R4V R4F R4G R4D R4Final R4Min R4Min.HB088 HB08 Set

section Aux

theorem exists_eps_R {m : ℕ} (G : (Fin (m + 1) → ℝ) → ℂ) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) :
    ∃ ε R : ℝ, 0 < ε ∧ ε ≤ R ∧ ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R := by
  rcases (tsupport G).eq_empty_or_nonempty with h | hne
  · exact ⟨1, 1, one_pos, le_rfl, fun σ hσ => by rw [h] at hσ; exact absurd hσ (Set.notMem_empty _)⟩
  obtain ⟨σ₀, hσ₀, hmin⟩ := hGc.isCompact.exists_isMinOn hne
    (continuous_apply (0 : Fin (m + 1))).continuousOn
  obtain ⟨R', hR'⟩ := hGc.isCompact.isBounded.exists_norm_le
  have hε : 0 < σ₀ 0 := (hGg hσ₀).2
  refine ⟨σ₀ 0, max R' (σ₀ 0), hε, le_max_right _ _, fun σ hσ j => ⟨?_, ?_⟩⟩
  · exact (hmin hσ).trans ((hGg hσ).1.monotone (Fin.zero_le j))
  · refine le_trans ?_ (le_max_left _ _)
    exact (le_abs_self _).trans ((norm_le_pi_norm σ j).trans (hR' σ hσ))

theorem exists_radius {Tok : Type*} (st : Tok → Finset (Axis → ℤ)) {n : ℕ} (lab : Fin n → Tok) :
    ∃ k : ℕ, ∀ i, ∀ z ∈ st (lab i), |z timeAxis| ≤ (k : ℤ) := by
  refine ⟨Finset.univ.sup fun i => (st (lab i)).sup fun z => (z timeAxis).natAbs,
    fun i z hz => ?_⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun z => (z timeAxis).natAbs) hz).trans
    (Finset.le_sup (f := fun i => (st (lab i)).sup fun z => (z timeAxis).natAbs) (Finset.mem_univ i))

/-- The bump of the profile (center `2`, radii `1/2`, `1`). -/
def bump0 : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- **An explicit profile `h`**: smooth, compactly supported in `[1, 3] ⊆ (0, ∞)`, `∫ h = 1`. -/
def hBump : ℝ → ℂ := fun x => ((bump0.normed volume x : ℝ) : ℂ)

theorem contDiff_hBump : ContDiff ℝ (⊤ : ℕ∞) hBump :=
  Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff_normed _)

theorem hasCompactSupport_hBump : HasCompactSupport hBump :=
  (ContDiffBump.hasCompactSupport_normed _).comp_left Complex.ofReal_zero

theorem tsupport_hBump : tsupport hBump ⊆ Ioi 0 := by
  refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
  rw [ContDiffBump.tsupport_normed_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq] at hx
  have : |x - 2| ≤ 1 := hx
  rw [abs_le] at this
  show (0 : ℝ) < x
  linarith [this.1]

theorem integral_hBump : ∫ c, hBump c = 1 := by
  unfold hBump
  rw [integral_complex_ofReal, ContDiffBump.integral_normed, Complex.ofReal_one]

/-- **The arithmetic of the geometry** (isolated: only real/natural numbers in context). -/
theorem geom_arith {R ε ℓ : ℝ} {P Dn A kst c t : ℕ} (hR : 0 < R) (hℓ : 0 < ℓ)
    (hc2 : 2 * R + 2 ≤ (c : ℝ)) (hBk : (2 * ℓ + 2 * R + 2 * t + 2 * c + 6 : ℝ) ≤ P)
    (hDn0 : (0 : ℝ) < Dn) (hA1 : R * (Dn : ℝ) ≤ A) (hA2 : (A : ℝ) < R * Dn + 1)
    (hk1 : (kst : ℝ) + 1 ≤ ε * Dn) (hk2 : (2 * kst + 8 : ℝ) ≤ Dn) :
    2 * (A + kst + 2) + Dn + 1 ≤ c * Dn ∧
    2 * (A + kst + 2) + c * Dn + Dn + 2 ≤ P * Dn ∧
    t * Dn + 2 * (A + kst + 2) + 1 < P * Dn ∧
    2 * ((R + t) * (Dn : ℝ)) < (P : ℝ) * Dn ∧
    2 * (R * (Dn : ℝ)) < (P : ℝ) * Dn ∧
    2 * ((R + (c + 1 : ℕ)) * (Dn : ℝ)) < (P : ℝ) * Dn ∧
    2 * ℓ ≤ (P : ℝ) := by
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hcD : (c : ℝ) * Dn ≥ (2 * R + 2) * Dn := mul_le_mul_of_nonneg_right hc2 hDn0.le
  have hPB : (P : ℝ) * Dn ≥ (2 * ℓ + 2 * R + 2 * t + 2 * c + 6) * Dn :=
    mul_le_mul_of_nonneg_right hBk hDn0.le
  have hℓD : 0 ≤ ℓ * Dn := by positivity
  have htD : 0 ≤ (t : ℝ) * Dn := by positivity
  have hcD0 : 0 ≤ (c : ℝ) * Dn := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by linarith⟩
  · have : ((2 * (A + kst + 2) + Dn + 1 : ℕ) : ℝ) ≤ ((c * Dn : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · have : ((2 * (A + kst + 2) + c * Dn + Dn + 2 : ℕ) : ℝ) ≤ ((P * Dn : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · have : ((t * Dn + 2 * (A + kst + 2) + 1 : ℕ) : ℝ) < ((P * Dn : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · linarith
  · linarith
  · push_cast; linarith

end Aux

section Feed

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

set_option maxHeartbeats 8000000 in
/-- **Items 7–8: the one-sided feed for every paired word**, from the seed alone. -/
theorem feed_HB114 (hT : WilsonTrajectory B C) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hseed : RectangularSeedAt C ℓ) (L : ContinuumLimit lattice values volumes T)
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
            Real.exp (-(gapTarget ℓ * ((s : ℝ) - 1))) * ‖b k N‖ + Th k N) ∧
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
  refine ⟨fun k N => √((1 / 39 * Real.exp (-(gapTarget ℓ *
    (((C.period (volumes k) : ℕ+) : ℕ) : ℝ)))) * ‖C.smear N (volumes k) (Fin.append tok tok) Ψ‖),
    ?_, ?_⟩
  · -- the one-sided inequality
    have hseedX := smear_phi_seed_X hT hℓ hseed lattice hreg st hst lL lR hlab kst hkL' hkR'
      G hG hGc hGg (Fj w hl (T := T)) hF hFc (fJ w hl) (Fj_eq_tensor w hl) (fJ_left w hl) hε hb
    have hadjE := left_adjoint_eq_right lattice hreg st hst lL lR hlab G (fJ w hl) (fJ_left w hl)
      hε hb
    have hB : ∀ᶠ k in atTop, (2 * ℓ + 2 * R + 2 * t + 2 * c + 6 : ℝ) ≤
        (((C.period (volumes k) : ℕ+) : ℕ) : ℝ) := hPt.eventually (eventually_ge_atTop _)
    have hDr : Tendsto (fun N => ε * (((C.denominator N : ℕ+) : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hDt).const_mul_atTop hε
    have hDE : ∀ᶠ N in atTop, ((kst : ℝ) + 1 ≤ ε * (((C.denominator N : ℕ+) : ℕ) : ℝ)) ∧
        2 * kst + 8 ≤ ((C.denominator N : ℕ+) : ℕ) := by
      filter_upwards [hDr.eventually (eventually_ge_atTop ((kst : ℝ) + 1)),
        hDt.eventually (eventually_ge_atTop (2 * kst + 8))] with N h1 h2 using ⟨h1, h2⟩
    filter_upwards [hvol.eventually hseedX, hB] with k hQ hBk
    set p := volumes k with hp
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have h2ℓ : 2 * ℓ ≤ (((C.period p : ℕ+) : ℕ) : ℝ) := by linarith
    filter_upwards [hQ h2ℓ, hadjE, hDE] with N hN hadjN hDN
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
    obtain ⟨n1, n2, n3, hwrapR, hwRR, hw'R, -⟩ := geom_arith (t := t) hR0 hℓ hc2 hBk hDn0 hA1 hA2 hk1 hk2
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
      (Real.exp_pos (-(gapTarget ℓ * ((s : ℝ) - 1)))).le
    have e2 : √((Zs lam (2 * (M1 + 1) + (1 + 1) + (r₀ + 1)) - 1) *
        (C.smear N p (Fin.append tok tok) Ψ).re) ≤
        √((1 / 39 * Real.exp (-(gapTarget ℓ * (P : ℝ)))) *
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
        Real.exp (-(gapTarget ℓ * ((s : ℝ) - 1))) *
          ‖C.smear N p tok (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg 1))‖ +
        √((1 / 39 * Real.exp (-(gapTarget ℓ * (P : ℝ)))) *
          ‖C.smear N p (Fin.append tok tok) Ψ‖) :=
      hs1.trans (add_le_add e3 (hthm.trans e2))
    exact key
  · -- the thermal remainder vanishes in the ordered limit
    intro ε' hε'
    have hexp0 : Tendsto (fun k => Real.exp (-(gapTarget ℓ *
        (((C.period (volumes k) : ℕ+) : ℕ) : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (hPt.const_mul_atTop (gapTarget_pos hℓ)))
    have hexp : Tendsto (fun k => 1 / 39 * Real.exp (-(gapTarget ℓ *
        (((C.period (volumes k) : ℕ+) : ℕ) : ℝ))) *
          (‖∫ x, Ψ x * T.correlation none (T.project ∘ Fin.append tok tok) x‖ + 1)) atTop (𝓝 0) := by
      have h := (hexp0.const_mul (1 / 39)).mul_const
        (‖∫ x, Ψ x * T.correlation none (T.project ∘ Fin.append tok tok) x‖ + 1)
      rw [mul_zero, zero_mul] at h
      exact h
    filter_upwards [hΨb, hexp (Iic_mem_nhds (by positivity : (0 : ℝ) < ε' ^ 2))] with k hk1 hk2
    filter_upwards [hk1] with N hN
    have ha : 0 ≤ 1 / 39 * Real.exp (-(gapTarget ℓ * (((C.period (volumes k) : ℕ+) : ℕ) : ℝ))) := by
      positivity
    calc √((1 / 39 * Real.exp (-(gapTarget ℓ * (((C.period (volumes k) : ℕ+) : ℕ) : ℝ)))) *
          ‖C.smear N (volumes k) (Fin.append tok tok) Ψ‖)
        ≤ √(ε' ^ 2) := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hN ha).trans hk2)
      _ = ε' := Real.sqrt_sq hε'.le

/-- **Items 9–10: the bridge from the seed.** Only the seed-level inputs remain: the cutoff
trajectory `hT`, the open seed `RectangularSeedAt C ℓ` (`ℓ > 0`) and the continuum limit `L`. -/
theorem bridge_HB114 (hT : WilsonTrajectory B C) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hseed : RectangularSeedAt C ℓ) (L : ContinuumLimit lattice values volumes T) :
    HasEnergyGapAt T.theory (gapTarget ℓ) ∧ HasMassGapAt T.theory (gapTarget ℓ) :=
  bridge_oneSided L (gapTarget_pos hℓ) hBump contDiff_hBump hasCompactSupport_hBump tsupport_hBump
    integral_hBump fun w m hl hw G hG hGc hGg => feed_HB114 hT hℓ hseed L w m hl hw G hG hGc hGg

end Feed

end HB114
