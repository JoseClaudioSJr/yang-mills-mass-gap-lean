import HB097Seed

/-! # HB-110: the one-sided limit and the cofinality of the volumes

* `ordered_le`: a one-sided bound on the real parts passes through the ordered double limit;
* `absorb_one_sided`: vacuum `e^{−Δ(s−1)}‖b‖` (`b` convergent) + remainder `Th → 0` gives
  `Re a ≤ A e^{−Δs} + ε` (real parts only);
* `converges_volumes_tendsto`: `Converges` alone forces `volumes k → ∞` (a one-insertion bump test
  far away must eventually be `suitable`; `periodStrict`);
* `Jh_eq_integral_phi`: `Jh(s) = ∫ φ_s · S(tokR)` (`integral_tsFun_eq_phiS`, `∫ h = 1`, `corr_tokR`
  on the ordered support of `φ_s`);
* `oneSided_phi_imp_minNat`: the one-sided lattice feed for the φ_s smears of the paired word gives
  `ContOSDecayMinNat` directly; `bridge_oneSided`: composed with `bridge_min_nat`. -/

set_option autoImplicit false

noncomputable section

namespace HB097

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V
  R4F R4G R4D R4Final R4Min R4Min.HB088 YangMills.Wilson HB08 HB092

/-! ## 1. Ordered double limits, one-sided -/

section Abstract

/-- **`ordered_le`.** -/
theorem ordered_le {a : ℕ → ℕ → ℂ} {row : ℕ → ℂ} {L : ℂ} {B : ℝ}
    (h1 : ∀ᶠ k in atTop, Tendsto (a k) atTop (𝓝 (row k))) (h2 : Tendsto row atTop (𝓝 L))
    (hb : ∀ᶠ k in atTop, ∀ᶠ N in atTop, (a k N).re ≤ B) : L.re ≤ B := by
  have hrow : ∀ᶠ k in atTop, (row k).re ≤ B := by
    filter_upwards [h1, hb] with k hk hbk
    exact le_of_tendsto ((Complex.continuous_re.tendsto _).comp hk) hbk
  exact le_of_tendsto ((Complex.continuous_re.tendsto _).comp h2) hrow

/-- **One-sided absorption.** -/
theorem absorb_one_sided {a b : ℕ → ℕ → ℂ} {Th : ℕ → ℕ → ℝ} {row : ℕ → ℂ} {J1 : ℂ} {Δ s : ℝ}
    (hb1 : ∀ᶠ k in atTop, Tendsto (b k) atTop (𝓝 (row k))) (hb2 : Tendsto row atTop (𝓝 J1))
    (hsplit : ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      (a k N).re ≤ Real.exp (-(Δ * (s - 1))) * ‖b k N‖ + Th k N)
    (hth : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop, Th k N ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      (a k N).re ≤ (Real.exp Δ * (‖J1‖ + 1)) * Real.exp (-(Δ * s)) + ε := by
  intro ε hε
  have hbd := HB091.eventually_norm_le_of_doubleLimit hb1 hb2
  have hexp : Real.exp (-(Δ * (s - 1))) = Real.exp Δ * Real.exp (-(Δ * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  filter_upwards [hsplit, hth ε hε, hbd] with k h1 h2 h3
  filter_upwards [h1, h2, h3] with N n1 n2 n3
  have he : 0 ≤ Real.exp (-(Δ * (s - 1))) := (Real.exp_pos _).le
  calc (a k N).re ≤ Real.exp (-(Δ * (s - 1))) * ‖b k N‖ + Th k N := n1
    _ ≤ Real.exp (-(Δ * (s - 1))) * (‖J1‖ + 1) + ε :=
        add_le_add (mul_le_mul_of_nonneg_left n3 he) n2
    _ = (Real.exp Δ * (‖J1‖ + 1)) * Real.exp (-(Δ * s)) + ε := by rw [hexp]; ring

end Abstract

/-! ## 2. Cofinality of the volumes -/

section Volumes

variable {g : GaugeGroup} {C : WilsonFamily g}

/-- A smooth one-insertion test equal to `1` at a point whose time coordinate is `L`. -/
def bumpTest (L : ℝ) : SeparatedTest 1 where
  toFun := fun x => (((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump
    (WithLp.toLp 2 (fun _ : Fin 1 => EuclideanSpace.single timeAxis L) : Points 1)) x : ℝ) : ℂ)
  contDiff' := Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff _)
  hasCompactSupport' := (ContDiffBump.hasCompactSupport _).comp_left Complex.ofReal_zero
  tsupport_subset' := fun x _ => by
    show Function.Injective x.ofLp
    exact fun a b _ => Subsingleton.elim a b

theorem center_mem_tsupport_bumpTest (L : ℝ) :
    (WithLp.toLp 2 (fun _ : Fin 1 => EuclideanSpace.single timeAxis L) : Points 1) ∈
      tsupport (bumpTest L : Points 1 → ℂ) := by
  refine subset_tsupport _ ?_
  show (((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump
    (WithLp.toLp 2 (fun _ : Fin 1 => EuclideanSpace.single timeAxis L) : Points 1))
      (WithLp.toLp 2 (fun _ : Fin 1 => EuclideanSpace.single timeAxis L)) : ℝ) : ℂ) ≠ 0
  rw [ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num))]
  simp

/-- **`converges_volumes_tendsto`.** `Converges` (with one token available) forces the volumes
to be cofinal. No new hypothesis: only `suitable` and `periodStrict`. -/
theorem converges_volumes_tendsto {volumes : ℕ → ℕ}
    {U : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ} (hC : C.Converges volumes U)
    (v : C.Token) : Tendsto volumes atTop atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨hsuit, -⟩ := hC 1 (fun _ => v) (bumpTest (((C.period M : ℕ+) : ℕ) : ℝ))
  filter_upwards [hsuit] with k hk
  have h := (hk (center_mem_tsupport_bumpTest _) 0 timeAxis).2
  simp only [PiLp.toLp_apply, EuclideanSpace.single_apply, if_true] at h
  have hP : (((C.period M : ℕ+) : ℕ) : ℝ) < (((C.period (volumes k) : ℕ+) : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) < (((C.period M : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (C.period M).pos
    linarith
  exact (C.periodStrict.lt_iff_lt.1 (by exact_mod_cast hP)).le

end Volumes

/-! ## 3. From the one-sided φ_s feed to `ContOSDecayMinNat` -/

section Feed

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

/-- `Jh(s) = ∫ φ_s · S(tokR)` at integer `s`. -/
theorem Jh_eq_integral_phi (L : ContinuumLimit lattice values volumes T)
    (P : Reconstruction.Phases T) (w : List (T.labels.carrier × TestFunction)) {m : ℕ}
    (hl : w.length = m + 1) (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h) (h1 : ∫ c, h c = 1)
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (u : ℕ) :
    Jh L.reconstruction w hl G h u =
      ∫ x, (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
        (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg u)) x *
          T.correlation none (T.project ∘ tokR L.reconstruction lattice w hl) x := by
  show ∫ x, tsFun h G (Fj w hl) u x * T.correlation none (tgJ L.reconstruction w hl) x = _
  rw [integral_tsFun_eq_phiS L.reconstruction L.fieldSpace P (tgJ L.reconstruction w hl) h G
    (Fj w hl) u hh.continuous hhc hG.continuous hGc hGg (contDiff_Fj w hl)
    (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg u), h1, one_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show phiS G (Fj w hl) u x * _ = phiS G (Fj w hl) u x * _
  by_cases hx : phiS G (Fj w hl) u x = 0
  · rw [hx, zero_mul, zero_mul]
  · have hmem := tsupport_phiS_subset G (Fj w hl (T := T)) (Nat.cast_nonneg u) hGc
      (hasCompactSupport_Fj w hl hw) hGg (subset_tsupport _ hx)
    obtain ⟨τ, hτ, y, rfl⟩ := phiK_ordered G (Fj w hl (T := T)) (Nat.cast_nonneg u) hGg hmem
    have hmono : StrictMono fun k => time ((eucPt τ y) k) := by
      have e : (fun k => time ((eucPt τ y) k)) = τ := funext fun k => time_eucPt _ _ k
      rw [e]; exact hτ
    rw [corr_tokR L.reconstruction lattice w hl L.adjoints P _ hmono]

/-- **One-sided feed ⇒ `ContOSDecayMinNat`.** For every paired word, the real part of the
difference of the φ_s smears (integer `s ≤ t`) is bounded by `e^{−Δ(s−1)}‖b‖ + Th`, with `b`
convergent in the ordered double limit and `Th → 0`. No norm bound is required. -/
theorem oneSided_phi_imp_minNat (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1)
    (hvt : ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
      (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
      (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m),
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
                Real.exp (-(Δ * ((s : ℝ) - 1))) * ‖b k N‖ + Th k N) ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop, Th k N ≤ ε) :
    ContOSDecayMinNat L.reconstruction Δ := by
  obtain ⟨P⟩ := L.vacuumSectors
  refine ⟨h, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  obtain ⟨b, row, J, hb1, hb2, hd⟩ := hvt w m hl hw G hG hGc hGg
  refine ⟨Real.exp Δ * (‖J‖ + 1), fun s t hs hst => ?_⟩
  obtain ⟨Th, hsplit, hth⟩ := hd s t hs hst
  obtain ⟨r1, h11, h12⟩ := exists_doubleLimit L.smeared (tokR L.reconstruction lattice w hl)
    (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw)
      (Nat.cast_nonneg s))
  obtain ⟨r2, h21, h22⟩ := exists_doubleLimit L.smeared (tokR L.reconstruction lattice w hl)
    (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw)
      (Nat.cast_nonneg t))
  have hsplit' : ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      (C.smear N (volumes k) (tokR L.reconstruction lattice w hl)
          (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
            (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg s)) -
        C.smear N (volumes k) (tokR L.reconstruction lattice w hl)
          (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
            (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg t))).re ≤
        Real.exp (-(Δ * ((s : ℝ) - 1))) * ‖b k N‖ + Th k N :=
    hsplit.mono fun k hk => hk.mono fun N hN => by rw [Complex.sub_re]; exact hN
  have hab := absorb_one_sided hb1 hb2 hsplit' hth
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlim := ordered_le (row := fun k => r1 k - r2 k)
    (by filter_upwards [h11, h21] with k hk1 hk2; exact hk1.sub hk2) (h12.sub h22) (hab ε hε)
  rw [Jh_eq_integral_phi L P w hl hw h hh hhc h1 G hG hGc hGg s,
    Jh_eq_integral_phi L P w hl hw h hh hhc h1 G hG hGc hGg t, ← Complex.sub_re]
  exact hlim

/-- **Bridge from the one-sided feed.** -/
theorem bridge_oneSided (L : ContinuumLimit lattice values volumes T) {Δ : ℝ} (hΔ : 0 < Δ)
    (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1)
    (hvt : ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
      (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
      (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m),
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
                Real.exp (-(Δ * ((s : ℝ) - 1))) * ‖b k N‖ + Th k N) ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop, Th k N ≤ ε) :
    HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ := by
  obtain ⟨P⟩ := L.vacuumSectors
  exact bridge_min_nat L.reconstruction L.fieldSpace P hΔ
    (oneSided_phi_imp_minNat L h hh hhc hhpos h1 hvt)

end Feed

end HB097
