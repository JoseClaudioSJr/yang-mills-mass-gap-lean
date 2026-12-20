import SPVac
import HB114Aux
import HB114SeedX
import HB106Smear

/-! # Single phase, step 2 (lattice and ordered limit)

* `trace_one`: the trace `Tr(K^{…} X)` is `Z` times the public one-cluster smear (`corr_smear` with an
  empty left block);
* `smear_one`: that smear is `C.smear` of the one-sided test `tmTest` (shift by one time unit);
* `heat_le_vac_sq`: under `SeedData`, `Re ∫ φ_s S_none ≤ ‖∫ t_m S_none‖² + e^{−Δ(s−1)} ‖∫ φ_1 S_none‖`. -/

set_option autoImplicit false
noncomputable section

namespace SPhase

open MeasureTheory Filter Topology YangMills YangMills.Wilson YangMills.Hierarchy MassGapBridge
  MassGapBridge.Public YangMillsMassGap.PublicBridge MassGapBridge.Slab MassGapBridge.Replica
  MassGapBridge.TransferKernel HB097 HB092 YangMillsMassGap MassGapBridge.Tube MassGapBridge.Euclid
  ScratchR4 ScratchR4E R4C R4H R4P R4V R4F R4G R4D R4Final R4Min R4Min.HB088 HB08 HB114 Set
open scoped InnerProductSpace

section One

variable {g : GaugeGroup} {C : WilsonFamily g}

theorem finiteMoment_nil (N p : ℕ) {n : ℕ} (a : Fin 0 → C.Token) (lab : Fin n → C.Token)
    (y : Fin 0 → Site (C.period p * C.denominator N))
    (x : Fin n → Site (C.period p * C.denominator N)) :
    C.finiteMoment N p (Fin.append a lab) (Fin.append y x) = C.finiteMoment N p lab x := by
  unfold WilsonFamily.finiteMoment
  congr 1
  funext U
  rw [Fin.prod_univ_add]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.append_right]

set_option maxHeartbeats 1000000 in
/-- **One-slab trace formula with the public one-cluster smear.** -/
theorem trace_one (hreg : WilsonRegularity C) (st : C.Token → Finset (Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    {r₀ M1 m₀ : ℕ} (hr : 1 ≤ r₀) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (hl : C.period p * C.denominator N = lw r₀ (M1 + ((m₀ + (M1 + 1)) + 1))) {n : ℕ}
    (labR : Fin n → C.Token) (wR : (Fin n → Site (C.period p * C.denominator N)) → ℂ)
    (cR : Site (C.period p * C.denominator N))
    (hsR : ∀ s ∈ sobsSites C N p st labR wR cR, r₀ + (M1 + 1 + (m₀ + 1)) ≤ (s timeAxis).val)
    {KR : ℝ} (hKR : ∀ V, ‖sobs C N p labR wR cR V‖ ≤ KR) {μ₀ : ℝ} {ι : Type}
    (b : HilbertBasis ι ℂ (SliceSpace g (C.period p * C.denominator N).val)) {Zc : ℂ}
    (hZ : HasSum (fun i => ⟪b i, ((Slab.Kop (G := toUGroup g) μ₀ hβ) ^
      (C.period p * C.denominator N).val) (b i)⟫_ℂ) Zc) :
    HasSum (fun i => ⟪b i, ((Slab.Kop (G := toUGroup g) μ₀ hβ) ^
        ((r₀ + 1) + (M1 + 1) + (m₀ + 1))) (Slab.HB104.hat μ₀ hβ
          (measurable_obsAt g _ (measurable_sobs C hreg N p labR wR cR)
            (r₀ + (M1 + 1 + (m₀ + 1))) (m := M1)) (fun _ => hKR _) (b i))⟫_ℂ)
      (Zc * ∑ xR, wR xR * C.finiteMoment N p labR (fun j => xR j + cR)) := by
  have hlv : (C.period p * C.denominator N).val = r₀ + ((M1 + ((m₀ + (M1 + 1)) + 1)) + 2) := by
    rw [hl]; rfl
  have hM : r₀ + 1 + ((M1 + (m₀ + 1)) + (M1 + 1) + 1) = (C.period p * C.denominator N).val := by
    omega
  have hFR := measurable_obsAt g _ (measurable_sobs C hreg N p labR wR cR)
    (r₀ + (M1 + 1 + (m₀ + 1))) (m := M1)
  have hone : HB097.obsAt g (C.period p * C.denominator N)
      (sobs C N p (Fin.elim0 : Fin 0 → C.Token) (fun _ => 1) 0) r₀ (m := M1) =
      Slab.HB104.one M1 := by
    funext x
    simp [HB097.obsAt, sobs]
  have hs0 : ∀ s ∈ sobsSites C N p st (Fin.elim0 : Fin 0 → C.Token) (fun _ => 1) 0,
      r₀ ≤ (s timeAxis).val ∧ (s timeAxis).val ≤ r₀ + M1 + 1 := by
    intro s hs
    obtain ⟨x, -, i, -⟩ := mem_sobsSites C hs
    exact i.elim0
  have hcs := HB106.corr_smear C hreg st hst hr N p hβ hl (Fin.elim0 : Fin 0 → C.Token) labR
    (fun _ => 1) wR 0 cR hs0 hsR (KL := 1) (KR := KR) (fun V => by simp [sobs]) hKR
  have htr := Slab.HB104.trace_hat b hM
    (Slab.HB104.measurable_word3 (Slab.HB104.measurable_one M1) m₀ hFR)
    (Slab.HB104.norm_word3_le (Slab.HB104.norm_one_le M1) m₀ (fun _ => hKR _)) hZ
  rw [← Slab.HB104.hat_word3 (Slab.HB104.measurable_one M1) hFR (Slab.HB104.norm_one_le M1)
    (fun _ => hKR _) m₀, Slab.HB104.hat_one, ← hone, hcs] at htr
  simp only [finiteMoment_nil, one_mul, Finset.univ_unique, Finset.sum_singleton] at htr
  refine htr.congr_fun fun i => ?_
  rw [pow_add, pow_add, mul_assoc]
  rfl

end One

section Smear1

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g} {T : Hierarchy C} {m : ℕ}

theorem margN_tensorTest {n : ℕ} (f : Fin n → TestFunction) (x : Points n) :
    margN (tensorTest f) x = ∏ i, mfac (f i) (x.ofLp i) := by
  unfold margN tensorTest mfac
  have e : ∀ r : Fin n → ℝ, ∀ i,
      (x - tv r).ofLp i = x.ofLp i - EuclideanSpace.single timeAxis (r i) := fun r i => rfl
  simp_rw [e]
  rw [volume_pi]
  exact integral_fintype_prod_eq_prod (fun i t => f i (x.ofLp i - EuclideanSpace.single timeAxis t))

/-- Tests of the one-sided word. -/
def f1 (w : List (T.labels.carrier × TestFunction)) (hl : w.length = m + 1) :
    Fin (m + 1) → TestFunction := fun j => (w[(j : ℕ)]'(by rw [hl]; exact j.isLt)).2

theorem F1_eq (w : List (T.labels.carrier × TestFunction)) (hl : w.length = m + 1) :
    F1 (T := T) w hl = tensorTest (f1 w hl) := by
  unfold F1 Fc1
  congr 1

theorem fJ_right (w : List (T.labels.carrier × TestFunction)) (hl : w.length = m + 1)
    (j : Fin (m + 1)) : fJ (T := T) w hl (Fin.natAdd (m + 1) j) = f1 w hl j := by
  obtain ⟨j, hj⟩ := j
  simp only [fJ, f1, wTests, List.get_eq_getElem, Fin.cast_mk, Fin.natAdd_mk, jWord, leftWord,
    adjWord, List.getElem_append, List.getElem_reverse, List.getElem_map, List.length_reverse,
    List.length_map]
  rw [dif_neg (by rw [hl]; omega)]
  congr 2
  omega

theorem tmFun_eq_psiR (w : List (T.labels.carrier × TestFunction)) (hl : w.length = m + 1)
    (G : (Fin (m + 1) → ℝ) → ℂ) (z : Fin (m + 1) → Spacetime) :
    tmFun G (F1 (T := T) w hl) (WithLp.toLp 2 z) = psiR G (fJ (T := T) w hl) ((1 : ℕ) : ℝ) z := by
  unfold tmFun psiR K1
  rw [F1_eq, margN_tensorTest]
  simp only [fJ_right, Nat.cast_one]
  rfl

/-- **The one-sided smear is the one-cluster sum.** -/
theorem smear_one (D : WilsonData B C) (hreg : WilsonRegularity C)
    (w : List (T.labels.carrier × TestFunction)) (hl : w.length = m + 1)
    (t : SeparatedTest (m + 1)) (G : (Fin (m + 1) → ℝ) → ℂ)
    (ht : ∀ x, t x = tmFun G (F1 (T := T) w hl) x) {ε R : ℝ} (hε : 0 < ε)
    (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (hwrap : 2 * ((R + (1 : ℕ)) * ((C.denominator N : ℕ) : ℝ)) <
      (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ)) (lab : Fin (m + 1) → C.Token)
    (c : Site (C.period p * C.denominator N)) :
    C.smear N p lab t = (C.mesh N : ℂ) ^ (4 * (m + 1)) *
      ∑ x : Fin (m + 1) → Site (C.period p * C.denominator N), psiR G (fJ (T := T) w hl) 0 (fun i => C.place N p (x i)) *
        C.finiteMoment N p lab (fun j => x j + c) := by
  unfold WilsonFamily.smear
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (fun _ : Fin (m + 1) =>
    tvecP (C.period p * C.denominator N) (1 * C.denominator N)))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight, Pi.add_apply]
  rw [ht, tmFun_eq_psiR, psiR_place_shift G (fJ w hl) hb hε N p 1 hwrap y,
    finiteMoment_translate D hreg N p hβ lab y c]
  congr 1
  exact finiteMoment_translate D hreg N p hβ lab y _

end Smear1

/-! ## The ordered limit -/

theorem ordered_vac {a e b t q : ℕ → ℕ → ℂ} {ra re rb rt rq : ℕ → ℂ} {A E B T Q : ℂ} {δ : ℕ → ℝ}
    {r : ℝ} (ha : ∀ᶠ k in atTop, Tendsto (a k) atTop (𝓝 (ra k))) (ha' : Tendsto ra atTop (𝓝 A))
    (he : ∀ᶠ k in atTop, Tendsto (e k) atTop (𝓝 (re k))) (he' : Tendsto re atTop (𝓝 E))
    (hb : ∀ᶠ k in atTop, Tendsto (b k) atTop (𝓝 (rb k))) (hb' : Tendsto rb atTop (𝓝 B))
    (ht : ∀ᶠ k in atTop, Tendsto (t k) atTop (𝓝 (rt k))) (ht' : Tendsto rt atTop (𝓝 T))
    (hq : ∀ᶠ k in atTop, Tendsto (q k) atTop (𝓝 (rq k))) (hq' : Tendsto rq atTop (𝓝 Q))
    (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, ∀ᶠ N in atTop, (a k N).re ≤
      (√(1 + δ k) * ‖e k N‖ + √(δ k * ‖b k N‖)) ^ 2 + r * ‖b k N‖ +
        √(√(δ k * ‖q k N‖)) * √‖t k N‖) :
    A.re ≤ ‖E‖ ^ 2 + r * ‖B‖ := by
  set Φ : ℝ × ℂ × ℂ × ℂ × ℂ → ℝ := fun x =>
    (√(1 + x.1) * ‖x.2.1‖ + √(x.1 * ‖x.2.2.1‖)) ^ 2 + r * ‖x.2.2.1‖ +
      √(√(x.1 * ‖x.2.2.2.2‖)) * √‖x.2.2.2.1‖ with hΦ
  have hc : Continuous Φ := by rw [hΦ]; fun_prop
  have h1 : ∀ᶠ k in atTop, (ra k).re ≤ Φ (δ k, re k, rb k, rt k, rq k) := by
    filter_upwards [ha, he, hb, ht, hq, h] with k k1 k2 k3 k4 k5 k6
    exact le_of_tendsto_of_tendsto ((Complex.continuous_re.tendsto _).comp k1)
      ((hc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
        (k2.prodMk_nhds (k3.prodMk_nhds (k4.prodMk_nhds k5))))) k6
  have h2 := le_of_tendsto_of_tendsto ((Complex.continuous_re.tendsto _).comp ha')
    ((hc.tendsto _).comp (hδ.prodMk_nhds
      (he'.prodMk_nhds (hb'.prodMk_nhds (ht'.prodMk_nhds hq'))))) h1
  simpa [hΦ] using h2

section Feed

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

set_option maxHeartbeats 8000000 in
/-- **Vacuum subtraction in the continuum, from `SeedData`.** -/
theorem heat_le_vac_sq (hT : WilsonTrajectory B C) (Sd : SeedPublic.SeedData C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T)
    (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
    (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (tm : SeparatedTest (m + 1))
    (htm : ∀ x, tm x = tmFun G (F1 (T := T) w hl) x) (s : ℕ) (hs : 1 ≤ s) :
    (∫ x, phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
        (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg s) x *
      T.correlation none (T.project ∘ tokR L.reconstruction lattice w hl) x).re ≤
    ‖∫ x, tm x * T.correlation none (T.project ∘ labR L.reconstruction w hl) x‖ ^ 2 +
      Real.exp (-(gapTarget Sd.ell * ((s : ℝ) - 1))) *
        ‖∫ x, phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
            (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg 1) x *
          T.correlation none (T.project ∘ tokR L.reconstruction lattice w hl) x‖ := by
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
  obtain ⟨t, hts⟩ : ∃ t : ℕ, t + 1 = 2 * s := ⟨2 * s - 1, by omega⟩
  have hst' : s ≤ t := by omega
  obtain ⟨rs, hs1', hs2'⟩ := exists_doubleLimit L.smeared tok
    (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg s))
  obtain ⟨rt, ht1', ht2'⟩ := exists_doubleLimit L.smeared tok
    (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg t))
  obtain ⟨re, he1', he2'⟩ := exists_doubleLimit L.smeared lR tm
  have hδ : Tendsto (fun k => 1 / 39 * Real.exp (-(gapTarget Sd.ell *
      (((C.period (volumes k) : ℕ+) : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hPt.const_mul_atTop (gapTarget_pos Sd.ell_pos)))).const_mul (1 / 39 : ℝ)
    rw [mul_zero] at h
    exact h
  refine ordered_vac hs1' hs2' he1' he2' h11 h12 ht1' ht2' hΨ1 hΨ2 hδ ?_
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
  filter_upwards [hQ, hadjE, hDE, eventually_ge_atTop (Sd.N0 (volumes k))] with N hN hadjN hDN hN0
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
  obtain ⟨ι, b, lam, j0, X, hK, h1, hlam, hX, hfam, -, hZ0, hZ1, hth⟩ :=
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
  rw [htok] at hthm
  rw [← hΨ] at hthm
  -- the spectral gap of the package, in this eigenbasis
  have hKP := TransferKernel.transferKernel_of_seedData hT Sd (hvolS k).1 (hvolS k).2 hN0
  have hgap := gap_of_package hT hKP b lam (show ∀ i, kernelAt hT N p (b i) = (lam i : ℂ) • b i
    from hK) h1
  have hsK : (normalizedTransfer g (C.period p * C.denominator N).val hβ).IsSymmetric :=
    normalize_isSymmetric (YangMillsMassGap.R5.transferOp_isSymmetric hβ) _
  -- one insertion
  have hLv : (C.period p * C.denominator N).val = 2 * (M1 + 1) + (1 + 1) + (r₀ + 1) := by
    have h : (C.period p * C.denominator N).val = r₀ + ((M1 + ((1 + (M1 + 1)) + 1)) + 2) :=
      congrArg PNat.val hlg
    rw [h]; ring
  have hZt := hasSum_trace_pow b hlam hK (M := (C.period p * C.denominator N).val) (by omega)
  rw [show Zs lam (C.period p * C.denominator N).val = Zs lam (2 * (M1 + 1) + (1 + 1) + (r₀ + 1))
    from congrArg (Zs lam) hLv] at hZt
  have htr := trace_one hreg st hst hr₀ N p hβ hlg lR
    (fun x => psiR G (fJ w hl) 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)) hsR hKR b hZt
  have hD1 : Dn ≤ t * Dn := Nat.le_mul_of_pos_left _ (by omega)
  have hDs : s * Dn ≤ t * Dn := Nat.mul_le_mul_right _ hst'
  have hDs1 : Dn ≤ s * Dn := Nat.le_mul_of_pos_left _ (by omega)
  have hDm : Dn + t * Dn = 2 * (s * Dn) := by
    have : (t + 1) * Dn = 2 * s * Dn := by rw [hts]
    linarith [this, add_mul t 1 Dn, mul_assoc 2 s Dn]
  have hexp : r₀ + 1 + (M1 + 1) + (1 + 1) = (r₀ + 1 - Dn) + (M1 + 1) + (1 + 1 + Dn) := by omega
  rw [hexp] at htr
  have hvac := vac_le_trace1 b hlam hsK hK h1 _ (l := 2 * (M1 + 1) + (1 + 1) + (r₀ + 1))
    (a := M1 + 1) (u1 := 1 + 1 + Dn) (v1 := r₀ + 1 - Dn) (by omega) (by omega) htr
  have hmain := T1_le_vac b hlam h1 (Real.exp_pos _).le hgap
    (Slab.HB104.hat ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ hβ
          (measurable_obsAt g _ (measurable_sobs C hreg N p lR
            (fun x => psiR G (fJ w hl) 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
            (r₀ + (M1 + 1 + (1 + 1))) (m := M1)) (fun _ => hKR _))
    (us := 1 + 1 + s * Dn) (vs := r₀ + 1 - s * Dn) (u1 := 1 + 1 + Dn) (v1 := r₀ + 1 - Dn)
    (ut := 1 + 1 + t * Dn) (vt := r₀ + 1 - t * Dn) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have hrate : Real.exp (-(C.mesh N * gapTarget Sd.ell)) ^ (1 + 1 + s * Dn - (1 + 1 + Dn)) =
      Real.exp (-(gapTarget Sd.ell * ((s : ℝ) - 1))) := by
    have e : 1 + 1 + s * Dn - (1 + 1 + Dn) = (s - 1) * Dn := by
      rw [Nat.sub_mul, one_mul]; omega
    have e' : (((s - 1 : ℕ)) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
    rw [e, HB093.pow_rate_nat, e']
  rw [hrate] at hmain
  generalize hXg : Slab.HB104.hat ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ hβ
          (measurable_obsAt g _ (measurable_sobs C hreg N p lR
            (fun x => psiR G (fJ w hl) 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
            (r₀ + (M1 + 1 + (1 + 1))) (m := M1)) (fun _ => hKR _) = X at *
  have hmesh : 0 < C.mesh N := inv_pos.2 hDn0
  set μ : ℝ := C.mesh N ^ (4 * (m + 1)) with hμdef
  have hμ : 0 ≤ μ := pow_nonneg hmesh.le _
  have hμ2 : C.mesh N ^ (4 * (m + 1 + (m + 1))) = μ ^ 2 := by
    rw [hμdef, ← pow_mul]; congr 1; ring
  set Z : ℝ := Zs lam (2 * (M1 + 1) + (1 + 1) + (r₀ + 1)) with hZdef
  have hZpos : 0 < Z := by linarith
  have hT0 : ∀ u v, 0 ≤ T1 b X lam u v := fun u v => tsum_nonneg (gTerm_nonneg b X hlam u v)
  have hSm : ∀ j : ℕ, j ≤ t → C.smear N p tok (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc
      (Nat.cast_nonneg j)) = ((μ ^ 2 * (T1 b X lam (1 + 1 + j * Dn) (r₀ + 1 - j * Dn) / Z) : ℝ) : ℂ) := by
    intro j hj
    have h := hfam j hj (Nat.cast_nonneg j)
    rw [htok] at h
    rw [h, ← hμ2]
    push_cast
    rfl
  have hSn : ∀ j : ℕ, j ≤ t → ‖C.smear N p tok (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc
      (Nat.cast_nonneg j))‖ = μ ^ 2 * (T1 b X lam (1 + 1 + j * Dn) (r₀ + 1 - j * Dn) / Z) := by
    intro j hj
    rw [hSm j hj, Complex.norm_real, Real.norm_of_nonneg]
    exact mul_nonneg (sq_nonneg _) (div_nonneg (hT0 _ _) hZpos.le)
  have hEe : ‖C.smear N p lR tm‖ = μ * (‖((Z : ℝ) : ℂ) * ∑ xR : Fin (m + 1) → Site (C.period p * C.denominator N), psiR G (fJ w hl) 0
      (fun i => C.place N p (xR i)) * C.finiteMoment N p lR (fun j => xR j + tvecP _ (r₀ + K0))‖ / Z) := by
    have hwrap1 : 2 * ((R + (1 : ℕ)) * ((C.denominator N : ℕ) : ℝ)) <
        (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
      refine lt_of_le_of_lt ?_ hwrap
      have : ((1 : ℕ) : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
      have := mul_le_mul_of_nonneg_right (add_le_add_left this R) hDn0.le
      rw [← hDndef]; linarith
    rw [smear_one lattice hreg w hl tm G htm hε hb N p hβ hwrap1 lR (tvecP _ (r₀ + K0)), norm_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hZpos.le, mul_div_cancel_left₀ _ hZpos.ne',
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hmesh.le]
  have hfin := normalized_vac (μ := μ) (δ := 1 / 39 * Real.exp (-(gapTarget Sd.ell * (P : ℝ))))
    (R := ∑' q, thPart b lam X j0 (1 + 1 + Dn) (r₀ + 1 - Dn) q) hμ hZ0 hZ1 (norm_nonneg _)
    (norm_nonneg _) (hT0 _ _) (tsum_nonneg (thPart_nonneg b hlam X j0 _ _)) hmain
    hvac
  have e1 := hSn 1 (by omega)
  rw [one_mul] at e1
  rw [hSm s hst', Complex.ofReal_re, e1, hSn t le_rfl, hEe]
  refine hfin.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_nonneg _)))
  rw [hμ2] at hthm
  refine hthm.trans (Real.sqrt_le_sqrt ?_)
  calc (Z - 1) * (C.smear N p (Fin.append tok tok) Ψ).re
      ≤ (Z - 1) * ‖C.smear N p (Fin.append tok tok) Ψ‖ :=
        mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hZ0
    _ ≤ _ := mul_le_mul_of_nonneg_right hZ1 (norm_nonneg _)

end Feed

end SPhase
