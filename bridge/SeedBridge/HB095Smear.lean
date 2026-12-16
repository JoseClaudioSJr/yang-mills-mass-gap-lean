import HB095Global

/-! # HB-095r (C): the bridge smear as one c′-integral of block-factorized sums -/

set_option autoImplicit false

noncomputable section

namespace HB095

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C
open MassGapBridge.Public YangMillsMassGap.PublicBridge HB094
open scoped ContDiff

variable {g : GaugeGroup} {m : ℕ}

/-- Time marginal of a one-point test. -/
def mT (f : TestFunction) (y : Spacetime) : ℂ := ∫ t : ℝ, f (y - EuclideanSpace.single timeAxis t)

variable (C : WilsonFamily g) (N p : ℕ) (h : ℝ → ℂ) (G : (Fin (m + 1) → ℝ) → ℂ)
  (f : Fin (m + 1 + (m + 1)) → TestFunction) (s : ℝ)

/-- Left block weight at `c′`. -/
def PhiL (c' : ℝ) (xL : Fin (m + 1) → Site (C.period p * C.denominator N)) : ℂ :=
  h (time (C.place N p (xL 0))) *
    (starRingEnd ℂ) (G fun j => c' - time (C.place N p (xL (Fin.rev j)))) *
      ∏ i, mT (f (Fin.castAdd (m + 1) i)) (C.place N p (xL i))

/-- Right block weight at `c′`. -/
def PhiR (c' : ℝ) (xR : Fin (m + 1) → Site (C.period p * C.denominator N)) : ℂ :=
  G (fun k => time (C.place N p (xR k)) - (c' + s)) *
    ∏ j, mT (f (Fin.natAdd (m + 1) j)) (C.place N p (xR j))

/-- **Block factorization of the bridge test at a lattice configuration.** -/
theorem tsFun_place_eq (x : Fin (m + 1 + (m + 1)) → Site (C.period p * C.denominator N)) :
    tsFun h G (tensorTest f) s (WithLp.toLp 2 fun i => C.place N p (x i)) =
      ∫ c', PhiL C N p h G f c' (fun i => x (Fin.castAdd (m + 1) i)) *
        PhiR C N p G f s c' (fun j => x (Fin.natAdd (m + 1) j)) := by
  unfold tsFun Kfun
  rw [margF_tensorTest, Fin.prod_univ_add, ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun c' => ?_)
  simp only [PhiL, PhiR, timesOf, mT, WithLp.ofLp_toLp]
  ring

theorem continuous_phi (hG : Continuous G)
    (xL xR : Fin (m + 1) → Site (C.period p * C.denominator N)) :
    Continuous fun c' => PhiL C N p h G f c' xL * PhiR C N p G f s c' xR := by
  unfold PhiL PhiR
  refine ((continuous_const.mul (Complex.continuous_conj.comp (hG.comp
    (continuous_pi fun j => continuous_id.sub continuous_const)))).mul continuous_const).mul
    ((hG.comp (continuous_pi fun k => continuous_const.sub
      (continuous_id.add continuous_const))).mul continuous_const)

theorem hasCompactSupport_phi (hGc : HasCompactSupport G)
    (xL xR : Fin (m + 1) → Site (C.period p * C.denominator N)) :
    HasCompactSupport fun c' => PhiL C N p h G f c' xL * PhiR C N p G f s c' xR := by
  obtain ⟨Rb, hRb⟩ := hGc.isCompact.isBounded.exists_norm_le
  refine HasCompactSupport.intro (K := Icc (time (C.place N p (xR 0)) - s - Rb)
    (time (C.place N p (xR 0)) - s + Rb)) isCompact_Icc fun c' hc' => ?_
  by_contra hne
  have hG0 : G (fun k => time (C.place N p (xR k)) - (c' + s)) ≠ 0 := by
    intro h0
    apply hne
    simp only [PhiR, h0, zero_mul, mul_zero]
  have hmem := hRb _ (subset_tsupport G hG0)
  have h0 : |time (C.place N p (xR 0)) - (c' + s)| ≤ Rb := by
    have := (norm_le_pi_norm (fun k => time (C.place N p (xR k)) - (c' + s)) 0).trans hmem
    rwa [Real.norm_eq_abs] at this
  rw [abs_le] at h0
  exact hc' ⟨by linarith [h0.2], by linarith [h0.1]⟩

theorem integrable_phi (hG : Continuous G) (hGc : HasCompactSupport G)
    (xL xR : Fin (m + 1) → Site (C.period p * C.denominator N)) :
    Integrable fun c' => PhiL C N p h G f c' xL * PhiR C N p G f s c' xR :=
  (continuous_phi C N p h G f s hG xL xR).integrable_of_hasCompactSupport
    (hasCompactSupport_phi C N p h G f s hGc xL xR)

/-- The `c′`-integrand: a block-factorized weighted sum of unnormalized moments. -/
def Wc (lab : Fin (m + 1 + (m + 1)) → C.Token) (c' : ℝ) : ℂ :=
  ∑ xL, ∑ xR, PhiL C N p h G f c' xL * PhiR C N p G f s c' xR *
    ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
      C.finiteMoment N p (Fin.append (fun i => lab (Fin.castAdd (m + 1) i))
        (fun j => lab (Fin.natAdd (m + 1) j))) (Fin.append xL xR))

/-- **Global factorization (C).** `Zpub · smear = mesh^{4n} ∫ dc′ W(c′)`. -/
theorem Zpub_mul_smear_eq_integral (lab : Fin (m + 1 + (m + 1)) → C.Token)
    (hG : Continuous G) (hGc : HasCompactSupport G) :
    (Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
        ∑ x : Fin (m + 1 + (m + 1)) → Site (C.period p * C.denominator N),
          tsFun h G (tensorTest f) s (WithLp.toLp 2 fun i => C.place N p (x i)) *
            C.finiteMoment N p lab x =
      ∫ c', Wc C N p h G f s lab c' := by
  rw [Finset.mul_sum]
  have hre : ∀ x : Fin (m + 1 + (m + 1)) → Site (C.period p * C.denominator N),
      (Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
        (tsFun h G (tensorTest f) s (WithLp.toLp 2 fun i => C.place N p (x i)) *
          C.finiteMoment N p lab x) =
      ∫ c', PhiL C N p h G f c' (fun i => x (Fin.castAdd (m + 1) i)) *
          PhiR C N p G f s c' (fun j => x (Fin.natAdd (m + 1) j)) *
        ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
          C.finiteMoment N p lab x) := by
    intro x
    rw [tsFun_place_eq, integral_mul_const]
    ring
  simp_rw [hre]
  rw [← integral_finsetSum _ fun x _ => (integrable_phi C N p h G f s hG hGc _ _).mul_const _]
  refine integral_congr_ae (Eventually.of_forall fun c' => ?_)
  unfold Wc
  dsimp only
  rw [← Fintype.sum_prod_type', ← (Fin.appendEquiv (m + 1) (m + 1)).sum_comp]
  refine Fintype.sum_congr _ _ fun x => ?_
  have hlab : Fin.append (fun i => lab (Fin.castAdd (m + 1) i))
      (fun j => lab (Fin.natAdd (m + 1) j)) = lab := Fin.append_castAdd_natAdd
  rw [hlab]
  simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]
  rfl

/-! ## A + D: one translation `a(c′)` for all configurations, and the gap `T^{⌊sD⌋+1}` -/

section Uniform

variable {B : Maxwell.Reference g}

set_option maxHeartbeats 4000000 in
/-- **Uniform translation and spectral separation.** For every `c′`, the `c′`-integrand `W(c′)`
of the bridge smear is `Σᵢ ⟪bᵢ, T² A_{F_L} T^{⌊s D_N⌋+1} A_{F_R} bᵢ⟫` — with **one** lattice
translation `a(c′) = ⌊(c′−R) D_N⌋ − k` valid for all configurations in the support of the
`c′`-weights (eventually in `N`, for `period p ≥ L0`; `β ≥ 0` is proved). -/
theorem Wc_gap (D : YangMills.Wilson.WilsonData B C) (hreg : WilsonRegularity C)
    (lab : Fin (m + 1 + (m + 1)) → C.Token) (hs : 0 ≤ s) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) :
    ∃ (N0 : ℕ) (L0 : ℝ) (M1 : ℕ → ℕ), ∀ N ≥ N0, ∀ p, L0 ≤ ((C.period p : ℕ) : ℝ) →
      ∃ hβ : 0 ≤ C.beta N p, ∀ (c' : ℝ) {ι : Type} (b : HilbertBasis ι ℂ
          (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
            ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
              (C.period p * C.denominator N).val])),
      ∃ (KL KR : ℝ)
        (FL : MassGapBridge.Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
          (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] (M1 N) → ℂ)
        (hFL : Measurable FL) (hFLK : ∀ y, ‖FL y‖ ≤ KL)
        (FR : MassGapBridge.Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
          (C.period p * C.denominator N).val, (C.period p * C.denominator N).val]
          ((C.period p * C.denominator N).val - 4 -
            (M1 N + (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1))) → ℂ)
        (hFR : Measurable FR) (hFRK : ∀ y, ‖FR y‖ ≤ KR),
        HasSum (fun i => inner ℂ (b i)
            (((YangMillsMassGap.R5.transferOpG (toUGroup g)
              (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
                (C.period p * C.denominator N).val]) hβ) ^ (1 + 1))
              (MassGapBridge.Slab.slabOpC hβ hFL hFLK
                (((YangMillsMassGap.R5.transferOpG (toUGroup g)
                  (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
                    (C.period p * C.denominator N).val]) hβ) ^
                    (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1))
                  (MassGapBridge.Slab.slabOpC hβ hFR hFRK (b i))))))
          (Wc C N p h G f s lab c') := by
  obtain ⟨st, hglob⟩ := exists_gap_global g D hreg
  set k : ℕ := Finset.univ.sup fun i => (st (lab i)).sup fun z => (z timeAxis).natAbs with hk
  have hkz : ∀ i, ∀ z ∈ st (lab i), |(z timeAxis : ℤ)| ≤ (k : ℤ) := by
    intro i z hz
    have h1 : (z timeAxis).natAbs ≤ (st (lab i)).sup fun z => (z timeAxis).natAbs :=
      Finset.le_sup (f := fun z => (z timeAxis).natAbs) hz
    have h2 : ((st (lab i)).sup fun z => (z timeAxis).natAbs) ≤ k :=
      Finset.le_sup (f := fun i => (st (lab i)).sup fun z => (z timeAxis).natAbs)
        (Finset.mem_univ i)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans h2
  obtain ⟨ε, R, hε, hεR, hb⟩ := good_bounds hGc hGg
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (beta_nonneg_eventually hreg)
  refine ⟨max ⌈max ((k + 2) / ε) (2 * k + 6)⌉₊ N1, s + 2 * R + 1,
    fun N => 2 * k + ⌈(R - ε) * ((C.denominator N : ℕ) : ℝ)⌉₊, ?_⟩
  intro N hN p hP
  refine ⟨hN1 N (le_of_max_le_right hN) p, ?_⟩
  intro c' ι b
  set Dn : ℝ := ((C.denominator N : ℕ) : ℝ) with hDn
  have hDN : (N : ℝ) ≤ Dn := by
    rw [hDn]
    exact_mod_cast C.denominatorStrict.id_le N
  have hNge : max ((k + 2) / ε) (2 * k + 6) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_left hN)
  have hD0 : 0 < Dn := by rw [hDn]; exact_mod_cast (C.denominator N).pos
  have hD1 : (k + 2 : ℝ) ≤ ε * Dn := by
    have := (le_max_left _ _).trans (hNge.trans hDN)
    rw [div_le_iff₀ hε] at this
    linarith only [this]
  have hD2 : (2 * k + 6 : ℝ) ≤ Dn := (le_max_right _ _).trans (hNge.trans hDN)
  have hlv : (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) = ((C.period p : ℕ) : ℝ) * Dn := by
    rw [hDn, PNat.mul_coe]; push_cast; ring
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = 2 * k + ⌈(R - ε) * Dn⌉₊ := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d', d' = ⌊s * Dn⌋₊ := ⟨_, rfl⟩
  have hRε : 0 ≤ R - ε := sub_nonneg.mpr hεR
  have hRe : 0 ≤ (R - ε) * Dn := mul_nonneg hRε hD0.le
  have hceil : (⌈(R - ε) * Dn⌉₊ : ℝ) < (R - ε) * Dn + 1 := Nat.ceil_lt_add_one hRe
  have hsD : 0 ≤ s * Dn := mul_nonneg hs hD0.le
  have hfloor : (⌊s * Dn⌋₊ : ℝ) ≤ s * Dn := Nat.floor_le hsD
  have hPD : (s + 2 * R + 1) * Dn ≤ ((C.period p : ℕ) : ℝ) * Dn :=
    mul_le_mul_of_nonneg_right hP hD0.le
  have hRD : 0 ≤ (R + ε) * Dn := mul_nonneg (add_nonneg (hε.le.trans hεR) hε.le) hD0.le
  have hM : (m₁ + (d' + 1)) + 4 ≤ ((C.period p * C.denominator N : ℕ+) : ℕ) := by
    have : ((m₁ + (d' + 1) : ℕ) : ℝ) + 4 ≤ (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
      rw [hlv, hm₁, hd']
      push_cast
      linarith only [hceil, hfloor, hPD, hD2, hRD]
    exact_mod_cast this
  obtain ⟨m₂, hm₂⟩ : ∃ m₂, m₂ = ((C.period p * C.denominator N : ℕ+) : ℕ) - 4 - (m₁ + (d' + 1)) :=
    ⟨_, rfl⟩
  have hlw : C.period p * C.denominator N = lw 1 ((m₁ + (d' + 1)) + (m₂ + 1)) := by
    apply PNat.eq
    have e : ((lw 1 ((m₁ + (d' + 1)) + (m₂ + 1)) : ℕ+) : ℕ) = 1 + ((m₁ + (d' + 1)) + (m₂ + 1) + 2) :=
      rfl
    rw [e]
    omega
  haveI : NeZero ((C.period p * C.denominator N : ℕ+) : ℕ) :=
    ⟨(C.period p * C.denominator N).ne_zero⟩
  have hLc : ∀ xL, PhiL C N p h G f c' xL ≠ 0 → ∀ i, ∀ z ∈ st (lab (Fin.castAdd (m + 1) i)),
      (((z timeAxis : ℤ) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ)) + xL i timeAxis -
          (((⌊(c' - R) * Dn⌋ - k : ℤ)) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ))).val ≤
        m₁ + 1 := by
    intro xL hne i z hz
    have hG0 : G (fun j => c' - time (C.place N p (xL (Fin.rev j)))) ≠ 0 := by
      intro h0
      apply hne
      simp only [PhiL, h0, map_zero, mul_zero, zero_mul]
    have hσ := hb _ (subset_tsupport G hG0) (Fin.rev i)
    simp only [Fin.rev_rev, time_place] at hσ
    rw [← hDn] at hσ
    rw [cast_shift]
    obtain ⟨w0, wlt⟩ := left_win (c := c') (ε := ε) (R := R)
      (T := (xL i timeAxis).valMinAbs) hD0 (hkz _ z hz) (by linarith only [hσ.2]) (by linarith only [hσ.1])
    refine (val_bounds _ w0 0 (m₁ + 1) (by exact_mod_cast w0) ?_ (by omega)).2
    rw [hm₁]
    push_cast at wlt ⊢
    linarith only [wlt, Nat.le_ceil ((R - ε) * Dn)]
  have hRc : ∀ xR, PhiR C N p G f s c' xR ≠ 0 → ∀ j, ∀ z ∈ st (lab (Fin.natAdd (m + 1) j)),
      (m₁ + (d' + 1)) + 1 ≤ (((z timeAxis : ℤ) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ)) +
        xR j timeAxis -
          (((⌊(c' - R) * Dn⌋ - k : ℤ)) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ))).val ∧
      (((z timeAxis : ℤ) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ)) + xR j timeAxis -
          (((⌊(c' - R) * Dn⌋ - k : ℤ)) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ))).val ≤
        (m₁ + (d' + 1)) + (m₂ + 1) + 1 := by
    intro xR hne j z hz
    have hG0 : G (fun k => time (C.place N p (xR k)) - (c' + s)) ≠ 0 := by
      intro h0
      apply hne
      simp only [PhiR, h0, zero_mul]
    have hσ := hb _ (subset_tsupport G hG0) j
    simp only [time_place] at hσ
    rw [← hDn] at hσ
    rw [cast_shift]
    obtain ⟨w1, w2⟩ := right_win (c := c') (ε := ε) (R := R) (s := s)
      (T := (xR j timeAxis).valMinAbs) hD0 (hkz _ z hz) (by linarith only [hσ.1]) (by linarith only [hσ.2])
    have hw0 : (0 : ℝ) ≤ ((z timeAxis + (xR j timeAxis).valMinAbs -
        (⌊(c' - R) * Dn⌋ - k) : ℤ) : ℝ) := le_trans (by linarith only [hRD, hsD]) w1
    have hnat : (m₁ + (d' + 1)) + (m₂ + 1) + 1 + 2 = ((C.period p * C.denominator N : ℕ+) : ℕ) := by
      omega
    have hnatR : (((m₁ + (d' + 1)) + (m₂ + 1) + 1 : ℕ) : ℝ) + 2 =
        (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hnat
    refine val_bounds _ (by exact_mod_cast hw0) ((m₁ + (d' + 1)) + 1)
      ((m₁ + (d' + 1)) + (m₂ + 1) + 1) ?_ ?_ (by omega)
    · refine le_trans ?_ w1
      rw [hm₁, hd']
      push_cast
      linarith only [hceil, hD1, hsD, hfloor]
    · refine w2.trans ?_
      have : (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) - 2 ≥ (s + 2 * R) * Dn + 2 * k + 1 := by
        rw [hlv]; linarith only [hPD, hD2]
      linarith only [this, hnatR]
  obtain ⟨KL, KR, FL, hFL, hFLK, FR, hFR, hFRK, hsum⟩ :=
    hglob (r := 1) (m₁ := m₁) (d' := d') (m₂ := m₂) le_rfl N p (hN1 N (le_of_max_le_right hN) p)
      hlw (fun i => lab (Fin.castAdd (m + 1) i)) (fun j => lab (Fin.natAdd (m + 1) j))
      (PhiL C N p h G f c') (PhiR C N p G f s c')
      (((⌊(c' - R) * Dn⌋ - k : ℤ)) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ)) hLc hRc b
  subst hm₂
  subst hd'
  subst hm₁
  exact ⟨KL, KR, FL, hFL, hFLK, FR, hFR, hFRK, hsum⟩

/-- **HB-095r (A–D), global form.** For the bridge test `t_s` with tensor-product `F = ⊗ fᵢ`:
eventually in `N`, for `period p ≥ L0` (with `β ≥ 0` proved),
`Zpub · smear(t_s) = mesh^{4n} ∫ W(c′) dc′` and, for **every** `c′`, with **one** translation
`a(c′)` and the spectral gap `T^{⌊s D_N⌋+1}` (`⌊s D_N⌋+1 ≥ s D_N`),
`W(c′) = Σᵢ ⟪bᵢ, T² A_{F_L(c′)} T^{⌊s D_N⌋+1} A_{F_R(c′)} bᵢ⟫`. -/
theorem smear_gap_global (D : YangMills.Wilson.WilsonData B C) (hreg : WilsonRegularity C)
    (lab : Fin (m + 1 + (m + 1)) → C.Token)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (tensorTest f)) (hFc : HasCompactSupport (tensorTest f))
    (hs : 0 ≤ s) :
    ∃ (N0 : ℕ) (L0 : ℝ) (M1 : ℕ → ℕ), ∀ N ≥ N0, ∀ p, L0 ≤ ((C.period p : ℕ) : ℝ) →
      ∃ hβ : 0 ≤ C.beta N p,
      (Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
          C.smear N p lab (tsTest h G (tensorTest f) s hh hhc hG hGc hGg hF hFc hs) =
        (C.mesh N : ℂ) ^ (4 * (m + 1 + (m + 1))) * ∫ c', Wc C N p h G f s lab c' ∧
      ∀ (c' : ℝ) {ι : Type} (b : HilbertBasis ι ℂ
          (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
            ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
              (C.period p * C.denominator N).val])),
      ∃ (KL KR : ℝ)
        (FL : MassGapBridge.Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
          (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] (M1 N) → ℂ)
        (hFL : Measurable FL) (hFLK : ∀ y, ‖FL y‖ ≤ KL)
        (FR : MassGapBridge.Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
          (C.period p * C.denominator N).val, (C.period p * C.denominator N).val]
          ((C.period p * C.denominator N).val - 4 -
            (M1 N + (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1))) → ℂ)
        (hFR : Measurable FR) (hFRK : ∀ y, ‖FR y‖ ≤ KR),
        HasSum (fun i => inner ℂ (b i)
            (((YangMillsMassGap.R5.transferOpG (toUGroup g)
              (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
                (C.period p * C.denominator N).val]) hβ) ^ (1 + 1))
              (MassGapBridge.Slab.slabOpC hβ hFL hFLK
                (((YangMillsMassGap.R5.transferOpG (toUGroup g)
                  (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
                    (C.period p * C.denominator N).val]) hβ) ^
                    (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1))
                  (MassGapBridge.Slab.slabOpC hβ hFR hFRK (b i))))))
          (Wc C N p h G f s lab c') := by
  obtain ⟨N0, L0, M1, hW⟩ := Wc_gap (C := C) (h := h) (G := G) (f := f) (s := s) (D := D) (hreg := hreg)
    (lab := lab) (hs := hs) (hGc := hGc) (hGg := hGg)
  refine ⟨N0, L0, M1, fun N hN p hP => ?_⟩
  obtain ⟨hβ, hgap⟩ := hW N hN p hP
  refine ⟨hβ, ?_, hgap⟩
  rw [Zpub_mul_smear, ← Zpub_mul_smear_eq_integral (C := C) (N := N) (p := p) (h := h) (G := G) (f := f) (s := s)
    (lab := lab) (hG := hG.continuous) (hGc := hGc)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change tsFun h G (tensorTest f) s _ * _ = _
  ring

/-- `⌊s D⌋₊ + 1 ≥ s D`: the inserted transfer power is at least the physical separation. -/
theorem gap_ge (s Dn : ℝ) : s * Dn ≤ ((⌊s * Dn⌋₊ + 1 : ℕ) : ℝ) := by
  push_cast
  exact (Nat.lt_floor_add_one _).le

end Uniform

end HB095
