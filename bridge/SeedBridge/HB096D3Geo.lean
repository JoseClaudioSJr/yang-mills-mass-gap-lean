import HB096D3

/-! # HB-096r-D3 (geometry): shifted window, balanced split, both positive forms on the cubic torus -/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

noncomputable section

namespace HB096

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C
open MassGapBridge.Public YangMillsMassGap.PublicBridge HB094 HB095
open scoped ContDiff

variable {g : GaugeGroup} {m : ℕ} {C : WilsonFamily g} {h : ℝ → ℂ} {G : (Fin (m + 1) → ℝ) → ℂ}
  {f : Fin (m + 1 + (m + 1)) → YangMills.TestFunction} {s : ℝ} {B : Maxwell.Reference g}

set_option maxHeartbeats 4000000 in
/-- **Uniform translation and spectral separation.** For every `c′`, the `c′`-integrand `W(c′)`
of the bridge smear is `Σᵢ ⟪bᵢ, T² A_{F_L} T^{⌊s D_N⌋+1} A_{F_R} bᵢ⟫` — with **one** lattice
translation `a(c′) = ⌊(c′−R) D_N⌋ − k` valid for all configurations in the support of the
`c′`-weights (eventually in `N`, for `period p ≥ L0`; `β ≥ 0` is proved). -/
theorem Wc_gap_shift (D : YangMills.Wilson.WilsonData B C) (hreg : WilsonRegularity C)
    (lab : Fin (m + 1 + (m + 1)) → C.Token) (hs : 0 ≤ s) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) :
    ∃ (N0 : ℕ) (L0 A : ℝ) (M1 M2 : ℕ → ℕ),
      (∀ N ≥ N0, (M1 N : ℝ) ≤ A * ((C.denominator N : ℕ) : ℝ) ∧
        (M2 N : ℝ) ≤ A * ((C.denominator N : ℕ) : ℝ)) ∧
      ∀ N ≥ N0, ∀ p, L0 ≤ ((C.period p : ℕ) : ℝ) →
      ∃ (hβ : 0 ≤ C.beta N p), ∀ (r e : ℕ), 1 ≤ r →
      r + 1 + (M1 N + 1) + (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) + (M2 N + 1) + (e + 1) =
        ((C.period p * C.denominator N : ℕ+) : ℕ) → ∀ (c' : ℝ) {ι : Type} (b : HilbertBasis ι ℂ
          (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
            ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
              (C.period p * C.denominator N).val])),
      ∃ (KL KR : ℝ)
        (FL : MassGapBridge.Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
          (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] (M1 N) → ℂ)
        (hFL : Measurable FL) (hFLK : ∀ y, ‖FL y‖ ≤ KL)
        (FR : MassGapBridge.Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
          (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] (M2 N) → ℂ)
        (hFR : Measurable FR) (hFRK : ∀ y, ‖FR y‖ ≤ KR),
        HasSum (fun i => inner ℂ (b i)
            (((YangMillsMassGap.R5.transferOpG (toUGroup g)
              (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
                (C.period p * C.denominator N).val]) hβ) ^ (r + 1))
              (MassGapBridge.Slab.slabOpC hβ hFL hFLK
                (((YangMillsMassGap.R5.transferOpG (toUGroup g)
                  (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
                    (C.period p * C.denominator N).val]) hβ) ^
                    (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1))
                  (MassGapBridge.Slab.slabOpC hβ hFR hFRK
                    (((YangMillsMassGap.R5.transferOpG (toUGroup g)
                      (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
                        (C.period p * C.denominator N).val]) hβ) ^ (e + 1)) (b i)))))))
          (Wc C N p h G f s lab c') := by
  obtain ⟨st, hglob⟩ := exists_gap_global_tail g D hreg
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
  refine ⟨max ⌈max ((k + 2) / ε) (2 * k + 10)⌉₊ N1, s + 2 * R + 1, 2 * R + 1,
    fun N => 2 * k + ⌈(R - ε) * ((C.denominator N : ℕ) : ℝ)⌉₊,
    fun N => ⌈(R + ε) * ((C.denominator N : ℕ) : ℝ)⌉₊, ?_, ?_⟩
  · intro N hN
    have hDN : (N : ℝ) ≤ ((C.denominator N : ℕ) : ℝ) := by
      exact_mod_cast C.denominatorStrict.id_le N
    have hNge : (2 * k + 10 : ℝ) ≤ N := (le_max_right _ _).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_left hN))
    have hD0 : (0 : ℝ) ≤ ((C.denominator N : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 := Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.mpr hεR) hD0)
    have h2 := Nat.ceil_lt_add_one (mul_nonneg (add_nonneg (hε.le.trans hεR) hε.le) hD0)
    have h3 : ε * ((C.denominator N : ℕ) : ℝ) ≤ R * ((C.denominator N : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hεR hD0
    have h4 : 0 ≤ ε * ((C.denominator N : ℕ) : ℝ) := mul_nonneg hε.le hD0
    constructor
    · push_cast
      linarith only [h1, h3, h4, hDN, hNge]
    · linarith only [h2, h3, hDN, hNge]
  intro N hN p hP
  set Dn : ℝ := ((C.denominator N : ℕ) : ℝ) with hDn
  have hDN : (N : ℝ) ≤ Dn := by
    rw [hDn]
    exact_mod_cast C.denominatorStrict.id_le N
  have hNge : max ((k + 2) / ε) (2 * k + 10) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_left hN)
  have hD0 : 0 < Dn := by rw [hDn]; exact_mod_cast (C.denominator N).pos
  have hD1 : (k + 2 : ℝ) ≤ ε * Dn := by
    have := (le_max_left _ _).trans (hNge.trans hDN)
    rw [div_le_iff₀ hε] at this
    linarith only [this]
  have hD2 : (2 * k + 10 : ℝ) ≤ Dn := (le_max_right _ _).trans (hNge.trans hDN)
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
  obtain ⟨m₂s, hm₂s⟩ : ∃ m₂s, m₂s = ⌈(R + ε) * Dn⌉₊ := ⟨_, rfl⟩
  have hceil2 : (⌈(R + ε) * Dn⌉₊ : ℝ) < (R + ε) * Dn + 1 := Nat.ceil_lt_add_one hRD
  refine ⟨hN1 N (le_of_max_le_right hN) p, ?_⟩
  intro r e hr heq c' ι b
  have heq' : r + 1 + (m₁ + 1) + (d' + 1) + (m₂s + 1) + (e + 1) =
      ((C.period p * C.denominator N : ℕ+) : ℕ) := by
    rw [hm₁, hd', hm₂s]; exact heq
  have hlw : C.period p * C.denominator N = lw r ((m₁ + (d' + 1)) + ((m₂s + (e + 1)) + 1)) := by
    apply PNat.eq
    have e' : ((lw r ((m₁ + (d' + 1)) + ((m₂s + (e + 1)) + 1)) : ℕ+) : ℕ) =
        r + ((m₁ + (d' + 1)) + ((m₂s + (e + 1)) + 1) + 2) := rfl
    rw [e']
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
        (m₁ + (d' + 1)) + 1 + m₂s + 1 := by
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
    refine val_bounds _ (by exact_mod_cast hw0) ((m₁ + (d' + 1)) + 1)
      ((m₁ + (d' + 1)) + 1 + m₂s + 1) ?_ ?_ (by omega)
    · refine le_trans ?_ w1
      rw [hm₁, hd']
      push_cast
      linarith only [hceil, hD1, hsD, hfloor]
    · refine w2.trans ?_
      rw [hm₁, hd', hm₂s]
      push_cast
      linarith only [Nat.le_ceil ((R - ε) * Dn), Nat.le_ceil ((R + ε) * Dn),
        Nat.lt_floor_add_one (s * Dn)]
  obtain ⟨KL, KR, FL, hFL, hFLK, FR, hFR, hFRK, hsum⟩ :=
    hglob (r := r) (m₁ := m₁) (d' := d') (m₂s := m₂s) (e := e) hr N p (hN1 N (le_of_max_le_right hN) p)
      hlw (fun i => lab (Fin.castAdd (m + 1) i)) (fun j => lab (Fin.natAdd (m + 1) j))
      (PhiL C N p h G f c') (PhiR C N p G f s c')
      (((⌊(c' - R) * Dn⌋ - k : ℤ)) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ)) hLc hRc b
  subst hm₂s
  subst hd'
  subst hm₁
  exact ⟨KL, KR, FL, hFL, hFLK, FR, hFR, hFRK, hsum⟩



theorem transfer_pow_pos {β : ℝ} (hβ : 0 ≤ β) {l : ℕ} [NeZero l] {t : ℕ} (ht : t ≤ 1) :
    ((YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![l, l, l]) hβ) ^ t).IsPositive := by
  interval_cases t
  · simpa using ContinuousLinearMap.isPositive_one
  · simpa using YangMillsMassGap.R5.transferOp_isPositive (G := toUGroup g) (S := ![l, l, l]) hβ

set_option maxHeartbeats 4000000 in
/-- **HB-096r-D3.** Eventually in `N`, for `period p ≥ L0`, there are a window shift `r ≥ 1`, a
tail `e` and a parity `t = l mod 2` such that **both** positive forms live on the cubic torus of
side `l`: `2(r+1) + 2(M1+1) + t = l` and `2(e+1) + 2(M2+1) + (2(d−t) + t) = l`. For every `c′` and
basis: `|W(c′)|² ≤ Q_L Q_R` (Cauchy–Schwarz in the positive form `⟪x, T^t y⟫`), with
`Q_L = Σᵢ ⟪bᵢ, T^{r+1} A_{F_L} T^t A_{ΘF_L} T^{r+1} bᵢ⟫`,
`Q_R = Σᵢ ⟪bᵢ, T^{e+1} A_{ΘF_R} T^{2(d−t)+t} A_{F_R} T^{e+1} bᵢ⟫`. -/
theorem Wc_D3 (D : YangMills.Wilson.WilsonData B C) (hreg : WilsonRegularity C)
    (lab : Fin (m + 1 + (m + 1)) → C.Token) (hs : 0 ≤ s) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) :
    ∃ (N0 : ℕ) (L0 : ℝ) (M1 M2 : ℕ → ℕ), ∀ N ≥ N0, ∀ p, L0 ≤ ((C.period p : ℕ) : ℝ) →
      ∃ (hβ : 0 ≤ C.beta N p) (r e t : ℕ), 1 ≤ r ∧ t ≤ 1 ∧
      r + 1 + (M1 N + 1) + (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) + (M2 N + 1) + (e + 1) = ((C.period p * C.denominator N : ℕ+) : ℕ) ∧
      (r + 1) + (M1 N + 1) + t + (M1 N + 1) + (r + 1) = ((C.period p * C.denominator N : ℕ+) : ℕ) ∧
      (e + 1) + (M2 N + 1) + (((⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) - t) + t + ((⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) - t)) + (M2 N + 1) + (e + 1) = ((C.period p * C.denominator N : ℕ+) : ℕ) ∧
      ∀ (c' : ℝ) {ι : Type} (b : HilbertBasis ι ℂ
          (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
            ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val])),
      ∃ (KL KR : ℝ)
        (FL : MassGapBridge.Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val] (M1 N) → ℂ)
        (hFL : Measurable FL) (hFLK : ∀ y, ‖FL y‖ ≤ KL)
        (FR : MassGapBridge.Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val] (M2 N) → ℂ)
        (hFR : Measurable FR) (hFRK : ∀ y, ‖FR y‖ ≤ KR),
        ‖Wc C N p h G f s lab c'‖ ^ 2 ≤ (∑' i, RCLike.re (inner ℂ (((TT C N p hβ ^ 0) * MassGapBridge.Slab.slabOpC hβ (MassGapBridge.Slab.measurable_reflC hFL) (MassGapBridge.Slab.norm_reflect_le hFLK) * TT C N p hβ ^ r) (TT C N p hβ (b i)))
            ((TT C N p hβ ^ t) (((TT C N p hβ ^ 0) * MassGapBridge.Slab.slabOpC hβ (MassGapBridge.Slab.measurable_reflC hFL) (MassGapBridge.Slab.norm_reflect_le hFLK) * TT C N p hβ ^ r) (TT C N p hβ (b i)))))) * (∑' i, RCLike.re (inner ℂ (((TT C N p hβ ^ ((⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) - t)) * MassGapBridge.Slab.slabOpC hβ hFR hFRK * TT C N p hβ ^ e) (TT C N p hβ (b i)))
            ((TT C N p hβ ^ t) (((TT C N p hβ ^ ((⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) - t)) * MassGapBridge.Slab.slabOpC hβ hFR hFRK * TT C N p hβ ^ e) (TT C N p hβ (b i)))))) ∧
        HasSum (fun i => inner ℂ (b i) ((TT C N p hβ ^ (r + 1)) (MassGapBridge.Slab.slabOpC hβ hFL hFLK ((TT C N p hβ ^ (0 + t + 0))
            (MassGapBridge.Slab.slabOpC hβ (MassGapBridge.Slab.measurable_reflC hFL) (MassGapBridge.Slab.norm_reflect_le hFLK) ((TT C N p hβ ^ (r + 1)) (b i)))))))
          ((∑' i, RCLike.re (inner ℂ (((TT C N p hβ ^ 0) * MassGapBridge.Slab.slabOpC hβ (MassGapBridge.Slab.measurable_reflC hFL) (MassGapBridge.Slab.norm_reflect_le hFLK) * TT C N p hβ ^ r) (TT C N p hβ (b i)))
            ((TT C N p hβ ^ t) (((TT C N p hβ ^ 0) * MassGapBridge.Slab.slabOpC hβ (MassGapBridge.Slab.measurable_reflC hFL) (MassGapBridge.Slab.norm_reflect_le hFLK) * TT C N p hβ ^ r) (TT C N p hβ (b i)))))) : ℝ) ∧
        HasSum (fun i => inner ℂ (b i) ((TT C N p hβ ^ (e + 1)) (MassGapBridge.Slab.slabOpC hβ (MassGapBridge.Slab.measurable_reflC hFR) (MassGapBridge.Slab.norm_reflect_le hFRK) ((TT C N p hβ ^ (((⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) - t) + t + ((⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) - t)))
            (MassGapBridge.Slab.slabOpC hβ hFR hFRK ((TT C N p hβ ^ (e + 1)) (b i)))))))
          ((∑' i, RCLike.re (inner ℂ (((TT C N p hβ ^ ((⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) - t)) * MassGapBridge.Slab.slabOpC hβ hFR hFRK * TT C N p hβ ^ e) (TT C N p hβ (b i)))
            ((TT C N p hβ ^ t) (((TT C N p hβ ^ ((⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) - t)) * MassGapBridge.Slab.slabOpC hβ hFR hFRK * TT C N p hβ ^ e) (TT C N p hβ (b i)))))) : ℝ) := by
  obtain ⟨N0, L0, A, M1, M2, hbd, hW⟩ := Wc_gap_shift (C := C) (h := h) (G := G) (f := f) (s := s)
    (D := D) (hreg := hreg) (lab := lab) (hs := hs) (hGc := hGc) (hGg := hGg)
  refine ⟨max N0 10, max L0 (2 * s + 2 * A + 1), M1, M2, fun N hN p hP => ?_⟩
  have hN0 : N ≥ N0 := le_of_max_le_left hN
  obtain ⟨hb1, hb2⟩ := hbd N hN0
  obtain ⟨hβ, hgap⟩ := hW N hN0 p (le_trans (le_max_left _ _) hP)
  have hDN : (N : ℝ) ≤ ((C.denominator N : ℕ) : ℝ) := by exact_mod_cast C.denominatorStrict.id_le N
  have hD10 : (10 : ℝ) ≤ ((C.denominator N : ℕ) : ℝ) :=
    le_trans (by exact_mod_cast le_of_max_le_right hN) hDN
  have hP' : (2 * s + 2 * A + 1) ≤ ((C.period p : ℕ) : ℝ) := le_trans (le_max_right _ _) hP
  have hlv : (((((C.period p * C.denominator N : ℕ+) : ℕ)) : ℕ) : ℝ) = ((C.period p : ℕ) : ℝ) * ((C.denominator N : ℕ) : ℝ) := by
    rw [PNat.mul_coe]; push_cast; ring
  have hsD : 0 ≤ s * ((C.denominator N : ℕ) : ℝ) := mul_nonneg hs (by positivity)
  have hfl : ((⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) ≤ s * ((C.denominator N : ℕ) : ℝ) :=
    Nat.floor_le hsD
  have hPD : (2 * s + 2 * A + 1) * ((C.denominator N : ℕ) : ℝ) ≤
      ((C.period p : ℕ) : ℝ) * ((C.denominator N : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hP' (by positivity)
  have hA0 : 0 ≤ A * ((C.denominator N : ℕ) : ℝ) := le_trans (Nat.cast_nonneg _) hb1
  have big1 : 2 * M1 N + 7 ≤ ((C.period p * C.denominator N : ℕ+) : ℕ) := by
    have : ((2 * M1 N + 7 : ℕ) : ℝ) ≤ (((((C.period p * C.denominator N : ℕ+) : ℕ)) : ℕ) : ℝ) := by
      rw [hlv]; push_cast; nlinarith [hb1, hPD, hsD, hD10, hA0]
    exact_mod_cast this
  have big2 : 2 * (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) + 2 * M2 N + 4 ≤ ((C.period p * C.denominator N : ℕ+) : ℕ) := by
    have : ((2 * (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) + 2 * M2 N + 4 : ℕ) : ℝ) ≤ (((((C.period p * C.denominator N : ℕ+) : ℕ)) : ℕ) : ℝ) := by
      rw [hlv]; push_cast; nlinarith [hb2, hPD, hfl, hD10, hA0]
    exact_mod_cast this
  obtain ⟨t, ht⟩ : ∃ t, t = ((C.period p * C.denominator N : ℕ+) : ℕ) % 2 := ⟨_, rfl⟩
  have ht1 : t ≤ 1 := by omega
  obtain ⟨r, hr⟩ : ∃ r, r = (((C.period p * C.denominator N : ℕ+) : ℕ) - t - 2 * M1 N - 4) / 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = ((C.period p * C.denominator N : ℕ+) : ℕ) - r - M1 N - (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) - M2 N - 4 := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by omega
  have heq : r + 1 + (M1 N + 1) + (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) + (M2 N + 1) + (e + 1) = ((C.period p * C.denominator N : ℕ+) : ℕ) := by omega
  refine ⟨hβ, r, e, t, hr1, ht1, heq, by omega, by omega, fun c' ι b => ?_⟩
  obtain ⟨KL, KR, FL, hFL, hFLK, FR, hFR, hFRK, hsum⟩ := hgap r e hr1 heq c' b
  refine ⟨KL, KR, FL, hFL, hFLK, FR, hFR, hFRK, ?_⟩
  have hS := MassGapBridge.Slab.summable_norm_sq_transfer (G := toUGroup g)
    (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val]) hβ b
  have hA := MassGapBridge.Slab.slabOpC_eq_adjoint_reflC hβ hFL hFLK
  have hRa : ContinuousLinearMap.adjoint (MassGapBridge.Slab.slabOpC hβ hFR hFRK) = MassGapBridge.Slab.slabOpC hβ (MassGapBridge.Slab.measurable_reflC hFR) (MassGapBridge.Slab.norm_reflect_le hFRK) := by
    rw [MassGapBridge.Slab.slabOpC_eq_adjoint_reflC hβ hFR hFRK, ContinuousLinearMap.adjoint_adjoint]
  obtain ⟨h1, h2, h3⟩ := trace_cs_pos b _ _ _ _
    (YangMillsMassGap.R5.transferOp_isPositive (G := toUGroup g) (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val]) hβ)
    hA (n₁ := 0) (t := t) (n₂ := (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) - t) (by omega) (transfer_pow_pos hβ ht1) hS hsum
  rw [hRa] at h3
  exact ⟨h1, h2, h3⟩

end HB096
