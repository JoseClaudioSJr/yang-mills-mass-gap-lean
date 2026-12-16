import HB096TailPub

/-! # HB-096r: uniform translation with a narrow right window, tail `T^{e+1}`, reflection and
the positive forms `Q_L`, `Q_R` -/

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
theorem Wc_gap_tail (D : YangMills.Wilson.WilsonData B C) (hreg : WilsonRegularity C)
    (lab : Fin (m + 1 + (m + 1)) → C.Token) (hs : 0 ≤ s) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) :
    ∃ (N0 : ℕ) (L0 : ℝ) (M1 M2 : ℕ → ℕ), ∀ N ≥ N0, ∀ p, L0 ≤ ((C.period p : ℕ) : ℝ) →
      ∃ (hβ : 0 ≤ C.beta N p) (e : ℕ),
      M1 N + (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) + (M2 N + (e + 1)) + 4 =
        ((C.period p * C.denominator N : ℕ+) : ℕ) ∧ ∀ (c' : ℝ) {ι : Type} (b : HilbertBasis ι ℂ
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
                (C.period p * C.denominator N).val]) hβ) ^ (1 + 1))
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
  refine ⟨max ⌈max ((k + 2) / ε) (2 * k + 10)⌉₊ N1, s + 2 * R + 1,
    fun N => 2 * k + ⌈(R - ε) * ((C.denominator N : ℕ) : ℝ)⌉₊,
    fun N => ⌈(R + ε) * ((C.denominator N : ℕ) : ℝ)⌉₊, ?_⟩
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
  have hM : (m₁ + (d' + 1)) + m₂s + 6 ≤ ((C.period p * C.denominator N : ℕ+) : ℕ) := by
    have : ((m₁ + (d' + 1) + m₂s : ℕ) : ℝ) + 6 ≤
        (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
      rw [hlv, hm₁, hd', hm₂s]
      push_cast
      linarith only [hceil, hceil2, hfloor, hPD, hD2]
    exact_mod_cast this
  obtain ⟨e, he⟩ : ∃ e, e = ((C.period p * C.denominator N : ℕ+) : ℕ) - 4 - (m₁ + (d' + 1)) - m₂s - 1 :=
    ⟨_, rfl⟩
  have hlw : C.period p * C.denominator N = lw 1 ((m₁ + (d' + 1)) + ((m₂s + (e + 1)) + 1)) := by
    apply PNat.eq
    have e' : ((lw 1 ((m₁ + (d' + 1)) + ((m₂s + (e + 1)) + 1)) : ℕ+) : ℕ) =
        1 + ((m₁ + (d' + 1)) + ((m₂s + (e + 1)) + 1) + 2) := rfl
    rw [e']
    omega
  refine ⟨hN1 N (le_of_max_le_right hN) p, e, ?_, ?_⟩
  · show 2 * k + ⌈(R - ε) * Dn⌉₊ + (⌊s * Dn⌋₊ + 1) + (⌈(R + ε) * Dn⌉₊ + (e + 1)) + 4 = _
    rw [← hm₁, ← hd', ← hm₂s]
    omega
  intro c' ι b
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
    hglob (r := 1) (m₁ := m₁) (d' := d') (m₂s := m₂s) (e := e) le_rfl N p (hN1 N (le_of_max_le_right hN) p)
      hlw (fun i => lab (Fin.castAdd (m + 1) i)) (fun j => lab (Fin.natAdd (m + 1) j))
      (PhiL C N p h G f c') (PhiR C N p G f s c')
      (((⌊(c' - R) * Dn⌋ - k : ℤ)) : ZMod ((C.period p * C.denominator N : ℕ+) : ℕ)) hLc hRc b
  subst hm₂s
  subst hd'
  subst hm₁
  exact ⟨KL, KR, FL, hFL, hFLK, FR, hFR, hFRK, hsum⟩


/-! ## Positive forms as traces -/

section Forms

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem pow_apply_add (T : H →L[ℂ] H) (a c : ℕ) (v : H) :
    (T ^ a) ((T ^ c) v) = (T ^ (a + c)) v := by
  rw [pow_add, ContinuousLinearMap.mul_apply]

/-- `‖T^a A' T^c (T v)‖² = ⟪v, T^{c+1} A'† T^{a+a} A' T^{c+1} v⟫`. -/
theorem norm_sq_form (T A' : H →L[ℂ] H) (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (a c : ℕ) (v : H) :
    ((‖((T ^ a) * A' * T ^ c) (T v)‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ v ((T ^ (c + 1)) (ContinuousLinearMap.adjoint A' ((T ^ (a + a))
        (A' ((T ^ (c + 1)) v))))) := by
  have hv : (T ^ c) (T v) = (T ^ (c + 1)) v := by
    rw [pow_succ, ContinuousLinearMap.mul_apply]
  simp only [ContinuousLinearMap.mul_apply]
  rw [hv]
  have e1 : ((‖(T ^ a) (A' ((T ^ (c + 1)) v))‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ ((T ^ a) (A' ((T ^ (c + 1)) v))) ((T ^ a) (A' ((T ^ (c + 1)) v))) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [e1, HB096.pow_symm T hT, pow_apply_add, ← ContinuousLinearMap.adjoint_inner_right,
    HB096.pow_symm T hT]

end Forms

/-- The transfer operator of the public lattice `(C.period p · D_N)`. -/
abbrev TT (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p) :=
  YangMillsMassGap.R5.transferOpG (toUGroup g)
    (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
      (C.period p * C.denominator N).val]) hβ

set_option maxHeartbeats 4000000 in
/-- **HB-096r (A + B + C).** Eventually in `N`, for `period p ≥ L0`: one translation `a(c′)`,
left block on `M1 N` slices, gap `d = ⌊s D_N⌋₊ + 1`, right block on `M2 N` slices and tail
`T^{e+1}`. For every `c′`, every basis `b` and every `j ≤ d`, with the **independent** reflected
left observable `F'_L = conj ∘ F_L ∘ Θ` (no relation with `F_R` is used):
`W(c′) = Σᵢ ⟪T^j A_{F'_L} T² bᵢ, T^{d-j} A_{F_R} T^{e+1} bᵢ⟫`, `|W(c′)|² ≤ Q_L Q_R`, with
`Q_L = Σᵢ ⟪bᵢ, T² A_{F_L} T^{2j} A_{F'_L} T² bᵢ⟫ ≥ 0` and
`Q_R = Σᵢ ⟪bᵢ, T^{e+1} A_{ΘF_R} T^{2(d-j)} A_{F_R} T^{e+1} bᵢ⟫ ≥ 0`. -/
theorem Wc_reflect_cs (D : YangMills.Wilson.WilsonData B C) (hreg : WilsonRegularity C)
    (lab : Fin (m + 1 + (m + 1)) → C.Token) (hs : 0 ≤ s) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) :
    ∃ (N0 : ℕ) (L0 : ℝ) (M1 M2 : ℕ → ℕ), ∀ N ≥ N0, ∀ p, L0 ≤ ((C.period p : ℕ) : ℝ) →
      ∃ (hβ : 0 ≤ C.beta N p) (e : ℕ),
      M1 N + (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1) + (M2 N + (e + 1)) + 4 =
        ((C.period p * C.denominator N : ℕ+) : ℕ) ∧
      ∀ (c' : ℝ) {ι : Type} (b : HilbertBasis ι ℂ
          (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
            ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
              (C.period p * C.denominator N).val])) (j : ℕ)
        (_ : j ≤ ⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1),
      ∃ (KL KR : ℝ)
        (FL : MassGapBridge.Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
          (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] (M1 N) → ℂ)
        (hFL : Measurable FL) (hFLK : ∀ y, ‖FL y‖ ≤ KL)
        (FR : MassGapBridge.Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
          (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] (M2 N) → ℂ)
        (hFR : Measurable FR) (hFRK : ∀ y, ‖FR y‖ ≤ KR),
        HasSum (fun i => inner ℂ
            (((TT C N p hβ ^ j) * MassGapBridge.Slab.slabOpC hβ
                (MassGapBridge.Slab.measurable_reflC hFL)
                (MassGapBridge.Slab.norm_reflect_le hFLK) * TT C N p hβ) (TT C N p hβ (b i)))
            (((TT C N p hβ ^ (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1 - j)) *
                MassGapBridge.Slab.slabOpC hβ hFR hFRK * TT C N p hβ ^ e) (TT C N p hβ (b i))))
          (Wc C N p h G f s lab c') ∧
        Summable (fun i => ‖((TT C N p hβ ^ j) * MassGapBridge.Slab.slabOpC hβ
                (MassGapBridge.Slab.measurable_reflC hFL)
                (MassGapBridge.Slab.norm_reflect_le hFLK) * TT C N p hβ) (TT C N p hβ (b i))‖ ^ 2) ∧
        Summable (fun i => ‖((TT C N p hβ ^ (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1 - j)) *
                MassGapBridge.Slab.slabOpC hβ hFR hFRK * TT C N p hβ ^ e) (TT C N p hβ (b i))‖ ^ 2) ∧
        ‖Wc C N p h G f s lab c'‖ ^ 2 ≤
          (∑' i, ‖((TT C N p hβ ^ j) * MassGapBridge.Slab.slabOpC hβ
                (MassGapBridge.Slab.measurable_reflC hFL)
                (MassGapBridge.Slab.norm_reflect_le hFLK) * TT C N p hβ) (TT C N p hβ (b i))‖ ^ 2) *
          (∑' i, ‖((TT C N p hβ ^ (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1 - j)) *
                MassGapBridge.Slab.slabOpC hβ hFR hFRK * TT C N p hβ ^ e) (TT C N p hβ (b i))‖ ^ 2) ∧
        HasSum (fun i => inner ℂ (b i) ((TT C N p hβ ^ (1 + 1))
            (MassGapBridge.Slab.slabOpC hβ hFL hFLK ((TT C N p hβ ^ (j + j))
              (MassGapBridge.Slab.slabOpC hβ (MassGapBridge.Slab.measurable_reflC hFL)
                (MassGapBridge.Slab.norm_reflect_le hFLK) ((TT C N p hβ ^ (1 + 1)) (b i)))))))
          (((∑' i, ‖((TT C N p hβ ^ j) * MassGapBridge.Slab.slabOpC hβ
                (MassGapBridge.Slab.measurable_reflC hFL)
                (MassGapBridge.Slab.norm_reflect_le hFLK) * TT C N p hβ) (TT C N p hβ (b i))‖ ^ 2 :
                  ℝ) : ℂ)) ∧
        HasSum (fun i => inner ℂ (b i) ((TT C N p hβ ^ (e + 1))
            (MassGapBridge.Slab.slabOpC hβ (MassGapBridge.Slab.measurable_reflC hFR)
                (MassGapBridge.Slab.norm_reflect_le hFRK)
              ((TT C N p hβ ^ ((⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1 - j) +
                  (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1 - j)))
                (MassGapBridge.Slab.slabOpC hβ hFR hFRK ((TT C N p hβ ^ (e + 1)) (b i)))))))
          (((∑' i, ‖((TT C N p hβ ^ (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1 - j)) *
                MassGapBridge.Slab.slabOpC hβ hFR hFRK * TT C N p hβ ^ e) (TT C N p hβ (b i))‖ ^ 2 :
                  ℝ) : ℂ)) := by
  obtain ⟨N0, L0, M1, M2, hW⟩ := Wc_gap_tail (C := C) (h := h) (G := G) (f := f) (s := s)
    (D := D) (hreg := hreg) (lab := lab) (hs := hs) (hGc := hGc) (hGg := hGg)
  refine ⟨N0, L0, M1, M2, fun N hN p hP => ?_⟩
  obtain ⟨hβ, e, heq, hgap⟩ := hW N hN p hP
  refine ⟨hβ, e, heq, fun c' ι b j hj => ?_⟩
  obtain ⟨KL, KR, FL, hFL, hFLK, FR, hFR, hFRK, hsum⟩ := hgap c' b
  refine ⟨KL, KR, FL, hFL, hFLK, FR, hFR, hFRK, ?_⟩
  have hT := MassGapBridge.Slab.transfer_symm (G := toUGroup g)
    (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
      (C.period p * C.denominator N).val]) hβ
  have hS := MassGapBridge.Slab.summable_norm_sq_transfer (G := toUGroup g)
    (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
      (C.period p * C.denominator N).val]) hβ b
  have hA := MassGapBridge.Slab.slabOpC_eq_adjoint_reflC hβ hFL hFLK
  obtain ⟨h1, h2, h3, h4⟩ := HB096.trace_cs b _ _ _ _ hT hA hj hS hsum
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · have hpt : ∀ i, ((‖((TT C N p hβ ^ j) * MassGapBridge.Slab.slabOpC hβ
                (MassGapBridge.Slab.measurable_reflC hFL)
                (MassGapBridge.Slab.norm_reflect_le hFLK) * TT C N p hβ ^ 1) (TT C N p hβ (b i))‖ ^ 2 :
                  ℝ) : ℂ) = _ := fun i => norm_sq_form _ _ hT j 1 (b i)
    simp only [pow_one] at hpt
    rw [← hA] at hpt
    simp only [← hpt]
    exact (Complex.hasSum_ofReal.mpr h2.hasSum)
  · have hR := MassGapBridge.Slab.slabOpC_eq_adjoint_reflC hβ hFR hFRK
    have hR' : ContinuousLinearMap.adjoint (MassGapBridge.Slab.slabOpC hβ hFR hFRK) =
        MassGapBridge.Slab.slabOpC hβ (MassGapBridge.Slab.measurable_reflC hFR)
          (MassGapBridge.Slab.norm_reflect_le hFRK) := by
      rw [hR, ContinuousLinearMap.adjoint_adjoint]
    have hpt : ∀ i, ((‖((TT C N p hβ ^ (⌊s * ((C.denominator N : ℕ) : ℝ)⌋₊ + 1 - j)) *
                MassGapBridge.Slab.slabOpC hβ hFR hFRK * TT C N p hβ ^ e) (TT C N p hβ (b i))‖ ^ 2 :
                  ℝ) : ℂ) = _ := fun i => norm_sq_form _ _ hT _ e (b i)
    rw [hR'] at hpt
    simp only [← hpt]
    exact (Complex.hasSum_ofReal.mpr h3.hasSum)

end HB096
