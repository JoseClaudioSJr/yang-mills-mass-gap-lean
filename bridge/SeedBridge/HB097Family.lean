import HB097Smear

/-! # HB-097 (A.6, cont.): the `d`-family with fixed `X`, `Y` -/

set_option autoImplicit false

noncomputable section

namespace HB097

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  MassGapBridge MassGapBridge.Slab MassGapBridge.Public YangMillsMassGap.PublicBridge
  MassGapBridge.Replica MassGapBridge.TransferKernel

section Family

variable {g : YangMills.GaugeGroup}

theorem mem_sobsSites_of (C : YangMills.WilsonFamily g) {N p : ℕ} {n : ℕ}
    (st : C.Token → Finset (YangMills.Axis → ℤ)) (lab : Fin n → C.Token)
    (w : (Fin n → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (c : YangMills.Site (C.period p * C.denominator N))
    (x : Fin n → YangMills.Site (C.period p * C.denominator N)) (hx : w x ≠ 0) (i : Fin n)
    {z : YangMills.Axis → ℤ} (hz : z ∈ st (lab i)) :
    (fun j => (z j : ZMod (C.period p * C.denominator N).val)) + (x i + c) ∈
      sobsSites C N p st lab w c :=
  Finset.mem_biUnion.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩,
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨z, hz, rfl⟩⟩⟩

theorem tvecN_time (l : ℕ+) (dd : ℕ) (s : YangMills.Site l) :
    (s + tvecN l dd) YangMills.timeAxis = s YangMills.timeAxis - (dd : ZMod l.val) := by
  simp [tvecN, sub_eq_add_neg]

set_option maxHeartbeats 4000000 in
/-- **A (lattice form).** The `d`-family of two-block smeared moments is `corrMix` with fixed
`X`, `Y` plus a `d`-independent term. -/
theorem family_corrMix_adj {B : YangMills.Maxwell.Reference g} {C : YangMills.WilsonFamily g}
    (D : YangMills.Wilson.WilsonData B C) (hreg : YangMills.WilsonRegularity C)
    (st : C.Token → Finset (YangMills.Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : YangMills.Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    {m m₀ r₀ : ℕ} (hr₀ : 1 ≤ r₀) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (hl : C.period p * C.denominator N = lw r₀ (m + ((m₀ + (m + 1)) + 1))) {a bn : ℕ}
    (labL : Fin a → C.Token) (labR : Fin bn → C.Token)
    (wL : (Fin a → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (wR : (Fin bn → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (c₀ : YangMills.Site (C.period p * C.denominator N))
    (hsL : ∀ s ∈ sobsSites C N p st labL wL c₀,
      r₀ ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r₀ + m + 1)
    (hsR : ∀ s ∈ sobsSites C N p st labR wR c₀,
      r₀ + (m + 1 + (m₀ + 1)) ≤ (s YangMills.timeAxis).val) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g (C.period p * C.denominator N).val))
      (lam : ι → ℝ) (j0 : ι)
      (X Y : SliceSpace g (C.period p * C.denominator N).val →L[ℂ]
        SliceSpace g (C.period p * C.denominator N).val),
      (∀ i, normalizedTransfer g (C.period p * C.denominator N).val hβ (b i) = (lam i : ℂ) • b i) ∧
      lam j0 = 1 ∧ Spec lam ∧
      (∀ (KL' KR' : ℝ) (hKL' : ∀ V, ‖sobs C N p labL wL c₀ V‖ ≤ KL')
          (hKR' : ∀ V, ‖sobs C N p labR wR c₀ V‖ ≤ KR'),
        ContinuousLinearMap.adjoint (slabOpC hβ (measurable_obsAt g _
          (measurable_sobs C hreg N p labL wL c₀) r₀ (m := m)) (fun _ => hKL' _)) =
          slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labR wR c₀)
            (r₀ + (m + 1 + (m₀ + 1))) (m := m)) (fun _ => hKR' _) → Y = X) ∧
      ∀ dd : ℕ, dd < r₀ →
        ∑ xL, ∑ xR, wL xL * wR xR * C.finiteMoment N p (Fin.append labL labR)
            (Fin.append (fun i => xL i + (c₀ + tvecN _ dd)) (fun j => xR j + c₀)) =
          HB096.corrMix b (lam := lam) X Y (m + 1) (m₀ + 1 + dd) (r₀ + 1 - dd) +
            mixTr b (lam := lam) X Y (m + 1) (m₀ + 1) (r₀ + 1) := by
  have hLv : (C.period p * C.denominator N).val = r₀ + (m + ((m₀ + (m + 1)) + 1) + 2) := congrArg PNat.val hl
  obtain ⟨ι, b, lam, j0, hK, h1, hlam, -⟩ := replica_identity_wilson (g := g) (C.period p * C.denominator N).val hβ
  set T := YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val, (C.period p * C.denominator N).val]) hβ with hT
  set μ₀ : ℝ := ‖T‖ with hμdef
  have hKs : (normalizedTransfer g (C.period p * C.denominator N).val hβ).IsSymmetric :=
    normalize_isSymmetric (YangMillsMassGap.R5.transferOp_isSymmetric hβ) _
  have hμ : 0 < μ₀ := by
    rcases (norm_nonneg T).lt_or_eq with h | h
    · exact h
    · exfalso
      have hb := hK j0
      rw [h1, normalizedTransfer_eq] at hb
      have h0 : ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ = 0 := h.symm
      rw [h0, inv_zero, Complex.ofReal_zero, zero_smul, ContinuousLinearMap.zero_apply,
        Complex.ofReal_one, one_smul] at hb
      have hn := b.orthonormal.1 j0
      rw [← hb, norm_zero] at hn
      exact zero_ne_one hn
  have hTK : T = ((μ₀ : ℂ)) • normalizedTransfer g (C.period p * C.denominator N).val hβ := by
    have hw : ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ = μ₀ := rfl
    rw [normalizedTransfer_eq, hw, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hμ.ne',
      Complex.ofReal_one, one_smul]
    rfl
  obtain ⟨KL, hKL⟩ := exists_bound_sobs C hreg N p labL wL c₀
  obtain ⟨KR, hKR⟩ := exists_bound_sobs C hreg N p labR wR c₀
  obtain ⟨AL, hAL⟩ : ∃ A, slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labL wL c₀) r₀ (m := m))
      (fun _ => hKL _) = A := ⟨_, rfl⟩
  obtain ⟨AR, hAR⟩ : ∃ A, slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labR wR c₀)
      (r₀ + (m + 1 + (m₀ + 1))) (m := m)) (fun _ => hKR _) = A := ⟨_, rfl⟩
  refine ⟨ι, b, lam, j0, (((μ₀ ^ (m + 1))⁻¹ : ℝ) : ℂ) • AR,
    ContinuousLinearMap.adjoint ((((μ₀ ^ (m + 1))⁻¹ : ℝ) : ℂ) • AL), hK, h1, hlam,
    fun KL' KR' hKL' hKR' hadj => ?_, fun dd hdd => ?_⟩
  · have e1 : slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labL wL c₀) r₀ (m := m))
        (fun _ => hKL' _) = AL := by rw [← hAL]; exact slabOpC_congr hβ rfl _ _ _ _
    have e2 : slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labR wR c₀)
        (r₀ + (m + 1 + (m₀ + 1))) (m := m)) (fun _ => hKR' _) = AR := by
      rw [← hAR]; exact slabOpC_congr hβ rfl _ _ _ _
    rw [e1, e2] at hadj
    rw [map_smulₛₗ, hadj, Complex.conj_ofReal]
  -- the torus for `dd`
  have hld : C.period p * C.denominator N = lw (r₀ - dd) (m + ((m₀ + dd + (m + 1)) + 1)) :=
    PNat.eq (by show (C.period p * C.denominator N).val = r₀ - dd + (m + ((m₀ + dd + (m + 1)) + 1) + 2); omega)
  have hsLd : ∀ s ∈ sobsSites C N p st labL wL (c₀ + tvecN _ dd),
      r₀ - dd ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r₀ - dd + m + 1 := by
    intro s hs
    obtain ⟨x, hx, i, z, hz, rfl⟩ := mem_sobsSites C hs
    have hmem := mem_sobsSites_of C st labL wL c₀ x hx i hz
    have h0 := hsL _ hmem
    have e : (fun j => (z j : ZMod (C.period p * C.denominator N).val)) + (x i + (c₀ + tvecN _ dd)) =
        ((fun j => (z j : ZMod (C.period p * C.denominator N).val)) + (x i + c₀)) + tvecN _ dd := by abel
    rw [e, tvecN_time, val_sub_natCast_of_le _ (by omega) (by omega)]
    omega
  have hsRd : ∀ s ∈ sobsSites C N p st labR wR c₀,
      r₀ - dd + (m + 1 + (m₀ + dd + 1)) ≤ (s YangMills.timeAxis).val := by
    intro s hs
    have := hsR s hs
    omega
  have hKLd : ∀ V, ‖sobs C N p labL wL (c₀ + tvecN _ dd) V‖ ≤ KL := fun V => by
    rw [sobs_add D]
    exact hKL _
  have htr := smear_split C hreg st hst (r := r₀ - dd) (m₁ := m) (m₀ := m₀ + dd) (m₂ := m)
    (by omega) N p hβ hld labL labR wL wR (c₀ + tvecN _ dd) c₀ hsLd hsRd hKLd hKR b
  -- the slab operators are those of `dd = 0`
  have hFL : obsAt g _ (sobs C N p labL wL (c₀ + tvecN _ dd)) (r₀ - dd) (m := m) =
      obsAt g _ (sobs C N p labL wL c₀) r₀ (m := m) := by
    funext y
    simp only [obsAt]
    rw [sobs_add D]
    have h := obs_placeAt_add g _ (a := r₀ - dd) (dd := dd) (m := m) (by omega)
      (sobs C N p labL wL c₀) y
    rw [Nat.sub_add_cancel hdd.le] at h
    exact h.symm
  have hopL : slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labL wL
      (c₀ + tvecN _ dd)) (r₀ - dd) (m := m)) (fun _ => hKLd _) = AL := by
    rw [← hAL]; exact slabOpC_congr hβ hFL _ _ _ _
  have hopR : slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labR wR c₀)
      (r₀ - dd + (m + 1 + (m₀ + dd + 1))) (m := m)) (fun _ => hKR _) = AR := by
    have e : r₀ - dd + (m + 1 + (m₀ + dd + 1)) = r₀ + (m + 1 + (m₀ + 1)) := by omega
    rw [← hAR]; exact slabOpC_congr hβ (by rw [e]) _ _ _ _
  rw [hopL, hopR] at htr
  -- the partition function
  have hZ := hasSum_trace_Zpub C hβ _ (by omega) b
  replace hZ : HasSum (fun i => inner ℂ (b i)
      (((YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val, (C.period p * C.denominator N).val]) hβ) ^
        (2 * (m + 1) + (m₀ + dd + 1) + (r₀ - dd + 1))) (b i)))
      ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℝ) : ℂ) := by
    rw [show 2 * (m + 1) + (m₀ + dd + 1) + (r₀ - dd + 1) = (C.period p * C.denominator N).val by omega]
    exact hZ
  rw [show (YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val, (C.period p * C.denominator N).val]) hβ) =
    ((μ₀ : ℂ)) • normalizedTransfer g (C.period p * C.denominator N).val hβ from hTK] at hZ htr
  have key := trace_eq_corrMix b hlam hKs hK h1 hμ AL AR (m + 1) (m₀ + dd + 1) (r₀ - dd + 1)
    (by omega) hZ htr
  rw [key, mixTr_congr b _ _ (m + 1) (show m₀ + dd + 1 + (r₀ - dd + 1) = m₀ + 1 + (r₀ + 1) by omega)]
  congr 2 <;> omega

set_option maxHeartbeats 4000000 in
/-- **A (lattice form)**, original statement (kept). -/
theorem family_corrMix {B : YangMills.Maxwell.Reference g} {C : YangMills.WilsonFamily g}
    (D : YangMills.Wilson.WilsonData B C) (hreg : YangMills.WilsonRegularity C)
    (st : C.Token → Finset (YangMills.Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : YangMills.Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    {m m₀ r₀ : ℕ} (hr₀ : 1 ≤ r₀) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (hl : C.period p * C.denominator N = lw r₀ (m + ((m₀ + (m + 1)) + 1))) {a bn : ℕ}
    (labL : Fin a → C.Token) (labR : Fin bn → C.Token)
    (wL : (Fin a → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (wR : (Fin bn → YangMills.Site (C.period p * C.denominator N)) → ℂ)
    (c₀ : YangMills.Site (C.period p * C.denominator N))
    (hsL : ∀ s ∈ sobsSites C N p st labL wL c₀,
      r₀ ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r₀ + m + 1)
    (hsR : ∀ s ∈ sobsSites C N p st labR wR c₀,
      r₀ + (m + 1 + (m₀ + 1)) ≤ (s YangMills.timeAxis).val) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g (C.period p * C.denominator N).val))
      (lam : ι → ℝ) (j0 : ι)
      (X Y : SliceSpace g (C.period p * C.denominator N).val →L[ℂ]
        SliceSpace g (C.period p * C.denominator N).val),
      (∀ i, normalizedTransfer g (C.period p * C.denominator N).val hβ (b i) = (lam i : ℂ) • b i) ∧
      lam j0 = 1 ∧ Spec lam ∧
      ∀ dd : ℕ, dd < r₀ →
        ∑ xL, ∑ xR, wL xL * wR xR * C.finiteMoment N p (Fin.append labL labR)
            (Fin.append (fun i => xL i + (c₀ + tvecN _ dd)) (fun j => xR j + c₀)) =
          HB096.corrMix b (lam := lam) X Y (m + 1) (m₀ + 1 + dd) (r₀ + 1 - dd) +
            mixTr b (lam := lam) X Y (m + 1) (m₀ + 1) (r₀ + 1) := by
  obtain ⟨ι, b, lam, j0, X, Y, hK, h1, hlam, -, hfam⟩ :=
    family_corrMix_adj D hreg st hst hr₀ N p hβ hl labL labR wL wR c₀ hsL hsR
  exact ⟨ι, b, lam, j0, X, Y, hK, h1, hlam, hfam⟩

end Family

end HB097
