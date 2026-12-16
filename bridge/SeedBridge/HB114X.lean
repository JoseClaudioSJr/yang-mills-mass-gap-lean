import HB097Seed
import HB108Thermal

/-! # HB-114 (O-108, part 1): the witness `X` made explicit along the chain

Verbatim copies of `family_corrMix_adj`, `smear_phi_family_adj`, `smear_phi_sym`,
`smear_phi_one_sided`, `smear_phi_seed` (approved modules untouched), each with one more conjunct:
`X = hat ‖T‖ hβ (obsAt (sobs_R …))` — the normalized slab operator of the right block
(HB-104 `hat`, `μ₀ = ‖T‖`). -/

set_option autoImplicit false

noncomputable section

namespace HB097

section FamX

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  MassGapBridge MassGapBridge.Slab MassGapBridge.Public YangMillsMassGap.PublicBridge
  MassGapBridge.Replica MassGapBridge.TransferKernel

variable {g : YangMills.GaugeGroup}

set_option maxHeartbeats 4000000 in
theorem family_corrMix_X {B : YangMills.Maxwell.Reference g} {C : YangMills.WilsonFamily g}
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
      (∀ (KR' : ℝ) (hKR' : ∀ V, ‖sobs C N p labR wR c₀ V‖ ≤ KR'),
        X = Slab.HB104.hat ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ hβ
          (measurable_obsAt g _ (measurable_sobs C hreg N p labR wR c₀)
            (r₀ + (m + 1 + (m₀ + 1))) (m := m)) (fun _ => hKR' _)) ∧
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
    fun KR' hKR' => ?_, fun KL' KR' hKL' hKR' hadj => ?_, fun dd hdd => ?_⟩
  · rw [← hAR]
    rfl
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

end FamX

section SPX

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge MassGapBridge.Public YangMillsMassGap.PublicBridge MassGapBridge.Slab
  MassGapBridge.Replica MassGapBridge.TransferKernel YangMillsMassGap.R5 HB092 R4C

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

set_option maxHeartbeats 4000000 in
theorem smear_phi_family_X (D : Wilson.WilsonData B C) (hreg : WilsonRegularity C)
    (st : C.Token → Finset (Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    {m : ℕ} (labL labR : Fin (m + 1) → C.Token) (k : ℕ)
    (hkL : ∀ i, ∀ z ∈ st (labL i), |z timeAxis| ≤ (k : ℤ))
    (hkR : ∀ j, ∀ z ∈ st (labR j), |z timeAxis| ≤ (k : ℤ))
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (F : Points (m + 1 + (m + 1)) → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) (f : Fin (m + 1 + (m + 1)) → TestFunction)
    (hFf : F = tensorTest f) {ε R : ℝ} (hε : 0 < ε)
    (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R)
    (N p : ℕ) (hβ : 0 ≤ C.beta N p) {M1 m₀ r₀ K0 S : ℕ} (hr₀ : 1 ≤ r₀)
    (hl : C.period p * C.denominator N = lw r₀ (M1 + ((m₀ + (M1 + 1)) + 1)))
    (hK0 : R * ((C.denominator N : ℕ) : ℝ) + k ≤ K0)
    (hM1 : (K0 : ℝ) + k ≤ M1 + 1 + ε * ((C.denominator N : ℕ) : ℝ))
    (hm0 : ((M1 + m₀ + 2 + k : ℕ) : ℝ) ≤ K0 + ε * ((C.denominator N : ℕ) : ℝ))
    (hup : (K0 : ℝ) + R * ((C.denominator N : ℕ) : ℝ) + k ≤ ((2 * M1 + m₀ + 3 : ℕ) : ℝ))
    (hwrap : 2 * ((R + S) * ((C.denominator N : ℕ) : ℝ)) <
      (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ))
    (hS : S * C.denominator N < r₀) :
    (∀ s ∈ sobsSites C N p st labL (fun x => psiL G f (fun i => C.place N p (x i)))
        (tvecP _ (r₀ + K0)), r₀ ≤ (s timeAxis).val ∧ (s timeAxis).val ≤ r₀ + M1 + 1) ∧
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g (C.period p * C.denominator N).val))
      (lam : ι → ℝ) (j0 : ι)
      (X Y : SliceSpace g (C.period p * C.denominator N).val →L[ℂ]
        SliceSpace g (C.period p * C.denominator N).val),
      (∀ i, normalizedTransfer g (C.period p * C.denominator N).val hβ (b i) = (lam i : ℂ) • b i) ∧
      lam j0 = 1 ∧ Spec lam ∧
      (∀ (KR : ℝ) (hKR : ∀ V, ‖sobs C N p labR (fun x => psiR G f 0 (fun i => C.place N p (x i)))
            (tvecP _ (r₀ + K0)) V‖ ≤ KR),
        X = Slab.HB104.hat ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ hβ
          (measurable_obsAt g _ (measurable_sobs C hreg N p labR
            (fun x => psiR G f 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
            (r₀ + (M1 + 1 + (m₀ + 1))) (m := M1)) (fun _ => hKR _)) ∧
      (∀ (KL KR : ℝ)
          (hKL : ∀ V, ‖sobs C N p labL (fun x => psiL G f (fun i => C.place N p (x i)))
            (tvecP _ (r₀ + K0)) V‖ ≤ KL)
          (hKR : ∀ V, ‖sobs C N p labR (fun x => psiR G f 0 (fun i => C.place N p (x i)))
            (tvecP _ (r₀ + K0)) V‖ ≤ KR),
        ContinuousLinearMap.adjoint
          (slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labL
            (fun x => psiL G f (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))) r₀ (m := M1))
            (fun _ => hKL _)) =
        slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labR
            (fun x => psiR G f 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
            (r₀ + (M1 + 1 + (m₀ + 1))) (m := M1)) (fun _ => hKR _) → Y = X) ∧
      ∀ s : ℕ, s ≤ S → ∀ hs : (0 : ℝ) ≤ s,
        C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc hs) =
          (C.mesh N : ℂ) ^ (4 * (m + 1 + (m + 1))) *
            (HB096.corrMix b (lam := lam) X Y (M1 + 1) (m₀ + 1 + s * C.denominator N)
                (r₀ + 1 - s * C.denominator N) +
              mixTr b (lam := lam) X Y (M1 + 1) (m₀ + 1) (r₀ + 1)) := by
  set l : ℕ := ((C.period p * C.denominator N : ℕ+) : ℕ) with hldef
  haveI : NeZero l := ⟨(C.period p * C.denominator N).ne_zero⟩
  have hLv : l = r₀ + (M1 + ((m₀ + (M1 + 1)) + 1) + 2) := congrArg PNat.val hl
  have hLv' : (C.period p * C.denominator N).val = r₀ + (M1 + ((m₀ + (M1 + 1)) + 1) + 2) :=
    congrArg PNat.val hl
  set Dn : ℝ := ((C.denominator N : ℕ) : ℝ) with hDn
  have hD0 : 0 < Dn := by rw [hDn]; exact_mod_cast (C.denominator N).pos
  set wL : (Fin (m + 1) → Site (C.period p * C.denominator N)) → ℂ :=
    fun x => psiL G f (fun i => C.place N p (x i)) with hwL
  set wR : (Fin (m + 1) → Site (C.period p * C.denominator N)) → ℂ :=
    fun x => psiR G f 0 (fun j => C.place N p (x j)) with hwR
  set c₀ : Site (C.period p * C.denominator N) := tvecP _ (r₀ + K0) with hc₀
  have hc₀t : c₀ timeAxis = ((r₀ + K0 : ℕ) : ZMod l) := by
    rw [hc₀, tvecP, Pi.single_eq_same]
  subst hFf
  have hsL : ∀ s ∈ sobsSites C N p st labL wL c₀,
      r₀ ≤ (s timeAxis).val ∧ (s timeAxis).val ≤ r₀ + M1 + 1 := by
    intro s hs
    obtain ⟨x, hx, i, z, hz, rfl⟩ := mem_sobsSites C hs
    have hG0 : G (fun j => -time (C.place N p (x (Fin.rev j)))) ≠ 0 := by
      intro h0; apply hx; simp only [hwL, psiL, h0, map_zero, zero_mul]
    have hmem := hb _ (subset_tsupport _ hG0) (Fin.rev i)
    simp only [Fin.rev_rev] at hmem
    obtain ⟨ha1, ha2⟩ := valMinAbs_bounds_of_time (x i) (lo := -R) (hi := -ε)
      (by linarith [hmem.2]) (by linarith [hmem.1])
    rw [← hDn, neg_mul] at ha1 ha2
    have hz' := hkL i z hz
    rw [abs_le] at hz'
    have hz1 : (-(k : ℝ)) ≤ (z timeAxis : ℝ) := by exact_mod_cast hz'.1
    have hz2 : (z timeAxis : ℝ) ≤ k := by exact_mod_cast hz'.2
    have hεD : 0 ≤ ε * Dn := by positivity
    have hn1 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
    have hn2 : (0 : ℝ) ≤ M1 := Nat.cast_nonneg _
    have hn3 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    have hn4 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
    have hn5 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have e : ((fun j => (z j : ZMod (C.period p * C.denominator N).val)) + (x i + c₀)) timeAxis =
        ((z timeAxis : ℤ) : ZMod (C.period p * C.denominator N).val) +
          (x i timeAxis + ((r₀ + K0 : ℕ) : ZMod (C.period p * C.denominator N).val)) := by
      rw [Pi.add_apply, Pi.add_apply, hc₀t]
    rw [e]
    have hK0' : R * Dn + k ≤ (K0 : ℝ) := hK0
    have hM1' : (K0 : ℝ) + k ≤ M1 + 1 + ε * Dn := hM1
    refine win_val _ _ _ (ZMod.coe_valMinAbs _) _ _ _ ?_ ?_ ?_ (by omega)
    · have : (0 : ℝ) ≤ (z timeAxis : ℝ) + ((x i timeAxis).valMinAbs : ℝ) + ((r₀ + K0 : ℕ) : ℝ) := by
        simp only [Nat.cast_add]; linarith
      exact_mod_cast this
    · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]; linarith
    · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]; linarith
  have hsR : ∀ s ∈ sobsSites C N p st labR wR c₀,
      r₀ + (M1 + 1 + (m₀ + 1)) ≤ (s timeAxis).val := by
    intro s hs
    obtain ⟨x, hx, i, z, hz, rfl⟩ := mem_sobsSites C hs
    have hG0 : G (fun j => time (C.place N p (x j)) - 0) ≠ 0 := by
      intro h0; apply hx; simp only [hwR, psiR, Nat.cast_zero, h0, zero_mul]
    have hmem := hb _ (subset_tsupport _ hG0) i
    simp only [sub_zero] at hmem
    obtain ⟨ha1, ha2⟩ := valMinAbs_bounds_of_time (x i) hmem.1 hmem.2
    rw [← hDn] at ha1 ha2
    have hz' := hkR i z hz
    rw [abs_le] at hz'
    have hz1 : (-(k : ℝ)) ≤ (z timeAxis : ℝ) := by exact_mod_cast hz'.1
    have hz2 : (z timeAxis : ℝ) ≤ k := by exact_mod_cast hz'.2
    have hεD : 0 ≤ ε * Dn := by positivity
    have hn1 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
    have hn2 : (0 : ℝ) ≤ M1 := Nat.cast_nonneg _
    have hn3 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    have hn4 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
    have hn5 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have e : ((fun j => (z j : ZMod (C.period p * C.denominator N).val)) + (x i + c₀)) timeAxis =
        ((z timeAxis : ℤ) : ZMod (C.period p * C.denominator N).val) +
          (x i timeAxis + ((r₀ + K0 : ℕ) : ZMod (C.period p * C.denominator N).val)) := by
      rw [Pi.add_apply, Pi.add_apply, hc₀t]
    rw [e]
    have hm0' : (M1 : ℝ) + m₀ + 2 + k ≤ K0 + ε * Dn := by exact_mod_cast hm0
    have hup' : (K0 : ℝ) + R * Dn + k ≤ 2 * M1 + m₀ + 3 := by exact_mod_cast hup
    refine (win_val _ _ _ (ZMod.coe_valMinAbs _) _ (r₀ + (M1 + 1 + (m₀ + 1)))
      (r₀ + (2 * M1 + m₀ + 3)) ?_ ?_ ?_ (by omega)).1
    · have : (0 : ℝ) ≤ (z timeAxis : ℝ) + ((x i timeAxis).valMinAbs : ℝ) + ((r₀ + K0 : ℕ) : ℝ) := by
        simp only [Nat.cast_add]; linarith
      exact_mod_cast this
    · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]; linarith
    · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]; linarith
  obtain ⟨ι, b, lam, j0, X, Y, hK, h1, hlam, hX, hadj, hfam⟩ :=
    family_corrMix_X D hreg st hst hr₀ N p hβ hl labL labR wL wR c₀ hsL hsR
  refine ⟨hsL, ι, b, lam, j0, X, Y, hK, h1, hlam, hX, hadj, fun s hsS hs => ?_⟩
  have hdd : s * C.denominator N < r₀ := lt_of_le_of_lt (Nat.mul_le_mul_right _ hsS) hS
  have hsS' : (s : ℝ) ≤ S := by exact_mod_cast hsS
  have hwrap' : 2 * ((R + s) * Dn) < (l : ℝ) := by
    refine lt_of_le_of_lt ?_ hwrap
    have := mul_le_mul_of_nonneg_right (add_le_add_left hsS' R) hD0.le
    linarith
  rw [smear_append, ← hfam _ hdd]
  congr 1
  refine Finset.sum_congr rfl fun xL _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (fun _ : Fin (m + 1) =>
    tvecP (C.period p * C.denominator N) (s * C.denominator N)))]
  refine Finset.sum_congr rfl fun yR _ => ?_
  simp only [Equiv.coe_addRight, Pi.add_apply]
  rw [phiTestS_apply, phiS_tensor_append, psiR_place_shift G f hb hε N p s hwrap' yR]
  have hM : C.finiteMoment N p (Fin.append labL labR)
      (Fin.append xL (fun j => yR j + tvecP _ (s * C.denominator N))) =
      C.finiteMoment N p (Fin.append labL labR)
        (Fin.append (fun i => xL i + (c₀ + tvecN _ (s * C.denominator N)))
          (fun j => yR j + c₀)) := by
    rw [← finiteMoment_translate D hreg N p hβ _
      (Fin.append xL (fun j => yR j + tvecP _ (s * C.denominator N)))
      (c₀ + tvecN _ (s * C.denominator N))]
    congr 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right, tvecP_eq_neg]; abel
  have hfun : (yR + fun _ : Fin (m + 1) => tvecP (C.period p * C.denominator N)
      (s * C.denominator N)) = fun j => yR j + tvecP _ (s * C.denominator N) := rfl
  rw [hfun, hM]

end SPX

section SymX

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C HB092
open MassGapBridge.Slab MassGapBridge.Public YangMillsMassGap.PublicBridge
open MassGapBridge.Replica MassGapBridge.TransferKernel YangMillsMassGap.R5

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g} {m : ℕ}

set_option maxHeartbeats 4000000 in
theorem smear_phi_sym_X (D : Wilson.WilsonData B C) (hreg : WilsonRegularity C)
    (st : C.Token → Finset (Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    (labL labR : Fin (m + 1) → C.Token)
    (hlab : ∀ i, labL i = D.starToken (labR (Fin.rev i))) (k : ℕ)
    (hkL : ∀ i, ∀ z ∈ st (labL i), |z timeAxis| ≤ (k : ℤ))
    (hkR : ∀ j, ∀ z ∈ st (labR j), |z timeAxis| ≤ (k : ℤ))
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (F : Points (m + 1 + (m + 1)) → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) (f : Fin (m + 1 + (m + 1)) → TestFunction)
    (hFf : F = tensorTest f)
    (hf : ∀ i, f (Fin.castAdd (m + 1) i) = conjugateTest (f (Fin.natAdd (m + 1) (Fin.rev i))))
    {ε R : ℝ} (hε : 0 < ε) (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ (p : ℕ) (hβ : 0 ≤ C.beta N p) {M1 m₀ r₀ K0 S : ℕ} (hr₀ : 1 ≤ r₀)
      (hl : C.period p * C.denominator N = lw r₀ (M1 + ((m₀ + (M1 + 1)) + 1)))
      (hsym : 2 * K0 = 2 * M1 + m₀ + 3)
      (hK0 : R * ((C.denominator N : ℕ) : ℝ) + k ≤ K0)
      (hM1 : (K0 : ℝ) + k ≤ M1 + 1 + ε * ((C.denominator N : ℕ) : ℝ))
      (hm0 : ((M1 + m₀ + 2 + k : ℕ) : ℝ) ≤ K0 + ε * ((C.denominator N : ℕ) : ℝ))
      (hup : (K0 : ℝ) + R * ((C.denominator N : ℕ) : ℝ) + k ≤ ((2 * M1 + m₀ + 3 : ℕ) : ℝ))
      (hwrap : 2 * ((R + S) * ((C.denominator N : ℕ) : ℝ)) <
        (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ))
      (hS : S * C.denominator N < r₀),
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g (C.period p * C.denominator N).val))
      (lam : ι → ℝ) (j0 : ι)
      (X : SliceSpace g (C.period p * C.denominator N).val →L[ℂ]
        SliceSpace g (C.period p * C.denominator N).val),
      (∀ i, normalizedTransfer g (C.period p * C.denominator N).val hβ (b i) = (lam i : ℂ) • b i) ∧
      lam j0 = 1 ∧ Spec lam ∧
      (∀ (KR : ℝ) (hKR : ∀ V, ‖sobs C N p labR (fun x => psiR G f 0 (fun i => C.place N p (x i)))
            (tvecP _ (r₀ + K0)) V‖ ≤ KR),
        X = Slab.HB104.hat ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ hβ
          (measurable_obsAt g _ (measurable_sobs C hreg N p labR
            (fun x => psiR G f 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
            (r₀ + (M1 + 1 + (m₀ + 1))) (m := M1)) (fun _ => hKR _)) ∧
      ∀ s : ℕ, s ≤ S → ∀ hs : (0 : ℝ) ≤ s,
        C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc hs) =
          (C.mesh N : ℂ) ^ (4 * (m + 1 + (m + 1))) *
            ((T1 b X lam (m₀ + 1 + s * C.denominator N) (r₀ + 1 - s * C.denominator N) /
              Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) : ℝ) : ℂ) := by
  refine (left_adjoint_eq_right D hreg st hst labL labR hlab G f hf hε hb).mono fun N hN => ?_
  intro p hβ M1 m₀ r₀ K0 S hr₀ hl hsym hK0 hM1 hm0 hup hwrap hS
  obtain ⟨hsL, ι, b, lam, j0, X, Y, hK, h1, hlam, hX, hadj, hfam⟩ :=
    smear_phi_family_X D hreg st hst labL labR k hkL hkR G hG hGc hGg F hF hFc f hFf hε hb N p
      hβ hr₀ hl hK0 hM1 hm0 hup hwrap hS
  obtain ⟨KL, hKL⟩ := exists_bound_sobs C hreg N p labL
    (fun x => psiL G f (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))
  obtain ⟨KR, hKR⟩ := exists_bound_sobs C hreg N p labR
    (fun x => psiR G f 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))
  have hwrap0 : 2 * (R * ((C.denominator N : ℕ) : ℝ)) <
      (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) ≤ (S : ℝ) * ((C.denominator N : ℕ) : ℝ) := by positivity
    have e : 2 * ((R + S) * ((C.denominator N : ℕ) : ℝ)) =
        2 * (R * ((C.denominator N : ℕ) : ℝ)) + 2 * ((S : ℝ) * ((C.denominator N : ℕ) : ℝ)) := by
      ring
    linarith
  have hYX : Y = X := hadj KL KR hKL hKR (hN p hβ hr₀ hl hsym hwrap0 hsL hKL hKR)
  subst hYX
  refine ⟨ι, b, lam, j0, Y, hK, h1, hlam, hX, fun s hsS hs => ?_⟩
  have hdd : s * C.denominator N < r₀ := lt_of_le_of_lt (Nat.mul_le_mul_right _ hsS) hS
  rw [hfam s hsS hs, mixTr_congr b Y Y (M1 + 1) (u' := m₀ + 1 + s * C.denominator N)
    (v' := r₀ + 1 - s * C.denominator N) (by omega), corrMix_self_add_mixTr,
    show 2 * (M1 + 1) + (m₀ + 1 + s * C.denominator N) + (r₀ + 1 - s * C.denominator N) =
      2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1) by omega]

open Classical in
set_option maxHeartbeats 4000000 in
theorem smear_phi_one_sided_X (D : Wilson.WilsonData B C) (hreg : WilsonRegularity C)
    (st : C.Token → Finset (Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    (labL labR : Fin (m + 1) → C.Token)
    (hlab : ∀ i, labL i = D.starToken (labR (Fin.rev i))) (k : ℕ)
    (hkL : ∀ i, ∀ z ∈ st (labL i), |z timeAxis| ≤ (k : ℤ))
    (hkR : ∀ j, ∀ z ∈ st (labR j), |z timeAxis| ≤ (k : ℤ))
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (F : Points (m + 1 + (m + 1)) → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) (f : Fin (m + 1 + (m + 1)) → TestFunction)
    (hFf : F = tensorTest f)
    (hf : ∀ i, f (Fin.castAdd (m + 1) i) = conjugateTest (f (Fin.natAdd (m + 1) (Fin.rev i))))
    {ε R : ℝ} (hε : 0 < ε) (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ (p : ℕ) (hβ : 0 ≤ C.beta N p) {M1 m₀ r₀ K0 S : ℕ} (hr₀ : 1 ≤ r₀)
      (hl : C.period p * C.denominator N = lw r₀ (M1 + ((m₀ + (M1 + 1)) + 1)))
      (hsym : 2 * K0 = 2 * M1 + m₀ + 3)
      (hK0 : R * ((C.denominator N : ℕ) : ℝ) + k ≤ K0)
      (hM1 : (K0 : ℝ) + k ≤ M1 + 1 + ε * ((C.denominator N : ℕ) : ℝ))
      (hm0 : ((M1 + m₀ + 2 + k : ℕ) : ℝ) ≤ K0 + ε * ((C.denominator N : ℕ) : ℝ))
      (hup : (K0 : ℝ) + R * ((C.denominator N : ℕ) : ℝ) + k ≤ ((2 * M1 + m₀ + 3 : ℕ) : ℝ))
      (hwrap : 2 * ((R + S) * ((C.denominator N : ℕ) : ℝ)) <
        (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ))
      (hS : S * C.denominator N < r₀),
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g (C.period p * C.denominator N).val))
      (lam : ι → ℝ) (j0 : ι)
      (X : SliceSpace g (C.period p * C.denominator N).val →L[ℂ]
        SliceSpace g (C.period p * C.denominator N).val),
      (∀ i, normalizedTransfer g (C.period p * C.denominator N).val hβ (b i) = (lam i : ℂ) • b i) ∧
      lam j0 = 1 ∧ Spec lam ∧
      (∀ (KR : ℝ) (hKR : ∀ V, ‖sobs C N p labR (fun x => psiR G f 0 (fun i => C.place N p (x i)))
            (tvecP _ (r₀ + K0)) V‖ ≤ KR),
        X = Slab.HB104.hat ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ hβ
          (measurable_obsAt g _ (measurable_sobs C hreg N p labR
            (fun x => psiR G f 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
            (r₀ + (M1 + 1 + (m₀ + 1))) (m := M1)) (fun _ => hKR _)) ∧
      (∀ s : ℕ, s ≤ S → ∀ hs : (0 : ℝ) ≤ s,
        C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc hs) =
          (C.mesh N : ℂ) ^ (4 * (m + 1 + (m + 1))) *
            ((T1 b X lam (m₀ + 1 + s * C.denominator N) (r₀ + 1 - s * C.denominator N) /
              Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) : ℝ) : ℂ)) ∧
      ∀ ρ : ℝ, 0 ≤ ρ → (∀ i, i ≠ j0 → lam i ≤ ρ) →
        ∀ s t : ℕ, 1 ≤ s → s ≤ t → t ≤ S →
          ∀ (hs : (0 : ℝ) ≤ s) (ht : (0 : ℝ) ≤ t) (h1 : (0 : ℝ) ≤ ((1 : ℕ) : ℝ)),
            (C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc hs)).re -
                (C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc ht)).re ≤
              ρ ^ ((s - 1) * C.denominator N) *
                  (C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc h1)).re +
                C.mesh N ^ (4 * (m + 1 + (m + 1))) *
                  ((∑' q, thPart b lam X j0 (m₀ + 1 + C.denominator N)
                      (r₀ + 1 - C.denominator N) q) /
                    Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1))) := by
  refine (smear_phi_sym_X D hreg st hst labL labR hlab k hkL hkR G hG hGc hGg F hF hFc f hFf hf hε
    hb).mono fun N hN => ?_
  intro p hβ M1 m₀ r₀ K0 S hr₀ hl hsym hK0 hM1 hm0 hup hwrap hS
  obtain ⟨ι, b, lam, j0, X, hK, h1, hlam, hX, hfam⟩ :=
    hN p hβ hr₀ hl hsym hK0 hM1 hm0 hup hwrap hS
  refine ⟨ι, b, lam, j0, X, hK, h1, hlam, hX, hfam, fun ρ hρ0 hρ s t hs1 hst htS hs ht h1' => ?_⟩
  have hS1 : 1 ≤ S := le_trans hs1 (le_trans hst htS)
  rw [hfam s (le_trans hst htS) hs, hfam t htS ht, hfam 1 hS1 h1']
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  set Dn : ℕ := (C.denominator N : ℕ) with hDn
  set Z : ℝ := Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) with hZdef
  set μ : ℝ := C.mesh N ^ (4 * (m + 1 + (m + 1))) with hμ
  have hDpos : (0 : ℝ) < Dn := by rw [hDn]; exact_mod_cast (C.denominator N).pos
  have hmesh : 0 < C.mesh N := by
    have h := HB093.mesh_mul_den (C := C) N
    rcases lt_or_ge 0 (C.mesh N) with hc | hc
    · exact hc
    · have : C.mesh N * ((C.denominator N).val : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc hDpos.le
      linarith
  have hμ0 : 0 ≤ μ := pow_nonneg hmesh.le _
  have hZ : 0 < Z := Zs_pos hlam h1 (by omega)
  have h1D : 1 * Dn ≤ s * Dn := Nat.mul_le_mul_right _ hs1
  have hsD : s * Dn ≤ t * Dn := Nat.mul_le_mul_right _ hst
  have htD : t * Dn < r₀ := lt_of_le_of_lt (Nat.mul_le_mul_right _ htS) hS
  have key := T1_diff_le_ref_total b hlam h1 hρ0 hρ X (us := m₀ + 1 + s * Dn)
    (vs := r₀ + 1 - s * Dn) (ut := m₀ + 1 + t * Dn) (vt := r₀ + 1 - t * Dn)
    (u1 := m₀ + 1 + 1 * Dn) (v1 := r₀ + 1 - 1 * Dn) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have he : m₀ + 1 + s * Dn - (m₀ + 1 + 1 * Dn) = (s - 1) * Dn := by
    rw [Nat.sub_mul]; omega
  rw [he, one_mul] at key
  rw [one_mul]
  have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right key hZ.le) hμ0
  calc μ * (T1 b X lam (m₀ + 1 + s * Dn) (r₀ + 1 - s * Dn) / Z) -
        μ * (T1 b X lam (m₀ + 1 + t * Dn) (r₀ + 1 - t * Dn) / Z)
      = μ * ((T1 b X lam (m₀ + 1 + s * Dn) (r₀ + 1 - s * Dn) -
          T1 b X lam (m₀ + 1 + t * Dn) (r₀ + 1 - t * Dn)) / Z) := by ring
    _ ≤ _ := h2
    _ = _ := by ring

end SymX

section SeedX

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge MassGapBridge.Public YangMillsMassGap.PublicBridge MassGapBridge.Slab
  MassGapBridge.Replica MassGapBridge.TransferKernel YangMillsMassGap.R5 HB092 R4C YangMills.Wilson

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g} {m : ℕ}

open Classical in
set_option maxHeartbeats 4000000 in
theorem smear_phi_seed_X (hT : WilsonTrajectory B C) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hseed : RectangularSeedAt C ℓ) (D : Wilson.WilsonData B C) (hreg : WilsonRegularity C)
    (st : C.Token → Finset (Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    (labL labR : Fin (m + 1) → C.Token)
    (hlab : ∀ i, labL i = D.starToken (labR (Fin.rev i))) (k : ℕ)
    (hkL : ∀ i, ∀ z ∈ st (labL i), |z timeAxis| ≤ (k : ℤ))
    (hkR : ∀ j, ∀ z ∈ st (labR j), |z timeAxis| ≤ (k : ℤ))
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (F : Points (m + 1 + (m + 1)) → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) (f : Fin (m + 1 + (m + 1)) → TestFunction)
    (hFf : F = tensorTest f)
    (hf : ∀ i, f (Fin.castAdd (m + 1) i) = conjugateTest (f (Fin.natAdd (m + 1) (Fin.rev i))))
    {ε R : ℝ} (hε : 0 < ε) (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R) :
    ∀ᶠ p in atTop, 2 * ℓ ≤ ((C.period p : ℕ+) : ℕ) → ∀ᶠ N : ℕ in atTop,
      ∀ (hβ : 0 ≤ C.beta N p) {M1 m₀ r₀ K0 S : ℕ} (hr₀ : 1 ≤ r₀)
      (hl : C.period p * C.denominator N = lw r₀ (M1 + ((m₀ + (M1 + 1)) + 1)))
      (hsym : 2 * K0 = 2 * M1 + m₀ + 3)
      (hK0 : R * ((C.denominator N : ℕ) : ℝ) + k ≤ K0)
      (hM1 : (K0 : ℝ) + k ≤ M1 + 1 + ε * ((C.denominator N : ℕ) : ℝ))
      (hm0 : ((M1 + m₀ + 2 + k : ℕ) : ℝ) ≤ K0 + ε * ((C.denominator N : ℕ) : ℝ))
      (hup : (K0 : ℝ) + R * ((C.denominator N : ℕ) : ℝ) + k ≤ ((2 * M1 + m₀ + 3 : ℕ) : ℝ))
      (hwrap : 2 * ((R + S) * ((C.denominator N : ℕ) : ℝ)) <
        (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ))
      (hS : S * C.denominator N < r₀),
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g (C.period p * C.denominator N).val))
      (lam : ι → ℝ) (j0 : ι)
      (X : SliceSpace g (C.period p * C.denominator N).val →L[ℂ]
        SliceSpace g (C.period p * C.denominator N).val),
      (∀ i, normalizedTransfer g (C.period p * C.denominator N).val hβ (b i) = (lam i : ℂ) • b i) ∧
      lam j0 = 1 ∧ Spec lam ∧
      (∀ (KR : ℝ) (hKR : ∀ V, ‖sobs C N p labR (fun x => psiR G f 0 (fun i => C.place N p (x i)))
            (tvecP _ (r₀ + K0)) V‖ ≤ KR),
        X = Slab.HB104.hat ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ hβ
          (measurable_obsAt g _ (measurable_sobs C hreg N p labR
            (fun x => psiR G f 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
            (r₀ + (M1 + 1 + (m₀ + 1))) (m := M1)) (fun _ => hKR _)) ∧
      (∀ s : ℕ, s ≤ S → ∀ hs : (0 : ℝ) ≤ s,
        C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc hs) =
          (C.mesh N : ℂ) ^ (4 * (m + 1 + (m + 1))) *
            ((T1 b X lam (m₀ + 1 + s * C.denominator N) (r₀ + 1 - s * C.denominator N) /
              Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) : ℝ) : ℂ)) ∧
      (∀ s t : ℕ, 1 ≤ s → s ≤ t → t ≤ S →
          ∀ (hs : (0 : ℝ) ≤ s) (ht : (0 : ℝ) ≤ t) (h1 : (0 : ℝ) ≤ ((1 : ℕ) : ℝ)),
            (C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc hs)).re -
                (C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc ht)).re ≤
              Real.exp (-(gapTarget ℓ * ((s : ℝ) - 1))) *
                  (C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc h1)).re +
                C.mesh N ^ (4 * (m + 1 + (m + 1))) *
                  ((∑' q, thPart b lam X j0 (m₀ + 1 + C.denominator N)
                      (r₀ + 1 - C.denominator N) q) /
                    Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)))) ∧
      0 ≤ Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) - 1 ∧
      Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) - 1 ≤
        (1 / 39) * Real.exp (-(gapTarget ℓ * ((C.period p : ℕ+) : ℕ))) ∧
      (1 ≤ S → ∀ l uA vA : ℕ, 2 * (r₀ + 1 - C.denominator N) = l + (uA + vA) →
        2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1) ≤ l → 2 ≤ uA →
        C.mesh N ^ (4 * (m + 1 + (m + 1))) *
            ((∑' q, thPart b lam X j0 (m₀ + 1 + C.denominator N) (r₀ + 1 - C.denominator N) q) /
              Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1))) ≤
          √((Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) - 1) *
            ((C.mesh N ^ (4 * (m + 1 + (m + 1)))) ^ 2 * (∑' i, lam i ^ uA *
              RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint X *
                  normalizedTransfer g (C.period p * C.denominator N).val hβ ^
                    (m₀ + 1 + C.denominator N) * X) (b i))
                ((normalizedTransfer g (C.period p * C.denominator N).val hβ ^ vA)
                  ((ContinuousLinearMap.adjoint X *
                    normalizedTransfer g (C.period p * C.denominator N).val hβ ^
                      (m₀ + 1 + C.denominator N) * X) (b i))))) /
              Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1))))) := by
  have hOS := smear_phi_one_sided_X D hreg st hst labL labR hlab k hkL hkR G hG hGc hGg F hF hFc f
    hFf hf hε hb
  filter_upwards [transferKernel_of_seed hT hℓ hseed] with p hp hper
  filter_upwards [hp hper, hOS] with N hKP hN
  intro hβ M1 m₀ r₀ K0 S hr₀ hl hsym hK0 hM1 hm0 hup hwrap hS
  obtain ⟨ι, b, lam, j0, X, hK, h1, hlam, hX, hfam, hone⟩ :=
    hN p hβ hr₀ hl hsym hK0 hM1 hm0 hup hwrap hS
  have hLv : (C.period p * C.denominator N).val = r₀ + (M1 + ((m₀ + (M1 + 1)) + 1) + 2) :=
    congrArg PNat.val hl
  have hside : SeedPublic.side C N p = (C.period p * C.denominator N).val := rfl
  have hidx : 2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1) = SeedPublic.side C N p := by
    rw [hside, hLv]; ring
  have hK' : ∀ i, kernelAt hT N p (b i) = (lam i : ℂ) • b i := hK
  have hgap := gap_of_package hT hKP b lam hK' h1
  have hZ := Zs_side_of_package hT hKP (by rw [← hidx]; omega) b lam hK'
  have hDpos : (0 : ℝ) < ((C.denominator N : ℕ) : ℝ) := by exact_mod_cast (C.denominator N).pos
  have hmesh : 0 < C.mesh N := by
    have h := HB093.mesh_mul_den (C := C) N
    rcases lt_or_ge 0 (C.mesh N) with hc | hc
    · exact hc
    · have : C.mesh N * ((C.denominator N).val : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc hDpos.le
      linarith
  have hsK : (normalizedTransfer g (C.period p * C.denominator N).val hβ).IsSymmetric :=
    normalize_isSymmetric (YangMillsMassGap.R5.transferOp_isSymmetric hβ) _
  refine ⟨ι, b, lam, j0, X, hK, h1, hlam, hX, hfam, fun s t hs1 hst htS hs ht h1' => ?_, ?_, ?_, ?_⟩
  · have h := hone _ (Real.exp_pos _).le hgap s t hs1 hst htS hs ht h1'
    have e : (((s - 1 : ℕ)) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs1, Nat.cast_one]
    rw [HB093.pow_rate_nat, e] at h
    exact h
  · rw [hidx]; exact hZ.1
  · rw [hidx]; exact hZ.2
  · intro hS1 l uA vA hA2 hnl huA
    have hD : C.denominator N * 1 ≤ C.denominator N * S := Nat.mul_le_mul_left _ hS1
    have hv1 : 2 ≤ r₀ + 1 - C.denominator N := by
      have : S * C.denominator N = C.denominator N * S := Nat.mul_comm _ _
      omega
    exact thermal_ref_normalized b hlam hsK hK X h1 (u1 := m₀ + 1 + C.denominator N) hv1 hA2
      (by omega) hnl huA (pow_nonneg hmesh.le _)


end SeedX

end HB097
