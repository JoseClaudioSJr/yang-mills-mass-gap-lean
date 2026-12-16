import HB114X
import HB114SeedData

/-! # HB-114 errata, item 2: `smear_phi_seed_X` pointwise in `p ∈ Π`

Verbatim copy of `smear_phi_seed_X` with the spectral package `transferKernel_of_seedData`
(`SeedData`, `p ∈ Π`, `2ℓ_* ≤ P_p`, `∀ᶠ N`) in place of `transferKernel_of_seed`
(`RectangularSeedAt`). -/

set_option autoImplicit false

noncomputable section

namespace HB097

section SeedDataX

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge MassGapBridge.Public YangMillsMassGap.PublicBridge MassGapBridge.Slab
  MassGapBridge.Replica MassGapBridge.TransferKernel YangMillsMassGap.R5 HB092 R4C YangMills.Wilson

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g} {m : ℕ}

open Classical in
set_option maxHeartbeats 4000000 in
theorem smear_phi_seedData_X (hT : WilsonTrajectory B C) (Sd : SeedPublic.SeedData C) {p : ℕ}
    (hpS : p ∈ Sd.Pi) (hper : 2 * Sd.ell ≤ (C.period p).val) (D : Wilson.WilsonData B C) (hreg : WilsonRegularity C)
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
    ∀ᶠ N : ℕ in atTop,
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
              Real.exp (-(gapTarget Sd.ell * ((s : ℝ) - 1))) *
                  (C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc h1)).re +
                C.mesh N ^ (4 * (m + 1 + (m + 1))) *
                  ((∑' q, thPart b lam X j0 (m₀ + 1 + C.denominator N)
                      (r₀ + 1 - C.denominator N) q) /
                    Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)))) ∧
      0 ≤ Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) - 1 ∧
      Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) - 1 ≤
        (1 / 39) * Real.exp (-(gapTarget Sd.ell * ((C.period p : ℕ+) : ℕ))) ∧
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
  filter_upwards [Filter.eventually_ge_atTop (Sd.N0 p), hOS] with N hN0 hN
  have hKP := TransferKernel.transferKernel_of_seedData hT Sd hpS hper hN0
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


end SeedDataX

end HB097
