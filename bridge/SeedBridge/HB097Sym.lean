import HB097Pair
import HB097OneSided

/-! # HB-107 (1): the symmetric wrapper — one operator `X`, the φ_s smear is `T₁(X) / Z`

For the reflection-paired word (`labL i = ⋆ labR (rev i)`, left tests = conjugated right tests
reversed) and the symmetric geometry `2K0 = 2M₁ + m₀ + 3`, eventually in `N`, the operators of
`smear_phi_family_adj` satisfy `A_L† = A_R` (`left_adjoint_eq_right`), hence `Y = X`, and

`smear(φ_s) = mesh^{4n} · T₁(X)(m₀+1+sD, r₀+1−sD) / Z_{2(M₁+1)+(m₀+1)+(r₀+1)}`  for `s ≤ S`.

`X` does not depend on `s` (it is fixed before the quantifier on `s`), nor on `S` beyond the
geometric hypotheses. -/

set_option autoImplicit false

noncomputable section

namespace HB097

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C HB092
open MassGapBridge.Slab MassGapBridge.Public YangMillsMassGap.PublicBridge
open MassGapBridge.Replica MassGapBridge.TransferKernel YangMillsMassGap.R5

section Sym

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g} {m : ℕ}

set_option maxHeartbeats 4000000 in
/-- **Symmetric wrapper.** -/
theorem smear_phi_sym (D : Wilson.WilsonData B C) (hreg : WilsonRegularity C)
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
      ∀ s : ℕ, s ≤ S → ∀ hs : (0 : ℝ) ≤ s,
        C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc hs) =
          (C.mesh N : ℂ) ^ (4 * (m + 1 + (m + 1))) *
            ((T1 b X lam (m₀ + 1 + s * C.denominator N) (r₀ + 1 - s * C.denominator N) /
              Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) : ℝ) : ℂ) := by
  refine (left_adjoint_eq_right D hreg st hst labL labR hlab G f hf hε hb).mono fun N hN => ?_
  intro p hβ M1 m₀ r₀ K0 S hr₀ hl hsym hK0 hM1 hm0 hup hwrap hS
  obtain ⟨hsL, ι, b, lam, j0, X, Y, hK, h1, hlam, hadj, hfam⟩ :=
    smear_phi_family_adj D hreg st hst labL labR k hkL hkR G hG hGc hGg F hF hFc f hFf hε hb N p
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
  refine ⟨ι, b, lam, j0, Y, hK, h1, hlam, fun s hsS hs => ?_⟩
  have hdd : s * C.denominator N < r₀ := lt_of_le_of_lt (Nat.mul_le_mul_right _ hsS) hS
  rw [hfam s hsS hs, mixTr_congr b Y Y (M1 + 1) (u' := m₀ + 1 + s * C.denominator N)
    (v' := r₀ + 1 - s * C.denominator N) (by omega), corrMix_self_add_mixTr,
    show 2 * (M1 + 1) + (m₀ + 1 + s * C.denominator N) + (r₀ + 1 - s * C.denominator N) =
      2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1) by omega]

open Classical in
set_option maxHeartbeats 4000000 in
/-- **HB-107 (lattice, one-sided).** Eventually in `N`, on every admissible torus, for every gap
`ρ` of the normalized transfer operator and `1 ≤ s ≤ t ≤ S`:
`Re smear(φ_s) − Re smear(φ_t) ≤ ρ^{(s−1)D} Re smear(φ_1) + mesh^{4n} R₁ / Z`,
with `R₁ = Σ_{i≠j0} λᵢ^{v₁}⟪X bᵢ, K^{u₁} X bᵢ⟫` (`thPart`, `u₁ = m₀+1+D`, `v₁ = r₀+1−D`).
Only the one-sided real inequality; no absolute value. -/
theorem smear_phi_one_sided (D : Wilson.WilsonData B C) (hreg : WilsonRegularity C)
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
  refine (smear_phi_sym D hreg st hst labL labR hlab k hkL hkR G hG hGc hGg F hF hFc f hFf hf hε
    hb).mono fun N hN => ?_
  intro p hβ M1 m₀ r₀ K0 S hr₀ hl hsym hK0 hM1 hm0 hup hwrap hS
  obtain ⟨ι, b, lam, j0, X, hK, h1, hlam, hfam⟩ :=
    hN p hβ hr₀ hl hsym hK0 hM1 hm0 hup hwrap hS
  refine ⟨ι, b, lam, j0, X, hK, h1, hlam, hfam, fun ρ hρ0 hρ s t hs1 hst htS hs ht h1' => ?_⟩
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

end Sym

end HB097
