import HB114Psi

/-! # HB-114 (item 6, assembled): `Ĥ = Re smear(Ψ)` on the explicit witness

For the very `X = hat ‖T‖ (obsAt sobs_R)` of `smear_phi_seed_X`, in its eigenbasis:
`mesh^{8n} · Σᵢ λᵢ^{r+1} Re⟪C bᵢ, K^{e_v+1} C bᵢ⟫ / Z = Re smear(Ψ)` (`C = X† K^{m₀+1+D} X`),
with `Ψ = φ₁ ⊗ τ_c φ₁` fixed. Chain: `fourSlab_hasSum` (O-108 core) → `four_sobs_moment`
(`obsAt_word3` + `four_block_public`) → `smear_Psi`. Exact identity; no bound. -/

set_option autoImplicit false

noncomputable section

namespace HB114

open MeasureTheory YangMills YangMills.Wilson MassGapBridge MassGapBridge.Public
  YangMillsMassGap.PublicBridge MassGapBridge.Slab MassGapBridge.Replica
  MassGapBridge.TransferKernel HB097 HB092 R4C Set YangMills.Hierarchy
open scoped InnerProductSpace

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g} {m : ℕ}

/-- The window bounds of the two blocks of `φ_s` (verbatim from `smear_phi_family_adj`). -/
theorem sites_LR (st : C.Token → Finset (Axis → ℤ))
    (labL labR : Fin (m + 1) → C.Token) (k : ℕ)
    (hkL : ∀ i, ∀ z ∈ st (labL i), |z timeAxis| ≤ (k : ℤ))
    (hkR : ∀ j, ∀ z ∈ st (labR j), |z timeAxis| ≤ (k : ℤ))
    (G : (Fin (m + 1) → ℝ) → ℂ) (f : Fin (m + 1 + (m + 1)) → TestFunction) {ε R : ℝ} (hε : 0 < ε)
    (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R)
    (N p : ℕ) {M1 m₀ r₀ K0 : ℕ}
    (hl : C.period p * C.denominator N = lw r₀ (M1 + ((m₀ + (M1 + 1)) + 1)))
    (hK0 : R * ((C.denominator N : ℕ) : ℝ) + k ≤ K0)
    (hM1 : (K0 : ℝ) + k ≤ M1 + 1 + ε * ((C.denominator N : ℕ) : ℝ))
    (hm0 : ((M1 + m₀ + 2 + k : ℕ) : ℝ) ≤ K0 + ε * ((C.denominator N : ℕ) : ℝ))
    (hup : (K0 : ℝ) + R * ((C.denominator N : ℕ) : ℝ) + k ≤ ((2 * M1 + m₀ + 3 : ℕ) : ℝ)) :
    (∀ s ∈ sobsSites C N p st labL (fun x => psiL G f (fun i => C.place N p (x i)))
        (tvecP _ (r₀ + K0)), r₀ ≤ (s timeAxis).val ∧ (s timeAxis).val ≤ r₀ + M1 + 1) ∧
    (∀ s ∈ sobsSites C N p st labR (fun x => psiR G f 0 (fun i => C.place N p (x i)))
        (tvecP _ (r₀ + K0)), r₀ + (M1 + 1 + (m₀ + 1)) ≤ (s timeAxis).val) := by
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
  exact ⟨hsL, hsR⟩

/-- `A_L† = A_R` at the level of `hat` (real normalization). -/
theorem hat_adjoint_of {d : ℕ} {Gr : YangMillsMassGap.G5A.UGroup d} {S : Fin 3 → ℕ}
    [∀ k, NeZero (S k)] {μ₀ β : ℝ} (hβ : 0 ≤ β) {mm : ℕ}
    {FL FR : SlabObs Gr S mm → ℂ} (hFL : Measurable FL) (hFR : Measurable FR) {cL cR : ℝ}
    (hcL : ∀ x, ‖FL x‖ ≤ cL) (hcR : ∀ x, ‖FR x‖ ≤ cR)
    (h : ContinuousLinearMap.adjoint (slabOpC hβ hFL hcL) = slabOpC hβ hFR hcR) :
    ContinuousLinearMap.adjoint (Slab.HB104.hat μ₀ hβ hFR hcR) = Slab.HB104.hat μ₀ hβ hFL hcL := by
  unfold Slab.HB104.hat
  rw [LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal, ← h, ContinuousLinearMap.adjoint_adjoint]

theorem shift2 (l : ℕ+) (c₀ : Site l) (r₀ r M1 m₀ e Dn : ℕ) (he : e = m₀ + Dn) :
    c₀ + (tvecN l (r₀ + (M1 + 1 + (m₀ + 1))) - tvecN l (r + (M1 + 1 + (e + 1)))) =
      c₀ + (tvecN l r₀ - tvecN l r) + tvecP l (1 * Dn) := by
  rw [show r + (M1 + 1 + (e + 1)) = (r + (M1 + 1 + (m₀ + 1))) + Dn by omega,
    tvecN_add l (r + (M1 + 1 + (m₀ + 1))) Dn, tvecN_add l r (M1 + 1 + (m₀ + 1)),
    tvecN_add l r₀ (M1 + 1 + (m₀ + 1)), tvecP_eq_neg, one_mul]
  abel

theorem shift3 (l : ℕ+) (c₀ : Site l) (r₀ r a₃ cD : ℕ) (h : a₃ = r + cD) :
    c₀ + (tvecN l r₀ - tvecN l a₃) = c₀ + (tvecN l r₀ - tvecN l r) + tvecP l cD := by
  rw [h, tvecN_add l r cD, tvecP_eq_neg]
  abel

theorem shift4 (l : ℕ+) (c₀ : Site l) (r₀ r M1 m₀ a₄ cD Dn : ℕ)
    (h : a₄ = (r + (M1 + 1 + (m₀ + 1))) + (cD + Dn)) :
    c₀ + (tvecN l (r₀ + (M1 + 1 + (m₀ + 1))) - tvecN l a₄) =
      c₀ + (tvecN l r₀ - tvecN l r) + tvecP l (cD + Dn) := by
  rw [h, tvecN_add l (r + (M1 + 1 + (m₀ + 1))) (cD + Dn), tvecN_add l r (M1 + 1 + (m₀ + 1)),
    tvecN_add l r₀ (M1 + 1 + (m₀ + 1)), tvecP_eq_neg]
  abel

set_option maxHeartbeats 8000000 in
/-- **Item 6: `Ĥ = Re smear(Ψ)`** for the explicit `X` (fixed `N`, `p`). -/
theorem Hhat_eq_smear (D : WilsonData B C) (hreg : WilsonRegularity C)
    (st : C.Token → Finset (Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    (labL labR : Fin (m + 1) → C.Token)
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (F : Points (m + 1 + (m + 1)) → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) (f : Fin (m + 1 + (m + 1)) → TestFunction)
    (hFf : F = tensorTest f) {ε R : ℝ} (hε : 0 < ε)
    (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R) (c : ℕ) (hc : 1 + 2 * R < c)
    (N p : ℕ) (hβ : 0 ≤ C.beta N p) {M1 m₀ r₀ K0 ev r : ℕ}
    (hl : C.period p * C.denominator N = lw r₀ (M1 + ((m₀ + (M1 + 1)) + 1)))
    (hl4 : C.period p * C.denominator N = lw r
      (((M1 + ((m₀ + C.denominator N) + 1)) + (M1 + 1)) +
        ((ev + (((M1 + ((m₀ + C.denominator N) + 1)) + (M1 + 1)) + 1)) + 1)))
    (hcD : ((M1 + ((m₀ + C.denominator N) + 1)) + (M1 + 1)) + 1 + (ev + 1) = c * C.denominator N)
    (hr : 1 ≤ r)
    (hsL : ∀ s ∈ sobsSites C N p st labL (fun x => psiL G f (fun i => C.place N p (x i)))
        (tvecP _ (r₀ + K0)), r₀ ≤ (s timeAxis).val ∧ (s timeAxis).val ≤ r₀ + M1 + 1)
    (hsR : ∀ s ∈ sobsSites C N p st labR (fun x => psiR G f 0 (fun i => C.place N p (x i)))
        (tvecP _ (r₀ + K0)), r₀ + (M1 + 1 + (m₀ + 1)) ≤ (s timeAxis).val)
    (hw : 2 * ((R + (c + 1 : ℕ)) * ((C.denominator N : ℕ) : ℝ)) <
      (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ))
    {KL KR : ℝ}
    (hKL : ∀ V, ‖sobs C N p labL (fun x => psiL G f (fun i => C.place N p (x i)))
      (tvecP _ (r₀ + K0)) V‖ ≤ KL)
    (hKR : ∀ V, ‖sobs C N p labR (fun x => psiR G f 0 (fun i => C.place N p (x i)))
      (tvecP _ (r₀ + K0)) V‖ ≤ KR)
    (hadj : ContinuousLinearMap.adjoint
          (slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labL
            (fun x => psiL G f (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))) r₀ (m := M1))
            (fun _ => hKL _)) =
        slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labR
            (fun x => psiR G f 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
            (r₀ + (M1 + 1 + (m₀ + 1))) (m := M1)) (fun _ => hKR _))
    {ι : Type} (b : HilbertBasis ι ℂ (SliceSpace g (C.period p * C.denominator N).val))
    (lam : ι → ℝ) {j0 : ι}
    (hK : ∀ i, normalizedTransfer g (C.period p * C.denominator N).val hβ (b i) = (lam i : ℂ) • b i)
    (h1 : lam j0 = 1) (hlam : Spec lam) :
    (C.mesh N ^ (4 * (m + 1 + (m + 1)))) ^ 2 * (∑' i, lam i ^ (r + 1) *
        RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint (Slab.HB104.hat
              ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ hβ
              (measurable_obsAt g _ (measurable_sobs C hreg N p labR
                (fun x => psiR G f 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
                (r₀ + (M1 + 1 + (m₀ + 1))) (m := M1)) (fun _ => hKR _)) *
            normalizedTransfer g (C.period p * C.denominator N).val hβ ^
              (m₀ + 1 + C.denominator N) * Slab.HB104.hat
              ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ hβ
              (measurable_obsAt g _ (measurable_sobs C hreg N p labR
                (fun x => psiR G f 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
                (r₀ + (M1 + 1 + (m₀ + 1))) (m := M1)) (fun _ => hKR _)) (b i))
          ((normalizedTransfer g (C.period p * C.denominator N).val hβ ^ (ev + 1))
            ((ContinuousLinearMap.adjoint (Slab.HB104.hat
              ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ hβ
              (measurable_obsAt g _ (measurable_sobs C hreg N p labR
                (fun x => psiR G f 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
                (r₀ + (M1 + 1 + (m₀ + 1))) (m := M1)) (fun _ => hKR _)) *
              normalizedTransfer g (C.period p * C.denominator N).val hβ ^
                (m₀ + 1 + C.denominator N) * Slab.HB104.hat
              ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ hβ
              (measurable_obsAt g _ (measurable_sobs C hreg N p labR
                (fun x => psiR G f 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
                (r₀ + (M1 + 1 + (m₀ + 1))) (m := M1)) (fun _ => hKR _)) (b i))))) /
      Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) =
    (C.smear N p (Fin.append (Fin.append labL labR) (Fin.append labL labR))
      (Psi G hG hGc hGg F hF hFc hε hb c hc)).re := by
  set Dn := ((C.denominator N : ℕ+) : ℕ) with hDn
  have hLv : (C.period p * C.denominator N).val = r₀ + (M1 + ((m₀ + (M1 + 1)) + 1) + 2) :=
    congrArg PNat.val hl
  have hLv4 : (C.period p * C.denominator N).val = r + ((((M1 + ((m₀ + Dn) + 1)) + (M1 + 1)) +
      ((ev + (((M1 + ((m₀ + Dn) + 1)) + (M1 + 1)) + 1)) + 1)) + 2) := congrArg PNat.val hl4
  have hn : 2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1) = (C.period p * C.denominator N).val := by omega
  have hKs : (normalizedTransfer g (C.period p * C.denominator N).val hβ).IsSymmetric :=
    normalize_isSymmetric (YangMillsMassGap.R5.transferOp_isSymmetric hβ) _
  have hKs' : ∀ x y, inner ℂ (normalizedTransfer g (C.period p * C.denominator N).val hβ x) y =
      inner ℂ x (normalizedTransfer g (C.period p * C.denominator N).val hβ y) := fun x y => hKs x y
  -- the trace of `K^n` is `Z`
  have hZ : HasSum (fun i => inner ℂ (b i)
      ((normalizedTransfer g (C.period p * C.denominator N).val hβ ^
        (C.period p * C.denominator N).val) (b i)))
      ((Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) : ℝ) : ℂ) := by
    rw [hn]
    have hs := (hlam.summable (C.period p * C.denominator N).val (by omega)).hasSum
    refine (Complex.hasSum_ofReal.2 hs).congr_fun fun i => ?_
    rw [HB097P.inner_basis_pow b _ lam hKs' hK, TransferKernel.inner_self_basis, mul_one]
  obtain ⟨KL', hKL'⟩ := exists_bound_sobs C hreg N p labL
    (fun x => psiL G f (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))
  have hadj' := hat_adjoint_of (μ₀ := ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖) hβ
    _ _ (fun _ => hKL _) (fun _ => hKR _) hadj
  have hfs := fourSlab_hasSum b hβ lam hK hKs _ _ (fun _ => hKL _) (fun _ => hKR _) hadj'
    (m₀ + Dn) ev r (M := (C.period p * C.denominator N).val) (by omega) hZ
  rw [show m₀ + 1 + Dn = m₀ + Dn + 1 by omega]
  refine (congrArg (fun z => (C.mesh N ^ (4 * (m + 1 + (m + 1)))) ^ 2 * z /
    Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1))) hfs.tsum_eq).trans ?_
  -- the Wilson moment of the thermal word
  have hmom := four_sobs_moment D hreg st hst (e := m₀ + Dn) (ev := ev) N p hβ labL labR
    (fun x => psiL G f (fun i => C.place N p (x i)))
    (fun x => psiR G f 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)) hl hl4 hr hsL hsR
  rw [shift2 _ _ r₀ r M1 m₀ (m₀ + Dn) Dn rfl,
    shift3 _ _ r₀ r (r + (((M1 + (m₀ + Dn + 1)) + (M1 + 1)) + 1 + (ev + 1))) (c * Dn) (by omega),
    shift4 _ _ r₀ r M1 m₀ (r + (((M1 + (m₀ + Dn + 1)) + (M1 + 1)) + 1 + (ev + 1)) +
      (M1 + 1 + (m₀ + Dn + 1))) (c * Dn) Dn (by omega)] at hmom
  have hsm := smear_Psi D hreg G hG hGc hGg F hF hFc f hFf hε hb c hc N p hβ labL labR
    (tvecP _ (r₀ + K0) + (tvecN _ r₀ - tvecN _ r)) hw
  rw [show (c + 1) * Dn = c * Dn + Dn by ring] at hsm
  rw [hsm, ← hmom]
  have hZ0 : 0 < Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) := Zs_pos hlam h1 (by omega)
  rw [Complex.re_ofReal_mul, show (C.mesh N : ℂ) ^ (4 * (m + 1 + (m + 1) + (m + 1 + (m + 1)))) =
      (((C.mesh N ^ (4 * (m + 1 + (m + 1)))) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul]
  field_simp
  rfl

end HB114
