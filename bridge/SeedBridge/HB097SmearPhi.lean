import HB097Lat

/-! # HB-097 A: `smear_phi_family` — the lattice smear of `φ_s` is `corrMix` with fixed `X`, `Y`

On a torus of side `l = lw r₀ (M₁ + ((m₀ + (M₁+1)) + 1))`, with the physical geometry of
`φ_s` (left block at physical times `[−R, −ε]`, right block at `[s+ε, s+R]`, stencils of time
radius `k`), for every integer `s ≤ S`:

  `smear(φ_s) = mesh^{4n} · (corrMix X Y (M₁+1) (m₀+1+sD) (r₀+1−sD) + mixTr X Y (M₁+1) (m₀+1) (r₀+1))`

with `X`, `Y` and the spectral data **independent of `s`**, and the additive term `mixTr`
independent of `s`. No `c′` and no profile `h`. -/

set_option autoImplicit false

noncomputable section

namespace HB097

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge MassGapBridge.Public YangMillsMassGap.PublicBridge MassGapBridge.Slab
  MassGapBridge.Replica MassGapBridge.TransferKernel YangMillsMassGap.R5 HB092 R4C

section Geom

/-- Window of a shifted stencil site, from integer bounds. -/
theorem win_val {n : ℕ} [NeZero n] (z : ℤ) (y : ZMod n) (a : ℤ) (ha : (a : ZMod n) = y) (c : ℕ)
    (lo hi : ℕ) (h0 : 0 ≤ z + a + c) (hlo : (lo : ℝ) ≤ (z : ℝ) + a + c)
    (hhi : (z : ℝ) + a + c ≤ hi) (hn : hi < n) :
    lo ≤ ((z : ZMod n) + (y + (c : ZMod n))).val ∧ ((z : ZMod n) + (y + (c : ZMod n))).val ≤ hi := by
  have e : (z : ZMod n) + (y + (c : ZMod n)) = ((z + a + c : ℤ) : ZMod n) := by
    rw [← ha]; push_cast; ring
  rw [e]
  exact HB094.val_bounds _ h0 lo hi (by push_cast; exact hlo) (by push_cast; exact hhi) hn

end Geom

section Main

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

theorem valMinAbs_bounds_of_time {N p : ℕ} (y : Site (C.period p * C.denominator N)) {lo hi : ℝ}
    (h1 : lo ≤ time (C.place N p y)) (h2 : time (C.place N p y) ≤ hi) :
    lo * ((C.denominator N : ℕ) : ℝ) ≤ ((y timeAxis).valMinAbs : ℝ) ∧
      ((y timeAxis).valMinAbs : ℝ) ≤ hi * ((C.denominator N : ℕ) : ℝ) := by
  have hD0 : 0 < ((C.denominator N : ℕ) : ℝ) := by exact_mod_cast (C.denominator N).pos
  have hmD : C.mesh N * ((C.denominator N : ℕ) : ℝ) = 1 := HB093.mesh_mul_den N
  rw [time_place_val] at h1 h2
  have e : ((y timeAxis).valMinAbs : ℝ) =
      (C.mesh N * ((y timeAxis).valMinAbs : ℝ)) * ((C.denominator N : ℕ) : ℝ) := by
    rw [mul_comm (C.mesh N), mul_assoc, hmD, mul_one]
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right h1 hD0.le, mul_le_mul_of_nonneg_right h2 hD0.le⟩

set_option maxHeartbeats 4000000 in
/-- **A (lattice, fixed `N`, `p`).** -/
theorem smear_phi_family_adj (D : Wilson.WilsonData B C) (hreg : WilsonRegularity C)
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
  obtain ⟨ι, b, lam, j0, X, Y, hK, h1, hlam, hadj, hfam⟩ :=
    family_corrMix_adj D hreg st hst hr₀ N p hβ hl labL labR wL wR c₀ hsL hsR
  refine ⟨hsL, ι, b, lam, j0, X, Y, hK, h1, hlam, hadj, fun s hsS hs => ?_⟩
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

set_option maxHeartbeats 4000000 in
/-- **A (lattice, fixed `N`, `p`)**, original statement (kept). -/
theorem smear_phi_family (D : Wilson.WilsonData B C) (hreg : WilsonRegularity C)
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
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g (C.period p * C.denominator N).val))
      (lam : ι → ℝ) (j0 : ι)
      (X Y : SliceSpace g (C.period p * C.denominator N).val →L[ℂ]
        SliceSpace g (C.period p * C.denominator N).val),
      (∀ i, normalizedTransfer g (C.period p * C.denominator N).val hβ (b i) = (lam i : ℂ) • b i) ∧
      lam j0 = 1 ∧ Spec lam ∧
      ∀ s : ℕ, s ≤ S → ∀ hs : (0 : ℝ) ≤ s,
        C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc hs) =
          (C.mesh N : ℂ) ^ (4 * (m + 1 + (m + 1))) *
            (HB096.corrMix b (lam := lam) X Y (M1 + 1) (m₀ + 1 + s * C.denominator N)
                (r₀ + 1 - s * C.denominator N) +
              mixTr b (lam := lam) X Y (M1 + 1) (m₀ + 1) (r₀ + 1)) := by
  obtain ⟨-, ι, b, lam, j0, X, Y, hK, h1, hlam, -, hfam⟩ :=
    smear_phi_family_adj D hreg st hst labL labR k hkL hkR G hG hGc hGg F hF hFc f hFf hε hb N p hβ
      hr₀ hl hK0 hM1 hm0 hup hwrap hS
  exact ⟨ι, b, lam, j0, X, Y, hK, h1, hlam, hfam⟩

end Main

end HB097
