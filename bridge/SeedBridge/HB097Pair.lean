import HB097Refl

/-! # HB-105 B3 (P1): reflection pairing of the two factors of `φ_s`

For the reflection-paired joint test (`jWord = adj(u)ʳᵉᵛ ++ u`) the left tests are the pointwise
conjugates of the right tests in reversed order. Since `mfac` integrates out the time coordinate,
`ψ_L(xL) = conj ψ_{R,0}(yR)` whenever `yR k` is the time mirror of `xL (rev k)`. -/

set_option autoImplicit false

noncomputable section

namespace HB097

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C HB092

section P1

variable {m : ℕ}

theorem mfac_conj (f : TestFunction) (q : Spacetime) :
    mfac (conjugateTest f) q = (starRingEnd ℂ) (mfac f q) := by
  unfold mfac
  rw [← integral_conj]
  rfl

/-- `mfac` only sees the spatial position. -/
theorem mfac_congr_space (f : TestFunction) {q q' : Spacetime}
    (h : ∀ i, i ≠ timeAxis → q i = q' i) : mfac f q' = mfac f q := by
  have e : q' = q + EuclideanSpace.single timeAxis (q' timeAxis - q timeAxis) := by
    ext i
    by_cases hi : i = timeAxis
    · subst hi; simp
    · simp [EuclideanSpace.single_apply, hi, h i hi]
  rw [e, mfac_add_time]

/-- **Pairing of the factors.** If the left tests are the conjugated right tests in reverse order
and `yR k` is the mirror of `xL (rev k)` (same spatial position, opposite time), then
`ψ_L(xL) = conj ψ_{R,0}(yR)`. -/
theorem psiL_eq_conj_psiR (G : (Fin (m + 1) → ℝ) → ℂ) (f : Fin (m + 1 + (m + 1)) → TestFunction)
    (hf : ∀ i, f (Fin.castAdd (m + 1) i) = conjugateTest (f (Fin.natAdd (m + 1) (Fin.rev i))))
    (xL yR : Fin (m + 1) → Spacetime)
    (ht : ∀ k, time (yR k) = -time (xL (Fin.rev k)))
    (hs : ∀ k, ∀ i, i ≠ timeAxis → yR k i = xL (Fin.rev k) i) :
    psiL G f xL = (starRingEnd ℂ) (psiR G f 0 yR) := by
  unfold psiL psiR
  rw [map_mul, map_prod]
  have hG : (fun j => -time (xL (Fin.rev j))) = fun k => time (yR k) - 0 :=
    funext fun k => by rw [ht, sub_zero]
  rw [hG]
  congr 1
  rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Fin.revPerm_apply, hf, mfac_conj, Fin.rev_rev]
  congr 1
  exact mfac_congr_space _ fun i hi => (hs k i hi)

end P1


/-! ## P2. The joint test of the paired word -/

section P2

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
  (u : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : u.length = m + 1)

/-- The test functions of the joint word `adj(u)ʳᵉᵛ ++ u`, indexed by `Fin (m+1+(m+1))`. -/
def fJ : Fin (m + 1 + (m + 1)) → TestFunction :=
  fun j => wTests (jWord u u (A := T.theory)) (Fin.cast (R4H.hN u hl).symm j)

theorem Fj_eq_tensor : R4F.Fj u hl (T := T) = tensorTest (fJ u hl) := rfl

/-- Left tests are the conjugated right tests, in reversed order. -/
theorem fJ_left (i : Fin (m + 1)) :
    fJ u hl (Fin.castAdd (m + 1) i) =
      conjugateTest (fJ u hl (Fin.natAdd (m + 1) (Fin.rev i))) := by
  obtain ⟨i, hi⟩ := i
  have e : Fin.natAdd (m + 1) (Fin.rev ⟨i, hi⟩) = ⟨m + 1 + (m - i), by omega⟩ :=
    Fin.ext (by simp only [Fin.natAdd, Fin.val_rev]; omega)
  rw [e]
  simp only [fJ, wTests, List.get_eq_getElem, Fin.cast_mk, Fin.castAdd_mk, jWord, leftWord,
    adjWord, List.getElem_append, List.getElem_reverse, List.getElem_map, List.length_reverse,
    List.length_map]
  rw [dif_pos (by rw [hl]; exact hi), dif_neg (by rw [hl]; omega)]
  simp only [hl]
  have h : m + 1 - 1 - i = m + 1 + (m - i) - (m + 1) := by omega
  simp only [h]

end P2


/-! ## P3. Lattice pairing: the reflected left observable is the right observable -/

section P3

variable {g : GaugeGroup} {C : WilsonFamily g}

theorem timeMirror_add {l : ℕ+} (a b : Site l) :
    Wilson.timeMirror (a + b) = Wilson.timeMirror a + Wilson.timeMirror b := by
  funext i
  simp only [Wilson.timeMirror, Pi.add_apply]
  split_ifs <;> abel

theorem place_timeMirror_space (N p : ℕ) (y : Site (C.period p * C.denominator N)) (i : Axis)
    (hi : i ≠ timeAxis) : C.place N p (Wilson.timeMirror y) i = C.place N p y i := by
  simp [WilsonFamily.place, Wilson.timeMirror, hi]

theorem place_timeMirror_time (N p : ℕ) (y : Site (C.period p * C.denominator N))
    (h : 2 * (y timeAxis).val ≠ (C.period p * C.denominator N).val) :
    time (C.place N p (Wilson.timeMirror y)) = -time (C.place N p y) := by
  rw [time_place_val, time_place_val]
  simp only [Wilson.timeMirror, ↓reduceIte]
  rw [ZMod.valMinAbs_neg_of_ne_half h]
  push_cast; ring

/-- At the half period, the physical time is `l/(2D)` and the mirror fixes it. -/
theorem place_half (N p : ℕ) (y : Site (C.period p * C.denominator N))
    (h : 2 * (y timeAxis).val = (C.period p * C.denominator N).val) :
    time (C.place N p y) = (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) /
        (2 * ((C.denominator N : ℕ) : ℝ)) ∧
      time (C.place N p (Wilson.timeMirror y)) = time (C.place N p y) := by
  haveI : NeZero (C.period p * C.denominator N).val := ⟨(C.period p * C.denominator N).ne_zero⟩
  have hneg : -(y timeAxis) = y timeAxis := (ZMod.neg_eq_self_iff _).2 (Or.inr h)
  refine ⟨?_, ?_⟩
  · rw [time_place_val]
    have hv : (y timeAxis).valMinAbs = (y timeAxis).val := by
      rw [ZMod.valMinAbs_def_pos, if_pos (by omega)]
    rw [hv]
    have hmD : C.mesh N * ((C.denominator N : ℕ) : ℝ) = 1 := HB093.mesh_mul_den N
    have hD0 : 0 < ((C.denominator N : ℕ) : ℝ) := by exact_mod_cast (C.denominator N).pos
    have h2 : (2 : ℝ) * ((y timeAxis).val : ℝ) = (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
      exact_mod_cast h
    have hmesh : C.mesh N = 1 / ((C.denominator N : ℕ) : ℝ) := eq_div_of_mul_eq hD0.ne' hmD
    rw [hmesh, ← h2]
    field_simp
    norm_cast
  · rw [time_place_val, time_place_val]
    simp only [Wilson.timeMirror, ↓reduceIte, hneg]

variable {m : ℕ}

/-- **Weight pairing.** With `Θ(z + c₀) − b − c₀ = Θ z` (symmetric geometry) and `2RD < l`,
the reflected left weight at `x ∘ rev + c₀` is the right weight at `x`. -/
theorem wRef_psi_pair (G : (Fin (m + 1) → ℝ) → ℂ) (f : Fin (m + 1 + (m + 1)) → TestFunction)
    (hf : ∀ i, f (Fin.castAdd (m + 1) i) = conjugateTest (f (Fin.natAdd (m + 1) (Fin.rev i))))
    {ε R : ℝ} (hε : 0 < ε) (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R) (N p : ℕ)
    (hwrap : 2 * (R * ((C.denominator N : ℕ) : ℝ)) <
      (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ))
    (c₀ b : Site (C.period p * C.denominator N))
    (hcb : ∀ z, Wilson.timeMirror (z + c₀) - b - c₀ = Wilson.timeMirror z)
    (x : Fin (m + 1) → Site (C.period p * C.denominator N)) :
    wRef (fun x' => psiL G f (fun i => C.place N p (x' i))) c₀ b (fun i => x (Fin.rev i) + c₀) =
      psiR G f 0 (fun k => C.place N p (x k)) := by
  have hD0 : 0 < ((C.denominator N : ℕ) : ℝ) := by exact_mod_cast (C.denominator N).pos
  have hhalf : R < (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) /
      (2 * ((C.denominator N : ℕ) : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  simp only [wRef, mirrorEquiv, Equiv.coe_fn_symm_mk, hcb]
  by_cases hh : ∀ k, 2 * (x k timeAxis).val ≠ (C.period p * C.denominator N).val
  · rw [psiL_eq_conj_psiR G f hf _ (fun k => C.place N p (x k))
      (fun k => by simp only [Fin.rev_rev]; rw [place_timeMirror_time N p _ (hh k), neg_neg])
      (fun k i hi => by simp only [Fin.rev_rev]; rw [place_timeMirror_space N p _ i hi])]
    simp
  · push_neg at hh
    obtain ⟨k, hk⟩ := hh
    obtain ⟨h1, h2⟩ := place_half N p (x k) hk
    have hR0 : psiR G f 0 (fun k => C.place N p (x k)) = 0 := by
      unfold psiR
      by_contra hne
      have hG : (G fun j => time (C.place N p (x j)) - 0) ≠ 0 := left_ne_zero_of_mul hne
      have := (hb _ (subset_tsupport _ hG) k).2
      rw [sub_zero, h1] at this
      linarith
    have hL0 : psiL G f (fun i => C.place N p (Wilson.timeMirror (x (Fin.rev i)))) = 0 := by
      unfold psiL
      by_contra hne
      have hG : (G fun j => -time (C.place N p (Wilson.timeMirror (x (Fin.rev (Fin.rev j)))))) ≠ 0 := by
        intro h0; apply hne; rw [h0, map_zero, zero_mul]
      have := (hb _ (subset_tsupport _ hG) k).1
      simp only [Fin.rev_rev] at this
      rw [h2, h1] at this
      have : (0 : ℝ) < (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) /
          (2 * ((C.denominator N : ℕ) : ℝ)) := by positivity
      linarith
    rw [hR0, hL0, star_zero]

/-- Reindexing `y = x ∘ rev + c₀`. -/
def revShift {l : ℕ+} (n : ℕ) (c₀ : Site l) : (Fin n → Site l) ≃ (Fin n → Site l) where
  toFun x := fun i => x (Fin.rev i) + c₀
  invFun y := fun i => y (Fin.rev i) - c₀
  left_inv x := funext fun i => by simp
  right_inv y := funext fun i => by simp

/-- **Observable pairing.** If the reflected left labels are the right labels in reversed order
and the reflected left weight is the right weight (reindexed), the two smeared insertions agree. -/
theorem sobs_pair {n : ℕ} (N p : ℕ) (labJ labR : Fin n → C.Token)
    (hlab : ∀ i, labJ i = labR (Fin.rev i))
    (wJ wR : (Fin n → Site (C.period p * C.denominator N)) → ℂ)
    (c₀ : Site (C.period p * C.denominator N))
    (hw : ∀ x, wJ (fun i => x (Fin.rev i) + c₀) = wR x) :
    sobs C N p labJ wJ 0 = sobs C N p labR wR c₀ := by
  funext V
  unfold sobs
  rw [← Equiv.sum_comp (revShift n c₀)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [revShift, Equiv.coe_fn_mk, add_zero]
  rw [hw]
  congr 1
  rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Fin.revPerm_apply, hlab, Fin.rev_rev]

end P3


/-! ## P4. `A_L† = A_R`: the two blocks of `φ_s` give `X = Y` -/

section P4

open MassGapBridge.Slab MassGapBridge.Public YangMillsMassGap.PublicBridge

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g} {m : ℕ}

/-- Symmetric geometry: `Θ c₀ − b_R − c₀ = 0` when `2 K0 = 2M + m₀ + 3`. -/
theorem symm_shift (l : ℕ+) {r₀ M m₀ K0 : ℕ} (hsym : 2 * K0 = 2 * M + m₀ + 3) (z : Site l) :
    Wilson.timeMirror (z + tvecP l (r₀ + K0)) - bRefl l r₀ M m₀ - tvecP l (r₀ + K0) =
      Wilson.timeMirror z := by
  rw [timeMirror_add]
  have h0 : Wilson.timeMirror (tvecP l (r₀ + K0)) - bRefl l r₀ M m₀ - tvecP l (r₀ + K0) = 0 := by
    funext i
    simp only [Wilson.timeMirror, tvecP, bRefl, tvecN, MassGapBridge.Public.tvec, Pi.sub_apply,
      Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    by_cases hi : i = timeAxis
    · subst hi
      simp only [↓reduceIte, Pi.single_eq_same]
      have e : (2 * (r₀ + (M + 1 + (m₀ + 1))) + M + 1 : ℕ) = 2 * (r₀ + K0) + (M + 1 + (m₀ + 1)) := by
        omega
      rw [e]
      push_cast
      ring
    · simp [hi, Pi.single_eq_of_ne hi]
  calc Wilson.timeMirror z + Wilson.timeMirror (tvecP l (r₀ + K0)) - bRefl l r₀ M m₀ -
        tvecP l (r₀ + K0) =
      Wilson.timeMirror z + (Wilson.timeMirror (tvecP l (r₀ + K0)) - bRefl l r₀ M m₀ -
        tvecP l (r₀ + K0)) := by abel
    _ = Wilson.timeMirror z := by rw [h0, add_zero]

set_option maxHeartbeats 4000000 in
/-- **B3 core: `A_L† = A_R`.** For the reflection-paired word (`labL i = Θ(labR (rev i))`, left
tests = conjugated right tests reversed) with the symmetric geometry `2K0 = 2M + m₀ + 3` and
`2RD < l`, the adjoint of the left slab operator of `φ_s` is the right slab operator, eventually in
the mesh. Hence `Y = X` in `family_corrMix`/`smear_phi_family`. -/
theorem left_adjoint_eq_right (D : Wilson.WilsonData B C) (hreg : WilsonRegularity C)
    (st : C.Token → Finset (Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    (labL labR : Fin (m + 1) → C.Token)
    (hlab : ∀ i, labL i = D.starToken (labR (Fin.rev i)))
    (G : (Fin (m + 1) → ℝ) → ℂ) (f : Fin (m + 1 + (m + 1)) → TestFunction)
    (hf : ∀ i, f (Fin.castAdd (m + 1) i) = conjugateTest (f (Fin.natAdd (m + 1) (Fin.rev i))))
    {ε R : ℝ} (hε : 0 < ε) (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ (p : ℕ) (hβ : 0 ≤ C.beta N p) {r₀ M m₀ K0 : ℕ} (hr₀ : 1 ≤ r₀)
      (hl : C.period p * C.denominator N = lw r₀ (M + ((m₀ + (M + 1)) + 1)))
      (hsym : 2 * K0 = 2 * M + m₀ + 3)
      (hwrap : 2 * (R * ((C.denominator N : ℕ) : ℝ)) <
        (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ))
      (hsL : ∀ s ∈ sobsSites C N p st labL
          (fun x => psiL G f (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)),
        r₀ ≤ (s timeAxis).val ∧ (s timeAxis).val ≤ r₀ + M + 1)
      {KL KR : ℝ}
      (hKL : ∀ V, ‖sobs C N p labL (fun x => psiL G f (fun i => C.place N p (x i)))
        (tvecP _ (r₀ + K0)) V‖ ≤ KL)
      (hKR : ∀ V, ‖sobs C N p labR (fun x => psiR G f 0 (fun i => C.place N p (x i)))
        (tvecP _ (r₀ + K0)) V‖ ≤ KR),
      ContinuousLinearMap.adjoint
          (slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labL
            (fun x => psiL G f (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))) r₀ (m := M))
            (fun _ => hKL _)) =
        slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labR
            (fun x => psiR G f 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
            (r₀ + (M + 1 + (m₀ + 1))) (m := M)) (fun _ => hKR _) := by
  refine (left_adjoint_eq_refl D hreg st hst labL).mono fun N hN => ?_
  intro p hβ r₀ M m₀ K0 hr₀ hl hsym hwrap hsL KL KR hKL hKR
  have hJ : sobs C N p (fun i => D.starToken (labL i))
      (wRef (fun x => psiL G f (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))
        (bRefl (C.period p * C.denominator N) r₀ M m₀)) 0 =
      sobs C N p labR (fun x => psiR G f 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)) :=
    sobs_pair N p _ labR (fun i => by rw [hlab, D.star_involutive])
      _ _ (tvecP _ (r₀ + K0))
      (wRef_psi_pair G f hf hε hb N p hwrap _ _ (symm_shift _ hsym))
  have hK1 : ∀ V, ‖sobs C N p labL (fun x => psiL G f (fun i => C.place N p (x i)))
      (tvecP _ (r₀ + K0)) V‖ ≤ max KL KR := fun V => (hKL V).trans (le_max_left _ _)
  have hK2 : ∀ V, ‖sobs C N p (fun i => D.starToken (labL i))
      (wRef (fun x => psiL G f (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))
        (bRefl (C.period p * C.denominator N) r₀ M m₀)) 0 V‖ ≤ max KL KR := fun V => by
    rw [hJ]; exact (hKR V).trans (le_max_right _ _)
  have key := hN p hβ hr₀ hl _ _ hsL hK1 hK2
  have e1 : slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labL
      (fun x => psiL G f (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))) r₀ (m := M))
      (fun _ => hKL _) = slabOpC hβ (measurable_obsAt g _ (measurable_sobs C hreg N p labL
      (fun x => psiL G f (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))) r₀ (m := M))
      (fun _ => hK1 _) := slabOpC_congr hβ rfl _ _ _ _
  rw [e1, key]
  exact slabOpC_congr hβ (by rw [hJ]) _ _ _ _


end P4

end HB097
