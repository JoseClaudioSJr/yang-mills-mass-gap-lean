import HB114Tok

/-! # HB-114 (item 5): the four blocks of the thermal word are public insertions of `X`

The two slab observables of the explicit witness (`F_L = obsAt (sobs_L) r₀`,
`F_R = obsAt (sobs_R) (r₀ + M₁ + 1 + m₀ + 1)`) are moved, by translation of the lattice
(`obs_placeAt_add`, `sobs_add`), to the four consecutive windows of `HB108.four_block_public`;
the product of the four `sobs` is one `sobs` of the four-block word, and the Wilson moment of
`word3 (word3 F_L e F_R) e_v (word3 F_L e F_R)` is a finite sum of `finiteMoment`s. -/

set_option autoImplicit false

noncomputable section

namespace HB114

open MeasureTheory YangMills YangMills.Wilson MassGapBridge MassGapBridge.Public
  YangMillsMassGap.PublicBridge MassGapBridge.Slab HB097

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

section Move

theorem tvecN_add (l : ℕ+) (a dd : ℕ) : tvecN l (a + dd) = tvecN l a + tvecN l dd := by
  unfold tvecN
  rw [← Pi.single_add]
  congr 1
  push_cast
  ring

/-- **Window move.** -/
theorem obsAt_sobs_move (D : WilsonData B C) (N p : ℕ) {n : ℕ} (lab : Fin n → C.Token)
    (w : (Fin n → Site (C.period p * C.denominator N)) → ℂ) (c : Site (C.period p * C.denominator N))
    {a a' m : ℕ} (ha : a + (m + 2) ≤ (C.period p * C.denominator N).val)
    (ha' : a' + (m + 2) ≤ (C.period p * C.denominator N).val) :
    obsAt g _ (sobs C N p lab w c) a' (m := m) =
      obsAt g _ (sobs C N p lab w (c + (tvecN _ a' - tvecN _ a))) a (m := m) := by
  funext y
  simp only [obsAt]
  rcases le_total a a' with h | h
  · obtain ⟨dd, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [obs_placeAt_add g _ (a := a) (dd := dd) (m := m) (by omega) (sobs C N p lab w c) y,
      ← sobs_add D, tvecN_add]
    congr 2
    abel
  · obtain ⟨dd, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [obs_placeAt_add g _ (a := a') (dd := dd) (m := m) (by omega)
      (sobs C N p lab w (c + (tvecN _ a' - tvecN _ (a' + dd)))) y, ← sobs_add D, tvecN_add]
    congr 2
    abel

theorem mem_sobsSites_add {N p n : ℕ} {st : C.Token → Finset (Axis → ℤ)} {lab : Fin n → C.Token}
    {w : (Fin n → Site (C.period p * C.denominator N)) → ℂ}
    {c bb s : Site (C.period p * C.denominator N)} (hs : s ∈ sobsSites C N p st lab w (c + bb)) :
    s - bb ∈ sobsSites C N p st lab w c := by
  obtain ⟨x, hx, i, z, hz, rfl⟩ := mem_sobsSites C hs
  unfold sobsSites
  refine Finset.mem_biUnion.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩,
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨z, hz, ?_⟩⟩⟩
  abel

theorem val_move {L : ℕ} [NeZero L] (u : ZMod L) {a a' m : ℕ}
    (h : a' ≤ u.val ∧ u.val ≤ a' + m + 1) (ha : a + m + 1 < L) :
    a ≤ (u + (-(a' : ZMod L) + a)).val ∧ (u + (-(a' : ZMod L) + a)).val ≤ a + m + 1 := by
  have hu : u = ((u.val : ℕ) : ZMod L) := (ZMod.natCast_zmod_val u).symm
  have e : u + (-(a' : ZMod L) + a) = ((u.val - a' + a : ℕ) : ZMod L) := by
    rw [Nat.cast_add, Nat.cast_sub h.1, ← hu]; ring
  rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Sites follow the move.** -/
theorem sites_move {N p n : ℕ} {st : C.Token → Finset (Axis → ℤ)} {lab : Fin n → C.Token}
    {w : (Fin n → Site (C.period p * C.denominator N)) → ℂ} {c : Site (C.period p * C.denominator N)}
    {a a' m : ℕ}
    (hs : ∀ s ∈ sobsSites C N p st lab w c, a' ≤ (s timeAxis).val ∧ (s timeAxis).val ≤ a' + m + 1)
    (ha : a + m + 1 < (C.period p * C.denominator N).val) :
    ∀ s ∈ sobsSites C N p st lab w (c + (tvecN _ a' - tvecN _ a)),
      a ≤ (s timeAxis).val ∧ (s timeAxis).val ≤ a + m + 1 := by
  intro s hsm
  have h := hs _ (mem_sobsSites_add hsm)
  have e : s timeAxis = (s - (tvecN (C.period p * C.denominator N) a' -
      tvecN (C.period p * C.denominator N) a) : Site (C.period p * C.denominator N)) timeAxis +
      (-(a' : ZMod (C.period p * C.denominator N).val) + a) := by
    simp only [Pi.sub_apply, tvecN, Pi.single_eq_same]; ring
  rw [e]
  exact val_move _ h ha

end Move

section Expand

/-- Two smeared observables multiply into one, on the appended word (translation `0`). -/
theorem sobs_mul (N p : ℕ) {a b : ℕ} (la : Fin a → C.Token) (lb : Fin b → C.Token)
    (wa : (Fin a → Site (C.period p * C.denominator N)) → ℂ)
    (wb : (Fin b → Site (C.period p * C.denominator N)) → ℂ)
    (ca cb : Site (C.period p * C.denominator N)) (V : Configuration g (C.period p * C.denominator N)) :
    sobs C N p la wa ca V * sobs C N p lb wb cb V =
      sobs C N p (Fin.append la lb) (fun y => wa (fun i => y (Fin.castAdd b i) - ca) *
        wb (fun j => y (Fin.natAdd a j) - cb)) 0 V := by
  unfold sobs
  rw [Finset.sum_mul_sum, ← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]
  rw [← (Equiv.subRight (fun _ : Fin a => ca)).sum_comp]
  refine Finset.sum_congr rfl fun ya _ => ?_
  rw [← (Equiv.subRight (fun _ : Fin b => cb)).sum_comp]
  refine Finset.sum_congr rfl fun yb _ => ?_
  simp only [Equiv.subRight_apply, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right,
    Fin.prod_univ_add, add_zero, Pi.sub_apply, sub_add_cancel]
  have e1 : (ya - fun _ : Fin a => ca) = fun i => ya i - ca := rfl
  have e2 : (yb - fun _ : Fin b => cb) = fun j => yb j - cb := rfl
  rw [e1, e2]
  ring

variable (hreg : WilsonRegularity C)

include hreg in
theorem integral_sobs (N p : ℕ) (hβ : 0 ≤ C.beta N p) {n : ℕ} (lab : Fin n → C.Token)
    (w : (Fin n → Site (C.period p * C.denominator N)) → ℂ) (c : Site (C.period p * C.denominator N)) :
    ∫ V, sobs C N p lab w c V ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar =
      ∑ x, w x * C.finiteMoment N p lab (fun i => x i + c) := by
  have hint : ∀ x : Fin n → Site (C.period p * C.denominator N),
      Integrable (fun V => ∏ i, C.insertion N p (lab i) (x i + c) V)
        (wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) := by
    intro x
    obtain ⟨K, hK⟩ := exists_bound_prod_insertion g C hreg N p lab (fun i => x i + c)
    exact integrable_wilsonLaw g C hβ _ (measurable_prod_insertion g C hreg N p _ _) hK
  unfold sobs
  rw [integral_finsetSum _ fun x _ => (hint x).const_mul _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul]
  rfl

end Expand

/-- The weight of the four-block word. -/
def W4 {N p a b : ℕ} (wL : (Fin a → Site (C.period p * C.denominator N)) → ℂ)
    (wR : (Fin b → Site (C.period p * C.denominator N)) → ℂ)
    (c1 c2 c3 c4 : Site (C.period p * C.denominator N))
    (y : Fin ((a + b) + (a + b)) → Site (C.period p * C.denominator N)) : ℂ :=
  (wL (fun i => y (Fin.castAdd (a + b) (Fin.castAdd b i)) - c1) *
      wR (fun j => y (Fin.castAdd (a + b) (Fin.natAdd a j)) - c2)) *
    (wL (fun i => y (Fin.natAdd (a + b) (Fin.castAdd b i)) - c3) *
      wR (fun j => y (Fin.natAdd (a + b) (Fin.natAdd a j)) - c4))

set_option maxHeartbeats 4000000 in
/-- **Item 5: `obsAt_word3` + `four_block_public` on the explicit witness.** The Wilson moment of
the thermal word built from the very slab observables of `X` (and `X† `) is the finite sum of
four-block lattice moments. -/
theorem four_sobs_moment (D : WilsonData B C) (hreg : WilsonRegularity C)
    (st : C.Token → Finset (Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    {a b M1 m₀ r₀ e ev r : ℕ} (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (labL : Fin a → C.Token) (labR : Fin b → C.Token)
    (wL : (Fin a → Site (C.period p * C.denominator N)) → ℂ)
    (wR : (Fin b → Site (C.period p * C.denominator N)) → ℂ) (c₀ : Site (C.period p * C.denominator N))
    (hl : C.period p * C.denominator N = lw r₀ (M1 + ((m₀ + (M1 + 1)) + 1)))
    (hl4 : C.period p * C.denominator N = lw r (((M1 + (e + 1)) + (M1 + 1)) +
      ((ev + (((M1 + (e + 1)) + (M1 + 1)) + 1)) + 1)))
    (hr : 1 ≤ r)
    (hsL : ∀ s ∈ sobsSites C N p st labL wL c₀,
      r₀ ≤ (s timeAxis).val ∧ (s timeAxis).val ≤ r₀ + M1 + 1)
    (hsR : ∀ s ∈ sobsSites C N p st labR wR c₀, r₀ + (M1 + 1 + (m₀ + 1)) ≤ (s timeAxis).val) :
    Slab.wilsonMoment (C.beta N p) r
        (Slab.HB104.word3
          (Slab.HB104.word3 (obsAt g _ (sobs C N p labL wL c₀) r₀ (m := M1)) e
            (obsAt g _ (sobs C N p labR wR c₀) (r₀ + (M1 + 1 + (m₀ + 1))) (m := M1))) ev
          (Slab.HB104.word3 (obsAt g _ (sobs C N p labL wL c₀) r₀ (m := M1)) e
            (obsAt g _ (sobs C N p labR wR c₀) (r₀ + (M1 + 1 + (m₀ + 1))) (m := M1)))) =
      ∑ y, W4 wL wR (c₀ + (tvecN _ r₀ - tvecN _ r))
          (c₀ + (tvecN _ (r₀ + (M1 + 1 + (m₀ + 1))) - tvecN _ (r + (M1 + 1 + (e + 1)))))
          (c₀ + (tvecN _ r₀ - tvecN _ (r + (((M1 + (e + 1)) + (M1 + 1)) + 1 + (ev + 1)))))
          (c₀ + (tvecN _ (r₀ + (M1 + 1 + (m₀ + 1))) -
            tvecN _ (r + (((M1 + (e + 1)) + (M1 + 1)) + 1 + (ev + 1)) + (M1 + 1 + (e + 1))))) y *
        C.finiteMoment N p (Fin.append (Fin.append labL labR) (Fin.append labL labR)) y := by
  have hLv : (C.period p * C.denominator N).val = r₀ + (M1 + ((m₀ + (M1 + 1)) + 1) + 2) :=
    congrArg PNat.val hl
  have hLv4 : (C.period p * C.denominator N).val = r + ((((M1 + (e + 1)) + (M1 + 1)) +
      ((ev + (((M1 + (e + 1)) + (M1 + 1)) + 1)) + 1)) + 2) := congrArg PNat.val hl4
  set o₂ := r₀ + (M1 + 1 + (m₀ + 1)) with ho₂
  set a₂ := r + (M1 + 1 + (e + 1)) with ha₂
  set a₃ := r + (((M1 + (e + 1)) + (M1 + 1)) + 1 + (ev + 1)) with ha₃
  set a₄ := a₃ + (M1 + 1 + (e + 1)) with ha₄
  set c1 := c₀ + (tvecN (C.period p * C.denominator N) r₀ - tvecN _ r) with hc1
  set c2 := c₀ + (tvecN (C.period p * C.denominator N) o₂ - tvecN _ a₂) with hc2
  set c3 := c₀ + (tvecN (C.period p * C.denominator N) r₀ - tvecN _ a₃) with hc3
  set c4 := c₀ + (tvecN (C.period p * C.denominator N) o₂ - tvecN _ a₄) with hc4
  have h1 := obsAt_sobs_move D N p labL wL c₀ (a := r) (a' := r₀) (m := M1) (by omega) (by omega)
  have h2 := obsAt_sobs_move D N p labR wR c₀ (a := a₂) (a' := o₂) (m := M1) (by omega) (by omega)
  have h3 := obsAt_sobs_move D N p labL wL c₀ (a := a₃) (a' := r₀) (m := M1) (by omega) (by omega)
  have h4 := obsAt_sobs_move D N p labR wR c₀ (a := a₄) (a' := o₂) (m := M1) (by omega) (by omega)
  rw [← hc1] at h1
  rw [← hc2] at h2
  rw [← hc3] at h3
  rw [← hc4] at h4
  have hw : Slab.HB104.word3
      (Slab.HB104.word3 (obsAt g _ (sobs C N p labL wL c₀) r₀ (m := M1)) e
        (obsAt g _ (sobs C N p labR wR c₀) o₂ (m := M1))) ev
      (Slab.HB104.word3 (obsAt g _ (sobs C N p labL wL c₀) r₀ (m := M1)) e
        (obsAt g _ (sobs C N p labR wR c₀) o₂ (m := M1))) =
      Slab.HB104.word3
        (Slab.HB104.word3 (obsAt g _ (sobs C N p labL wL c1) r (m := M1)) e
          (obsAt g _ (sobs C N p labR wR c2) a₂ (m := M1))) ev
        (Slab.HB104.word3 (obsAt g _ (sobs C N p labL wL c3) a₃ (m := M1)) e
          (obsAt g _ (sobs C N p labR wR c4) a₄ (m := M1))) := by
    rw [← h1, ← h2, ← h3, ← h4]
  rw [hw]
  have hsR' : ∀ s ∈ sobsSites C N p st labR wR c₀,
      o₂ ≤ (s timeAxis).val ∧ (s timeAxis).val ≤ o₂ + M1 + 1 := fun s hs =>
    ⟨hsR s hs, by have := ZMod.val_lt (s timeAxis); omega⟩
  have hs₁ := sites_move (a := r) hsL (by omega)
  have hs₂ := sites_move (a := a₂) hsR' (by omega)
  have hs₃ := sites_move (a := a₃) hsL (by omega)
  have hs₄ := sites_move (a := a₄) hsR' (by omega)
  rw [← hc1] at hs₁
  rw [← hc2] at hs₂
  rw [← hc3] at hs₃
  rw [← hc4] at hs₄
  obtain ⟨KL, hKL⟩ := exists_bound_sobs C hreg N p labL wL c₀
  obtain ⟨KR, hKR⟩ := exists_bound_sobs C hreg N p labR wR c₀
  have hK : ∀ {n : ℕ} (lab : Fin n → C.Token) (w : (Fin n → Site (C.period p * C.denominator N)) → ℂ)
      (K : ℝ), (∀ V, ‖sobs C N p lab w c₀ V‖ ≤ K) → ∀ (bb : Site (C.period p * C.denominator N)) V,
      ‖sobs C N p lab w (c₀ + bb) V‖ ≤ K := fun lab w K h bb V => by
    rw [sobs_add D]; exact h _
  have key := HB108.four_block_public g C hβ hr _ hl4
    (publicLocal_sobs C N p st hst labL wL c1) (publicLocal_sobs C N p st hst labR wR c2)
    (publicLocal_sobs C N p st hst labL wL c3) (publicLocal_sobs C N p st hst labR wR c4)
    hs₁ hs₂ hs₃ (fun s hs => (hs₄ s hs).1)
    (measurable_sobs C hreg N p labL wL c1) (measurable_sobs C hreg N p labR wR c2)
    (measurable_sobs C hreg N p labL wL c3) (measurable_sobs C hreg N p labR wR c4)
    (hK labL wL KL hKL _) (hK labR wR KR hKR _) (hK labL wL KL hKL _) (hK labR wR KR hKR _)
  have hm : Measurable ((fun V => sobs C N p labL wL c1 V * sobs C N p labR wR c2 V) *
      (fun V => sobs C N p labL wL c3 V * sobs C N p labR wR c4 V)) :=
    ((measurable_sobs C hreg N p labL wL c1).mul (measurable_sobs C hreg N p labR wR c2)).mul
      ((measurable_sobs C hreg N p labL wL c3).mul (measurable_sobs C hreg N p labR wR c4))
  have hKp : ∀ V, ‖((fun V => sobs C N p labL wL c1 V * sobs C N p labR wR c2 V) *
      (fun V => sobs C N p labL wL c3 V * sobs C N p labR wR c4 V)) V‖ ≤ (KL * KR) * (KL * KR) := by
    intro V
    have b1 := hK labL wL KL hKL (tvecN _ r₀ - tvecN _ r) V
    have b2 := hK labR wR KR hKR (tvecN _ o₂ - tvecN _ a₂) V
    have b3 := hK labL wL KL hKL (tvecN _ r₀ - tvecN _ a₃) V
    have b4 := hK labR wR KR hKR (tvecN _ o₂ - tvecN _ a₄) V
    rw [Pi.mul_apply, norm_mul, norm_mul, norm_mul]
    have n1 := norm_nonneg (sobs C N p labL wL c1 V)
    have n2 := norm_nonneg (sobs C N p labR wR c2 V)
    have n3 := norm_nonneg (sobs C N p labL wL c3 V)
    have n4 := norm_nonneg (sobs C N p labR wR c4 V)
    exact mul_le_mul (mul_le_mul b1 b2 n2 (n1.trans b1)) (mul_le_mul b3 b4 n4 (n3.trans b3))
      (mul_nonneg n3 n4) (mul_nonneg (n1.trans b1) (n2.trans b2))
  rw [← Zpub_mul_integral_wilsonLaw g _ C hβ hm hKp] at key
  have hZ : (Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) ≠ 0 := by
    exact_mod_cast (Zpub_pos g (C.period p * C.denominator N) C hβ).ne'
  rw [mul_left_cancel₀ hZ key]
  have hprod : ((fun V => sobs C N p labL wL c1 V * sobs C N p labR wR c2 V) *
      (fun V => sobs C N p labL wL c3 V * sobs C N p labR wR c4 V)) =
      sobs C N p (Fin.append (Fin.append labL labR) (Fin.append labL labR))
        (W4 wL wR c1 c2 c3 c4) 0 := by
    funext V
    rw [Pi.mul_apply, sobs_mul, sobs_mul, sobs_mul]
    congr 1
    funext y
    simp only [sub_zero]
    rfl
  rw [hprod, integral_sobs hreg N p hβ]
  simp only [add_zero]

end HB114
