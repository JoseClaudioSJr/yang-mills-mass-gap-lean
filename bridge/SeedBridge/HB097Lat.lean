import HB097Phi

/-! # HB-097 (A.5, lattice side): splitting the smear of `φ_s` and moving `s` into a translation

* `finiteMoment_translate`: a common lattice translation leaves the finite moment unchanged.
* `smear_append`: the smear over `Fin (a+b)` sites is a double sum over the two blocks.
* `psiR_place_shift`: on the lattice, `ψ_{R,s}(place(xR + sD·e_t)) = ψ_{R,0}(place xR)` as long as
  the period exceeds `2(R+s)` (no wrap-around), for every configuration `xR`. -/

set_option autoImplicit false

noncomputable section

namespace HB097

open Complex MeasureTheory Filter Topology Set YangMills YangMillsMassGap
  MassGapBridge MassGapBridge.Public YangMillsMassGap.PublicBridge

section Lat

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

theorem finiteMoment_translate (D : Wilson.WilsonData B C) (hreg : WilsonRegularity C) (N p : ℕ)
    (hβ : 0 ≤ C.beta N p) {n : ℕ} (lab : Fin n → C.Token)
    (x : Fin n → Site (C.period p * C.denominator N)) (b : Site (C.period p * C.denominator N)) :
    C.finiteMoment N p lab (fun i => x i + b) = C.finiteMoment N p lab x := by
  have hZ := Zpub_pos g (C.period p * C.denominator N) C hβ
  have h1 := Zpub_mul_finiteMoment_prod g C hreg N p hβ lab (fun i => x i + b)
  have h2 := Zpub_mul_finiteMoment_prod g C hreg N p hβ lab x
  rw [integral_prod_insertion_translate g D _ N p lab x b Complex.re,
    integral_prod_insertion_translate g D _ N p lab x b Complex.im, ← h2] at h1
  exact mul_left_cancel₀ (by exact_mod_cast hZ.ne') h1

theorem place_append (N p : ℕ) {a b : ℕ} (xL : Fin a → Site (C.period p * C.denominator N))
    (xR : Fin b → Site (C.period p * C.denominator N)) :
    (fun i => C.place N p (Fin.append xL xR i)) =
      Fin.append (fun i => C.place N p (xL i)) (fun j => C.place N p (xR j)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

/-- **The smear as a double sum over the two blocks.** -/
theorem smear_append (N p : ℕ) {a b : ℕ} (labL : Fin a → C.Token) (labR : Fin b → C.Token)
    (t : SeparatedTest (a + b)) :
    C.smear N p (Fin.append labL labR) t =
      (C.mesh N : ℂ) ^ (4 * (a + b)) * ∑ xL : Fin a → Site (C.period p * C.denominator N),
        ∑ xR : Fin b → Site (C.period p * C.denominator N),
          t (WithLp.toLp 2 (Fin.append (fun i => C.place N p (xL i))
              (fun j => C.place N p (xR j)))) *
            C.finiteMoment N p (Fin.append labL labR) (Fin.append xL xR) := by
  unfold WilsonFamily.smear
  congr 1
  rw [← Fintype.sum_prod_type', ← (Fin.appendEquiv a b).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.appendEquiv_apply]
  rw [place_append]
  rfl

/-! ## The time shift -/

/-- Positive lattice time vector `n·e_t`. -/
def tvecP (l : ℕ+) (n : ℕ) : Site l := Pi.single timeAxis (n : ZMod l.val)

theorem tvecP_eq_neg (l : ℕ+) (n : ℕ) : tvecP l n = -tvecN l n := by
  funext i
  simp only [tvecP, tvecN, Pi.neg_apply]
  by_cases h : i = timeAxis
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem place_add_tvecP_space (N p n : ℕ) (y : Site (C.period p * C.denominator N)) (i : Axis)
    (hi : i ≠ timeAxis) : C.place N p (y + tvecP _ n) i = C.place N p y i := by
  have e : (y + tvecP (C.period p * C.denominator N) n) i = y i := by
    rw [Pi.add_apply, tvecP, Pi.single_eq_of_ne hi]
    exact add_zero (y i)
  simp only [WilsonFamily.place]
  rw [e]

/-- If `valMinAbs` of the time coordinate does not wrap, the shift is exact. -/
theorem valMinAbs_add_nat {l : ℕ} [NeZero l] (y : ZMod l) (n : ℕ)
    (h1 : -(l : ℤ) < (y.valMinAbs + n) * 2) (h2 : (y.valMinAbs + n) * 2 ≤ l) :
    (y + (n : ZMod l)).valMinAbs = y.valMinAbs + n := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨?_, h1, h2⟩
  push_cast
  simp

theorem place_eq_add_time (N p : ℕ) (y y' : Site (C.period p * C.denominator N))
    (hsp : ∀ i, i ≠ timeAxis → y' i = y i) :
    C.place N p y' = C.place N p y +
      EuclideanSpace.single timeAxis (C.place N p y' timeAxis - C.place N p y timeAxis) := by
  ext i
  by_cases hi : i = timeAxis
  · subst hi; simp
  · simp only [PiLp.add_apply, EuclideanSpace.single_apply, if_neg hi, add_zero]
    simp [WilsonFamily.place, hsp i hi]

theorem time_place_val (N p : ℕ) (y : Site (C.period p * C.denominator N)) :
    time (C.place N p y) = C.mesh N * ((y timeAxis).valMinAbs : ℝ) := by
  simp [time, WilsonFamily.place]


/-- Per-site no-wrap: if either the unshifted time lies in `[ε, R]` or the shifted one lies in
`[s+ε, s+R]`, the shift by `sD` lattice steps is exactly `+s` in physical time. -/
theorem time_place_shift {ε R : ℝ} (hε : 0 < ε) (N p s : ℕ)
    (hl : 2 * ((R + s) * ((C.denominator N : ℕ) : ℝ)) <
      (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ))
    (y : Site (C.period p * C.denominator N))
    (h : (ε ≤ time (C.place N p y) ∧ time (C.place N p y) ≤ R) ∨
      (ε ≤ time (C.place N p (y + tvecP _ (s * C.denominator N))) - s ∧
        time (C.place N p (y + tvecP _ (s * C.denominator N))) - s ≤ R)) :
    time (C.place N p (y + tvecP _ (s * C.denominator N))) - s = time (C.place N p y) := by
  set l : ℕ := ((C.period p * C.denominator N : ℕ+) : ℕ) with hldef
  haveI : NeZero l := ⟨(C.period p * C.denominator N).ne_zero⟩
  set Dn : ℝ := ((C.denominator N : ℕ) : ℝ) with hDn
  have hD0 : 0 < Dn := by rw [hDn]; exact_mod_cast (C.denominator N).pos
  have hmD : C.mesh N * Dn = 1 := HB093.mesh_mul_den N
  have hmesh : C.mesh N = 1 / Dn := by field_simp; linarith [hmD]
  set n : ℕ := s * C.denominator N with hn
  have hnR : (n : ℝ) = s * Dn := by rw [hn, hDn]; push_cast; ring
  have ht : (y + tvecP (C.period p * C.denominator N) n) timeAxis = y timeAxis + (n : ZMod l) := by
    rw [Pi.add_apply, tvecP, Pi.single_eq_same]
  rw [time_place_val, time_place_val, ht]
  set a : ℤ := (y timeAxis).valMinAbs with ha
  set a' : ℤ := (y timeAxis + (n : ZMod l)).valMinAbs with ha'
  have hR0 : 0 ≤ R := by
    rcases h with h | h <;> linarith [h.1, h.2]
  have hlR : (2 : ℝ) * ((R + s) * Dn) < l := hl
  have key : a' = a + n := by
    rcases h with h | h
    · rw [time_place_val, hmesh] at h
      have h1 : ε * Dn ≤ a := by
        have := h.1; rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hD0] at this; linarith
      have h2 : (a : ℝ) ≤ R * Dn := by
        have := h.2; rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hD0] at this; linarith
      refine valMinAbs_add_nat _ n ?_ ?_
      · have : (-(l : ℝ)) < ((a : ℝ) + n) * 2 := by
          have : (0 : ℝ) ≤ ε * Dn := by positivity
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have : (0 : ℝ) < l := by linarith
          nlinarith
        exact_mod_cast this
      · have : ((a : ℝ) + n) * 2 ≤ l := by rw [hnR]; nlinarith
        exact_mod_cast this
    · rw [time_place_val, ht, hmesh] at h
      have h1 : (s + ε) * Dn ≤ a' := by
        have := h.1; rw [div_mul_eq_mul_div, one_mul, le_sub_iff_add_le, le_div_iff₀ hD0] at this
        linarith
      have h2 : (a' : ℝ) ≤ (s + R) * Dn := by
        have := h.2; rw [div_mul_eq_mul_div, one_mul, sub_le_iff_le_add, div_le_iff₀ hD0] at this
        linarith
      have hya : y timeAxis = ((a' - n : ℤ) : ZMod l) := by
        rw [ha']; push_cast
        exact eq_sub_of_add_eq (ZMod.coe_valMinAbs _).symm
      have hval : a = a' - n := by
        rw [ha, ZMod.valMinAbs_spec]
        refine ⟨hya, ?_, ?_⟩
        · have : (-(l : ℝ)) < ((a' : ℝ) - n) * 2 := by
            rw [hnR]
            have : (0 : ℝ) ≤ ε * Dn := by positivity
            have : (0 : ℝ) < l := by nlinarith
            nlinarith
          exact_mod_cast this
        · have : ((a' : ℝ) - n) * 2 ≤ l := by rw [hnR]; nlinarith
          exact_mod_cast this
      omega
  rw [key]
  push_cast
  rw [hnR, hmesh]
  field_simp
  ring

/-- **A.5 (lattice shift).** `ψ_{R,s}(place(xR + sD·e_t)) = ψ_{R,0}(place xR)`, for every `xR`,
once `2(R+s) D < l`. -/
theorem psiR_place_shift {m : ℕ} (G : (Fin (m + 1) → ℝ) → ℂ)
    (f : Fin (m + 1 + (m + 1)) → TestFunction) {ε R : ℝ}
    (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R) (hε : 0 < ε) (N p s : ℕ)
    (hl : 2 * ((R + s) * ((C.denominator N : ℕ) : ℝ)) <
      (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ))
    (xR : Fin (m + 1) → Site (C.period p * C.denominator N)) :
    psiR G f s (fun j => C.place N p (xR j + tvecP _ (s * C.denominator N))) =
      psiR G f 0 (fun j => C.place N p (xR j)) := by
  unfold psiR
  have hprod : (∏ j, mfac (f (Fin.natAdd (m + 1) j))
      (C.place N p (xR j + tvecP _ (s * C.denominator N)))) =
      ∏ j, mfac (f (Fin.natAdd (m + 1) j)) (C.place N p (xR j)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [place_eq_add_time N p (xR j) (xR j + tvecP _ (s * C.denominator N))
      (fun i hi => ?_), mfac_add_time]
    rw [Pi.add_apply, tvecP, Pi.single_eq_of_ne hi]
    exact add_zero _
  rw [hprod]
  congr 1
  by_cases h0 : G (fun k => time (C.place N p (xR k)) - 0) = 0
  · by_cases h1 : G (fun k => time (C.place N p (xR k + tvecP _ (s * C.denominator N))) - s) = 0
    · rw [h0, h1]
    · have hmem := hb _ (subset_tsupport _ h1)
      have e : (fun k => time (C.place N p (xR k + tvecP _ (s * C.denominator N))) - (s : ℝ)) =
          fun k => time (C.place N p (xR k)) - 0 := funext fun k => by
        rw [sub_zero]; exact time_place_shift hε N p s hl (xR k) (Or.inr (hmem k))
      rw [e]
  · have hmem := hb _ (subset_tsupport _ h0)
    have e : (fun k => time (C.place N p (xR k + tvecP _ (s * C.denominator N))) - (s : ℝ)) =
        fun k => time (C.place N p (xR k)) - 0 := funext fun k => by
      have := hmem k
      simp only [sub_zero] at this
      rw [sub_zero]; exact time_place_shift hε N p s hl (xR k) (Or.inl this)
    rw [e]

end Lat

end HB097
