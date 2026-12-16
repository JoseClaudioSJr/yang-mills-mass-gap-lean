import HB114Move

/-! # HB-114 (item 6): the fixed test `Ψ = φ₁ ⊗ τ_c φ₁` and `Ĥ = Re smear(Ψ)`

* `pairTest φ ψ c`: `Ψ(z) = φ(z_L) ψ(z_R − c e_t)` is a `SeparatedTest (n + n)` as soon as the
  supports of `φ`, `ψ` lie in the time slab `[a, b]` and `b − a < c`.
* `tsupport_phiS_time`: `tsupport φ_s ⊆ {−R ≤ t ≤ s + R}`.
* lattice shifts of `ψ_L`, `ψ_R` (no wrap), and `smear_pair`: `smear(Ψ) = mesh^{8n} Σ W₄ · moment`. -/

set_option autoImplicit false

noncomputable section

namespace HB114

open MeasureTheory YangMills YangMills.Wilson MassGapBridge MassGapBridge.Public
  YangMillsMassGap.PublicBridge MassGapBridge.Slab HB097 HB092 R4C Set YangMills.Hierarchy

section Pair

variable {n : ℕ}

/-- Left block. -/
def bL (z : Points (n + n)) : Points n := WithLp.toLp 2 fun i => z.ofLp (Fin.castAdd n i)
/-- Right block. -/
def bR (z : Points (n + n)) : Points n := WithLp.toLp 2 fun j => z.ofLp (Fin.natAdd n j)
/-- Join (inverse of the blocks). -/
def bJ (u v : Points n) : Points (n + n) := WithLp.toLp 2 (Fin.append u.ofLp v.ofLp)

theorem contDiff_bL : ContDiff ℝ (⊤ : ℕ∞) (bL (n := n)) := by
  rw [contDiff_piLp]
  intro i
  exact contDiff_piLp_apply (p := 2) (E := fun _ : Fin (n + n) => Spacetime) (i := Fin.castAdd n i)

theorem contDiff_bR : ContDiff ℝ (⊤ : ℕ∞) (bR (n := n)) := by
  rw [contDiff_piLp]
  intro i
  exact contDiff_piLp_apply (p := 2) (E := fun _ : Fin (n + n) => Spacetime) (i := Fin.natAdd n i)

theorem continuous_bJ : Continuous fun q : Points n × Points n => bJ q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]
    exact ((PiLp.continuous_apply 2 _ i).comp continuous_fst)
  · simp only [Fin.append_right]
    exact ((PiLp.continuous_apply 2 _ j).comp continuous_snd)

theorem bJ_blocks (z : Points (n + n)) : bJ (bL z) (bR z) = z := by
  unfold bJ bL bR
  simp only [Fin.append_castAdd_natAdd]

/-- The uniform time translation. -/
def tc (c : ℝ) : Points n := WithLp.toLp 2 fun _ => EuclideanSpace.single timeAxis c

theorem time_sub_tc (x : Points n) (c : ℝ) (k : Fin n) :
    time ((x - tc c).ofLp k) = time (x.ofLp k) - c := by
  simp [tc, time]

/-- `Ψ(z) = φ(z_L) ψ(z_R − c e_t)`. -/
def pairFun (φ ψ : Points n → ℂ) (c : ℝ) (z : Points (n + n)) : ℂ := φ (bL z) * ψ (bR z - tc c)

theorem tsupport_pairFun {φ ψ : Points n → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (c : ℝ)
    {z : Points (n + n)} (hz : z ∈ tsupport (pairFun φ ψ c)) :
    bL z ∈ tsupport φ ∧ bR z - tc c ∈ tsupport ψ := by
  have hcL : Continuous (bL (n := n)) := contDiff_bL.continuous
  have hcR : Continuous fun z : Points (n + n) => bR z - tc c := contDiff_bR.continuous.sub continuous_const
  exact ⟨tsupport_comp_subset_preimage φ hcL (tsupport_mul_subset_left hz),
    tsupport_comp_subset_preimage ψ hcR (tsupport_mul_subset_right hz)⟩

/-- **The paired test.** -/
def pairTest (φ ψ : SeparatedTest n) {a b c : ℝ}
    (hφ : ∀ x ∈ tsupport (φ : Points n → ℂ), ∀ k, a ≤ time (x.ofLp k) ∧ time (x.ofLp k) ≤ b)
    (hψ : ∀ x ∈ tsupport (ψ : Points n → ℂ), ∀ k, a ≤ time (x.ofLp k) ∧ time (x.ofLp k) ≤ b)
    (hc : b - a < c) : SeparatedTest (n + n) where
  toFun := pairFun φ ψ c
  contDiff' := (φ.contDiff.comp contDiff_bL).mul
    (ψ.contDiff.comp (contDiff_bR.sub contDiff_const))
  hasCompactSupport' := by
    have hcont : Continuous fun q : Points n × Points n => bJ q.1 (q.2 + tc c) :=
      continuous_bJ.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
    refine HasCompactSupport.intro (K := (fun q : Points n × Points n => bJ q.1 (q.2 + tc c)) ''
        (tsupport (φ : Points n → ℂ) ×ˢ tsupport (ψ : Points n → ℂ)))
      (((φ.hasCompactSupport.isCompact).prod (ψ.hasCompactSupport.isCompact)).image hcont)
      fun z hz => ?_
    by_contra hne
    apply hz
    refine ⟨(bL z, bR z - tc c), ⟨subset_tsupport _ fun h => hne ?_,
      subset_tsupport _ fun h => hne ?_⟩, ?_⟩
    · show φ (bL z) * ψ (bR z - tc c) = 0
      rw [h, zero_mul]
    · show φ (bL z) * ψ (bR z - tc c) = 0
      rw [h, mul_zero]
    · show bJ (bL z) (bR z - tc c + tc c) = z
      rw [sub_add_cancel, bJ_blocks]
  tsupport_subset' := by
    intro z hz
    obtain ⟨h1, h2⟩ := tsupport_pairFun φ.continuous ψ.continuous c hz
    have s1 := φ.tsupport_subset h1
    have s2 := ψ.tsupport_subset h2
    show Function.Injective z.ofLp
    intro i j hij
    revert hij
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
      refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;> intro hij
    · exact congrArg _ (s1 (show (bL z).ofLp i' = (bL z).ofLp j' from hij))
    · exfalso
      have t1 := (hφ _ h1 i').2
      have t2 := (hψ _ h2 j').1
      rw [time_sub_tc] at t2
      have e : time ((bL z).ofLp i') = time ((bR z).ofLp j') := congrArg time hij
      have e1 : time ((bR z).ofLp j') = time (z.ofLp (Fin.natAdd n j')) := rfl
      linarith
    · exfalso
      have t1 := (hφ _ h1 j').2
      have t2 := (hψ _ h2 i').1
      rw [time_sub_tc] at t2
      have e : time ((bR z).ofLp i') = time ((bL z).ofLp j') := congrArg time hij
      linarith
    · have e : (bR z - tc c).ofLp i' = (bR z - tc c).ofLp j' := by
        simp only [WithLp.ofLp_sub, Pi.sub_apply]
        exact congrArg (· - _) (show (bR z).ofLp i' = (bR z).ofLp j' from hij)
      exact congrArg _ (s2 e)
  
end Pair

section Supp

variable {m : ℕ}

theorem continuous_time_apply {n : ℕ} (k : Fin n) : Continuous fun x : Points n => time (x.ofLp k) :=
  (PiLp.continuous_apply 2 _ timeAxis).comp (PiLp.continuous_apply 2 _ k)

/-- **Time slab of `φ_s`.** -/
theorem tsupport_phiS_time (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ)
    {s ε R : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R) :
    ∀ x ∈ tsupport (phiS G F s), ∀ k, -R ≤ time (x.ofLp k) ∧ time (x.ofLp k) ≤ s + R := by
  have hcl : IsClosed {x : Points (m + 1 + (m + 1)) |
      ∀ k, -R ≤ time (x.ofLp k) ∧ time (x.ofLp k) ≤ s + R} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun k => (isClosed_le continuous_const (continuous_time_apply k)).inter
      (isClosed_le (continuous_time_apply k) continuous_const)
  refine fun x hx => closure_minimal (fun x hx => ?_) hcl hx
  have hP : PhiT G s (timesOf x) ≠ 0 := fun h => hx (by simp only [phiS, h, zero_mul])
  have hL : G (fun j => -timesOf x (Fin.castAdd (m + 1) (Fin.rev j))) ≠ 0 := fun h =>
    hP (by simp only [PhiT, h, map_zero, zero_mul])
  have hR : G (fun k => timesOf x (Fin.natAdd (m + 1) k) - s) ≠ 0 := fun h =>
    hP (by simp only [PhiT, h, mul_zero])
  intro k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · have h := hb _ (subset_tsupport _ hL) (Fin.rev i)
    simp only [Fin.rev_rev, timesOf] at h
    constructor <;> linarith [h.1, h.2]
  · have h := hb _ (subset_tsupport _ hR) j
    simp only [timesOf] at h
    constructor <;> linarith [h.1, h.2]

end Supp

section Shift

variable {g : GaugeGroup} {C : WilsonFamily g} {m : ℕ}

theorem time_sub_single (q : Spacetime) (c : ℝ) :
    time (q - EuclideanSpace.single timeAxis c) = time q - c := by
  simp [time]

theorem mfac_sub_time (f : TestFunction) (q : Spacetime) (c : ℝ) :
    mfac f (q - EuclideanSpace.single timeAxis c) = mfac f q := by
  have e : q - EuclideanSpace.single timeAxis c = q + EuclideanSpace.single timeAxis (-c) := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.single_apply]
    split_ifs <;> ring
  rw [e, mfac_add_time]

/-- `ψ_{R,s}(x − c e_t) = ψ_{R,s+c}(x)`. -/
theorem psiR_sub (G : (Fin (m + 1) → ℝ) → ℂ) (f : Fin (m + 1 + (m + 1)) → TestFunction) (s c : ℝ)
    (xR : Fin (m + 1) → Spacetime) :
    psiR G f s (fun j => xR j - EuclideanSpace.single timeAxis c) = psiR G f (s + c) xR := by
  unfold psiR
  simp only [time_sub_single, mfac_sub_time]
  congr 2
  funext k; ring

/-- Per-site no-wrap for nonpositive times. -/
theorem time_place_shiftL {R : ℝ} (N p c : ℕ)
    (hl : 2 * ((R + c) * ((C.denominator N : ℕ) : ℝ)) <
      (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ))
    (y : Site (C.period p * C.denominator N))
    (h : (-R ≤ time (C.place N p y) ∧ time (C.place N p y) ≤ 0) ∨
      (-R ≤ time (C.place N p (y + tvecP _ (c * C.denominator N))) - c ∧
        time (C.place N p (y + tvecP _ (c * C.denominator N))) - c ≤ 0)) :
    time (C.place N p (y + tvecP _ (c * C.denominator N))) - c = time (C.place N p y) := by
  set l : ℕ := ((C.period p * C.denominator N : ℕ+) : ℕ) with hldef
  haveI : NeZero l := ⟨(C.period p * C.denominator N).ne_zero⟩
  set Dn : ℝ := ((C.denominator N : ℕ) : ℝ) with hDn
  have hD0 : 0 < Dn := by rw [hDn]; exact_mod_cast (C.denominator N).pos
  have hmD : C.mesh N * Dn = 1 := HB093.mesh_mul_den N
  have hmesh : C.mesh N = 1 / Dn := by field_simp; linarith [hmD]
  set n : ℕ := c * C.denominator N with hn
  have hnR : (n : ℝ) = c * Dn := by rw [hn, hDn]; push_cast; ring
  have ht : (y + tvecP (C.period p * C.denominator N) n) timeAxis = y timeAxis + (n : ZMod l) := by
    rw [Pi.add_apply, tvecP, Pi.single_eq_same]
  rw [time_place_val, time_place_val, ht]
  set a : ℤ := (y timeAxis).valMinAbs with ha
  set a' : ℤ := (y timeAxis + (n : ZMod l)).valMinAbs with ha'
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hR0 : 0 ≤ R := by
    rcases h with h | h <;> linarith [h.1, h.2]
  have hlR : (2 : ℝ) * ((R + c) * Dn) < l := hl
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have key : a' = a + n := by
    rcases h with h | h
    · rw [time_place_val, hmesh] at h
      have h1 : -R * Dn ≤ a := by
        have := h.1; rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hD0] at this; linarith
      have h2 : (a : ℝ) ≤ 0 := by
        have := h.2; rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hD0] at this; linarith
      refine valMinAbs_add_nat _ n ?_ ?_
      · have : (-(l : ℝ)) < ((a : ℝ) + n) * 2 := by nlinarith
        exact_mod_cast this
      · have : ((a : ℝ) + n) * 2 ≤ l := by rw [hnR]; nlinarith
        exact_mod_cast this
    · rw [time_place_val, ht, hmesh] at h
      have h1 : (c - R) * Dn ≤ a' := by
        have := h.1; rw [div_mul_eq_mul_div, one_mul, le_sub_iff_add_le, le_div_iff₀ hD0] at this
        linarith
      have h2 : (a' : ℝ) ≤ c * Dn := by
        have := h.2; rw [div_mul_eq_mul_div, one_mul, sub_nonpos, div_le_iff₀ hD0] at this
        linarith
      have hya : y timeAxis = ((a' - n : ℤ) : ZMod l) := by
        rw [ha']; push_cast
        exact eq_sub_of_add_eq (ZMod.coe_valMinAbs _).symm
      have hval : a = a' - n := by
        rw [ha, ZMod.valMinAbs_spec]
        refine ⟨hya, ?_, ?_⟩
        · have : (-(l : ℝ)) < ((a' : ℝ) - n) * 2 := by rw [hnR]; nlinarith
          exact_mod_cast this
        · have : ((a' : ℝ) - n) * 2 ≤ l := by rw [hnR]; nlinarith
          exact_mod_cast this
      omega
  rw [key]
  push_cast
  rw [hnR, hmesh]
  field_simp
  ring

/-- **Lattice shift of `ψ_L`.** `ψ_L(place(x + cD e_t) − c e_t) = ψ_L(place x)` (no wrap). -/
theorem psiL_place_shift (G : (Fin (m + 1) → ℝ) → ℂ) (f : Fin (m + 1 + (m + 1)) → TestFunction)
    {ε R : ℝ} (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R) (hε : 0 < ε) (N p c : ℕ)
    (hl : 2 * ((R + c) * ((C.denominator N : ℕ) : ℝ)) <
      (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ))
    (x : Fin (m + 1) → Site (C.period p * C.denominator N)) :
    psiL G f (fun i => C.place N p (x i + tvecP _ (c * C.denominator N)) -
        EuclideanSpace.single timeAxis (c : ℝ)) = psiL G f (fun i => C.place N p (x i)) := by
  unfold psiL
  have hprod : (∏ i, mfac (f (Fin.castAdd (m + 1) i))
      (C.place N p (x i + tvecP _ (c * C.denominator N)) - EuclideanSpace.single timeAxis (c : ℝ))) =
      ∏ i, mfac (f (Fin.castAdd (m + 1) i)) (C.place N p (x i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mfac_sub_time, place_eq_add_time N p (x i) (x i + tvecP _ (c * C.denominator N))
      (fun j hj => ?_), mfac_add_time]
    rw [Pi.add_apply, tvecP, Pi.single_eq_of_ne hj]
    exact add_zero _
  rw [hprod]
  congr 1
  simp only [time_sub_single]
  by_cases h0 : G (fun j => -time (C.place N p (x (Fin.rev j)))) = 0
  · by_cases h1 : G (fun j => -(time (C.place N p (x (Fin.rev j) +
        tvecP _ (c * C.denominator N))) - c)) = 0
    · rw [h0, h1]
    · have hmem := hb _ (subset_tsupport _ h1)
      have e : (fun j => -(time (C.place N p (x (Fin.rev j) + tvecP _ (c * C.denominator N))) -
          (c : ℝ))) = fun j => -time (C.place N p (x (Fin.rev j))) := funext fun j => by
        rw [time_place_shiftL N p c hl (x (Fin.rev j))
          (Or.inr ⟨by linarith [(hmem j).2], by linarith [(hmem j).1]⟩)]
      rw [e]
  · have hmem := hb _ (subset_tsupport _ h0)
    have e : (fun j => -(time (C.place N p (x (Fin.rev j) + tvecP _ (c * C.denominator N))) -
        (c : ℝ))) = fun j => -time (C.place N p (x (Fin.rev j))) := funext fun j => by
      rw [time_place_shiftL N p c hl (x (Fin.rev j))
        (Or.inl ⟨by linarith [(hmem j).2], by linarith [(hmem j).1]⟩)]
    rw [e]

end Shift

section Smear

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g} {m : ℕ}

/-- **The fixed test** `Ψ = φ₁ ⊗ τ_c φ₁` (`c > 1 + 2R`, a natural number, independent of `N`, `p`,
`s`, `t`). -/
def Psi (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (F : Points (m + 1 + (m + 1)) → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) {ε R : ℝ} (hε : 0 < ε)
    (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R) (c : ℕ) (hc : 1 + 2 * R < c) :
    SeparatedTest ((m + 1 + (m + 1)) + (m + 1 + (m + 1))) :=
  pairTest (phiTestS G F hG hGc hGg hF hFc zero_le_one) (phiTestS G F hG hGc hGg hF hFc zero_le_one)
    (a := -R) (b := 1 + R) (c := (c : ℝ)) (tsupport_phiS_time G F zero_le_one hε hb)
    (tsupport_phiS_time G F zero_le_one hε hb) (by linarith)

theorem phiS_blocks (G : (Fin (m + 1) → ℝ) → ℂ) (f : Fin (m + 1 + (m + 1)) → TestFunction) (s : ℝ)
    (x : Points (m + 1 + (m + 1))) :
    phiS G (tensorTest f) s x = psiL G f (fun i => x.ofLp (Fin.castAdd (m + 1) i)) *
      psiR G f s (fun j => x.ofLp (Fin.natAdd (m + 1) j)) := by
  have e : x = WithLp.toLp 2 (Fin.append (fun i => x.ofLp (Fin.castAdd (m + 1) i))
      (fun j => x.ofLp (Fin.natAdd (m + 1) j))) := by
    rw [Fin.append_castAdd_natAdd]
  conv_lhs => rw [e]
  exact phiS_tensor_append G f s _ _

set_option maxHeartbeats 4000000 in
/-- **Item 6 (lattice): `smear(Ψ)` is the four-block sum with the weights of `X`.** -/
theorem smear_Psi (D : WilsonData B C) (hreg : WilsonRegularity C)
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (F : Points (m + 1 + (m + 1)) → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) (f : Fin (m + 1 + (m + 1)) → TestFunction)
    (hFf : F = tensorTest f) {ε R : ℝ} (hε : 0 < ε)
    (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R) (c : ℕ) (hc : 1 + 2 * R < c)
    (N p : ℕ) (hβ : 0 ≤ C.beta N p) (labL labR : Fin (m + 1) → C.Token)
    (c1 : Site (C.period p * C.denominator N))
    (hw : 2 * ((R + (c + 1 : ℕ)) * ((C.denominator N : ℕ) : ℝ)) <
      (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ)) :
    C.smear N p (Fin.append (Fin.append labL labR) (Fin.append labL labR))
        (Psi G hG hGc hGg F hF hFc hε hb c hc) =
      (C.mesh N : ℂ) ^ (4 * ((m + 1 + (m + 1)) + (m + 1 + (m + 1)))) *
        ∑ y, W4 (fun x => psiL G f (fun i => C.place N p (x i)))
            (fun x => psiR G f 0 (fun i => C.place N p (x i))) c1
            (c1 + tvecP _ (1 * C.denominator N)) (c1 + tvecP _ (c * C.denominator N))
            (c1 + tvecP _ ((c + 1) * C.denominator N)) y *
          C.finiteMoment N p (Fin.append (Fin.append labL labR) (Fin.append labL labR)) y := by
  subst hFf
  set Dn : ℝ := ((C.denominator N : ℕ) : ℝ) with hDn
  have hD0 : 0 < Dn := by rw [hDn]; exact_mod_cast (C.denominator N).pos
  have hl1 : 2 * ((R + ((1 : ℕ) : ℝ)) * Dn) < (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
    refine lt_of_le_of_lt ?_ hw
    have : ((1 : ℕ) : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 c
    nlinarith
  have hlc : 2 * ((R + (c : ℝ)) * Dn) < (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
    refine lt_of_le_of_lt ?_ hw
    have : (c : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  unfold WilsonFamily.smear
  congr 1
  symm
  rw [← Equiv.sum_comp (Equiv.addRight (fun _ : Fin ((m + 1 + (m + 1)) + (m + 1 + (m + 1))) => c1))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight]
  have hy : (y + fun _ => c1) = fun i => y i + c1 := rfl
  rw [hy, finiteMoment_translate D hreg N p hβ _ y c1]
  congr 1
  symm
  -- the test side
  show phiS G (tensorTest f) 1 (bL _) * phiS G (tensorTest f) 1 (bR _ - tc (c : ℝ)) = _
  rw [phiS_blocks, phiS_blocks]
  have eL : ∀ k, (bL (n := m + 1 + (m + 1)) (WithLp.toLp 2 fun i => C.place N p (y i))).ofLp k =
      C.place N p (y (Fin.castAdd _ k)) := fun k => rfl
  have eR : ∀ k, (bR (n := m + 1 + (m + 1)) (WithLp.toLp 2 fun i => C.place N p (y i)) -
      tc (c : ℝ)).ofLp k = C.place N p (y (Fin.natAdd _ k)) - EuclideanSpace.single timeAxis (c : ℝ) :=
    fun k => by simp [bR, tc]
  simp only [eL, eR]
  -- the weight side
  unfold W4
  have s0 : ∀ (u : Site (C.period p * C.denominator N)), u + c1 - c1 = u := fun u => by abel
  have s1 : ∀ (u t : Site (C.period p * C.denominator N)), u + c1 - (c1 + t) = u - t :=
    fun u t => by abel
  simp only [s0, s1]
  -- block 2: `ψ_{R,1}` vs `ψ_{R,0}` shifted by `D`
  have b2 := psiR_place_shift (C := C) G f hb hε N p 1 hl1
    (fun j => y (Fin.castAdd _ (Fin.natAdd (m + 1) j)) - tvecP _ (1 * C.denominator N))
  simp only [sub_add_cancel, Nat.cast_one] at b2
  -- block 3: `ψ_L` shifted by `cD`
  have b3 := psiL_place_shift (C := C) G f hb hε N p c hlc
    (fun i => y (Fin.natAdd _ (Fin.castAdd (m + 1) i)) - tvecP _ (c * C.denominator N))
  simp only [sub_add_cancel] at b3
  -- block 4: `ψ_{R,1}(· − c) = ψ_{R,c+1}` vs `ψ_{R,0}` shifted by `(c+1)D`
  have b4 := psiR_place_shift (C := C) G f hb hε N p (c + 1) hw
    (fun j => y (Fin.natAdd _ (Fin.natAdd (m + 1) j)) - tvecP _ ((c + 1) * C.denominator N))
  simp only [sub_add_cancel] at b4
  rw [psiR_sub, b2, b3, show (1 : ℝ) + c = ((c + 1 : ℕ) : ℝ) by push_cast; ring, b4]

end Smear

end HB114
