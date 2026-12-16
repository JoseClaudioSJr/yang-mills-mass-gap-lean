import MassGapBridge.InsertionSlab
set_option autoImplicit false
open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5
noncomputable section
namespace MassGapBridge.Slab
section Generic
variable {X : Type*} [MeasurableSpace X]
theorem integral_cons_split (μ : Measure X) [IsProbabilityMeasure μ] {k : ℕ} (f : (Fin (k + 1) → X) → ℝ) :
    ∫ x, f x ∂(Measure.pi fun _ : Fin (k + 1) => μ) =
      ∫ p, f (Fin.cons p.1 p.2) ∂(μ.prod (Measure.pi fun _ : Fin k => μ)) := by
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).symm).integral_comp']
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero',
    Equiv.coe_fn_mk]

theorem integral_snoc_split (μ : Measure X) [IsProbabilityMeasure μ] {k : ℕ} (f : (Fin (k + 1) → X) → ℝ) :
    ∫ x, f x ∂(Measure.pi fun _ : Fin (k + 1) => μ) =
      ∫ p, f (Fin.snoc p.2 p.1) ∂(μ.prod (Measure.pi fun _ : Fin k => μ)) := by
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) (Fin.last k)).symm).integral_comp']
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last',
    Equiv.coe_fn_mk]

theorem integral_append_split (μ : Measure X) [IsProbabilityMeasure μ] {a b : ℕ} (f : (Fin (a + b) → X) → ℝ) :
    ∫ x, f x ∂(Measure.pi fun _ : Fin (a + b) => μ) =
      ∫ p, f (Fin.append p.1 p.2) ∂((Measure.pi fun _ : Fin a => μ).prod (Measure.pi fun _ : Fin b => μ)) := by
  let e : (Fin (a + b) → X) ≃ᵐ (Fin a → X) × (Fin b → X) :=
    (MeasurableEquiv.piCongrLeft (fun _ => X) finSumFinEquiv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin a ⊕ Fin b => X)
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin (a + b) => μ) finSumFinEquiv
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => μ)
  have h : MeasurePreserving e (Measure.pi fun _ : Fin (a + b) => μ)
      ((Measure.pi fun _ : Fin a => μ).prod (Measure.pi fun _ : Fin b => μ)) := h2.comp h1.symm
  rw [← (h.symm e).integral_comp']
  congr 1
  funext p
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [e, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  · simp [e, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

theorem measurable_append {a b : ℕ} :
    Measurable fun p : (Fin a → X) × (Fin b → X) => (Fin.append p.1 p.2 : Fin (a + b) → X) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; exact (measurable_pi_apply j).comp measurable_fst
  · simp only [Fin.append_right]; exact (measurable_pi_apply j).comp measurable_snd

theorem measurable_cons_pair {k : ℕ} :
    Measurable fun p : X × (Fin k → X) => (Fin.cons p.1 p.2 : Fin (k + 1) → X) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd

theorem measurable_snoc_pair {k : ℕ} :
    Measurable fun p : X × (Fin k → X) => (Fin.snoc p.2 p.1 : Fin (k + 1) → X) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_fst
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_snd

theorem natAdd_castSucc_add_one {r m : ℕ} (j : Fin (m + 1)) :
    (Fin.natAdd r j.castSucc : Fin (r + (m + 2))) + 1 = Fin.natAdd r j.succ := by
  ext
  simp only [Fin.val_add, Fin.val_natAdd, Fin.val_castSucc, Fin.val_succ, Fin.val_one']
  have h1 : 1 % (r + (m + 2)) = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

theorem natAdd_last_add_one {r m : ℕ} :
    (Fin.natAdd r (Fin.last (m + 1)) : Fin (r + (m + 2))) + 1 = 0 := by
  ext
  simp only [Fin.val_add, Fin.val_natAdd, Fin.val_last, Fin.val_one', Fin.val_zero]
  have h1 : 1 % (r + (m + 2)) = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1, show r + (m + 1) + 1 = r + (m + 2) by omega, Nat.mod_self]

theorem castAdd_add_one {r m : ℕ} (i : Fin r) :
    (Fin.castAdd (m + 2) i : Fin (r + (m + 2))) + 1 = ⟨i.val + 1, by omega⟩ := by
  ext
  simp only [Fin.val_add, Fin.val_castAdd, Fin.val_one']
  have h1 : 1 % (r + (m + 2)) = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

omit [MeasurableSpace X] in
theorem append_apply_le {r m : ℕ} (Vc : Fin r → X) (Vs : Fin (m + 2) → X) (k : ℕ) (hk : k ≤ r) :
    (Fin.append Vc Vs : Fin (r + (m + 2)) → X) ⟨k, by omega⟩ = (Fin.snoc Vc (Vs 0) : Fin (r + 1) → X) ⟨k, by omega⟩ := by
  rcases Nat.lt_or_eq_of_le hk with h | h
  · have e1 : (⟨k, by omega⟩ : Fin (r + (m + 2))) = Fin.castAdd (m + 2) ⟨k, h⟩ := rfl
    have e2 : (⟨k, by omega⟩ : Fin (r + 1)) = Fin.castSucc ⟨k, h⟩ := rfl
    rw [e1, e2, Fin.append_left, Fin.snoc_castSucc]
  · subst h
    have e1 : (⟨k, by omega⟩ : Fin (k + (m + 2))) = Fin.natAdd k 0 := by ext; simp
    have e2 : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [e1, e2, Fin.append_right, Fin.snoc_last]

end Generic

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}
local notation "SConfig" => YangMillsMassGap.R5.SConfigG G
local notation "TConfig" => YangMillsMassGap.R5.TConfigG G
local notation "sHaar" => YangMillsMassGap.R5.sHaarG G
local notation "tHaar" => YangMillsMassGap.R5.tHaarG G
local notation "kpow" => YangMillsMassGap.R5.kpowG G
local notation "slabWeight" => slabWeightG G
local notation "slabKer" => slabKerG G
local notation "slabMeasure" => slabMeasureG G
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

variable (G) in
/-- `H(V_s) = ∫ F(V_s, w) Π ρ dw`: the slab observable with its temporal layers integrated out. -/
def slabTemporalG (β : ℝ) {m : ℕ} (F : SlabObs G S m → ℝ) (Vs : Fin (m + 2) → SConfig S) : ℝ :=
  ∫ w, F (Vs, w) * slabWeight β Vs w ∂(Measure.pi fun _ : Fin (m + 1) => tHaar)

local notation "slabTemporal" => slabTemporalG G

variable (G) in
/-- The slab observable placed at times `r, …, r + m + 1` of the cyclic time `Fin (r + (m + 2))`. -/
def placeG {m : ℕ} (r : ℕ) (F : SlabObs G S m → ℝ)
    (z : (Fin (r + (m + 2)) → SConfig S) × (Fin (r + (m + 2)) → TConfig S)) : ℝ :=
  F (fun j => z.1 (Fin.natAdd r j), fun j => z.2 (Fin.natAdd r j.castSucc))

local notation "place" => placeG G

/-- **Integrating out all temporal links** for fixed slices `V = (V_c, V_s)`. -/
theorem integral_temporal_cyclic (β : ℝ) {m r : ℕ} (F : SlabObs G S m → ℝ)
    (Vc : Fin r → SConfig S) (Vs : Fin (m + 2) → SConfig S) :
    ∫ W, place r F (Fin.append Vc Vs, W) *
        ∏ t : Fin (r + (m + 2)), rho β ((Fin.append Vc Vs : Fin (r + (m + 2)) → SConfig S) t) (W t)
          ((Fin.append Vc Vs : Fin (r + (m + 2)) → SConfig S) (t + 1))
        ∂(Measure.pi fun _ : Fin (r + (m + 2)) => tHaar) =
      (∏ i : Fin r, kernel β (Vc i) ((Fin.snoc Vc (Vs 0) : Fin (r + 1) → SConfig S) i.succ)) *
        (kernel β (Vs (Fin.last (m + 1))) ((Fin.snoc Vc (Vs 0) : Fin (r + 1) → SConfig S) 0) *
          slabTemporal β F Vs) := by
  set V : Fin (r + (m + 2)) → SConfig S := Fin.append Vc Vs with hV
  set c : Fin (r + 1) → SConfig S := Fin.snoc Vc (Vs 0) with hc
  have hVs : ∀ j : Fin (m + 2), V (Fin.natAdd r j) = Vs j := fun j => Fin.append_right _ _ _
  have hVc : ∀ i : Fin r, V (Fin.castAdd (m + 2) i) = Vc i := fun i => Fin.append_left _ _ _
  have hnext : ∀ i : Fin r, V (Fin.castAdd (m + 2) i + 1) = c i.succ := fun i => by
    rw [castAdd_add_one, hV, append_apply_le Vc Vs (i.val + 1) (by omega)]; rfl
  have hzero : V (Fin.natAdd r (Fin.last (m + 1)) + 1) = c 0 := by
    rw [natAdd_last_add_one]
    exact append_apply_le Vc Vs 0 (Nat.zero_le r)
  have hstep : ∀ j : Fin (m + 1), V (Fin.natAdd r j.castSucc + 1) = Vs j.succ := fun j => by
    rw [natAdd_castSucc_add_one, hVs]
  -- split the temporal layers
  rw [integral_append_split tHaar]
  have hpt : ∀ p : (Fin r → TConfig S) × (Fin (m + 2) → TConfig S),
      place r F (V, Fin.append p.1 p.2) *
          ∏ t : Fin (r + (m + 2)), rho β (V t) ((Fin.append p.1 p.2 : Fin (r + (m + 2)) → TConfig S) t) (V (t + 1)) =
        (∏ i : Fin r, rho β (Vc i) (p.1 i) (c i.succ)) *
          ((rho β (Vs (Fin.last (m + 1))) (p.2 (Fin.last (m + 1))) (c 0)) *
            (F (Vs, fun j => p.2 j.castSucc) * slabWeight β Vs (fun j => p.2 j.castSucc))) := fun p => by
    rw [Fin.prod_univ_add, Fin.prod_univ_castSucc]
    simp only [Fin.append_left, Fin.append_right, hVc, hnext, hVs, hstep, hzero]
    unfold placeG slabWeightG
    simp only [Fin.append_right, hVs]
    ring
  simp_rw [hpt]
  rw [integral_prod_mul (f := fun Wc : Fin r → TConfig S => ∏ i : Fin r, rho β (Vc i) (Wc i) (c i.succ))
    (g := fun Ws : Fin (m + 2) → TConfig S => (rho β (Vs (Fin.last (m + 1))) (Ws (Fin.last (m + 1))) (c 0)) *
            (F (Vs, fun j => Ws j.castSucc) * slabWeight β Vs (fun j => Ws j.castSucc)))]
  congr 1
  · rw [integral_fintype_prod_eq_prod
      (fun (i : Fin r) (w : TConfig S) => rho β (Vc i) w (c i.succ))]
    exact Finset.prod_congr rfl fun i _ => integral_rho β _ _
  · rw [integral_snoc_split tHaar]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    rw [integral_prod_mul (f := fun wl : TConfig S => rho β (Vs (Fin.last (m + 1))) wl (c 0))
      (g := fun w : Fin (m + 1) → TConfig S => F (Vs, w) * slabWeight β Vs w), integral_rho]
    rfl

theorem measurable_slabTemporal (β : ℝ) {m : ℕ} {F : SlabObs G S m → ℝ} (hF : Measurable F) :
    Measurable (slabTemporal β F) := by
  have hm : Measurable fun q : (Fin (m + 2) → SConfig S) × (Fin (m + 1) → TConfig S) =>
      F (q.1, q.2) * slabWeight β q.1 q.2 :=
    hF.mul (measurable_slabWeight_comp β measurable_fst measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : Fin (m + 1) => tHaar)).measurable

theorem abs_slabTemporal_le {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℝ} {C : ℝ}
    (hC : ∀ x, |F x| ≤ C) (Vs : Fin (m + 2) → SConfig S) : |slabTemporal β F Vs| ≤ C := by
  have hb : ∀ w : Fin (m + 1) → TConfig S, ‖F (Vs, w) * slabWeight β Vs w‖ ≤ C := fun w => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (slabWeight_nonneg β _ _)]
    have h0 : 0 ≤ C := (abs_nonneg _).trans (hC (Vs, w))
    calc |F (Vs, w)| * slabWeight β Vs w ≤ C * 1 :=
          mul_le_mul (hC _) (slabWeight_le_one hβ _ _) (slabWeight_nonneg β _ _) h0
      _ = C := mul_one C
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin (m + 1) => tHaar)
    (Filter.Eventually.of_forall hb)
  rw [probReal_univ, mul_one] at h
  rw [← Real.norm_eq_abs]
  exact h

/-- The closing transfer kernels form the corridor's weighted chain. -/
theorem closing_eq_chain (β : ℝ) {r : ℕ} (Vc : Fin r → SConfig S) (a b : SConfig S) :
    (∏ i : Fin r, kernel β (Vc i) ((Fin.snoc Vc a : Fin (r + 1) → SConfig S) i.succ)) *
        kernel β b ((Fin.snoc Vc a : Fin (r + 1) → SConfig S) 0) =
      chain β r (fun _ _ => 1) b Vc a := by
  rw [chain_one_eq_prod, Fin.prod_univ_succ, mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · simp only [path, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [path, ← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc]

/-- **The cyclic Fubini identity**: with all temporal links and all slices integrated,
the slab observable at times `r, …, r+m+1` of a cyclic chain of `r + m + 2` steps gives
`∫∫ k_F(a, b) K^{(r)}(b, a) da db`. -/
theorem integral_cyclic_slab {β : ℝ} (hβ : 0 ≤ β) {m r : ℕ} {F : SlabObs G S m → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    ∫ V, ∫ W, place r F (V, W) *
        ∏ t : Fin (r + (m + 2)), rho β (V t) (W t) (V (t + 1))
        ∂(Measure.pi fun _ : Fin (r + (m + 2)) => tHaar) ∂(Measure.pi fun _ : Fin (r + (m + 2)) => sHaar) =
      ∫ a, ∫ b, slabKer β F (a, b) * kpow β r (b, a) ∂sHaar ∂sHaar := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary _))
  rw [integral_append_split sHaar]
  have h1 : ∀ p : (Fin r → SConfig S) × (Fin (m + 2) → SConfig S),
      ∫ W, place r F (Fin.append p.1 p.2, W) *
        ∏ t : Fin (r + (m + 2)), rho β ((Fin.append p.1 p.2 : Fin (r + (m + 2)) → SConfig S) t) (W t)
          ((Fin.append p.1 p.2 : Fin (r + (m + 2)) → SConfig S) (t + 1))
        ∂(Measure.pi fun _ : Fin (r + (m + 2)) => tHaar) =
      slabTemporal β F p.2 * chain β r (fun _ _ => 1) (p.2 (Fin.last (m + 1))) p.1 (p.2 0) := fun p => by
    rw [integral_temporal_cyclic, ← closing_eq_chain]
    ring
  simp_rw [h1]
  -- Fubini: integrate the closing slices first
  have hmeasH := measurable_slabTemporal β hF
  have hchain := measurable_chain (G := G) (S := S) β r (fun _ _ => (1 : ℝ)) (fun _ => measurable_const)
  have hm : Measurable fun p : (Fin r → SConfig S) × (Fin (m + 2) → SConfig S) =>
      slabTemporal β F p.2 * chain β r (fun _ _ => 1) (p.2 (Fin.last (m + 1))) p.1 (p.2 0) := by
    refine (hmeasH.comp measurable_snd).mul ?_
    have hl : Measurable fun p : (Fin r → SConfig S) × (Fin (m + 2) → SConfig S) =>
        p.2 (Fin.last (m + 1)) := (measurable_pi_apply (Fin.last (m + 1))).comp measurable_snd
    have h0 : Measurable fun p : (Fin r → SConfig S) × (Fin (m + 2) → SConfig S) => p.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd
    exact hchain.comp (hl.prodMk (measurable_fst.prodMk h0))
  have hint : Integrable (fun p : (Fin r → SConfig S) × (Fin (m + 2) → SConfig S) =>
      slabTemporal β F p.2 * chain β r (fun _ _ => 1) (p.2 (Fin.last (m + 1))) p.1 (p.2 0))
      ((Measure.pi fun _ : Fin r => sHaar).prod (Measure.pi fun _ : Fin (m + 2) => sHaar)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hc := abs_chain_le hβ zero_le_one r (fun _ _ => (1 : ℝ)) (fun _ _ => by simp)
      (p.2 (Fin.last (m + 1))) p.1 (p.2 0)
    rw [one_pow] at hc
    calc |slabTemporal β F p.2| * |chain β r (fun _ _ => 1) (p.2 (Fin.last (m + 1))) p.1 (p.2 0)|
        ≤ C * 1 := mul_le_mul (abs_slabTemporal_le hβ hC _) hc (abs_nonneg _) hC0
      _ = C := mul_one C
  rw [integral_prod_symm _ hint]
  have h2 : ∀ Vs : Fin (m + 2) → SConfig S,
      ∫ Vc, slabTemporal β F Vs * chain β r (fun _ _ => 1) (Vs (Fin.last (m + 1))) Vc (Vs 0)
        ∂(Measure.pi fun _ : Fin r => sHaar) =
      slabTemporal β F Vs * kpow β r (Vs (Fin.last (m + 1)), Vs 0) := fun Vs => by
    rw [integral_const_mul, integral_chain hβ zero_le_one r (fun _ _ => 1) (fun _ => measurable_const)
      (fun _ _ => by simp), wk_one]
  simp_rw [h2]
  -- split the slab slices `V_s = (a, z, b)`
  rw [integral_cons_split sHaar]
  have hkp := measurable_kpow (G := G) (S := S) β r
  have hbd : ∀ (Vs : Fin (m + 2) → SConfig S) (x y : SConfig S),
      ‖slabTemporal β F Vs * kpow β r (x, y)‖ ≤ C := fun Vs x y => by
    rw [Real.norm_eq_abs, abs_mul]
    calc |slabTemporal β F Vs| * |kpow β r (x, y)| ≤ C * 1 :=
          mul_le_mul (abs_slabTemporal_le hβ hC _) (abs_kpow_le hβ r _) (abs_nonneg _) hC0
      _ = C := mul_one C
  have hintA : Integrable (fun p : SConfig S × (Fin (m + 1) → SConfig S) =>
      slabTemporal β F (Fin.cons p.1 p.2) *
        kpow β r ((Fin.cons p.1 p.2 : Fin (m + 2) → SConfig S) (Fin.last (m + 1)),
          (Fin.cons p.1 p.2 : Fin (m + 2) → SConfig S) 0))
      ((YangMillsMassGap.R5.sHaarG G (S := S)).prod (Measure.pi fun _ : Fin (m + 1) => sHaar)) := by
    have hc := measurable_cons_pair (X := SConfig S) (k := m + 1)
    have hl : Measurable fun p : SConfig S × (Fin (m + 1) → SConfig S) =>
        (Fin.cons p.1 p.2 : Fin (m + 2) → SConfig S) (Fin.last (m + 1)) :=
      (measurable_pi_apply (Fin.last (m + 1))).comp hc
    have h0 : Measurable fun p : SConfig S × (Fin (m + 1) → SConfig S) =>
        (Fin.cons p.1 p.2 : Fin (m + 2) → SConfig S) 0 :=
      (measurable_pi_apply 0).comp hc
    refine Integrable.of_bound ((hmeasH.comp hc).mul (hkp.comp (hl.prodMk h0))).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => hbd _ _ _)
  rw [integral_prod _ hintA]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  show ∫ Vt, slabTemporal β F (Fin.cons a Vt) *
      kpow β r ((Fin.cons a Vt : Fin (m + 2) → SConfig S) (Fin.last (m + 1)),
        (Fin.cons a Vt : Fin (m + 2) → SConfig S) 0) ∂(Measure.pi fun _ : Fin (m + 1) => sHaar) = _
  rw [integral_snoc_split sHaar]
  have hpt : ∀ q : SConfig S × (Fin m → SConfig S),
      slabTemporal β F (Fin.cons a (Fin.snoc q.2 q.1)) *
        kpow β r ((Fin.cons a (Fin.snoc q.2 q.1) : Fin (m + 2) → SConfig S) (Fin.last (m + 1)),
          (Fin.cons a (Fin.snoc q.2 q.1) : Fin (m + 2) → SConfig S) 0) =
      slabTemporal β F (path a q.2 q.1) * kpow β r (q.1, a) := fun q => by
    rw [show (Fin.cons a (Fin.snoc q.2 q.1) : Fin (m + 2) → SConfig S) = path a q.2 q.1 from rfl,
      path_last, path_zero]
  simp_rw [hpt]
  have hintB : Integrable (fun q : SConfig S × (Fin m → SConfig S) =>
      slabTemporal β F (path a q.2 q.1) * kpow β r (q.1, a))
      ((YangMillsMassGap.R5.sHaarG G (S := S)).prod (Measure.pi fun _ : Fin m => sHaar)) := by
    have hp : Measurable fun q : SConfig S × (Fin m → SConfig S) => path a q.2 q.1 :=
      (measurable_path (G := G) (S := S) m).comp
        (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
    refine Integrable.of_bound ((hmeasH.comp hp).mul
      (hkp.comp (measurable_fst.prodMk measurable_const))).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q => hbd _ _ _)
  rw [integral_prod _ hintB]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  show ∫ z, slabTemporal β F (path a z b) * kpow β r (b, a) ∂(Measure.pi fun _ : Fin m => sHaar) =
    slabKer β F (a, b) * kpow β r (b, a)
  rw [integral_mul_const]
  congr 1
  unfold slabKerG slabMeasureG
  rw [integral_prod _ (by
    have := integrable_slabIntegrand (G := G) (S := S) hβ hF hC a b
    unfold slabMeasureG at this
    exact this)]
  rfl

/-! ## From the torus to the cyclic chain -/

local notation "slices" => YangMillsMassGap.R5.slicesG G
local notation "sAction" => YangMillsMassGap.R5.sActionG G
local notation "transferOp" => YangMillsMassGap.R5.transferOpG G
local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G

/-- The Wilson weight of a sliced configuration is the cyclic product of step weights. -/
theorem sliceWeight_eq_prod {n : ℕ} [NeZero n] (β : ℝ) (V : ZMod n → SConfig S)
    (W : ZMod n → TConfig S) :
    sliceWeightG G β (V, W) = ∏ t, rho β (V t) (W t) (V (t + 1)) := by
  unfold sliceWeightG rho
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hshift : ∏ t : ZMod n, Real.exp (-(β / 2) * sAction (V (t + 1))) =
      ∏ t, Real.exp (-(β / 2) * sAction (V t)) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun t => rfl
  rw [hshift, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [← Real.exp_add]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

instance neZero_slabTime (r m : ℕ) : NeZero (r + (m + 2)) := ⟨by omega⟩

/-- **Moment identity on the torus** (unnormalized): for the rectangular torus with time extent
`r + m + 2`, the Wilson integral of the slab observable placed at times `r, …, r+m+1` is
`∫∫ k_F(a, b) K^{(r)}(b, a) da db`. -/
theorem integral_torus_slab {β : ℝ} (hβ : 0 ≤ β) {m r : ℕ} {F : SlabObs G S m → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    ∫ U, place r F (slices U) * boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) =
      ∫ a, ∫ b, slabKer β F (a, b) * kpow β r (b, a) ∂sHaar ∂sHaar := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary _))
  have hpm : Measurable (placeG G (S := S) r F) := by
    unfold placeG
    refine hF.comp ?_
    exact (measurable_pi_lambda _ fun j => (measurable_pi_apply _).comp measurable_fst).prodMk
      (measurable_pi_lambda _ fun j => (measurable_pi_apply _).comp measurable_snd)
  have hgm : Measurable fun z : (ZMod (r + (m + 2)) → SConfig S) × (ZMod (r + (m + 2)) → TConfig S) =>
      place r F z * sliceWeightG G β z :=
    hpm.mul (continuous_sliceWeight β).measurable
  have hint : Integrable (fun z : (ZMod (r + (m + 2)) → SConfig S) × (ZMod (r + (m + 2)) → TConfig S) =>
      place r F z * sliceWeightG G β z)
      ((Measure.pi fun _ : ZMod (r + (m + 2)) => sHaar).prod
        (Measure.pi fun _ : ZMod (r + (m + 2)) => tHaar)) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable C (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |sliceWeightG G β z| ≤ 1 := by
      unfold sliceWeightG
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (Finset.sum_nonneg fun t _ => ?_)))
      exact add_nonneg (sAction_nonneg _) (tAction_nonneg _ _ _)
    calc |place r F z| * |sliceWeightG G β z| ≤ C * 1 :=
          mul_le_mul (hC _) h1 (abs_nonneg _) hC0
      _ = C := mul_one C
  have h := integral_map (μ := YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S))
    measurable_slices.aemeasurable hgm.aestronglyMeasurable
  rw [haarConfig_map_slices] at h
  calc ∫ U, place r F (slices U) * boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S))
      = ∫ U, place r F (slices U) * sliceWeightG G β (slices U)
          ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun U => by
          show place r F (slices U) * boltz β U = place r F (slices U) * sliceWeightG G β (slices U)
          rw [boltz_eq_sliceWeight])
    _ = ∫ z, place r F z * sliceWeightG G β z ∂((Measure.pi fun _ : ZMod (r + (m + 2)) => sHaar).prod
          (Measure.pi fun _ : ZMod (r + (m + 2)) => tHaar)) := h.symm
    _ = ∫ V, ∫ W, place r F (V, W) * sliceWeightG G β (V, W)
          ∂(Measure.pi fun _ : ZMod (r + (m + 2)) => tHaar)
          ∂(Measure.pi fun _ : ZMod (r + (m + 2)) => sHaar) := integral_prod _ hint
    _ = ∫ V, ∫ W, place r F (V, W) * ∏ t, rho β (V t) (W t) (V (t + 1))
          ∂(Measure.pi fun _ : ZMod (r + (m + 2)) => tHaar)
          ∂(Measure.pi fun _ : ZMod (r + (m + 2)) => sHaar) := by
        simp_rw [sliceWeight_eq_prod]
    _ = _ := integral_cyclic_slab hβ hF hC

/-! ## Symmetry of the iterated kernel and the trace -/

theorem kcomp_assoc {k₁ k₂ k₃ : SConfig S × SConfig S → ℝ} (hk₁ : Measurable k₁)
    (hk₂ : Measurable k₂) (hk₃ : Measurable k₃) {C₁ C₂ C₃ : ℝ} (hC₁ : ∀ p, |k₁ p| ≤ C₁)
    (hC₂ : ∀ p, |k₂ p| ≤ C₂) (hC₃ : ∀ p, |k₃ p| ≤ C₃) (p : SConfig S × SConfig S) :
    kcomp (kcomp k₁ k₂) k₃ p = kcomp k₁ (kcomp k₂ k₃) p := by
  have hint : Integrable (Function.uncurry fun c e : SConfig S => k₁ (p.1, e) * k₂ (e, c) * k₃ (c, p.2))
      ((YangMillsMassGap.R5.sHaarG G (S := S)).prod (YangMillsMassGap.R5.sHaarG G (S := S))) := by
    have hm : Measurable (Function.uncurry fun c e : SConfig S => k₁ (p.1, e) * k₂ (e, c) * k₃ (c, p.2)) :=
      ((hk₁.comp (measurable_const.prodMk measurable_snd)).mul
        (hk₂.comp (measurable_snd.prodMk measurable_fst))).mul
        (hk₃.comp (measurable_fst.prodMk measurable_const))
    refine Integrable.of_bound hm.aestronglyMeasurable (C₁ * C₂ * C₃)
      (Filter.Eventually.of_forall fun q => ?_)
    show ‖k₁ (p.1, q.2) * k₂ (q.2, q.1) * k₃ (q.1, p.2)‖ ≤ C₁ * C₂ * C₃
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h2 := (abs_nonneg _).trans (hC₂ (q.2, q.1))
    have h3 := (abs_nonneg _).trans (hC₃ (q.1, p.2))
    have h1 := (abs_nonneg _).trans (hC₁ (p.1, q.2))
    exact mul_le_mul (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) h1)
      (hC₃ _) (abs_nonneg _) (mul_nonneg h1 h2)
  unfold kcomp
  calc ∫ c, (∫ e, k₁ (p.1, e) * k₂ (e, c) ∂sHaar) * k₃ (c, p.2) ∂sHaar
      = ∫ c, ∫ e, k₁ (p.1, e) * k₂ (e, c) * k₃ (c, p.2) ∂sHaar ∂sHaar :=
        integral_congr_ae (Filter.Eventually.of_forall fun c => (integral_mul_const _ _).symm)
    _ = ∫ e, ∫ c, k₁ (p.1, e) * k₂ (e, c) * k₃ (c, p.2) ∂sHaar ∂sHaar := integral_integral_swap hint
    _ = ∫ e, k₁ (p.1, e) * ∫ c, k₂ (e, c) * k₃ (c, p.2) ∂sHaar ∂sHaar :=
        integral_congr_ae (Filter.Eventually.of_forall fun e => by
          show ∫ c, k₁ (p.1, e) * k₂ (e, c) * k₃ (c, p.2) ∂sHaar =
            k₁ (p.1, e) * ∫ c, k₂ (e, c) * k₃ (c, p.2) ∂sHaar
          rw [← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun c => by ring))

theorem kpow_comm {β : ℝ} (hβ : 0 ≤ β) : ∀ (n : ℕ) (p : SConfig S × SConfig S),
    kcomp (kpow β n) (fun q => kernel β q.1 q.2) p = kpow β (n + 1) p
  | 0, _ => rfl
  | n + 1, p => by
    show kcomp (kcomp (fun q => kernel β q.1 q.2) (kpow β n)) (fun q => kernel β q.1 q.2) p = _
    rw [kcomp_assoc (measurable_kernel β) (measurable_kpow β n) (measurable_kernel β)
      (fun q : SConfig S × SConfig S => abs_kernel_le hβ q.1 q.2) (abs_kpow_le hβ n)
      (fun q : SConfig S × SConfig S => abs_kernel_le hβ q.1 q.2)]
    show ∫ e, kernel β p.1 e * kcomp (kpow β n) (fun q => kernel β q.1 q.2) (e, p.2) ∂sHaar =
      ∫ e, kernel β p.1 e * kpow β (n + 1) (e, p.2) ∂sHaar
    simp_rw [kpow_comm hβ n]

/-- **The iterated transfer kernel is symmetric**, pointwise. -/
theorem kpow_symm {β : ℝ} (hβ : 0 ≤ β) : ∀ (n : ℕ) (a b : SConfig S),
    kpow β n (a, b) = kpow β n (b, a)
  | 0, a, b => kernel_symm β a b
  | n + 1, a, b => by
    rw [← kpow_comm hβ n (b, a)]
    show ∫ c, kernel β a c * kpow β n (c, b) ∂sHaar = ∫ c, kpow β n (b, c) * kernel β c a ∂sHaar
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    show kernel β a c * kpow β n (c, b) = kpow β n (b, c) * kernel β c a
    rw [kpow_symm hβ n c b, kernel_symm β a c, mul_comm]

theorem isSymmetric_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →L[ℂ] E} (hs : (T : E →ₗ[ℂ] E).IsSymmetric) :
    ∀ k : ℕ, ((T ^ k : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric
  | 0 => fun x y => by simp
  | k + 1 => fun x y => by
    have ih := isSymmetric_pow hs k
    show inner ℂ ((T ^ (k + 1)) x) y = inner ℂ x ((T ^ (k + 1)) y)
    have e1 : (T ^ (k + 1)) x = T ((T ^ k) x) := by rw [pow_succ']; rfl
    have e2 : (T ^ (k + 1)) y = (T ^ k) (T y) := by rw [pow_succ]; rfl
    rw [e1, e2, show inner ℂ (T ((T ^ k) x)) y = inner ℂ ((T ^ k) x) (T y) from hs _ _]
    exact ih _ _

/-- **The moment as a trace**: in any Hilbert basis,
`Σ_i ⟪b_i, T^{r+1} A_F b_i⟫ = ∫∫ k_F(a, b) K^{(r)}(b, a) da db`. -/
theorem hasSum_trace_slab {β : ℝ} (hβ : 0 ≤ β) {m r : ℕ} {F : SlabObs G S m → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => inner ℂ (b i) (((transferOp hβ) ^ (r + 1)) (slabOp hβ hF hC (b i))))
      ((∫ a, ∫ b, slabKer β F (a, b) * kpow β r (b, a) ∂sHaar ∂sHaar : ℝ) : ℂ) := by
  have hs := hasSum_inner_kOp b (measurable_kpow β r) (measurable_slabKer β hF)
    (abs_kpow_le hβ r) (abs_slabKer_le hβ hC)
  have hsym := isSymmetric_pow (transferOp_isSymmetric (G := G) (S := S) hβ) (r + 1)
  have hf : (fun i => inner ℂ (b i) (((transferOp hβ) ^ (r + 1)) (slabOp hβ hF hC (b i)))) =
      fun i => inner ℂ (kOp (measurable_kpow β r) (abs_kpow_le hβ r) (b i))
        (kOp (measurable_slabKer β hF) (abs_slabKer_le hβ hC) (b i)) := funext fun i => by
    rw [← transferOp_pow hβ r]
    exact (hsym (b i) _).symm
  have hv : ∫ x, ∫ y, kpow β r (x, y) * slabKer β F (x, y) ∂sHaar ∂sHaar =
      ∫ a, ∫ b, slabKer β F (a, b) * kpow β r (b, a) ∂sHaar ∂sHaar :=
    integral_congr_ae (Filter.Eventually.of_forall fun x =>
      integral_congr_ae (Filter.Eventually.of_forall fun y => by
        show kpow β r (x, y) * slabKer β F (x, y) = slabKer β F (x, y) * kpow β r (y, x)
        rw [kpow_symm hβ r x y, mul_comm]))
  rw [hf, ← hv]
  exact hs

/-- **Moment identity (unnormalized)**: the Wilson integral of a slab observable on the torus of
time extent `r + m + 2` is the trace `Tr(T^{r+1} A_F)`, in any Hilbert basis. -/
theorem hasSum_trace_torus_slab {β : ℝ} (hβ : 0 ≤ β) {m r : ℕ} {F : SlabObs G S m → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => inner ℂ (b i) (((transferOp hβ) ^ (r + 1)) (slabOp hβ hF hC (b i))))
      ((∫ U, place r F (slices U) * boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) : ℝ) : ℂ) := by
  rw [integral_torus_slab hβ hF hC]
  exact hasSum_trace_slab hβ hF hC b

/-- **Moment identity (normalized by the top eigenvalue)**: with `K = μ₀⁻¹ T` and
`Â_F = μ₀^{-(m+1)} A_F`, `Σ_i ⟪b_i, K^{r+1} Â_F b_i⟫ = μ₀^{-(r+m+2)} ∫ F e^{-βS}`. -/
theorem hasSum_trace_torus_slabN {β : ℝ} (hβ : 0 ≤ β) {m r : ℕ} {F : SlabObs G S m → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) (μ₀ : ℝ) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbert S)) :
    HasSum (fun i => inner ℂ (b i) (((((μ₀⁻¹ : ℝ) : ℂ) • transferOp hβ) ^ (r + 1))
        (slabOpN hβ hF hC μ₀ (b i))))
      (((μ₀ ^ (r + (m + 2)))⁻¹ * ∫ U, place r F (slices U) * boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) : ℝ) : ℂ) := by
  have hc : ((μ₀⁻¹ : ℝ) : ℂ) ^ (r + 1) * (((μ₀ ^ (m + 1))⁻¹ : ℝ) : ℂ) =
      (((μ₀ ^ (r + (m + 2)))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_pow, ← mul_inv, ← pow_add,
      show r + 1 + (m + 1) = r + (m + 2) by ring]
  have hfun : (fun i => inner ℂ (b i) (((((μ₀⁻¹ : ℝ) : ℂ) • transferOp hβ) ^ (r + 1))
        (slabOpN hβ hF hC μ₀ (b i)))) =
      fun i => (((μ₀ ^ (r + (m + 2)))⁻¹ : ℝ) : ℂ) *
        inner ℂ (b i) (((transferOp hβ) ^ (r + 1)) (slabOp hβ hF hC (b i))) := funext fun i => by
    unfold slabOpN
    rw [smul_pow, smul_apply, smul_apply, map_smul,
      inner_smul_right, inner_smul_right, ← mul_assoc, hc]
  have hval : ((((μ₀ ^ (r + (m + 2)))⁻¹ * ∫ U, place r F (slices U) * boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) : ℝ) : ℂ)) =
      (((μ₀ ^ (r + (m + 2)))⁻¹ : ℝ) : ℂ) * ((∫ U, place r F (slices U) * boltz β U
        ∂(YangMillsMassGap.G5B.haarConfigG G (Site := RTorus (r + (m + 2)) S)) : ℝ) : ℂ) :=
    Complex.ofReal_mul _ _
  rw [hfun, hval]
  exact (hasSum_trace_torus_slab (r := r) hβ hF hC b).mul_left _
end MassGapBridge.Slab
