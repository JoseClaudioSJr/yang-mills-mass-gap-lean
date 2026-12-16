import HB097Norm
import HB097P100

/-! # HB-107: the one-sided two-moment route (abstract part)

With `X = Y` (HB-105, `left_adjoint_eq_right`) the φ_s smear is, on a fixed torus,
`corrMix X X σ u v + mixTr X X σ u v = T₁(X)(u, v) / Z` (`corrMix_self_add_mixTr`), with
`T₁(u, v) = Σ_{(i,k)} λᵢᵛ λₖᵘ |⟪bₖ, X bᵢ⟫|²` (upstream `gTerm`). Along `u_s + v_s = n` fixed:

* `pair_diff_le`: each pair with `λₖ ≤ λᵢ` decreases (bounded by its value at `s = 1`), each pair
  with `λₖ ≥ λᵢ` increases (difference `≤ 0`);
* `vac_pair_diff_le`: the vacuum column `i = j0` decays like `ρ^{u_s − u_1}`;
* `T1_diff_le_reference` (**`thermal_diff_le_reference`** + vacuum):
  `T₁(s) − T₁(t) ≤ ρ^{u_s−u_1} V₁ + R₁`, `V₁ + R₁ = T₁(1)`, `V₁, R₁ ≥ 0`
  (only one-sided: no absolute value, no new bound);
* `R1_eq_fiber`, `thermal_ref_sq_le`: `R₁ = Σ_{i≠j0} λᵢ^{v₁} ⟪X bᵢ, K^{u₁} X bᵢ⟫` and, by
  `thermal_four_slab_bound` with `A = X†`, `B = X` (so `C_A = C_B = X† K^{u₁} X`),
  `R₁² ≤ (Σ_{i≠j0} λᵢˡ) · H₁`, `H₁ = Tr(K^{u_A} C K^{v_A} C)` — one four-slab moment.

Pure Hilbert-space statements; no hypothesis beyond `Spec`, the eigenbasis and the gap `ρ` on
`λ` (which on the lattice comes from the seed, `uniform_rate_of_seed`). -/

set_option autoImplicit false

noncomputable section

namespace HB097

open MassGapBridge.Replica

section OneSided

/-! ## 1. Pointwise, real numbers -/

/-- **A pair along a fixed torus.** `u_s + v_s = u_t + v_t = u_1 + v_1`, `u_1 ≤ u_s ≤ u_t`:
`aᵛˢ cᵘˢ − aᵛᵗ cᵘᵗ ≤ aᵛ¹ cᵘ¹` (decreasing pairs bounded by the reference, increasing ones
contribute `≤ 0`). -/
theorem pair_diff_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) {us vs ut vt u1 v1 : ℕ}
    (hs : u1 ≤ us) (hst : us ≤ ut) (hn1 : us + vs = u1 + v1) (hn2 : ut + vt = u1 + v1) :
    a ^ vs * c ^ us - a ^ vt * c ^ ut ≤ a ^ v1 * c ^ u1 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hst
  have hv1 : v1 = vs + e := by omega
  have hvs : vs = vt + δ := by omega
  have h0 : 0 ≤ a ^ vt * c ^ (u1 + e + δ) := by positivity
  have hP : 0 ≤ a ^ v1 * c ^ u1 := by positivity
  rcases le_total c a with h | h
  · have hce : c ^ e ≤ a ^ e := pow_le_pow_left₀ hc h e
    have hk : 0 ≤ a ^ vs * c ^ u1 := by positivity
    have : a ^ vs * c ^ (u1 + e) ≤ a ^ v1 * c ^ u1 := by
      rw [hv1, pow_add, pow_add]
      calc a ^ vs * (c ^ u1 * c ^ e) = (a ^ vs * c ^ u1) * c ^ e := by ring
        _ ≤ (a ^ vs * c ^ u1) * a ^ e := mul_le_mul_of_nonneg_left hce hk
        _ = a ^ vs * a ^ e * c ^ u1 := by ring
    linarith
  · have hae : a ^ δ ≤ c ^ δ := pow_le_pow_left₀ ha h δ
    have hk : 0 ≤ a ^ vt * c ^ (u1 + e) := by positivity
    have : a ^ vs * c ^ (u1 + e) ≤ a ^ vt * c ^ (u1 + e + δ) := by
      rw [hvs, pow_add a vt δ, pow_add c (u1 + e) δ]
      calc a ^ vt * a ^ δ * c ^ (u1 + e) = (a ^ vt * c ^ (u1 + e)) * a ^ δ := by ring
        _ ≤ (a ^ vt * c ^ (u1 + e)) * c ^ δ := mul_le_mul_of_nonneg_left hae hk
        _ = a ^ vt * (c ^ (u1 + e) * c ^ δ) := by ring
    linarith

/-- **The vacuum column.** `c ≤ ρ` or `c = 1`, `u_1 ≤ u_s ≤ u_t`:
`cᵘˢ − cᵘᵗ ≤ ρ^{u_s − u_1} cᵘ¹`. -/
theorem vac_pair_diff_le {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (hcρ : c ≤ ρ ∨ c = 1)
    {us ut u1 : ℕ} (hs : u1 ≤ us) (hst : us ≤ ut) :
    c ^ us - c ^ ut ≤ ρ ^ (us - u1) * c ^ u1 := by
  rcases hcρ with h | rfl
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hs
    have he : u1 + e - u1 = e := by omega
    rw [he, pow_add]
    have h1 : c ^ e ≤ ρ ^ e := pow_le_pow_left₀ hc h e
    have h2 : 0 ≤ c ^ ut := pow_nonneg hc ut
    have h3 : 0 ≤ c ^ u1 := pow_nonneg hc u1
    nlinarith
  · simp only [one_pow, sub_self, mul_one]
    exact pow_nonneg hρ _

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type} (b : HilbertBasis ι ℂ E) {lam : ι → ℝ}

/-! ## 2. `X = Y`: the φ_s smear is `T₁ / Z` -/

theorem gTerm_smul (A : E →L[ℂ] E) (c : ℂ) (u v : ℕ) (p : ι × ι) :
    gTerm b (c • A) lam u v p = ‖c‖ ^ 2 * gTerm b A lam u v p := by
  unfold gTerm coef
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, norm_mul, mul_pow]
  ring

theorem T1_smul (A : E →L[ℂ] E) (c : ℂ) (u v : ℕ) :
    T1 b (c • A) lam u v = ‖c‖ ^ 2 * T1 b A lam u v := by
  unfold T1
  rw [← tsum_mul_left]
  exact tsum_congr fun p => gTerm_smul b A c u v p

theorem polA_self (X : E →L[ℂ] E) (k : Fin 4) :
    HB096.polA X X k = (1 + Complex.I ^ (k : ℕ)) • X := by
  rw [HB096.polA, add_smul, one_smul]

/-- **Diagonal mixed form.** `corrMix X X + mixTr X X = T₁(X)(u, v) / Z_{2σ+u+v}`. -/
theorem corrMix_self_add_mixTr (X : E →L[ℂ] E) (σ u v : ℕ) :
    HB096.corrMix b (lam := lam) X X σ u v + mixTr b (lam := lam) X X σ u v =
      ((T1 b X lam u v / Zs lam (2 * σ + u + v) : ℝ) : ℂ) := by
  rw [corrMix_add_mixTr]
  simp only [polA_self, T1_smul]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have n0 : ‖(1 : ℂ) + Complex.I ^ 0‖ ^ 2 = 4 := by norm_num
  have n1 : ‖(1 : ℂ) + Complex.I ^ 1‖ ^ 2 = 2 := by
    rw [pow_one, Complex.sq_norm, Complex.normSq_apply]; norm_num
  have n2 : ‖(1 : ℂ) + Complex.I ^ 2‖ ^ 2 = 0 := by rw [hI2]; simp
  have n3 : ‖(1 : ℂ) + Complex.I ^ 3‖ ^ 2 = 2 := by
    rw [hI3, Complex.sq_norm, Complex.normSq_apply]; norm_num
  rw [n0, n1, n2, n3, hI2, hI3]
  push_cast
  ring

/-! ## 3. `thermal_diff_le_reference` -/

variable [DecidableEq ι]

variable (lam) in
/-- Vacuum column of `T₁(u₁, v₁)`: the pairs `(j0, k)`. -/
def vacPart (X : E →L[ℂ] E) (j0 : ι) (u v : ℕ) (p : ι × ι) : ℝ :=
  if p.1 = j0 then gTerm b X lam u v p else 0

variable (lam) in
/-- Thermal reference of `T₁(u₁, v₁)`: the pairs `(i, k)` with `i ≠ j0`. -/
def thPart (X : E →L[ℂ] E) (j0 : ι) (u v : ℕ) (p : ι × ι) : ℝ :=
  if p.1 = j0 then 0 else gTerm b X lam u v p

theorem vacPart_add_thPart (X : E →L[ℂ] E) (j0 : ι) (u v : ℕ) (p : ι × ι) :
    vacPart b lam X j0 u v p + thPart b lam X j0 u v p = gTerm b X lam u v p := by
  unfold vacPart thPart; split_ifs <;> simp

theorem summable_vacPart (hl : Spec lam) (X : E →L[ℂ] E) (j0 : ι) (u : ℕ) {v : ℕ} (hv : 2 ≤ v) :
    Summable (vacPart b lam X j0 u v) :=
  Summable.of_nonneg_of_le (fun p => by unfold vacPart; split_ifs
                                        · exact gTerm_nonneg b X hl u v p
                                        · exact le_rfl)
    (fun p => by unfold vacPart; split_ifs
                 · exact le_rfl
                 · exact gTerm_nonneg b X hl u v p) (summable_gTerm b X hl u hv)

theorem summable_thPart (hl : Spec lam) (X : E →L[ℂ] E) (j0 : ι) (u : ℕ) {v : ℕ} (hv : 2 ≤ v) :
    Summable (thPart b lam X j0 u v) :=
  Summable.of_nonneg_of_le (fun p => by unfold thPart; split_ifs
                                        · exact le_rfl
                                        · exact gTerm_nonneg b X hl u v p)
    (fun p => by unfold thPart; split_ifs
                 · exact gTerm_nonneg b X hl u v p
                 · exact le_rfl) (summable_gTerm b X hl u hv)

theorem tsum_vacPart_add_thPart (hl : Spec lam) (X : E →L[ℂ] E) (j0 : ι) (u : ℕ) {v : ℕ}
    (hv : 2 ≤ v) :
    ∑' p, vacPart b lam X j0 u v p + ∑' p, thPart b lam X j0 u v p = T1 b X lam u v := by
  rw [← (summable_vacPart b hl X j0 u hv).tsum_add (summable_thPart b hl X j0 u hv)]
  exact tsum_congr fun p => vacPart_add_thPart b X j0 u v p

theorem tsum_vacPart_nonneg (hl : Spec lam) (X : E →L[ℂ] E) (j0 : ι) (u v : ℕ) :
    0 ≤ ∑' p, vacPart b lam X j0 u v p :=
  tsum_nonneg fun p => by unfold vacPart; split_ifs
                          · exact gTerm_nonneg b X hl u v p
                          · exact le_rfl

theorem tsum_thPart_nonneg (hl : Spec lam) (X : E →L[ℂ] E) (j0 : ι) (u v : ℕ) :
    0 ≤ ∑' p, thPart b lam X j0 u v p :=
  tsum_nonneg fun p => by unfold thPart; split_ifs
                          · exact le_rfl
                          · exact gTerm_nonneg b X hl u v p

/-- **Pairwise one-sided bound.** -/
theorem gTerm_diff_le (hl : Spec lam) {j0 : ι} (h1 : lam j0 = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i, i ≠ j0 → lam i ≤ ρ) (X : E →L[ℂ] E) {us vs ut vt u1 v1 : ℕ}
    (hs : u1 ≤ us) (hst : us ≤ ut) (hn1 : us + vs = u1 + v1) (hn2 : ut + vt = u1 + v1)
    (p : ι × ι) :
    gTerm b X lam us vs p - gTerm b X lam ut vt p ≤
      ρ ^ (us - u1) * vacPart b lam X j0 u1 v1 p + thPart b lam X j0 u1 v1 p := by
  have hq : 0 ≤ ‖coef b X p.2 p.1‖ ^ 2 := sq_nonneg _
  unfold vacPart thPart gTerm
  by_cases hp : p.1 = j0
  · rw [if_pos hp, if_pos hp, add_zero]
    have hc : lam p.2 ≤ ρ ∨ lam p.2 = 1 := by
      by_cases hk : p.2 = j0
      · right; rw [hk, h1]
      · left; exact hρ _ hk
    have key := mul_le_mul_of_nonneg_right (vac_pair_diff_le (hl.nonneg p.2) hρ0 hc hs hst) hq
    have hl1 : lam p.1 = 1 := by rw [hp, h1]
    rw [hl1]
    simp only [one_pow, one_mul]
    linarith
  · rw [if_neg hp, if_neg hp, mul_zero, zero_add]
    have key := mul_le_mul_of_nonneg_right
      (pair_diff_le (hl.nonneg p.1) (hl.nonneg p.2) hs hst hn1 hn2) hq
    linarith

/-- **`thermal_diff_le_reference` (with the vacuum column).** Along a fixed torus
(`u_s + v_s = u_t + v_t = u_1 + v_1`, `u_1 ≤ u_s ≤ u_t`, `2 ≤ v_t`):
`T₁(u_s, v_s) − T₁(u_t, v_t) ≤ ρ^{u_s − u_1} V₁ + R₁`. One-sided; the increasing pairs are
discarded. -/
theorem T1_diff_le_reference (hl : Spec lam) {j0 : ι} (h1 : lam j0 = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i, i ≠ j0 → lam i ≤ ρ) (X : E →L[ℂ] E) {us vs ut vt u1 v1 : ℕ}
    (hs : u1 ≤ us) (hst : us ≤ ut) (hn1 : us + vs = u1 + v1) (hn2 : ut + vt = u1 + v1)
    (hvt : 2 ≤ vt) :
    T1 b X lam us vs - T1 b X lam ut vt ≤
      ρ ^ (us - u1) * ∑' p, vacPart b lam X j0 u1 v1 p + ∑' p, thPart b lam X j0 u1 v1 p := by
  have hvs : 2 ≤ vs := by omega
  have hv1 : 2 ≤ v1 := by omega
  have hd : HasSum (fun p => gTerm b X lam us vs p - gTerm b X lam ut vt p)
      (T1 b X lam us vs - T1 b X lam ut vt) :=
    (summable_gTerm b X hl us hvs).hasSum.sub (summable_gTerm b X hl ut hvt).hasSum
  have hr : HasSum (fun p => ρ ^ (us - u1) * vacPart b lam X j0 u1 v1 p +
      thPart b lam X j0 u1 v1 p)
      (ρ ^ (us - u1) * ∑' p, vacPart b lam X j0 u1 v1 p + ∑' p, thPart b lam X j0 u1 v1 p) :=
    ((summable_vacPart b hl X j0 u1 hv1).hasSum.mul_left _).add
      (summable_thPart b hl X j0 u1 hv1).hasSum
  exact hasSum_le (fun p => gTerm_diff_le b hl h1 hρ0 hρ X hs hst hn1 hn2 p) hd hr

/-- **Step 4.** `T₁(s) − T₁(t) ≤ ρ^{u_s−u_1} T₁(1) + R₁` (`ρ ≤ 1` not needed). -/
theorem T1_diff_le_ref_total (hl : Spec lam) {j0 : ι} (h1 : lam j0 = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i, i ≠ j0 → lam i ≤ ρ) (X : E →L[ℂ] E) {us vs ut vt u1 v1 : ℕ}
    (hs : u1 ≤ us) (hst : us ≤ ut) (hn1 : us + vs = u1 + v1) (hn2 : ut + vt = u1 + v1)
    (hvt : 2 ≤ vt) :
    T1 b X lam us vs - T1 b X lam ut vt ≤
      ρ ^ (us - u1) * T1 b X lam u1 v1 + ∑' p, thPart b lam X j0 u1 v1 p := by
  have hv1 : 2 ≤ v1 := by omega
  have h := T1_diff_le_reference b hl h1 hρ0 hρ X hs hst hn1 hn2 hvt
  have e := tsum_vacPart_add_thPart b hl X j0 u1 hv1
  have hR := tsum_thPart_nonneg b hl X j0 u1 v1
  have hp : 0 ≤ ρ ^ (us - u1) := pow_nonneg hρ0 _
  have : ρ ^ (us - u1) * ∑' p, vacPart b lam X j0 u1 v1 p ≤ ρ ^ (us - u1) * T1 b X lam u1 v1 :=
    mul_le_mul_of_nonneg_left (by linarith) hp
  linarith

/-! ## 4. The reference `R₁` and the four-slab moment -/

/-- `R₁` as a fibre sum: `Σᵢ (i ≠ j0) λᵢ^{v₁} Σₖ λₖ^{u₁} |⟪bₖ, X bᵢ⟫|²`. -/
theorem R1_eq_fiber (hl : Spec lam) (X : E →L[ℂ] E) (j0 : ι) (u1 : ℕ) {v1 : ℕ} (hv1 : 2 ≤ v1) :
    ∑' p, thPart b lam X j0 u1 v1 p =
      ∑' i, (if i = j0 then 0 else lam i ^ v1 * ∑' k, lam k ^ u1 * ‖coef b X k i‖ ^ 2) := by
  have hs := summable_thPart b hl X j0 u1 hv1
  rw [hs.tsum_prod' (fun i => ?_)]
  · refine tsum_congr fun i => ?_
    by_cases hi : i = j0
    · simp [thPart, hi]
    · simp only [thPart, hi, if_false, gTerm]
      rw [← tsum_mul_left]
      exact tsum_congr fun k => by ring
  · by_cases hi : i = j0
    · simp [thPart, hi]
    · simp only [thPart, hi, if_false]
      exact summable_gTerm_fiber b X hl u1 v1 i

variable {K : E →L[ℂ] E}

/-- The inner fibre sum is the positive form `⟪X bᵢ, K^{u₁} X bᵢ⟫`. -/
theorem fiber_eq_form (hs : K.IsSymmetric) (hK : ∀ i, K (b i) = (lam i : ℂ) • b i)
    (X : E →L[ℂ] E) (u1 : ℕ) (i : ι) :
    ∑' k, lam k ^ u1 * ‖coef b X k i‖ ^ 2 =
      RCLike.re (inner ℂ (X (b i)) ((K ^ u1) (X (b i)))) :=
  (HB097P.form_hasSum b K lam (fun x y => hs x y) hK u1 (X (b i))).tsum_eq

/-- **Step 5: `thermal_four_slab_bound` with `A = X†`, `B = X`.** With `C = X† K^{u₁} X`,
`2v₁ = l + u_A + v_A`: `R₁² ≤ (Σ_{i≠j0} λᵢˡ) · Σᵢ λᵢ^{u_A} ⟪C bᵢ, K^{v_A} C bᵢ⟫`. -/
theorem thermal_ref_sq_le (hl : Spec lam) (hs : K.IsSymmetric)
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (X : E →L[ℂ] E) (j0 : ι) {u1 v1 l uA vA : ℕ}
    (hv1 : 2 ≤ v1) (hA2 : 2 * v1 = l + (uA + vA)) (hZ : Summable fun i => lam i ^ l)
    (hH : Summable fun i => lam i ^ uA *
      RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint X * K ^ u1 * X) (b i))
        ((K ^ vA) ((ContinuousLinearMap.adjoint X * K ^ u1 * X) (b i))))) :
    (∑' p, thPart b lam X j0 u1 v1 p) ^ 2 ≤
      (∑' i, Function.update (fun i => lam i ^ l) j0 0 i) *
        ∑' i, lam i ^ uA *
          RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint X * K ^ u1 * X) (b i))
            ((K ^ vA) ((ContinuousLinearMap.adjoint X * K ^ u1 * X) (b i)))) := by
  have hKs : ∀ x y, inner ℂ (K x) y = inner ℂ x (K y) := fun x y => hs x y
  have hl0 := hl.nonneg
  set C : E →L[ℂ] E := ContinuousLinearMap.adjoint X * K ^ u1 * X with hC
  have hCA : ContinuousLinearMap.adjoint X * K ^ u1 *
      ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint X) = C := by
    rw [ContinuousLinearMap.adjoint_adjoint]
  have hHA := hH
  rw [← hCA] at hHA
  obtain ⟨hsum, hbd⟩ := HB097P.thermal_four_slab_bound b K lam hKs hK hl0
    (i0 := j0) (ContinuousLinearMap.adjoint X) X (g := v1) (d := u1) (l := l) (gA := v1)
    (gB := v1) (uA := uA) (vA := vA) (uB := uA) (vB := vA) (by ring) hA2 hA2 hZ hHA hH
  rw [hCA] at hbd
  -- `h ≥ 0`, so `√(h h) = h`
  set h : ℝ := ∑' i, lam i ^ uA * RCLike.re (inner ℂ (C (b i)) ((K ^ vA) (C (b i)))) with hh
  have hpos := HB097P.pow_isPositive b K lam hKs hK hl0 vA
  have h0 : 0 ≤ h := tsum_nonneg fun i =>
    mul_nonneg (pow_nonneg (hl0 i) _) (by
      rw [← HB097P.pow_symm K hKs]
      exact hpos.re_inner_nonneg_left _)
  rw [Real.sqrt_mul_self h0] at hbd
  -- `R₁ = Re` of the four-slab series
  set f : ι → ℂ := Function.update (fun i => ((lam i ^ v1 : ℝ) : ℂ) *
    inner ℂ (b i) (ContinuousLinearMap.adjoint X ((K ^ u1) (X (b i))))) j0 0 with hf
  have hre : ∀ i, (f i).re =
      (if i = j0 then 0 else lam i ^ v1 * ∑' k, lam k ^ u1 * ‖coef b X k i‖ ^ 2) := by
    intro i
    by_cases hi : i = j0
    · subst hi; simp [hf]
    · simp only [hf, Function.update_of_ne hi, hi, if_false]
      rw [fiber_eq_form b hs hK X u1 i, ContinuousLinearMap.adjoint_inner_right,
        Complex.re_ofReal_mul]
      rfl
  have hR : ∑' p, thPart b lam X j0 u1 v1 p = (∑' i, f i).re := by
    rw [R1_eq_fiber b hl X j0 u1 hv1, Complex.re_tsum hsum]
    exact tsum_congr fun i => (hre i).symm
  rw [hR]
  have hle : (∑' i, f i).re ^ 2 ≤ ‖∑' i, f i‖ ^ 2 := by
    have := Complex.abs_re_le_norm (∑' i, f i)
    nlinarith [abs_nonneg (∑' i, f i).re, sq_abs (∑' i, f i).re, norm_nonneg (∑' i, f i)]
  exact hle.trans hbd

end OneSided

end HB097
