import YangMillsMassGap.MaxwellBoundaryExact

/-!
# G2-C: the matrix response reproduces the uniform field

Directions `μ < ν < last` (non-axial): the linear potential `A_ν = x_μ` vanishes
on the axial forest. With `x₀ = linPot|_I`, `b₀ = linPot|_B`, `F₀ = curl linPot`:

* `linPot_decompose`: `D_I x₀ + D_B b₀ = F₀`;
* `linPot_stationary_free`: `D_Iᵀ F₀ = 0` — the discrete Euler–Lagrange equation
  of `MaxwellEulerLagrange`, transported from `plaqSum` to sums over `Plaq`
  (`sum_plaq_eq_plaqSum`);
* `response_eq_uniform_field`: `R b₀ = F₀` (normal equations, invertible Gram);
* `linPot_boundary_flux_le_one`, `response_one_in_plane`;
* `maxwell_l1_obstruction`: every factorization `R = K D_∂` (which exists for
  `d ≥ 3`) has `∑_q |K(p,q)| ≥ 1` on every `(μ, ν)`-plaquette `p`.

Not formalized: the identification of `R` with the conditional mean of a Gaussian
measure (standard).
-/

set_option autoImplicit false

open scoped Classical
open Matrix

noncomputable section

namespace YangMillsMassGap.Cube

variable {m n : ℕ}

/-! ## Matrix algebra -/

/-- Normal equations: `D_I x + D_B b = F` and `D_Iᵀ F = 0` give `R b = F`. -/
theorem response_eq_of_normal {P L Bd : Type*} [Fintype P] [Fintype L] [DecidableEq L]
    [Fintype Bd] (DI : Matrix P L ℝ) (DB : Matrix P Bd ℝ) (hdet : IsUnit (DIᵀ * DI).det)
    (b : Bd → ℝ) (x : L → ℝ) (F : P → ℝ) (hdec : DI *ᵥ x + DB *ᵥ b = F)
    (hnorm : DIᵀ *ᵥ F = 0) :
    (DB - DI * (DIᵀ * DI)⁻¹ * DIᵀ * DB) *ᵥ b = F := by
  have hM : (DIᵀ * DI)⁻¹ * (DIᵀ * DI) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hexp : (DB - DI * (DIᵀ * DI)⁻¹ * DIᵀ * DB) *ᵥ b =
      DB *ᵥ b - DI *ᵥ ((DIᵀ * DI)⁻¹ *ᵥ (DIᵀ *ᵥ (DB *ᵥ b))) := by
    simp only [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hDB : DB *ᵥ b = F - DI *ᵥ x := by
    rw [← hdec]
    abel
  have h1 : DIᵀ *ᵥ (DB *ᵥ b) = -((DIᵀ * DI) *ᵥ x) := by
    rw [hDB, Matrix.mulVec_sub, hnorm, Matrix.mulVec_mulVec, zero_sub]
  have h2 : (DIᵀ * DI)⁻¹ *ᵥ (DIᵀ *ᵥ (DB *ᵥ b)) = -x := by
    rw [h1, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
  rw [hexp, h2, Matrix.mulVec_neg, sub_neg_eq_add, add_comm]
  exact hdec

/-! ## Sums over plaquettes -/

/-- Truncation of natural coordinates to the finite cube. -/
def fromNat (v : Vert m) : FVert m n := fun i => ⟨min (v i) n, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem fromNat_toNat (w : FVert m n) : fromNat (toNat w) = w :=
  funext fun i => Fin.ext (min_eq_left (Fin.is_le (w i)))

theorem toNat_fromNat {v : Vert m} (hv : InCube n v) : toNat (fromNat (n := n) v) = v :=
  funext fun i => min_eq_left (hv i)

/-- The sum over the plaquette type is `plaqSum`. -/
theorem sum_plaq_eq_plaqSum (G : Vert m → Fin (m + 1) → Fin (m + 1) → ℝ) :
    ∑ p : Plaq m n, G (toNat p.1.1) p.1.2.1 p.1.2.2 = plaqSum n G := by
  have hbox : ∀ H : Vert m → ℝ, ∑ v ∈ box n, H v = ∑ w : FVert m n, H (toNat w) := fun H =>
    (Finset.sum_nbij' toNat fromNat (fun w _ => mem_box.2 (toNat_inCube w))
      (fun _ _ => Finset.mem_univ _) (fun w _ => fromNat_toNat w)
      (fun v hv => toNat_fromNat (mem_box.1 hv)) (fun _ _ => rfl)).symm
  have hsub : ∑ p : Plaq m n, G (toNat p.1.1) p.1.2.1 p.1.2.2 =
      ∑ x : FVert m n × Fin (m + 1) × Fin (m + 1),
        if x.2.1 < x.2.2 ∧ (x.1 x.2.1 : ℕ) < n ∧ (x.1 x.2.2 : ℕ) < n then
          G (toNat x.1) x.2.1 x.2.2 else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype
      (Finset.univ.filter fun x : FVert m n × Fin (m + 1) × Fin (m + 1) =>
        x.2.1 < x.2.2 ∧ (x.1 x.2.1 : ℕ) < n ∧ (x.1 x.2.2 : ℕ) < n)
      (p := fun x : FVert m n × Fin (m + 1) × Fin (m + 1) =>
        x.2.1 < x.2.2 ∧ (x.1 x.2.1 : ℕ) < n ∧ (x.1 x.2.2 : ℕ) < n)
      (fun x => by simp) (fun x => G (toNat x.1) x.2.1 x.2.2)).symm
  rw [hsub, Fintype.sum_prod_type, plaqSum, hbox]
  exact Finset.sum_congr rfl fun w _ =>
    (Fintype.sum_prod_type _).trans
      (Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => rfl)

/-! ## The linear potential on the axial-gauge decomposition -/

/-- Free-link values of the linear potential. -/
def x0 (μ ν : Fin (m + 1)) : FreeLink m n → ℝ := fun l => linPot μ ν (toNat l.1.1) l.1.2

/-- Boundary values of the linear potential. -/
def b0 (μ ν : Fin (m + 1)) : BLink m n → ℝ := fun l => linPot μ ν (toNat l.1.1) l.1.2

/-- The uniform field on the plaquettes. -/
def F0 (μ ν : Fin (m + 1)) : Plaq m n → ℝ :=
  fun p => curl (linPot μ ν) (toNat p.1.1) p.1.2.1 p.1.2.2

/-- **`D_I x₀ + D_B b₀ = F₀`** (`ν` non-axial: `linPot` vanishes on the forest). -/
theorem linPot_decompose {μ ν : Fin (m + 1)} (hν : ν ≠ Fin.last m) :
    DI m n *ᵥ x0 μ ν + DB m n *ᵥ b0 μ ν = F0 μ ν := by
  have hagree : ∀ w κ, IsLink n w κ →
      extendZero (x0 (n := n) μ ν) w κ + extendB (b0 (n := n) μ ν) w κ = linPot μ ν w κ := by
    intro w κ hl
    rcases link_trichotomy hl with hb | hf | hfree
    · rw [extendZero_boundary _ hb, zero_add]
      unfold extendB
      rw [dif_pos ⟨hl.1, hl, hb⟩]
      rfl
    · rw [extendZero_forest _ hf, extendB_off _ (forest_not_boundary hf), add_zero]
      have hκ : κ ≠ ν := by
        rw [hf.1]
        exact hν.symm
      unfold linPot
      rw [if_neg hκ]
    · rw [extendB_off _ hfree.2.1, add_zero]
      unfold extendZero
      rw [dif_pos ⟨hl.1, hfree⟩]
      rfl
  rw [DI_mulVec, DB_mulVec]
  funext p
  have h1 := curl_congr
    (A := fun w κ => extendZero (x0 (n := n) μ ν) w κ + extendB (b0 (n := n) μ ν) w κ)
    (A' := linPot μ ν) hagree p.2.1.ne (toNat_inCube p.1.1) p.2.2.1 p.2.2.2
  have h2 : curl (fun w κ => extendZero (x0 (n := n) μ ν) w κ + extendB (b0 (n := n) μ ν) w κ)
      (toNat p.1.1) p.1.2.1 p.1.2.2 =
      curl (extendZero (x0 (n := n) μ ν)) (toNat p.1.1) p.1.2.1 p.1.2.2
        + curl (extendB (b0 (n := n) μ ν)) (toNat p.1.1) p.1.2.1 p.1.2.2 := by
    simp only [curl]
    ring
  rw [h2] at h1
  exact h1

/-- Elementary free variation `1_e`. -/
def unitFree (e : FreeLink m n) : FreeLink m n → ℝ := fun j => if j = e then 1 else 0

/-- **Column `e` of `D_I` is the curl of `B_e = extendZero 1_e`.** -/
theorem DI_apply (p : Plaq m n) (e : FreeLink m n) :
    DI m n p e = curl (extendZero (unitFree e)) (toNat p.1.1) p.1.2.1 p.1.2.2 :=
  LinearMap.toMatrix'_apply _ _ _

/-- **`(D_Iᵀ F)(e) = ∑_{p ∈ Plaq} curl(B_e)(p) · F(p)`.** -/
theorem DI_transpose_mulVec_apply (F : Plaq m n → ℝ) (e : FreeLink m n) :
    ((DI m n)ᵀ *ᵥ F) e =
      ∑ p : Plaq m n, curl (extendZero (unitFree e)) (toNat p.1.1) p.1.2.1 p.1.2.2 * F p := by
  show ∑ p : Plaq m n, DI m n p e * F p = _
  simp only [DI_apply]

/-- **Stationarity, coordinate `e`:**
`∑_{p ∈ Plaq} curl(B_e)(p) F₀(p)
  = ∑_{v ∈ box n, v_μ < n, v_ν < n} curl(B_e)(v, μ, ν) = 0`. -/
theorem linPot_stationary_coord {μ ν : Fin (m + 1)} (hμν : μ < ν) (e : FreeLink m n) :
    ∑ p : Plaq m n, curl (extendZero (unitFree e)) (toNat p.1.1) p.1.2.1 p.1.2.2 * F0 μ ν p
      = 0 := by
  -- sum over `Plaq` = `plaqSum` over `box n`
  have hbridge := sum_plaq_eq_plaqSum (n := n)
    (fun v α β => curl (linPot μ ν) v α β * curl (extendZero (unitFree e)) v α β)
  -- `F₀` selects the `(μ, ν)` plane: sum over `v ∈ box n` with `v_μ < n`, `v_ν < n`
  rw [plaqSum_linPot_mul hμν] at hbridge
  -- `B_e` vanishes on boundary links: `sum_curl_eq_zero`
  have hzero : ∑ v ∈ box n, (if v μ < n ∧ v ν < n then
      curl (extendZero (unitFree e)) v μ ν else 0) = 0 :=
    sum_curl_eq_zero hμν _ fun v κ _ hb => extendZero_boundary _ hb
  calc ∑ p : Plaq m n, curl (extendZero (unitFree e)) (toNat p.1.1) p.1.2.1 p.1.2.2 * F0 μ ν p
      = ∑ p : Plaq m n, curl (linPot μ ν) (toNat p.1.1) p.1.2.1 p.1.2.2
          * curl (extendZero (unitFree e)) (toNat p.1.1) p.1.2.1 p.1.2.2 :=
        Finset.sum_congr rfl fun p _ => mul_comm _ _
    _ = ∑ v ∈ box n, (if v μ < n ∧ v ν < n then
          curl (extendZero (unitFree e)) v μ ν else 0) := hbridge
    _ = 0 := hzero

/-- **`D_Iᵀ F₀ = 0`:** the uniform field is stationary for every free-link
variation, coordinate by coordinate. -/
theorem linPot_stationary_free {μ ν : Fin (m + 1)} (hμν : μ < ν) :
    (DI m n)ᵀ *ᵥ F0 μ ν = 0 := by
  funext e
  rw [DI_transpose_mulVec_apply]
  exact linPot_stationary_coord hμν e

/-- **The matrix response reproduces the uniform field:** `R b₀ = F₀`. -/
theorem response_eq_uniform_field (hm : 1 ≤ m) {μ ν : Fin (m + 1)} (hμν : μ < ν)
    (hν : ν ≠ Fin.last m) : R m n *ᵥ b0 μ ν = F0 μ ν :=
  response_eq_of_normal _ _ (isUnit_iff_ne_zero.2 (DI_gram_det_ne_zero hm)) _ (x0 μ ν) _
    (linPot_decompose hν) (linPot_stationary_free hμν)

/-- The boundary fluxes of the uniform field are bounded by `1`. -/
theorem linPot_boundary_flux_le_one {μ ν : Fin (m + 1)} (hμν : μ < ν) (hν : ν ≠ Fin.last m)
    (q : BPlaq m n) : |Dpartial (b0 μ ν) q| ≤ 1 := by
  have hdec := congrFun (linPot_decompose (n := n) (μ := μ) hν) q.1
  have hz : (DI m n *ᵥ x0 μ ν) q.1 = 0 := by
    rw [DI_mulVec]
    show curl (extendZero (x0 (n := n) μ ν)) (toNat q.1.1.1) q.1.1.2.1 q.1.1.2.2 = 0
    unfold curl
    rw [extendZero_boundary _ q.2.1, extendZero_boundary _ q.2.2.1,
      extendZero_boundary _ q.2.2.2.1, extendZero_boundary _ q.2.2.2.2]
    ring
  rw [Pi.add_apply, hz, zero_add, DB_mulVec] at hdec
  have hd : Dpartial (b0 μ ν) q = curlB (b0 μ ν) q.1 := rfl
  rw [hd, hdec]
  exact abs_curl_linPot_le_one hμν q.1.2.1 _

/-- Response `1` on every `(μ, ν)`-plaquette. -/
theorem response_one_in_plane (hm : 1 ≤ m) {μ ν : Fin (m + 1)} (hμν : μ < ν)
    (hν : ν ≠ Fin.last m) (p : Plaq m n) (hp : p.1.2.1 = μ ∧ p.1.2.2 = ν) :
    (R m n *ᵥ b0 μ ν) p = 1 := by
  rw [response_eq_uniform_field hm hμν hν]
  show curl (linPot μ ν) (toNat p.1.1) p.1.2.1 p.1.2.2 = 1
  rw [hp.1, hp.2]
  exact curl_linPot_self hμν _

/-- **`ℓ¹` obstruction for Maxwell** (`d ≥ 3`): the response factors through the
boundary fluxes, and every such factorization has `∑_q |K(p,q)| ≥ 1` on every
plaquette `p` of a non-axial plane `(μ, ν)`. -/
theorem maxwell_l1_obstruction (hm : 2 ≤ m) {μ ν : Fin (m + 1)} (hμν : μ < ν)
    (hν : ν ≠ Fin.last m) :
    (∃ K : (BPlaq m n → ℝ) →ₗ[ℝ] (Plaq m n → ℝ), K ∘ₗ Dpartial = Matrix.toLin' (R m n)) ∧
      ∀ K : (BPlaq m n → ℝ) →ₗ[ℝ] (Plaq m n → ℝ), K ∘ₗ Dpartial = Matrix.toLin' (R m n) →
        ∀ p : Plaq m n, p.1.2.1 = μ ∧ p.1.2.2 = ν →
          1 ≤ ∑ q, |LinearMap.toMatrix' K p q| :=
  ⟨response_factors_of_dim hm, fun K hK p hp =>
    one_le_l1_of_response K hK (b0 μ ν) (linPot_boundary_flux_le_one hμν hν) p
      (response_one_in_plane (by omega) hμν hν p hp)⟩

end YangMillsMassGap.Cube
