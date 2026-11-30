import YangMillsMassGap.MaxwellIncidence
import YangMillsMassGap.MaxwellEulerLagrange
import YangMillsMassGap.SignedKernelObstruction

/-!
# G2-C: the Maxwell response factors through the boundary fluxes

Axial gauge on the cube (free links `I`, forest `T`, boundary links `B`). With
`D_I` (free links → plaquettes) and `D_B` (boundary links → plaquettes), the
conditional mean of the plaquette fields given the boundary links is

  `R = D_B − D_I (D_Iᵀ D_I)⁻¹ D_Iᵀ D_B`.

1. `response_kills_boundaryGradient`: `R ∇_∂ φ = 0`. The gradient of the
   flattened potential (`flat`: interior values copied from the face
   `x_last = 0`) vanishes on `T`, equals `∇φ` on `B`, and has zero curl, so
   `D_B ∇φ = −D_I g`; then `R ∇φ = 0` by invertibility of the Gram matrix.
2. `BoundaryExact`: `ker D_∂ ⊆ im ∇_∂` (zero boundary flux ⇒ boundary gauge).
   This is the discrete `H¹(S^{d−1}) = 0`, `d ≥ 3`; a hypothesis here, proved in
   `MaxwellBoundaryExact` (`boundaryExact`).
3. `response_factors`: under `BoundaryExact`, `R = K D_∂` for a linear `K`
   (`exists_factor`, via `Submodule.liftQ` and `LinearMap.exists_extend`).
4. `one_le_l1_of_response`: if some boundary data with fluxes bounded by `1`
   has response `1` at the plaquette `p`, then `∑_q |K(p,q)| ≥ 1`
   (`SignedKernel.one_le_sum_abs_of_witness`).
-/

set_option autoImplicit false

open scoped Classical
open Matrix

noncomputable section

namespace YangMillsMassGap.Cube

/-! ## Abstract factorization -/

/-- If `ker f ⊆ ker g` then `g = k ∘ f` for some linear `k` (over a field). -/
theorem exists_factor {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
    [Module ℝ V] [AddCommGroup W] [Module ℝ W] (f : U →ₗ[ℝ] V) (g : U →ₗ[ℝ] W)
    (h : LinearMap.ker f ≤ LinearMap.ker g) : ∃ k : V →ₗ[ℝ] W, k ∘ₗ f = g := by
  obtain ⟨k, hk⟩ := LinearMap.exists_extend
    (((LinearMap.ker f).liftQ g h) ∘ₗ f.quotKerEquivRange.symm.toLinearMap)
  refine ⟨k, LinearMap.ext fun u => ?_⟩
  have h1 : k (f u) = (LinearMap.ker f).liftQ g h
      (f.quotKerEquivRange.symm ⟨f u, LinearMap.mem_range_self f u⟩) :=
    LinearMap.congr_fun hk ⟨f u, LinearMap.mem_range_self f u⟩
  show k (f u) = g u
  rw [h1, LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- The response vanishes on `b` as soon as `D_B b = −D_I g`. -/
theorem response_zero_of {P L Bd : Type*} [Fintype P] [Fintype L] [DecidableEq L] [Fintype Bd]
    (DI : Matrix P L ℝ) (DB : Matrix P Bd ℝ) (hdet : IsUnit (DIᵀ * DI).det) (b : Bd → ℝ)
    (g : L → ℝ) (hb : DB *ᵥ b = -(DI *ᵥ g)) :
    (DB - DI * (DIᵀ * DI)⁻¹ * DIᵀ * DB) *ᵥ b = 0 := by
  have hM : (DIᵀ * DI)⁻¹ * (DIᵀ * DI) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hexp : (DB - DI * (DIᵀ * DI)⁻¹ * DIᵀ * DB) *ᵥ b =
      DB *ᵥ b - DI *ᵥ ((DIᵀ * DI)⁻¹ *ᵥ (DIᵀ *ᵥ (DB *ᵥ b))) := by
    simp only [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have e1 : DIᵀ *ᵥ (DI *ᵥ g) = (DIᵀ * DI) *ᵥ g := Matrix.mulVec_mulVec _ _ _
  have e2 : (DIᵀ * DI)⁻¹ *ᵥ ((DIᵀ * DI) *ᵥ g) = g := by
    rw [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
  rw [hexp, hb, Matrix.mulVec_neg, e1, Matrix.mulVec_neg, e2, Matrix.mulVec_neg, sub_self]

variable {m n : ℕ}

/-! ## Boundary links and boundary data -/

variable (m n) in
/-- Boundary links of the finite cube. -/
abbrev BLink :=
  {l : FVert m n × Fin (m + 1) // IsLink n (toNat l.1) l.2 ∧ IsBoundary n (toNat l.1) l.2}

/-- Extension by zero of boundary data to all links. -/
def extendB (b : BLink m n → ℝ) (w : Vert m) (μ : Fin (m + 1)) : ℝ :=
  if h : InCube n w ∧ (IsLink n w μ ∧ IsBoundary n w μ) then
    b ⟨(fun i => ⟨w i, Nat.lt_succ_of_le (h.1 i)⟩, μ), h.2⟩
  else 0

theorem extendB_add (a b : BLink m n → ℝ) (w : Vert m) (μ : Fin (m + 1)) :
    extendB (a + b) w μ = extendB a w μ + extendB b w μ := by
  unfold extendB
  split_ifs <;> simp

theorem extendB_smul (c : ℝ) (a : BLink m n → ℝ) (w : Vert m) (μ : Fin (m + 1)) :
    extendB (c • a) w μ = c * extendB a w μ := by
  unfold extendB
  split_ifs <;> simp

theorem extendB_off (b : BLink m n → ℝ) {w : Vert m} {μ : Fin (m + 1)}
    (h : ¬ IsBoundary n w μ) : extendB b w μ = 0 := by
  unfold extendB
  exact dif_neg fun h' => h h'.2.2

/-- Boundary links → plaquettes. -/
def curlB : (BLink m n → ℝ) →ₗ[ℝ] (Plaq m n → ℝ) where
  toFun b p := curl (extendB b) (toNat p.1.1) p.1.2.1 p.1.2.2
  map_add' a b := by
    funext p
    simp only [curl, extendB_add, Pi.add_apply]
    ring
  map_smul' c a := by
    funext p
    simp only [curl, extendB_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

variable (m n) in
/-- The boundary incidence matrix `D_B`. -/
def DB : Matrix (Plaq m n) (BLink m n) ℝ := LinearMap.toMatrix' curlB

theorem DB_mulVec (b : BLink m n → ℝ) : DB m n *ᵥ b = curlB b :=
  LinearMap.toMatrix'_mulVec _ _

variable (m n) in
/-- **The Maxwell response** (conditional mean of the plaquette fields). -/
def R : Matrix (Plaq m n) (BLink m n) ℝ :=
  DB m n - DI m n * ((DI m n)ᵀ * DI m n)⁻¹ * (DI m n)ᵀ * DB m n

/-! ## Gauge -/

/-- Lattice gradient. -/
def grad (φ : Vert m → ℝ) (v : Vert m) (μ : Fin (m + 1)) : ℝ := φ (shift v μ) - φ v

theorem curl_grad (φ : Vert m → ℝ) (v : Vert m) (μ ν : Fin (m + 1)) :
    curl (grad φ) v μ ν = 0 := by
  have hc : shift (shift v μ) ν = shift (shift v ν) μ := by
    funext i
    simp only [shift_apply]
    ring
  unfold curl grad
  rw [hc]
  ring

/-- Boundary gauge transformations. -/
def gradB : (Vert m → ℝ) →ₗ[ℝ] (BLink m n → ℝ) where
  toFun φ l := grad φ (toNat l.1.1) l.1.2
  map_add' φ ψ := by
    funext l
    simp only [grad, Pi.add_apply]
    ring
  map_smul' c φ := by
    funext l
    simp only [grad, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

variable (n) in
/-- Flattened potential: interior values copied from the face `x_last = 0`. -/
def flat (φ : Vert m → ℝ) (v : Vert m) : ℝ :=
  if Interior n v then φ (Function.update v (Fin.last m) 0) else φ v

theorem grad_flat_boundary (φ : Vert m → ℝ) {w : Vert m} {κ : Fin (m + 1)}
    (hb : IsBoundary n w κ) : grad (flat n φ) w κ = grad φ w κ := by
  unfold grad flat
  rw [if_neg hb.2, if_neg hb.1]

theorem grad_flat_forest (φ : Vert m → ℝ) {w : Vert m} {κ : Fin (m + 1)}
    (hf : IsForest n w κ) : grad (flat n φ) w κ = 0 := by
  obtain ⟨rfl, htr, hlt⟩ := hf
  have hint : Interior n (shift w (Fin.last m)) := by
    intro i
    by_cases hi : i = Fin.last m
    · subst hi
      rw [shift_apply, if_pos rfl]
      omega
    · rw [shift_apply, if_neg hi, add_zero]
      exact htr i hi
  have hupd : Function.update (shift w (Fin.last m)) (Fin.last m) 0 =
      Function.update w (Fin.last m) 0 := by
    funext i
    by_cases hi : i = Fin.last m
    · subst hi
      simp
    · simp [shift_apply, hi]
  unfold grad flat
  rw [if_pos hint, hupd]
  by_cases hw : Interior n w
  · rw [if_pos hw, sub_self]
  · rw [if_neg hw]
    have h0 : w (Fin.last m) = 0 := by
      by_contra h
      apply hw
      intro i
      by_cases hi : i = Fin.last m
      · subst hi
        omega
      · exact htr i hi
    have hw0 : Function.update w (Fin.last m) 0 = w := by
      funext i
      by_cases hi : i = Fin.last m
      · subst hi
        simp [h0]
      · simp [Function.update_of_ne hi]
    rw [hw0, sub_self]

variable (n) in
/-- Free-link part of the gradient of the flattened potential. -/
def flatG (φ : Vert m → ℝ) : FreeLink m n → ℝ := fun l => grad (flat n φ) (toNat l.1.1) l.1.2

/-- Two 1-forms agreeing on the links of the cube have the same curl on its plaquettes. -/
theorem curl_congr {A A' : Vert m → Fin (m + 1) → ℝ}
    (h : ∀ w κ, IsLink n w κ → A w κ = A' w κ) {v : Vert m} {μ ν : Fin (m + 1)}
    (hμν : μ ≠ ν) (hv : InCube n v) (hvμ : v μ < n) (hvν : v ν < n) :
    curl A v μ ν = curl A' v μ ν := by
  have h1 : shift v μ ν = v ν := by simp [shift_apply, hμν.symm]
  have h2 : shift v ν μ = v μ := by simp [shift_apply, hμν]
  unfold curl
  rw [h v μ ⟨hv, hvμ⟩, h (shift v μ) ν ⟨inCube_shift hv hvμ, by rw [h1]; exact hvν⟩,
    h (shift v ν) μ ⟨inCube_shift hv hvν, by rw [h2]; exact hvμ⟩, h v ν ⟨hv, hvν⟩]

/-- **The response does not see boundary gauge transformations.** -/
theorem response_kills_boundaryGradient (hm : 1 ≤ m) (φ : Vert m → ℝ) :
    R m n *ᵥ gradB φ = 0 := by
  have hagree : ∀ w κ, IsLink n w κ →
      extendZero (flatG n φ) w κ + extendB (gradB (n := n) φ) w κ = grad (flat n φ) w κ := by
    intro w κ hl
    rcases link_trichotomy hl with hb | hf | hfree
    · rw [extendZero_boundary _ hb, zero_add]
      unfold extendB
      rw [dif_pos ⟨hl.1, hl, hb⟩]
      exact (grad_flat_boundary φ hb).symm
    · rw [extendZero_forest _ hf, zero_add, extendB_off _ (forest_not_boundary hf),
        grad_flat_forest φ hf]
    · rw [extendB_off _ hfree.2.1, add_zero]
      unfold extendZero
      rw [dif_pos ⟨hl.1, hfree⟩]
      rfl
  have hcurl : ∀ p : Plaq m n, curlB (gradB φ) p = -(curlMap (flatG n φ) p) := fun p => by
    have h1 := curl_congr (A := fun w κ => extendZero (flatG n φ) w κ + extendB (gradB (n := n) φ) w κ)
      (A' := grad (flat n φ)) hagree p.2.1.ne (toNat_inCube p.1.1) p.2.2.1 p.2.2.2
    have h2 : curl (fun w κ => extendZero (flatG n φ) w κ + extendB (gradB (n := n) φ) w κ)
        (toNat p.1.1) p.1.2.1 p.1.2.2 =
        curl (extendZero (flatG n φ)) (toNat p.1.1) p.1.2.1 p.1.2.2
          + curl (extendB (gradB (n := n) φ)) (toNat p.1.1) p.1.2.1 p.1.2.2 := by
      simp only [curl]
      ring
    rw [h2, curl_grad] at h1
    show curl (extendB (gradB (n := n) φ)) (toNat p.1.1) p.1.2.1 p.1.2.2 =
      -(curl (extendZero (flatG n φ)) (toNat p.1.1) p.1.2.1 p.1.2.2)
    linarith
  have hsum : DB m n *ᵥ gradB φ = -(DI m n *ᵥ flatG n φ) := by
    rw [DB_mulVec, DI_mulVec]
    funext p
    exact hcurl p
  exact response_zero_of _ _ (isUnit_iff_ne_zero.2 (DI_gram_det_ne_zero hm)) _ _ hsum

/-! ## Boundary fluxes and the factorization -/

variable (m n) in
/-- Boundary plaquettes: all four links are boundary links. -/
abbrev BPlaq :=
  {p : Plaq m n // IsBoundary n (toNat p.1.1) p.1.2.1
    ∧ IsBoundary n (shift (toNat p.1.1) p.1.2.1) p.1.2.2
    ∧ IsBoundary n (shift (toNat p.1.1) p.1.2.2) p.1.2.1
    ∧ IsBoundary n (toNat p.1.1) p.1.2.2}

/-- Boundary fluxes `D_∂`. -/
def Dpartial : (BLink m n → ℝ) →ₗ[ℝ] (BPlaq m n → ℝ) :=
  LinearMap.funLeft ℝ ℝ (Subtype.val : BPlaq m n → Plaq m n) ∘ₗ curlB

variable (m n) in
/-- Discrete `H¹(∂ cube) = 0`: zero boundary flux means boundary gauge. -/
def BoundaryExact : Prop :=
  LinearMap.ker (Dpartial (m := m) (n := n)) ≤ LinearMap.range (gradB (m := m) (n := n))

/-- **Factorization through the boundary fluxes** (given `BoundaryExact`). -/
theorem response_factors (hm : 1 ≤ m) (hex : BoundaryExact m n) :
    ∃ K : (BPlaq m n → ℝ) →ₗ[ℝ] (Plaq m n → ℝ), K ∘ₗ Dpartial = Matrix.toLin' (R m n) :=
  exists_factor _ _ fun b hb => by
    obtain ⟨φ, rfl⟩ := LinearMap.mem_range.1 (hex hb)
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    exact response_kills_boundaryGradient hm φ

/-- **`ℓ¹` obstruction for the flux kernel:** boundary data with fluxes bounded by
`1` and response `1` at `p` forces `∑_q |K(p,q)| ≥ 1`, for every factorization `K`. -/
theorem one_le_l1_of_response (K : (BPlaq m n → ℝ) →ₗ[ℝ] (Plaq m n → ℝ))
    (hK : K ∘ₗ Dpartial = Matrix.toLin' (R m n)) (b : BLink m n → ℝ)
    (hflux : ∀ q, |Dpartial b q| ≤ 1) (p : Plaq m n) (hp : (R m n *ᵥ b) p = 1) :
    1 ≤ ∑ q, |LinearMap.toMatrix' K p q| := by
  have h1 : LinearMap.toMatrix' K *ᵥ Dpartial b = R m n *ᵥ b := by
    calc LinearMap.toMatrix' K *ᵥ Dpartial b = K (Dpartial b) := LinearMap.toMatrix'_mulVec _ _
      _ = (K ∘ₗ Dpartial) b := rfl
      _ = Matrix.toLin' (R m n) b := by rw [hK]
      _ = R m n *ᵥ b := Matrix.toLin'_apply _ _
  refine SignedKernel.one_le_sum_abs_of_witness Finset.univ (fun q => LinearMap.toMatrix' K p q)
    (Dpartial b) (fun q _ => hflux q) ?_
  calc ∑ q ∈ Finset.univ, LinearMap.toMatrix' K p q * Dpartial b q
      = (LinearMap.toMatrix' K *ᵥ Dpartial b) p := rfl
    _ = (R m n *ᵥ b) p := by rw [h1]
    _ = 1 := hp

end YangMillsMassGap.Cube
