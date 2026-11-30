import YangMillsMassGap.MaxwellIncidence
import YangMillsMassGap.MaxwellEulerLagrange
import YangMillsMassGap.BlockDrift

/-!
# G3: massive scalar benchmark (`−Δ + m²` on the cube)

Positive control for the influence/drift machinery: with a mass term the method
must find a strict contraction, derived from the discrete operator itself.

Cube `{0, …, n}^d`, `d = m + 1`, interior `I` (all coordinates in `(0, n)`),
boundary `B` (the other vertices). `massSq > 0` stands for `m²`,
`κ = 2d + m²`.

**G3-A (local).** `A u = C η` is the interior equation
`κ u(x) = ∑_{y ∼ x} (u + η)(y)`; `A` and `C` are the matrices of the linear maps
`Aop`, `Cop`, and `H = A⁻¹ C`.
* `max_principle`, `min_principle` (discrete maximum principle, `massSq > 0`);
* `Amat_isUnit`: `A` is invertible (its kernel is trivial by the maximum principle);
* `Hmat_nonneg`: `H ≥ 0`;
* `Hmat_row_sum_le`: `∑_{z ∈ B} H(x, z) ≤ ρ = 2d / (2d + m²)` for every interior `x`;
* `rho_eq_one_sub_omega`, `massOmega_pos`, `massOmega_lt_one`:
  `ω = m² / (2d + m²) ∈ (0, 1)`, `ρ = 1 − ω`.

**G3-C (decay).** `response_decay`, `Hmat_row_sum_le_pow`: at depth `R` the rows
are `≤ q^R`, by induction on `R` (maximum principle at `R = 0`, the equation at
an interior point for the step).

**G3-B/C (blocks, abstract translation).** For a nonnegative kernel with rows
`≤ ρ` on translated blocks of a finite abelian group: column sums `≤ ρ · mult`
(`massive_column_le`, the `≤` version of the G1 change of variables), hence the
hypothesis of `Block.drift_le_uniform` with `ω = 1 − ρ` (`massive_drift`).

**G3-D (torus).** `HT_row_le`, `massive_drift_torus`: the cube kernel transported
to `(ZMod N)^d` (`N ≥ n + 1`), core = depth `≥ R`, gives the uniform drift with
rate `(1 − q^R) · |core|`. This is a deterministic
response kernel; no Gaussian conditional expectation is constructed, and nothing
is claimed about Yang–Mills.
-/

set_option autoImplicit false

open scoped Classical
open Matrix

noncomputable section

namespace YangMillsMassGap.Massive

open YangMillsMassGap.Cube

variable {m n : ℕ}

/-! ## The discrete operator -/

/-- `v − e_μ` (used at interior points, where `v_μ ≥ 1`). -/
def unshift (v : Vert m) (μ : Fin (m + 1)) : Vert m := Function.update v μ (v μ - 1)

/-- Sum over the `2d` nearest neighbours. -/
def nbrSum (f : Vert m → ℝ) (x : Vert m) : ℝ := ∑ μ, (f (shift x μ) + f (unshift x μ))

variable (m) in
/-- Diagonal of `−Δ + m²`: `κ = 2d + m²`. -/
def kappa (massSq : ℝ) : ℝ := 2 * ((m : ℝ) + 1) + massSq

variable (m) in
/-- Contraction rate `ρ = 2d / (2d + m²)`. -/
def rho (massSq : ℝ) : ℝ := 2 * ((m : ℝ) + 1) / kappa m massSq

variable (m) in
/-- `ω = m² / (2d + m²)`. -/
def massOmega (massSq : ℝ) : ℝ := massSq / kappa m massSq

theorem kappa_pos {massSq : ℝ} (hmass : 0 < massSq) : 0 < kappa m massSq := by
  unfold kappa
  positivity

theorem rho_eq_one_sub_omega {massSq : ℝ} (hmass : 0 < massSq) :
    rho m massSq = 1 - massOmega m massSq := by
  have hk := kappa_pos (m := m) hmass
  unfold rho massOmega
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hk.ne']
  unfold kappa
  ring

theorem massOmega_pos {massSq : ℝ} (hmass : 0 < massSq) : 0 < massOmega m massSq :=
  div_pos hmass (kappa_pos hmass)

theorem massOmega_lt_one {massSq : ℝ} (hmass : 0 < massSq) : massOmega m massSq < 1 := by
  have hk := kappa_pos (m := m) hmass
  unfold massOmega
  rw [div_lt_one hk]
  unfold kappa
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem rho_lt_one {massSq : ℝ} (hmass : 0 < massSq) : rho m massSq < 1 := by
  rw [rho_eq_one_sub_omega hmass]
  linarith [massOmega_pos (m := m) hmass]

theorem nbrSum_add (f g : Vert m → ℝ) (x : Vert m) :
    nbrSum (fun w => f w + g w) x = nbrSum f x + nbrSum g x := by
  unfold nbrSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ => by ring

theorem nbrSum_neg (f : Vert m → ℝ) (x : Vert m) :
    nbrSum (fun w => -f w) x = -nbrSum f x := by
  unfold nbrSum
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun μ _ => by ring

theorem inCube_unshift {v : Vert m} {μ : Fin (m + 1)} (hv : InCube n v) :
    InCube n (unshift v μ) := by
  intro i
  have := hv i
  unfold unshift
  rw [Function.update_apply]
  split_ifs with h
  · subst h
    omega
  · omega

/-- At an interior point all `2d` neighbours are in the cube. -/
theorem nbrSum_le {f : Vert m → ℝ} {x : Vert m} {c : ℝ} (hx : InCube n x) (hint : Interior n x)
    (hf : ∀ y, InCube n y → f y ≤ c) : nbrSum f x ≤ 2 * ((m : ℝ) + 1) * c := by
  calc nbrSum f x ≤ ∑ _μ : Fin (m + 1), (c + c) :=
        Finset.sum_le_sum fun μ _ =>
          add_le_add (hf _ (inCube_shift hx (hint μ).2)) (hf _ (inCube_unshift hx))
    _ = 2 * ((m : ℝ) + 1) * c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ## Maximum principle -/

/-- **Discrete maximum principle** for `−Δ + m²`, `m² > 0`. -/
theorem max_principle {massSq : ℝ} (hmass : 0 < massSq) (f : Vert m → ℝ)
    (hf : ∀ x, InCube n x → Interior n x → kappa m massSq * f x = nbrSum f x)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ x, InCube n x → ¬ Interior n x → f x ≤ M) :
    ∀ x, InCube n x → f x ≤ M := by
  have hne : (box n : Finset (Vert m)).Nonempty := ⟨0, mem_box.2 fun _ => Nat.zero_le _⟩
  obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image (box n) f hne
  have hx0c := mem_box.1 hx0
  have htop : f x0 ≤ M := by
    by_cases hint : Interior n x0
    · have hle := nbrSum_le hx0c hint fun y hy => hmax y (mem_box.2 hy)
      have heq := hf x0 hx0c hint
      unfold kappa at heq
      have hms : massSq * f x0 ≤ 0 := by linarith
      have h0 : f x0 ≤ 0 := by
        by_contra hc
        push Not at hc
        have := mul_pos hmass hc
        linarith
      linarith
    · exact hB x0 hx0c hint
  intro x hx
  exact (hmax x (mem_box.2 hx)).trans htop

/-- **Discrete minimum principle:** nonnegative boundary values give `f ≥ 0`. -/
theorem min_principle {massSq : ℝ} (hmass : 0 < massSq) (f : Vert m → ℝ)
    (hf : ∀ x, InCube n x → Interior n x → kappa m massSq * f x = nbrSum f x)
    (hB : ∀ x, InCube n x → ¬ Interior n x → 0 ≤ f x) :
    ∀ x, InCube n x → 0 ≤ f x := by
  intro x hx
  have h : -f x ≤ 0 := max_principle (n := n) hmass (fun w => -f w)
    (fun y hy hint => by
      show kappa m massSq * -f y = nbrSum (fun w => -f w) y
      rw [nbrSum_neg, ← hf y hy hint]
      ring)
    le_rfl (fun y hy hb => by
      show -f y ≤ 0
      linarith [hB y hy hb]) x hx
  linarith

/-! ## Interior and boundary values -/

variable (m n) in
/-- Interior vertices. -/
abbrev IV := {v : FVert m n // Interior n (toNat v)}

variable (m n) in
/-- Boundary vertices. -/
abbrev BV := {v : FVert m n // ¬ Interior n (toNat v)}

/-- Extension by zero of interior values. -/
def extI (u : IV m n → ℝ) (w : Vert m) : ℝ :=
  if h : InCube n w ∧ Interior n w then u ⟨fun i => ⟨w i, Nat.lt_succ_of_le (h.1 i)⟩, h.2⟩
  else 0

/-- Extension by zero of boundary values. -/
def extBV (η : BV m n → ℝ) (w : Vert m) : ℝ :=
  if h : InCube n w ∧ ¬ Interior n w then η ⟨fun i => ⟨w i, Nat.lt_succ_of_le (h.1 i)⟩, h.2⟩
  else 0

theorem extI_add (u v : IV m n → ℝ) (w : Vert m) :
    extI (u + v) w = extI u w + extI v w := by
  unfold extI
  split_ifs <;> simp

theorem extI_smul (c : ℝ) (u : IV m n → ℝ) (w : Vert m) :
    extI (c • u) w = c * extI u w := by
  unfold extI
  split_ifs <;> simp

theorem extBV_add (u v : BV m n → ℝ) (w : Vert m) :
    extBV (u + v) w = extBV u w + extBV v w := by
  unfold extBV
  split_ifs <;> simp

theorem extBV_smul (c : ℝ) (u : BV m n → ℝ) (w : Vert m) :
    extBV (c • u) w = c * extBV u w := by
  unfold extBV
  split_ifs <;> simp

theorem extI_val (u : IV m n → ℝ) (x : IV m n) : extI u (toNat x.1) = u x := by
  have h : InCube n (toNat x.1) ∧ Interior n (toNat x.1) := ⟨toNat_inCube _, x.2⟩
  simp only [extI, dif_pos h]
  all_goals exact congrArg u (Subtype.ext (funext fun i => Fin.ext rfl))

theorem extI_bdry (u : IV m n → ℝ) {w : Vert m} (h : ¬ Interior n w) : extI u w = 0 := by
  unfold extI
  exact dif_neg fun h' => h h'.2

theorem extBV_int (η : BV m n → ℝ) {w : Vert m} (h : Interior n w) : extBV η w = 0 := by
  unfold extBV
  exact dif_neg fun h' => h'.2 h

theorem extBV_zero (w : Vert m) : extBV (0 : BV m n → ℝ) w = 0 := by
  unfold extBV
  split_ifs <;> rfl

theorem extBV_one {w : Vert m} (hw : InCube n w) (hb : ¬ Interior n w) :
    extBV (fun _ : BV m n => (1 : ℝ)) w = 1 := by
  unfold extBV
  rw [dif_pos ⟨hw, hb⟩]

theorem extBV_nonneg {η : BV m n → ℝ} (hη : ∀ z, 0 ≤ η z) (w : Vert m) : 0 ≤ extBV η w := by
  unfold extBV
  split_ifs
  · exact hη _
  · exact le_rfl

theorem nbrSum_extI_add (u v : IV m n → ℝ) (x : Vert m) :
    nbrSum (extI (u + v)) x = nbrSum (extI u) x + nbrSum (extI v) x := by
  rw [← nbrSum_add]
  exact congrArg (fun f => nbrSum f x) (funext (extI_add u v))

theorem nbrSum_extI_smul (c : ℝ) (u : IV m n → ℝ) (x : Vert m) :
    nbrSum (extI (c • u)) x = c * nbrSum (extI u) x := by
  have h : extI (c • u) = fun w => c * extI u w := funext (extI_smul c u)
  rw [h]
  unfold nbrSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by ring

theorem nbrSum_extBV_add (u v : BV m n → ℝ) (x : Vert m) :
    nbrSum (extBV (u + v)) x = nbrSum (extBV u) x + nbrSum (extBV v) x := by
  rw [← nbrSum_add]
  exact congrArg (fun f => nbrSum f x) (funext (extBV_add u v))

theorem nbrSum_extBV_smul (c : ℝ) (u : BV m n → ℝ) (x : Vert m) :
    nbrSum (extBV (c • u)) x = c * nbrSum (extBV u) x := by
  have h : extBV (c • u) = fun w => c * extBV u w := funext (extBV_smul c u)
  rw [h]
  unfold nbrSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by ring

/-! ## Operator, incidence, kernel -/

/-- Interior operator `−Δ + m²` (Dirichlet: boundary values zero). -/
def Aop (massSq : ℝ) : (IV m n → ℝ) →ₗ[ℝ] (IV m n → ℝ) where
  toFun u x := kappa m massSq * extI u (toNat x.1) - nbrSum (extI u) (toNat x.1)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply, extI_add, nbrSum_extI_add]
    ring
  map_smul' c u := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, extI_smul, nbrSum_extI_smul]
    ring

/-- Interior–boundary incidence: `(C η)(x) = ∑_{z ∼ x, z ∈ B} η(z)`. -/
def Cop : (BV m n → ℝ) →ₗ[ℝ] (IV m n → ℝ) where
  toFun η x := nbrSum (extBV η) (toNat x.1)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply, nbrSum_extBV_add]
  map_smul' c u := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, nbrSum_extBV_smul]

variable (m n) in
/-- The matrix `A_m`. -/
def Amat (massSq : ℝ) : Matrix (IV m n) (IV m n) ℝ := LinearMap.toMatrix' (Aop massSq)

variable (m n) in
/-- The matrix `C`. -/
def Cmat : Matrix (IV m n) (BV m n) ℝ := LinearMap.toMatrix' Cop

variable (m n) in
/-- **The influence kernel** `H_m = A_m⁻¹ C`. -/
def Hmat (massSq : ℝ) : Matrix (IV m n) (BV m n) ℝ := (Amat m n massSq)⁻¹ * Cmat m n

/-- `A u = C η` is the interior equation `κ (u + η) = ∑_{neighbours} (u + η)`. -/
theorem solution_eq {massSq : ℝ} {u : IV m n → ℝ} {η : BV m n → ℝ}
    (h : Aop massSq u = Cop η) :
    ∀ w, InCube n w → Interior n w →
      kappa m massSq * (extI u w + extBV η w) = nbrSum (fun y => extI u y + extBV η y) w := by
  intro w hw hint
  have hx := congrFun h ⟨fun i => ⟨w i, Nat.lt_succ_of_le (hw i)⟩, hint⟩
  change kappa m massSq * extI u w - nbrSum (extI u) w = nbrSum (extBV η) w at hx
  rw [extBV_int η hint, add_zero, nbrSum_add]
  linarith

/-- **`A_m` is injective** (maximum principle). -/
theorem Amat_injective {massSq : ℝ} (hmass : 0 < massSq) :
    Function.Injective (Amat m n massSq).mulVec := by
  have hA : (Amat m n massSq).mulVec = Aop massSq :=
    funext fun u => LinearMap.toMatrix'_mulVec _ u
  rw [hA, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have hsol := solution_eq (η := (0 : BV m n → ℝ)) (hu.trans (map_zero Cop).symm)
  have hbd : ∀ w, InCube n w → ¬ Interior n w → extI u w + extBV (0 : BV m n → ℝ) w = 0 :=
    fun w _ hb => by rw [extI_bdry u hb, extBV_zero, add_zero]
  funext x
  have hle : extI u (toNat x.1) + extBV (0 : BV m n → ℝ) (toNat x.1) ≤ 0 :=
    max_principle hmass (fun y => extI u y + extBV (0 : BV m n → ℝ) y) hsol le_rfl
      (fun w hw hb => (hbd w hw hb).le) _ (toNat_inCube _)
  have hge : 0 ≤ extI u (toNat x.1) + extBV (0 : BV m n → ℝ) (toNat x.1) :=
    min_principle hmass (fun y => extI u y + extBV (0 : BV m n → ℝ) y) hsol
      (fun w hw hb => (hbd w hw hb).ge) _ (toNat_inCube _)
  rw [extI_val, extBV_zero, add_zero] at hle hge
  show u x = 0
  linarith

/-- **`A_m` is invertible** for `m² > 0`. -/
theorem Amat_isUnit {massSq : ℝ} (hmass : 0 < massSq) : IsUnit (Amat m n massSq) :=
  Matrix.mulVec_injective_iff_isUnit.1 (Amat_injective hmass)

theorem Amat_det_isUnit {massSq : ℝ} (hmass : 0 < massSq) : IsUnit (Amat m n massSq).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (Amat_isUnit hmass)

/-- `u = H η` solves `A u = C η`. -/
theorem response_solves {massSq : ℝ} (hmass : 0 < massSq) (η : BV m n → ℝ) :
    Aop massSq (Hmat m n massSq *ᵥ η) = Cop η := by
  rw [← LinearMap.toMatrix'_mulVec (Aop massSq), ← LinearMap.toMatrix'_mulVec Cop]
  show Amat m n massSq *ᵥ (((Amat m n massSq)⁻¹ * Cmat m n) *ᵥ η) = Cmat m n *ᵥ η
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (Amat_det_isUnit hmass),
    Matrix.one_mul]

theorem Hmat_apply (massSq : ℝ) (x : IV m n) (z : BV m n) :
    Hmat m n massSq x z = (Hmat m n massSq *ᵥ Pi.single z 1) x := by
  exact (congrFun (Matrix.mulVec_single_one (Hmat m n massSq) z) x).symm

/-- **`H_m ≥ 0`** (minimum principle). -/
theorem Hmat_nonneg {massSq : ℝ} (hmass : 0 < massSq) (x : IV m n) (z : BV m n) :
    0 ≤ Hmat m n massSq x z := by
  have hsol := solution_eq (response_solves hmass (Pi.single z 1))
  have hge : 0 ≤ extI (Hmat m n massSq *ᵥ Pi.single z 1) (toNat x.1)
      + extBV (Pi.single z 1) (toNat x.1) :=
    min_principle hmass
      (fun y => extI (Hmat m n massSq *ᵥ Pi.single z 1) y + extBV (Pi.single z 1) y) hsol
      (fun w _ hb => by
        show 0 ≤ extI (Hmat m n massSq *ᵥ Pi.single z 1) w + extBV (Pi.single z 1) w
        rw [extI_bdry _ hb, zero_add]
        exact extBV_nonneg (fun z' => by
          rw [Pi.single_apply]
          split_ifs <;> norm_num) w) _ (toNat_inCube _)
  rw [extI_val, extBV_int _ x.2, add_zero] at hge
  rw [Hmat_apply]
  exact hge

/-- **Strict contraction of the rows:** `∑_{z ∈ B} H_m(x, z) ≤ 2d / (2d + m²)`. -/
theorem Hmat_row_sum_le {massSq : ℝ} (hmass : 0 < massSq) (x : IV m n) :
    ∑ z, Hmat m n massSq x z ≤ rho m massSq := by
  have hrow : ∑ z, Hmat m n massSq x z = (Hmat m n massSq *ᵥ fun _ => 1) x := by
    simp [Matrix.mulVec, dotProduct]
  set u := Hmat m n massSq *ᵥ fun _ => (1 : ℝ) with hu
  have hsol := solution_eq (response_solves hmass (fun _ : BV m n => (1 : ℝ)))
  rw [← hu] at hsol
  -- `u + η ≤ 1` on the cube (maximum principle, boundary value `1`)
  have hle1 : ∀ y, InCube n y → extI u y + extBV (fun _ : BV m n => (1 : ℝ)) y ≤ 1 :=
    max_principle hmass (fun y => extI u y + extBV (fun _ : BV m n => (1 : ℝ)) y) hsol
      zero_le_one (fun w hw hb => by
        show extI u w + extBV (fun _ : BV m n => (1 : ℝ)) w ≤ 1
        rw [extI_bdry _ hb, extBV_one hw hb, zero_add])
  -- the equation at `x` with all `2d` neighbours `≤ 1`
  have hx := hsol (toNat x.1) (toNat_inCube _) x.2
  have hnb := nbrSum_le (toNat_inCube x.1) x.2 hle1
  rw [extI_val, extBV_int _ x.2, add_zero] at hx
  rw [hrow, rho, le_div_iff₀ (kappa_pos hmass)]
  show u x * kappa m massSq ≤ 2 * ((m : ℝ) + 1)
  linarith

/-! ## G3-C: decay `q^R` with the depth -/

theorem nbrSum_le_of {f : Vert m → ℝ} {x : Vert m} {c : ℝ}
    (h : ∀ μ, f (shift x μ) ≤ c ∧ f (unshift x μ) ≤ c) :
    nbrSum f x ≤ 2 * ((m : ℝ) + 1) * c := by
  calc nbrSum f x ≤ ∑ _μ : Fin (m + 1), (c + c) :=
        Finset.sum_le_sum fun μ _ => add_le_add (h μ).1 (h μ).2
    _ = 2 * ((m : ℝ) + 1) * c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem core_shift {x : Vert m} {R : ℕ} {μ : Fin (m + 1)}
    (hx : ∀ i, R + 1 ≤ x i ∧ x i + (R + 1) ≤ n) : ∀ i, R ≤ shift x μ i ∧ shift x μ i + R ≤ n := by
  intro i
  have := hx i
  rw [shift_apply]
  split_ifs <;> omega

theorem core_unshift {x : Vert m} {R : ℕ} {μ : Fin (m + 1)}
    (hx : ∀ i, R + 1 ≤ x i ∧ x i + (R + 1) ≤ n) :
    ∀ i, R ≤ unshift x μ i ∧ unshift x μ i + R ≤ n := by
  intro i
  have := hx i
  unfold unshift
  rw [Function.update_apply]
  split_ifs with h
  · subst h
    omega
  · omega

theorem rho_mul_kappa {massSq : ℝ} (hmass : 0 < massSq) :
    rho m massSq * kappa m massSq = 2 * ((m : ℝ) + 1) :=
  div_mul_cancel₀ _ (kappa_pos hmass).ne'

variable (m n) in
/-- Response to the constant boundary datum `1`, on the whole cube. -/
def respOne (massSq : ℝ) (y : Vert m) : ℝ :=
  extI (Hmat m n massSq *ᵥ fun _ => (1 : ℝ)) y + extBV (fun _ : BV m n => (1 : ℝ)) y

theorem respOne_eq {massSq : ℝ} (hmass : 0 < massSq) :
    ∀ y, InCube n y → Interior n y →
      kappa m massSq * respOne m n massSq y = nbrSum (respOne m n massSq) y :=
  solution_eq (response_solves hmass (fun _ : BV m n => (1 : ℝ)))

theorem respOne_le_one {massSq : ℝ} (hmass : 0 < massSq) :
    ∀ y, InCube n y → respOne m n massSq y ≤ 1 :=
  max_principle hmass (respOne m n massSq) (respOne_eq hmass) zero_le_one
    (fun w hw hb => by
      show extI (Hmat m n massSq *ᵥ fun _ => (1 : ℝ)) w
          + extBV (fun _ : BV m n => (1 : ℝ)) w ≤ 1
      rw [extI_bdry _ hb, extBV_one hw hb, zero_add])

/-- **G3-C:** at depth `R` (every coordinate in `[R, n − R]`) the response to the
boundary datum `1` is at most `q^R`, `q = 2d / (2d + m²)`. -/
theorem response_decay {massSq : ℝ} (hmass : 0 < massSq) :
    ∀ R : ℕ, ∀ y : Vert m, (∀ i, R ≤ y i ∧ y i + R ≤ n) →
      respOne m n massSq y ≤ rho m massSq ^ R := by
  intro R
  induction R with
  | zero =>
    intro y hy
    rw [pow_zero]
    exact respOne_le_one hmass y fun i => by
      have := hy i
      omega
  | succ R ih =>
    intro y hy
    have hin : InCube n y := fun i => by
      have := hy i
      omega
    have hint : Interior n y := fun i => by
      have := hy i
      omega
    have heq := respOne_eq hmass y hin hint
    have hnb := nbrSum_le_of (f := respOne m n massSq) (x := y)
      fun μ => ⟨ih _ (core_shift hy), ih _ (core_unshift hy)⟩
    have hk := kappa_pos (m := m) hmass
    have h1 : kappa m massSq * respOne m n massSq y ≤
        kappa m massSq * (rho m massSq ^ R * rho m massSq) := by
      rw [heq]
      calc nbrSum (respOne m n massSq) y ≤ 2 * ((m : ℝ) + 1) * rho m massSq ^ R := hnb
        _ = kappa m massSq * (rho m massSq ^ R * rho m massSq) := by
          rw [← rho_mul_kappa hmass]
          ring
    rw [pow_succ]
    exact le_of_mul_le_mul_left h1 hk

/-- **Rows decay exponentially with the depth:** `∑_{z ∈ B} H_m(x, z) ≤ q^R` for
interior `x` at depth `R`. -/
theorem Hmat_row_sum_le_pow {massSq : ℝ} (hmass : 0 < massSq) (x : IV m n) (R : ℕ)
    (hx : ∀ i, R ≤ toNat x.1 i ∧ toNat x.1 i + R ≤ n) :
    ∑ z, Hmat m n massSq x z ≤ rho m massSq ^ R := by
  have h := response_decay hmass R (toNat x.1) hx
  unfold respOne at h
  rw [extI_val, extBV_int _ x.2, add_zero] at h
  have hrow : ∑ z, Hmat m n massSq x z = (Hmat m n massSq *ᵥ fun _ => 1) x := by
    simp [Matrix.mulVec, dotProduct]
  rw [hrow]
  exact h

/-! ## G3-B/C: blocks (abstract translation) -/

section Blocks

variable {Site : Type*} [AddCommGroup Site] [Fintype Site] [DecidableEq Site]

/-- Translated block `x + I`. -/
def block (I : Finset Site) (x : Site) : Finset Site := I.image fun y => x + y

omit [Fintype Site] in
theorem mem_block (I : Finset Site) (x e : Site) : e ∈ block I x ↔ e - x ∈ I := by
  simp only [block, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨e - x, h, by abel⟩

/-- Influence of `e'` on `e` in the block at `x`. -/
def infl (I B : Finset Site) (H : Site → Site → ℝ) (x e e' : Site) : ℝ :=
  if e - x ∈ I ∧ e' - x ∈ B then H (e - x) (e' - x) else 0

/-- Multiplicity of translated blocks is `|I|`. -/
theorem mult_block (I : Finset Site) (e' : Site) :
    YangMillsMassGap.Block.mult (block I) e' = (I.card : ℝ) := by
  unfold YangMillsMassGap.Block.mult
  have h1 : (∑ x : Site, if e' ∈ block I x then (1 : ℝ) else 0) =
      ∑ x : Site, if e' - x ∈ I then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun x _ => by
      by_cases h : e' - x ∈ I
      · rw [if_pos ((mem_block I x e').2 h), if_pos h]
      · rw [if_neg fun hm => h ((mem_block I x e').1 hm), if_neg h]
  have h2 : (∑ x : Site, if e' - x ∈ I then (1 : ℝ) else 0) =
      ∑ y : Site, if y ∈ I then (1 : ℝ) else 0 :=
    Fintype.sum_equiv (Equiv.subLeft e') _ _ fun _ => rfl
  rw [h1, h2, Finset.sum_ite_mem_eq, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Column sums `≤ ρ · mult`** (translation, `≤` version of G1). -/
theorem massive_column_le (I B : Finset Site) (H : Site → Site → ℝ) {ρ : ℝ} (hrow : ∀ y ∈ I, ∑ z ∈ B, H y z ≤ ρ)
    (e' : Site) :
    ∑ x, ∑ e ∈ block I x, infl I B H x e e' ≤ ρ * YangMillsMassGap.Block.mult (block I) e' := by
  have hinner : ∀ x : Site, ∑ e ∈ block I x, infl I B H x e e' =
      if e' - x ∈ B then ∑ y ∈ I, H y (e' - x) else 0 := by
    intro x
    rw [← Finset.sum_ite_mem_eq (block I x)]
    have h1 : (∑ e : Site, if e ∈ block I x then infl I B H x e e' else 0) =
        ∑ y : Site, if y ∈ I then (if e' - x ∈ B then H y (e' - x) else 0) else 0 :=
      Fintype.sum_equiv (Equiv.subRight x) _ _ fun e => by
        simp only [Equiv.subRight_apply, infl, mem_block]
        by_cases hI : e - x ∈ I <;> by_cases hB : e' - x ∈ B <;> simp [hI, hB]
    rw [h1, Finset.sum_ite_mem_eq]
    by_cases hB : e' - x ∈ B <;> simp [hB]
  have h2 : (∑ x : Site, if e' - x ∈ B then ∑ y ∈ I, H y (e' - x) else 0) =
      ∑ z : Site, if z ∈ B then ∑ y ∈ I, H y z else 0 :=
    Fintype.sum_equiv (Equiv.subLeft e') _ _ fun _ => rfl
  rw [Finset.sum_congr rfl fun x _ => hinner x, h2, Finset.sum_ite_mem_eq, Finset.sum_comm,
    mult_block]
  calc ∑ y ∈ I, ∑ z ∈ B, H y z ≤ ∑ _y ∈ I, ρ := Finset.sum_le_sum hrow
    _ = ρ * (I.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Massive drift:** rows `≤ ρ = 1 − ω` give the uniform drift of
`Block.drift_le_uniform` with rate `ω |I|`. -/
theorem massive_drift (I B : Finset Site) (H : Site → Site → ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    (hrow : ∀ y ∈ I, ∑ z ∈ B, H y z ≤ 1 - ω) (d : Site → ℝ) (hd : ∀ e, 0 ≤ d e) :
    ∑ x, ∑ e ∈ block I x, (1 : ℝ) * (∑ e', infl I B H x e e' * d e' - d e) ≤
      -(ω * (I.card : ℝ)) * ∑ e, (1 : ℝ) * d e :=
  YangMillsMassGap.Block.drift_le_uniform (block I) (fun _ => 1) d (infl I B H)
    (fun _ => zero_le_one) hd hω (fun e => (mult_block I e).ge)
    (fun e' => by
      simp only [one_mul, mul_one]
      exact massive_column_le I B H hrow e')

end Blocks

/-! ## G3-D: the concrete kernel on the torus `(ZMod N)^d` -/

section Torus

variable {N : ℕ} [NeZero N]

variable (m N) in
/-- The torus `(ZMod N)^d`. -/
abbrev Torus := Fin (m + 1) → ZMod N

/-- Natural coordinates `0, …, N − 1` of a torus point. -/
def coords (y : Torus m N) : Vert m := fun i => (y i).val

/-- Image of a lattice point in the torus. -/
def embed (v : Vert m) : Torus m N := fun i => (v i : ZMod N)

omit [NeZero N] in
theorem coords_embed (hN : n + 1 ≤ N) {v : Vert m} (hv : InCube n v) :
    coords (embed v : Torus m N) = v :=
  funext fun i => ZMod.val_natCast_of_lt (by have := hv i; omega)

theorem embed_coords (y : Torus m N) : embed (coords y) = y :=
  funext fun i => ZMod.natCast_zmod_val (y i)

/-- The cube point with the coordinates of a torus point. -/
def cubePt (y : Torus m N) (h : InCube n (coords y)) : FVert m n :=
  fun i => ⟨(y i).val, Nat.lt_succ_of_le (h i)⟩

variable (m n N) in
/-- Central core of the reference box: depth `≥ R`. -/
def coreT (R : ℕ) : Finset (Torus m N) :=
  Finset.univ.filter fun y => InCube n (coords y) ∧ ∀ i, R ≤ coords y i ∧ coords y i + R ≤ n

variable (m n N) in
/-- Boundary of the reference box. -/
def bdryT : Finset (Torus m N) :=
  Finset.univ.filter fun y => InCube n (coords y) ∧ ¬ Interior n (coords y)

variable (m n N) in
/-- The massive kernel `H_m` transported to the torus (zero off interior × boundary). -/
def HT (massSq : ℝ) (y z : Torus m N) : ℝ :=
  if h : (InCube n (coords y) ∧ Interior n (coords y)) ∧
      (InCube n (coords z) ∧ ¬ Interior n (coords z)) then
    Hmat m n massSq ⟨cubePt y h.1.1, h.1.2⟩ ⟨cubePt z h.2.1, h.2.2⟩
  else 0

/-- **Rows of the transported kernel on the core are `≤ q^R`.** -/
theorem HT_row_le {massSq : ℝ} (hmass : 0 < massSq) (hN : n + 1 ≤ N) {R : ℕ} (hR : 1 ≤ R)
    (y : Torus m N) (hy : y ∈ coreT m n N R) :
    ∑ z ∈ bdryT m n N, HT m n N massSq y z ≤ rho m massSq ^ R := by
  obtain ⟨hyc, hyR⟩ := (Finset.mem_filter.1 hy).2
  have hyint : Interior n (coords y) := fun i => by
    have := hyR i
    omega
  have hsum : ∑ z ∈ bdryT m n N, HT m n N massSq y z =
      ∑ z' : BV m n, Hmat m n massSq (⟨cubePt y hyc, hyint⟩ : IV m n) z' := by
    symm
    refine Finset.sum_bij' (fun z' _ => (embed (toNat z'.1) : Torus m N))
      (fun z hz => (⟨cubePt z (Finset.mem_filter.1 hz).2.1, (Finset.mem_filter.1 hz).2.2⟩ : BV m n))
      ?_ ?_ ?_ ?_ ?_
    · intro z' _
      rw [bdryT, Finset.mem_filter, coords_embed hN (toNat_inCube _)]
      exact ⟨Finset.mem_univ _, toNat_inCube _, z'.2⟩
    · intro _ _
      exact Finset.mem_univ _
    · intro z' _
      apply Subtype.ext
      funext i
      apply Fin.ext
      show ((z'.1 i : ℕ) : ZMod N).val = z'.1 i
      exact ZMod.val_natCast_of_lt (by have := (z'.1 i).isLt; omega)
    · intro z _
      exact embed_coords z
    · intro z' _
      have hc : coords (embed (toNat z'.1) : Torus m N) = toNat z'.1 :=
        coords_embed hN (toNat_inCube _)
      have hcond : (InCube n (coords y) ∧ Interior n (coords y)) ∧
          (InCube n (coords (embed (toNat z'.1) : Torus m N)) ∧
            ¬ Interior n (coords (embed (toNat z'.1) : Torus m N))) := by
        refine ⟨⟨hyc, hyint⟩, ?_⟩
        rw [hc]
        exact ⟨toNat_inCube _, z'.2⟩
      unfold HT
      rw [dif_pos hcond]
      exact congrArg (Hmat m n massSq (⟨cubePt y hyc, hyint⟩ : IV m n))
        (Subtype.ext (funext fun i => Fin.ext
          (ZMod.val_natCast_of_lt (by have := (z'.1 i).isLt; omega)).symm))
  rw [hsum]
  exact Hmat_row_sum_le_pow hmass ⟨cubePt y hyc, hyint⟩ R hyR

theorem rho_nonneg {massSq : ℝ} (hmass : 0 < massSq) : 0 ≤ rho m massSq := by
  unfold rho
  exact div_nonneg (by positivity) (kappa_pos hmass).le

/-- `ω = 1 − q^R > 0` for `R ≥ 1`. -/
theorem one_sub_rho_pow_pos {massSq : ℝ} (hmass : 0 < massSq) {R : ℕ} (hR : 1 ≤ R) :
    0 < 1 - rho m massSq ^ R := by
  have := pow_lt_one₀ (rho_nonneg (m := m) hmass) (rho_lt_one hmass) (n := R) (by omega)
  linarith

/-- **G3-D on the torus:** all translates of the core of the box, with the concrete
massive kernel as influence, satisfy the uniform drift of `Block.drift_le_uniform`
with rate `(1 − q^R) · |core|`, `q = 2d / (2d + m²)`. -/
theorem massive_drift_torus {massSq : ℝ} (hmass : 0 < massSq) (hN : n + 1 ≤ N) {R : ℕ}
    (hR : 1 ≤ R) (d : Torus m N → ℝ) (hd : ∀ e, 0 ≤ d e) :
    ∑ x, ∑ e ∈ block (coreT m n N R) x,
        (1 : ℝ) * (∑ e', infl (coreT m n N R) (bdryT m n N) (HT m n N massSq) x e e' * d e'
          - d e) ≤
      -((1 - rho m massSq ^ R) * ((coreT m n N R).card : ℝ)) * ∑ e, (1 : ℝ) * d e :=
  massive_drift (coreT m n N R) (bdryT m n N) (HT m n N massSq)
    (one_sub_rho_pow_pos hmass hR).le
    (fun y hy => (HT_row_le hmass hN hR y hy).trans_eq (by ring)) d hd

end Torus

end YangMillsMassGap.Massive
