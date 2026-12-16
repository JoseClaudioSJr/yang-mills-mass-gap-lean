import YangMillsMassGap.Gap

/-!
# Lorentz boosts as elements of the public `ProperLorentz`

For a unit spatial direction `e` and rapidity `t`, the boost

  `B_{e,t}(τ, s) = (cosh t · τ + sinh t · ⟨s, e⟩, s + (sinh t · τ + (cosh t − 1) · ⟨s, e⟩) e)`

is a continuous linear map of spacetime with determinant `1` that preserves
`minkowskiSquare` and the forward cone, hence an element of the public type
`YangMills.ProperLorentz`. It is self-adjoint for the Euclidean inner product.

The construction and the determinant argument (`D(t) = D(t/2)²` and, by
conjugation with the spatial reflection, `D(-t) = D(t)`, so `D(t) = 1`) follow
`YM/Mink/Boost.lean` of yang-mills-group/OpenAI-YM-20261028 (Apache-2.0),
rewritten here against the public definitions (now the 04/11 statement library, `YangMills.Wightman` at c1bb5a55).

The geometric input for the mass gap is `exists_boost_time_lt`: every
nonzero momentum in the forward cone with `p² < Δ²` is boosted to energy
below `Δ`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap

open YangMills Real

/-! ## Time–space coordinates -/

/-- The spacetime vector with time `τ` and spatial part `s`. -/
def spacetimeMk (τ : ℝ) (s : Space) : Spacetime :=
  WithLp.toLp 2 (Fin.snoc (fun j : Fin 3 => s j) τ)

@[simp] theorem time_spacetimeMk (τ : ℝ) (s : Space) : time (spacetimeMk τ s) = τ := by
  simp [spacetimeMk, time]

@[simp] theorem spatial_spacetimeMk (τ : ℝ) (s : Space) : spatial (spacetimeMk τ s) = s := by
  ext j
  simp [spacetimeMk, spatial]

theorem spacetime_ext {x y : Spacetime} (ht : time x = time y)
    (hs : spatial x = spatial y) : x = y := by
  ext i
  induction i using Fin.lastCases with
  | last => exact ht
  | cast j =>
    have h := congrArg (fun v : Space => v j) hs
    simpa [spatial] using h

@[simp] theorem time_add (x y : Spacetime) : time (x + y) = time x + time y := by
  simp [time]

@[simp] theorem time_smul (c : ℝ) (x : Spacetime) : time (c • x) = c * time x := by
  simp [time]

@[simp] theorem spatial_add (x y : Spacetime) : spatial (x + y) = spatial x + spatial y := by
  ext j
  simp [spatial]

@[simp] theorem spatial_smul (c : ℝ) (x : Spacetime) : spatial (c • x) = c • spatial x := by
  ext j
  simp [spatial]

/-- `⟨x, y⟩ = x⁰ y⁰ + ⟨x⃗, y⃗⟩`. -/
theorem inner_spacetime (x y : Spacetime) :
    inner ℝ x y = time x * time y + inner ℝ (spatial x) (spatial y) := by
  simp [PiLp.inner_apply, Fin.sum_univ_castSucc, time, spatial, timeAxis]
  ring

theorem mem_forwardCone_iff (x : Spacetime) :
    x ∈ forwardCone ↔ 0 ≤ time x ∧ 0 ≤ minkowskiSquare x := by
  unfold minkowskiSquare
  have hn := norm_nonneg (spatial x)
  constructor
  · intro h
    have h' : ‖spatial x‖ ≤ time x := h
    constructor <;> nlinarith
  · rintro ⟨h0, h1⟩
    show ‖spatial x‖ ≤ time x
    nlinarith

/-! ## The boost -/

/-- Component of the spatial part along `e`. -/
def along (e : Space) (x : Spacetime) : ℝ := inner ℝ (spatial x) e

theorem along_abs_le {e : Space} (he : ‖e‖ = 1) (x : Spacetime) :
    |along e x| ≤ ‖spatial x‖ := by
  have h := abs_real_inner_le_norm (spatial x) e
  rwa [he, mul_one] at h

/-- The boost along `e` with rapidity `t`, as a function. -/
def boostFun (e : Space) (t : ℝ) (x : Spacetime) : Spacetime :=
  spacetimeMk (cosh t * time x + sinh t * along e x)
    (spatial x + (sinh t * time x + (cosh t - 1) * along e x) • e)

/-- The boost along `e` with rapidity `t`. -/
def boostL (e : Space) (t : ℝ) : Spacetime →L[ℝ] Spacetime :=
  LinearMap.toContinuousLinearMap
    { toFun := boostFun e t
      map_add' := fun x y => by
        apply spacetime_ext
        · simp only [boostFun, time_spacetimeMk, time_add, along, spatial_add, inner_add_left]
          ring
        · simp only [boostFun, spatial_spacetimeMk, time_add, along, spatial_add,
            inner_add_left]
          module
      map_smul' := fun c x => by
        apply spacetime_ext
        · simp only [boostFun, time_spacetimeMk, time_smul, along, spatial_smul,
            real_inner_smul_left, RingHom.id_apply]
          ring
        · simp only [boostFun, spatial_spacetimeMk, time_smul, along, spatial_smul,
            real_inner_smul_left, RingHom.id_apply]
          module }

theorem boostL_apply (e : Space) (t : ℝ) (x : Spacetime) :
    boostL e t x = boostFun e t x := rfl

theorem time_boost (e : Space) (t : ℝ) (x : Spacetime) :
    time (boostL e t x) = cosh t * time x + sinh t * along e x := by
  rw [boostL_apply, boostFun, time_spacetimeMk]

theorem spatial_boost (e : Space) (t : ℝ) (x : Spacetime) :
    spatial (boostL e t x) =
      spatial x + (sinh t * time x + (cosh t - 1) * along e x) • e := by
  rw [boostL_apply, boostFun, spatial_spacetimeMk]

theorem along_boost {e : Space} (he : ‖e‖ = 1) (t : ℝ) (x : Spacetime) :
    along e (boostL e t x) = sinh t * time x + cosh t * along e x := by
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [along, spatial_boost, inner_add_left, real_inner_smul_left, hee]
  unfold along
  ring

theorem boost_zero (e : Space) (x : Spacetime) : boostL e 0 x = x := by
  apply spacetime_ext
  · rw [time_boost]; simp
  · rw [spatial_boost]; simp

theorem boost_add {e : Space} (he : ‖e‖ = 1) (t s : ℝ) (x : Spacetime) :
    boostL e t (boostL e s x) = boostL e (t + s) x := by
  apply spacetime_ext
  · simp only [time_boost, along_boost he, cosh_add, sinh_add]
    ring
  · simp only [spatial_boost, time_boost, along_boost he, cosh_add, sinh_add]
    module

theorem boost_ne_zero {e : Space} (he : ‖e‖ = 1) (t : ℝ) {p : Spacetime} (hp : p ≠ 0) :
    boostL e t p ≠ 0 := by
  intro h
  apply hp
  have h' := boost_add he (-t) t p
  rw [h, map_zero, neg_add_cancel, boost_zero] at h'
  exact h'.symm

/-! ## Minkowski square and forward cone -/

theorem minkowskiSquare_boost {e : Space} (he : ‖e‖ = 1) (t : ℝ) (x : Spacetime) :
    minkowskiSquare (boostL e t x) = minkowskiSquare x := by
  unfold minkowskiSquare
  rw [time_boost, spatial_boost, norm_add_sq_real, real_inner_smul_right, norm_smul, he,
    Real.norm_eq_abs, mul_one, sq_abs]
  rw [show inner ℝ (spatial x) e = along e x from rfl]
  linear_combination (time x ^ 2 - along e x ^ 2) * cosh_sq_sub_sinh_sq t

theorem boost_mem_forwardCone {e : Space} (he : ‖e‖ = 1) (t : ℝ) {x : Spacetime}
    (hx : x ∈ forwardCone) : boostL e t x ∈ forwardCone := by
  have hx' : ‖spatial x‖ ≤ time x := hx
  have hx0 := (mem_forwardCone_iff x).1 hx
  rw [mem_forwardCone_iff, minkowskiSquare_boost he, time_boost]
  refine ⟨?_, hx0.2⟩
  have hcs := cosh_sq_sub_sinh_sq t
  have hc := cosh_pos t
  have hS : |sinh t| ≤ cosh t := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hprod : |sinh t * along e x| ≤ cosh t * time x := by
    rw [abs_mul]
    exact mul_le_mul hS ((along_abs_le he x).trans hx') (abs_nonneg _) hc.le
  linarith [neg_abs_le (sinh t * along e x)]

theorem boost_mem_forwardCone_iff {e : Space} (he : ‖e‖ = 1) (t : ℝ) (x : Spacetime) :
    boostL e t x ∈ forwardCone ↔ x ∈ forwardCone := by
  refine ⟨fun h => ?_, boost_mem_forwardCone he t⟩
  have h' := boost_mem_forwardCone he (-t) h
  rwa [boost_add he, neg_add_cancel, boost_zero] at h'

/-! ## Determinant -/

/-- Spatial reflection `(τ, s) ↦ (τ, -s)`. -/
def reflectL : Spacetime →L[ℝ] Spacetime :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => spacetimeMk (time x) (-spatial x)
      map_add' := fun x y => by
        apply spacetime_ext
        · simp
        · simp
          abel
      map_smul' := fun c x => by
        apply spacetime_ext <;> simp }

theorem time_reflect (x : Spacetime) : time (reflectL x) = time x :=
  time_spacetimeMk _ _

theorem spatial_reflect (x : Spacetime) : spatial (reflectL x) = -spatial x :=
  spatial_spacetimeMk _ _

theorem reflect_reflect (x : Spacetime) : reflectL (reflectL x) = x := by
  apply spacetime_ext
  · rw [time_reflect, time_reflect]
  · rw [spatial_reflect, spatial_reflect, neg_neg]

theorem along_reflect (e : Space) (x : Spacetime) :
    along e (reflectL x) = -along e x := by
  rw [along, spatial_reflect, inner_neg_left, along]

theorem reflect_boost_reflect (e : Space) (t : ℝ) (x : Spacetime) :
    reflectL (boostL e t (reflectL x)) = boostL e (-t) x := by
  apply spacetime_ext
  · simp only [time_reflect, time_boost, along_reflect, cosh_neg, sinh_neg]
    ring
  · simp only [spatial_reflect, spatial_boost, time_reflect, along_reflect, cosh_neg, sinh_neg]
    module

/-- Determinant of the boost. -/
def boostDet (e : Space) (t : ℝ) : ℝ :=
  LinearMap.det (boostL e t : Spacetime →ₗ[ℝ] Spacetime)

theorem boostDet_add {e : Space} (he : ‖e‖ = 1) (a b : ℝ) :
    boostDet e (a + b) = boostDet e a * boostDet e b := by
  unfold boostDet
  rw [← LinearMap.det_comp]
  congr 1
  exact LinearMap.ext fun x => (boost_add he a b x).symm

theorem boostDet_zero (e : Space) : boostDet e 0 = 1 := by
  unfold boostDet
  rw [show (boostL e 0 : Spacetime →ₗ[ℝ] Spacetime) = LinearMap.id from
    LinearMap.ext fun x => boost_zero e x, LinearMap.det_id]

theorem boostDet_neg (e : Space) (s : ℝ) : boostDet e (-s) = boostDet e s := by
  unfold boostDet
  have hconj : (boostL e (-s) : Spacetime →ₗ[ℝ] Spacetime) =
      (reflectL : Spacetime →ₗ[ℝ] Spacetime) ∘ₗ (boostL e s : Spacetime →ₗ[ℝ] Spacetime) ∘ₗ
        (reflectL : Spacetime →ₗ[ℝ] Spacetime) :=
    LinearMap.ext fun x => (reflect_boost_reflect e s x).symm
  have hRR : LinearMap.det (reflectL : Spacetime →ₗ[ℝ] Spacetime) *
      LinearMap.det (reflectL : Spacetime →ₗ[ℝ] Spacetime) = 1 := by
    rw [← LinearMap.det_comp,
      show (reflectL : Spacetime →ₗ[ℝ] Spacetime) ∘ₗ (reflectL : Spacetime →ₗ[ℝ] Spacetime) =
        LinearMap.id from LinearMap.ext reflect_reflect, LinearMap.det_id]
  rw [hconj, LinearMap.det_comp, LinearMap.det_comp]
  linear_combination (LinearMap.det (boostL e s : Spacetime →ₗ[ℝ] Spacetime)) * hRR

theorem det_boost {e : Space} (he : ‖e‖ = 1) (t : ℝ) :
    LinearMap.det (boostL e t : Spacetime →ₗ[ℝ] Spacetime) = 1 := by
  have h1 : boostDet e t * boostDet e t = 1 := by
    have h := boostDet_add he t (-t)
    rw [add_neg_cancel, boostDet_zero, boostDet_neg] at h
    linarith
  have h2 : boostDet e t = boostDet e (t / 2) * boostDet e (t / 2) := by
    rw [← boostDet_add he, add_halves]
  have h3 : boostDet e t = 1 := by nlinarith [sq_nonneg (boostDet e (t / 2))]
  exact h3

/-! ## The boost as a proper Lorentz transformation -/

/-- The boost as a unit, with inverse the opposite boost. -/
def boostUnit {e : Space} (he : ‖e‖ = 1) (t : ℝ) : (Spacetime →L[ℝ] Spacetime)ˣ where
  val := boostL e t
  inv := boostL e (-t)
  val_inv := ContinuousLinearMap.ext fun x => by
    show boostL e t (boostL e (-t) x) = x
    rw [boost_add he, add_neg_cancel, boost_zero]
  inv_val := ContinuousLinearMap.ext fun x => by
    show boostL e (-t) (boostL e t x) = x
    rw [boost_add he, neg_add_cancel, boost_zero]

/-- The boost as an element of the public `ProperLorentz`. -/
def boostLorentz {e : Space} (he : ‖e‖ = 1) (t : ℝ) : ProperLorentz :=
  ⟨boostUnit he t, det_boost he t, minkowskiSquare_boost he t,
    boost_mem_forwardCone_iff he t⟩

/-- Boosts are self-adjoint for the Euclidean inner product. -/
theorem boost_adjoint {e : Space} (t : ℝ) :
    ContinuousLinearMap.adjoint (boostL e t) = boostL e t := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [inner_spacetime, inner_spacetime, time_boost, time_boost, spatial_boost, spatial_boost,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (spatial y) e]
  unfold along
  ring

/-! ## Boosting a light momentum below the threshold -/

/-- Real-variable core: if `0 < n ≤ τ` and `τ² − n² < Δ²`, some rapidity brings
`cosh t · τ + sinh t · n` below `Δ`. -/
theorem exists_rapidity_lt {τ n Δ : ℝ} (hn : 0 < n) (hτ : n ≤ τ) (hΔ : 0 < Δ)
    (hm : τ ^ 2 - n ^ 2 < Δ ^ 2) : ∃ t : ℝ, cosh t * τ + sinh t * n < Δ := by
  have hA : 0 < τ + n := by linarith
  have hm0 : 0 ≤ τ ^ 2 - n ^ 2 := by nlinarith
  set c := (Δ ^ 2 + (τ ^ 2 - n ^ 2)) / (2 * Δ) with hc_def
  have hc : 0 < c := div_pos (by nlinarith) (by linarith)
  have hcΔ : c < Δ := by
    rw [hc_def, div_lt_iff₀ (by linarith)]
    nlinarith
  have hcm : τ ^ 2 - n ^ 2 < c * c := by
    rw [hc_def, div_mul_div_comm, lt_div_iff₀ (by nlinarith)]
    nlinarith [pow_pos (sub_pos.2 hm) 2]
  refine ⟨Real.log (c / (τ + n)), ?_⟩
  rw [cosh_eq, sinh_eq, Real.exp_neg, Real.exp_log (div_pos hc hA), inv_div]
  have e1 : c / (τ + n) * (τ + n) = c := div_mul_cancel₀ c hA.ne'
  have e2 : (τ + n) / c * (τ - n) = (τ ^ 2 - n ^ 2) / c := by
    rw [div_mul_eq_mul_div]
    congr 1
    ring
  have e3 : (τ ^ 2 - n ^ 2) / c < c := by
    rw [div_lt_iff₀ hc]
    exact hcm
  calc _ = (c / (τ + n) * (τ + n) + (τ + n) / c * (τ - n)) / 2 := by ring
    _ = (c + (τ ^ 2 - n ^ 2) / c) / 2 := by rw [e1, e2]
    _ < Δ := by linarith

/-- Every momentum in the forward cone with `p² < Δ²` is boosted to energy
below `Δ`. -/
theorem exists_boost_time_lt {Δ : ℝ} (hΔ : 0 < Δ) {p : Spacetime} (hp : p ∈ forwardCone)
    (hm : minkowskiSquare p < Δ ^ 2) :
    ∃ (e : Space) (_ : ‖e‖ = 1) (t : ℝ), time (boostL e t p) < Δ := by
  have hp' : ‖spatial p‖ ≤ time p := hp
  unfold minkowskiSquare at hm
  by_cases hs : spatial p = 0
  · refine ⟨EuclideanSpace.single 0 1, by simp, 0, ?_⟩
    rw [boost_zero]
    rw [hs, norm_zero] at hm hp'
    nlinarith
  · have hn : 0 < ‖spatial p‖ := norm_pos_iff.2 hs
    have he : ‖‖spatial p‖⁻¹ • spatial p‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have ha : along (‖spatial p‖⁻¹ • spatial p) p = ‖spatial p‖ := by
      rw [along, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hn.ne', one_mul]
    obtain ⟨t, ht⟩ := exists_rapidity_lt hn hp' hΔ hm
    exact ⟨_, he, t, by rw [time_boost, ha]; exact ht⟩

end YangMillsMassGap
