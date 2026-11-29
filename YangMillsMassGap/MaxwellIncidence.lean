import YangMillsMassGap.AxialGaugeInjective
import YangMillsMassGap.MaxwellTreeGauge

/-!
# The free-link incidence matrix `D_I` of the cube

Finite cube `{0, …, n}^(m+1)`. Free links `I` (neither boundary nor axial
forest, see `CubeGeometry`) and plaquettes are finite types. The matrix

  `D_I : Matrix Plaq FreeLink ℝ`

is the matrix of the linear map "extend by zero on `B ∪ T`, then take the curl
on every plaquette" (`LinearMap.toMatrix'`), so its entries are the incidence
signs `±1, 0` without having to enumerate them.

* `DI_mulVec_eq_zero_iff`: `D_I a = 0` iff the extension by zero of `a` is a
  closed 1-form (the kernel of `D_I` is the space of closed forms vanishing
  on `B ∪ T`);
* `DI_injective` (`d = m + 1 ≥ 2`): this kernel is trivial, by the two
  inductions of `AxialGaugeInjective`;
* `DI_gram_posDef`: `D_Iᵀ D_I` is positive definite (`MaxwellTreeGauge`), i.e.
  the axial-gauge Maxwell quadratic form on the free links is nondegenerate.

Nothing here is a contraction estimate: the gauge-fixed link influences grow
with `n` (see `scripts/maxwell`), and only gauge-invariant quantities should be
fed to the influence/drift machinery.
-/

set_option autoImplicit false

open scoped Classical
open Matrix

noncomputable section

namespace YangMillsMassGap.Cube

variable (m n : ℕ)

/-- Vertices of the finite cube. -/
abbrev FVert := Fin (m + 1) → Fin (n + 1)

variable {m n}

/-- Natural coordinates of a vertex. -/
def toNat (v : FVert m n) : Vert m := fun i => (v i : ℕ)

theorem toNat_inCube (v : FVert m n) : InCube n (toNat v) := fun i => Fin.is_le (v i)

variable (m n)

/-- Free links: the index set `I`. -/
abbrev FreeLink := {l : FVert m n × Fin (m + 1) // IsFree n (toNat l.1) l.2}

/-- Plaquettes `(v, μ, ν)`, `μ < ν`. -/
abbrev Plaq :=
  {p : FVert m n × Fin (m + 1) × Fin (m + 1) //
    p.2.1 < p.2.2 ∧ (p.1 p.2.1 : ℕ) < n ∧ (p.1 p.2.2 : ℕ) < n}

variable {m n}

/-- Extension by zero of a function on free links to all links. -/
def extendZero (a : FreeLink m n → ℝ) (w : Vert m) (μ : Fin (m + 1)) : ℝ :=
  if h : InCube n w ∧ IsFree n w μ then
    a ⟨(fun i => ⟨w i, Nat.lt_succ_of_le (h.1 i)⟩, μ), h.2⟩
  else 0

theorem extendZero_add (a b : FreeLink m n → ℝ) (w : Vert m) (μ : Fin (m + 1)) :
    extendZero (a + b) w μ = extendZero a w μ + extendZero b w μ := by
  unfold extendZero
  split_ifs <;> simp

theorem extendZero_smul (c : ℝ) (a : FreeLink m n → ℝ) (w : Vert m) (μ : Fin (m + 1)) :
    extendZero (c • a) w μ = c * extendZero a w μ := by
  unfold extendZero
  split_ifs <;> simp

theorem extendZero_free (a : FreeLink m n → ℝ) (l : FreeLink m n) :
    extendZero a (toNat l.1.1) l.1.2 = a l := by
  have h : InCube n (toNat l.1.1) ∧ IsFree n (toNat l.1.1) l.1.2 := ⟨toNat_inCube _, l.2⟩
  simp only [extendZero, dif_pos h]
  all_goals exact congrArg a (Subtype.ext (Prod.ext (funext fun i => Fin.ext rfl) rfl))

theorem extendZero_boundary (a : FreeLink m n → ℝ) {w : Vert m} {μ : Fin (m + 1)}
    (hb : IsBoundary n w μ) : extendZero a w μ = 0 := by
  unfold extendZero
  exact dif_neg fun h => h.2.2.1 hb

theorem extendZero_forest (a : FreeLink m n → ℝ) {w : Vert m} {μ : Fin (m + 1)}
    (hf : IsForest n w μ) : extendZero a w μ = 0 := by
  unfold extendZero
  exact dif_neg fun h => h.2.2.2 hf

/-- Extend by zero, then take the curl on every plaquette. -/
def curlMap : (FreeLink m n → ℝ) →ₗ[ℝ] (Plaq m n → ℝ) where
  toFun a p := curl (extendZero a) (toNat p.1.1) p.1.2.1 p.1.2.2
  map_add' a b := by
    funext p
    simp only [curl, extendZero_add, Pi.add_apply]
    ring
  map_smul' c a := by
    funext p
    simp only [curl, extendZero_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

variable (m n)

/-- **The free-link incidence matrix** `D_I` (rows: plaquettes, columns: free links). -/
def DI : Matrix (Plaq m n) (FreeLink m n) ℝ := LinearMap.toMatrix' curlMap

variable {m n}

theorem DI_mulVec (a : FreeLink m n → ℝ) : DI m n *ᵥ a = curlMap a :=
  LinearMap.toMatrix'_mulVec _ _

/-- `curlMap a = 0` iff the extension by zero of `a` is closed. -/
theorem curlMap_eq_zero_iff (a : FreeLink m n → ℝ) :
    curlMap a = 0 ↔ Closed n (extendZero a) := by
  constructor
  · intro h v μ ν hμν hv hvμ hvν
    have := congrFun h ⟨(fun i => ⟨v i, Nat.lt_succ_of_le (hv i)⟩, μ, ν), hμν, hvμ, hvν⟩
    exact this
  · intro h
    funext p
    exact h _ _ _ p.2.1 (toNat_inCube _) p.2.2.1 p.2.2.2

/-- **Kernel of `D_I` = closed forms vanishing on `B ∪ T`.** -/
theorem DI_mulVec_eq_zero_iff (a : FreeLink m n → ℝ) :
    DI m n *ᵥ a = 0 ↔ Closed n (extendZero a) := by
  rw [DI_mulVec]
  exact curlMap_eq_zero_iff a

/-- `curlMap` is injective in dimension `d = m + 1 ≥ 2`. -/
theorem curlMap_injective (hm : 1 ≤ m) : Function.Injective (curlMap (m := m) (n := n)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have hC := (curlMap_eq_zero_iff a).1 ha
  have hB : ∀ w μ, IsLink n w μ → IsBoundary n w μ → extendZero a w μ = 0 :=
    fun _ _ _ hb => extendZero_boundary a hb
  have hT : ∀ w μ, IsLink n w μ → IsForest n w μ → extendZero a w μ = 0 :=
    fun _ _ _ hf => extendZero_forest a hf
  funext l
  rw [← extendZero_free a l]
  exact eq_zero_of_closed hB hT hC hm l.2.1

/-- **`D_I` is injective** (`d ≥ 2`). -/
theorem DI_injective (hm : 1 ≤ m) : Function.Injective (DI m n).mulVec := by
  have h : (DI m n).mulVec = curlMap := funext DI_mulVec
  rw [h]
  exact curlMap_injective hm

/-- **`D_Iᵀ D_I` is positive definite** (`d ≥ 2`): the axial-gauge Maxwell form on
the free links of the cube is nondegenerate. -/
theorem DI_gram_posDef (hm : 1 ≤ m) : ((DI m n)ᵀ * DI m n).PosDef :=
  Maxwell.treeGauge_positiveDefinite _ (DI_injective hm)

theorem DI_gram_det_ne_zero (hm : 1 ≤ m) : ((DI m n)ᵀ * DI m n).det ≠ 0 :=
  Maxwell.treeGauge_det_ne_zero _ (DI_injective hm)

end YangMillsMassGap.Cube
