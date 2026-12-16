import Mathlib
import YangMillsMassGap.G5A_SU2

/-!
# G5-B2: the finite lattice — finitely many links and plaquettes, invertible shifts

G5-A only asked the shifts of a `Lattice4D` to commute. Here:

* **Finiteness.** `Link Site ≃ Site × Fin 4` (`linkEquiv`) and
  `Plaquette Site ≃ Site × {(μ, ν) : μ < ν}` (`plaqEquiv`); for a finite `Site` both are
  `Fintype`, with `#links = 4 · #sites` and `#plaquettes = 6 · #sites`
  (`card_link`, `card_plaquette`).
* **Invertible shifts.** `Lattice4DInv` adds a backward shift `unshift` inverse to `shift` in
  each direction; then every shift is a bijection (`shiftEquiv`). The periodic torus
  `(ZMod L)^4` is an instance (`unshift` subtracts `1`).
* **Non-degenerate plaquettes on the torus** (`L ≥ 2`): a unit shift moves every site
  (`torusShift_ne_self`), and the four links of every plaquette are pairwise distinct
  (`plaquette_links_pairwise_ne`). For `L = 1` this fails (every shift is the identity).

Scope: combinatorics of the finite lattice only; no measure on configurations yet.
-/

set_option autoImplicit false

noncomputable section

namespace YangMillsMassGap.G5B

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier


open YangMillsMassGap.G5A

/-! ## Finiteness of links and plaquettes -/

/-- `Link Site ≃ Site × Fin 4`. -/
def linkEquiv (Site : Type*) : Link Site ≃ Site × Fin 4 where
  toFun ℓ := (ℓ.site, ℓ.dir)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Plaquette Site ≃ Site × {(μ, ν) // μ < ν}`. -/
def plaqEquiv (Site : Type*) :
    Plaquette Site ≃ Site × {d : Fin 4 × Fin 4 // d.1 < d.2} where
  toFun p := (p.site, ⟨(p.dir1, p.dir2), p.h_lt⟩)
  invFun q := ⟨q.1, q.2.1.1, q.2.1.2, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (Site : Type*) [Fintype Site] : Fintype (Link Site) :=
  Fintype.ofEquiv _ (linkEquiv Site).symm

instance (Site : Type*) [Fintype Site] : Fintype (Plaquette Site) :=
  Fintype.ofEquiv _ (plaqEquiv Site).symm

theorem card_link (Site : Type*) [Fintype Site] :
    Fintype.card (Link Site) = 4 * Fintype.card Site := by
  rw [Fintype.card_congr (linkEquiv Site), Fintype.card_prod, Fintype.card_fin, mul_comm]

theorem card_dirPairs : Fintype.card {d : Fin 4 × Fin 4 // d.1 < d.2} = 6 := by
  decide

theorem card_plaquette (Site : Type*) [Fintype Site] :
    Fintype.card (Plaquette Site) = 6 * Fintype.card Site := by
  rw [Fintype.card_congr (plaqEquiv Site), Fintype.card_prod, card_dirPairs, mul_comm]

/-! ## Invertible shifts -/

/-- A four-dimensional lattice whose unit shifts have inverses. -/
class Lattice4DInv (Site : Type*) extends Lattice4D Site where
  unshift : Site → Fin 4 → Site
  unshift_shift : ∀ (x : Site) (μ : Fin 4), unshift (shift x μ) μ = x
  shift_unshift : ∀ (x : Site) (μ : Fin 4), shift (unshift x μ) μ = x

/-- Each unit shift is a bijection. -/
def shiftEquiv {Site : Type*} [Lattice4DInv Site] (μ : Fin 4) : Site ≃ Site where
  toFun x := Lattice4D.shift x μ
  invFun x := Lattice4DInv.unshift x μ
  left_inv x := Lattice4DInv.unshift_shift x μ
  right_inv x := Lattice4DInv.shift_unshift x μ

theorem shift_bijective {Site : Type*} [Lattice4DInv Site] (μ : Fin 4) :
    Function.Bijective fun x : Site => Lattice4D.shift x μ :=
  (shiftEquiv μ).bijective

/-- Backward unit shift on the torus. -/
def torusUnshift {L : ℕ} (x : Torus4D L) (μ : Fin 4) : Torus4D L :=
  fun ν => x ν - if ν = μ then 1 else 0

/-- **The periodic torus has invertible shifts.** -/
instance instLattice4DInvTorus (L : ℕ) [NeZero L] : Lattice4DInv (Torus4D L) where
  toLattice4D := instLattice4DTorus L
  unshift := torusUnshift
  unshift_shift x μ := by
    funext ν
    show x ν + (if ν = μ then 1 else 0) - (if ν = μ then 1 else 0) = x ν
    exact add_sub_cancel_right _ _
  shift_unshift x μ := by
    funext ν
    show x ν - (if ν = μ then 1 else 0) + (if ν = μ then 1 else 0) = x ν
    exact sub_add_cancel _ _

/-! ## Non-degenerate plaquettes on the torus, `L ≥ 2` -/

/-- For `L ≥ 2` a unit shift moves every site. -/
theorem torusShift_ne_self {L : ℕ} [Fact (1 < L)] (x : Torus4D L) (μ : Fin 4) :
    torusShift x μ ≠ x := by
  intro h
  have h1 := congrFun h μ
  simp only [torusShift, if_true] at h1
  exact one_ne_zero (add_eq_left.1 h1)

/-- The four links `⟨x,μ⟩, ⟨x+μ,ν⟩, ⟨x+ν,μ⟩, ⟨x,ν⟩` of a plaquette on the torus. -/
def plaqLinks {L : ℕ} (p : Plaquette (Torus4D L)) : Fin 4 → Link (Torus4D L) :=
  ![⟨p.site, p.dir1⟩, ⟨torusShift p.site p.dir1, p.dir2⟩,
    ⟨torusShift p.site p.dir2, p.dir1⟩, ⟨p.site, p.dir2⟩]

/-- **The four links of a plaquette are pairwise distinct** on the torus with `L ≥ 2`. -/
theorem plaquette_links_pairwise_ne {L : ℕ} [Fact (1 < L)] (p : Plaquette (Torus4D L)) :
    Function.Injective (plaqLinks p) := by
  have hd : p.dir1 ≠ p.dir2 := p.h_lt.ne
  have h1 := torusShift_ne_self p.site p.dir1
  have h2 := torusShift_ne_self p.site p.dir2
  have hd' := hd.symm
  have h1' := h1.symm
  have h2' := h2.symm
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    simp_all [plaqLinks, Link.mk.injEq]

end YangMillsMassGap.G5B
