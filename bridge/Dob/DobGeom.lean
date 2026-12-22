import DobWilson
import YangMillsMassGap.R5_Wilson

/-!
# Geometria do recobrimento temporal (FECHO, D3/D4)

Parte genérica: um morfismo de redes `φ : X → Y` (comuta com os deslocamentos) induz
`φL` em elos e `φP` em plaquetas, com `plaqTerm (U ∘ φL) p = plaqTerm U (φP p)`.
Sob deslocamentos bijetivos e `shift y μ ≠ y` em `Y`, `φP` é uma bijeção entre as plaquetas
que contêm `ℓ` e as que contêm `φL ℓ`.

Parte concreta: `cov : RTorus (2L) S → RTorus L S`, `(t, y) ↦ (t mod L, y)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory Function
open YangMillsMassGap.G5A YangMillsMassGap.G5B

namespace Dob.Geom

open Dob.Wilson

variable {d : ℕ} {G : UGroup d}

/-! ## Congruência e localidade de `plaqTerm` -/

section Generic

variable {X : Type*} [Lattice4D X] [DecidableEq X]

theorem plaqTerm_congr (p : Plaquette X) {U U' : GaugeConfig G X}
    (h : ∀ ℓ ∈ plaqSupp p, U ℓ = U' ℓ) : plaqTerm U p = plaqTerm U' p := by
  have h1 := h ⟨p.site, p.dir1⟩ (by simp [plaqSupp])
  have h2 := h ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ (by simp [plaqSupp])
  have h3 := h ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ (by simp [plaqSupp])
  have h4 := h ⟨p.site, p.dir2⟩ (by simp [plaqSupp])
  unfold plaqTerm plaquetteHolonomy
  simp only [h1, h2, h3, h4]

theorem mem_plaqSupp {p : Plaquette X} {ℓ : Link X} :
    ℓ ∈ plaqSupp p ↔ ℓ = ⟨p.site, p.dir1⟩ ∨ ℓ = ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ ∨
      ℓ = ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ ∨ ℓ = ⟨p.site, p.dir2⟩ := by
  simp [plaqSupp]

theorem card_plaqSupp_le (p : Plaquette X) : (plaqSupp p).card ≤ 4 := by
  unfold plaqSupp
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  simp

end Generic

/-! ## Morfismos de redes -/

section Hom

variable {X Y : Type*} [Lattice4D X] [Lattice4D Y] [DecidableEq X] [DecidableEq Y]
variable (φ : X → Y)

def homL (ℓ : Link X) : Link Y := ⟨φ ℓ.site, ℓ.dir⟩

def homP (p : Plaquette X) : Plaquette Y := ⟨φ p.site, p.dir1, p.dir2, p.h_lt⟩

variable {φ}
variable (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) μ)
include hφ

theorem plaqTerm_pullback (U : GaugeConfig G Y) (p : Plaquette X) :
    plaqTerm (fun ℓ => U (homL φ ℓ)) p = plaqTerm U (homP φ p) := by
  unfold plaqTerm plaquetteHolonomy
  simp only [homL, homP, hφ]

theorem homL_mem_supp {p : Plaquette X} {ℓ : Link X} (h : ℓ ∈ plaqSupp p) :
    homL φ ℓ ∈ plaqSupp (homP φ p) := by
  rw [mem_plaqSupp] at h ⊢
  rcases h with h | h | h | h <;> subst h <;> simp [homL, homP, hφ]

/-- Os elos de uma plaqueta têm imagens distintas, se `shift y μ ≠ y` em `Y`. -/
theorem homL_inj_supp (hne : ∀ (y : Y) μ, Lattice4D.shift y μ ≠ y) {p : Plaquette X}
    {ℓ ℓ' : Link X} (h : ℓ ∈ plaqSupp p) (h' : ℓ' ∈ plaqSupp p) (he : homL φ ℓ = homL φ ℓ') :
    ℓ = ℓ' := by
  have hd : p.dir1 ≠ p.dir2 := p.h_lt.ne
  rw [mem_plaqSupp] at h h'
  rcases h with h | h | h | h <;> rcases h' with h' | h' | h' | h' <;> subst h h' <;>
    simp only [homL, Link.mk.injEq, hφ] at he <;>
    first
    | rfl
    | exact absurd he.2 hd
    | exact absurd he.2 hd.symm
    | exact absurd he.1 (hne _ _)
    | exact absurd he.1.symm (hne _ _)

end Hom

/-! ## Bijeção local das plaquetas -/

section Local

variable {X Y : Type*} [Lattice4D X] [Lattice4D Y] [DecidableEq X] [DecidableEq Y]
  [Fintype X] [Fintype Y]
variable {φ : X → Y} (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) μ)
  (hXinj : ∀ μ, Injective fun x : X => Lattice4D.shift x μ)
  (hXsurj : ∀ μ, Surjective fun x : X => Lattice4D.shift x μ)
  (hYinj : ∀ μ, Injective fun y : Y => Lattice4D.shift y μ)
  (hYne : ∀ (y : Y) μ, Lattice4D.shift y μ ≠ y)
include hφ hXinj hXsurj hYinj hYne

/-- **Soma local.** `Σ_{p ∋ ℓ} F(φP p) = Σ_{q ∋ φL ℓ} F q`. -/
theorem sum_local {M : Type*} [AddCommMonoid M] (ℓ : Link X) (F : Plaquette Y → M) :
    ∑ p ∈ Finset.univ.filter (fun p : Plaquette X => ℓ ∈ plaqSupp p), F (homP φ p)
      = ∑ q ∈ Finset.univ.filter (fun q : Plaquette Y => homL φ ℓ ∈ plaqSupp q), F q := by
  apply Finset.sum_bij (fun p _ => homP φ p)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact homL_mem_supp hφ hp
  · intro p hp p' hp' he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
    simp only [homP, Plaquette.mk.injEq] at he
    obtain ⟨hs, h1, h2⟩ := he
    have hd : p.dir1 ≠ p.dir2 := p.h_lt.ne
    rw [mem_plaqSupp] at hp hp'
    -- reduz à igualdade dos sítios
    suffices hsite : p.site = p'.site by
      cases p; cases p'; simp_all
    rcases hp with h | h | h | h <;> rcases hp' with h' | h' | h' | h' <;>
      rw [h] at h' <;> simp only [Link.mk.injEq] at h' <;> (try simp only [← h1, ← h2] at h')
    all_goals first
      | exact h'
      | exact h'.1
      | exact hXinj _ h'
      | exact absurd h' hd
      | exact absurd h' hd.symm
      | exact absurd h'.2 hd
      | exact absurd h'.2 hd.symm
      | exact hXinj _ h'.1
      | (exfalso; apply hYne (φ p'.site) _; rw [← hφ, ← h'.1, hs])
      | (exfalso; apply hYne (φ p.site) _; rw [← hφ, h'.1, hs])
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [mem_plaqSupp] at hq
    simp only [homL, Link.mk.injEq] at hq
    rcases hq with ⟨hs, hd⟩ | ⟨hs, hd⟩ | ⟨hs, hd⟩ | ⟨hs, hd⟩
    · refine ⟨⟨ℓ.site, q.dir1, q.dir2, q.h_lt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_plaqSupp]
        left; cases ℓ; simp_all
      · simp [homP, hs]
    · obtain ⟨x, hx⟩ := hXsurj q.dir1 ℓ.site
      refine ⟨⟨x, q.dir1, q.dir2, q.h_lt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_plaqSupp]
        right; left; cases ℓ; simp_all
      · have hx' : Lattice4D.shift x q.dir1 = ℓ.site := hx
        have hxq : φ x = q.site := hYinj q.dir1 (by
          show Lattice4D.shift (φ x) q.dir1 = Lattice4D.shift q.site q.dir1
          rw [← hφ, hx', hs])
        cases q; simp only [homP] at hxq ⊢; rw [hxq]
    · obtain ⟨x, hx⟩ := hXsurj q.dir2 ℓ.site
      refine ⟨⟨x, q.dir1, q.dir2, q.h_lt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_plaqSupp]
        right; right; left; cases ℓ; simp_all
      · have hx' : Lattice4D.shift x q.dir2 = ℓ.site := hx
        have hxq : φ x = q.site := hYinj q.dir2 (by
          show Lattice4D.shift (φ x) q.dir2 = Lattice4D.shift q.site q.dir2
          rw [← hφ, hx', hs])
        cases q; simp only [homP] at hxq ⊢; rw [hxq]
    · refine ⟨⟨ℓ.site, q.dir1, q.dir2, q.h_lt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_plaqSupp]
        right; right; right; cases ℓ; simp_all
      · simp [homP, hs]
  · intro p _; rfl

end Local

/-! ## Localização do núcleo condicional -/

section CondLocal

variable {I : Type*} [Fintype I] [DecidableEq I] {S : Type*}
  [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- Se `V = A + W` com `A` independente da coordenada `i`, `condK V i = condK W i`. -/
theorem condK_split (σ : Measure S) {V A W : (I → S) → ℝ} (i : I)
    (hsplit : ∀ x, V x = A x + W x) (hA : ∀ x s, A (update x i s) = A x) (x : I → S) :
    condK σ V i x = condK σ W i x := by
  funext s
  simp only [condK, condZ, hsplit, hA, neg_add, Real.exp_add]
  rw [integral_const_mul]
  have : 0 < Real.exp (-A x) := Real.exp_pos _
  rw [mul_div_mul_left _ _ this.ne']

omit [Fintype I] [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [SecondCountableTopology S] [BorelSpace S] in
/-- `condK W i x` só depende de `r ↦ W(x[i:=r])`. -/
theorem condK_congr (σ : Measure S) {I' : Type*} [DecidableEq I'] {W : (I → S) → ℝ}
    {W' : (I' → S) → ℝ} (i : I) (i' : I') (x : I → S) (x' : I' → S)
    (h : ∀ r, W (update x i r) = W' (update x' i' r)) :
    condK σ W i x = condK σ W' i' x' := by
  funext s
  simp only [condK, condZ, h]

end CondLocal

/-! ## Núcleo de Wilson: forma local -/

section WilsonLocal

variable {X : Type*} [Lattice4D X] [Fintype X] [DecidableEq X]

/-- Potencial local no elo `ℓ`. -/
noncomputable def locV (β : ℝ) (ℓ : Link X) (U : GaugeConfig G X) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette X => ℓ ∈ plaqSupp p), plaqTerm U p

theorem wilsonK_eq_local (β : ℝ) (ℓ : Link X) (U : GaugeConfig G X) :
    wilsonK (G := G) β ℓ U = condK (haarG G) (locV β ℓ) ℓ U := by
  unfold wilsonK
  apply condK_split (haarG G) ℓ
    (A := fun U => β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette X => ℓ ∉ plaqSupp p),
      plaqTerm U p)
  · intro U
    simp only [wilsonAction, locV, ← mul_add]
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  · intro U s
    beta_reduce
    refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact plaqTerm_update_of_not_mem p U ℓ s hp

end WilsonLocal

/-! ## O toro retangular e o recobrimento temporal -/

section RT

open YangMillsMassGap.R5

variable {n : ℕ} [NeZero n] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

theorem rt_shift_zero (x : RTorus n S) : Lattice4D.shift x 0 = (x.1 + 1, x.2) := rfl

theorem rt_shift_succ (x : RTorus n S) (k : Fin 3) :
    Lattice4D.shift x k.succ = (x.1, sshift x.2 k) := rfl

theorem rt_shift_fst (x : RTorus n S) (μ : Fin 4) :
    (Lattice4D.shift x μ).1 = x.1 + if μ = 0 then 1 else 0 := by
  induction μ using Fin.cases with
  | zero => simp [rt_shift_zero]
  | succ k => simp [rt_shift_succ, Fin.succ_ne_zero]

theorem rt_shift_inj (μ : Fin 4) : Injective fun x : RTorus n S => Lattice4D.shift x μ := by
  intro x x' h
  induction μ using Fin.cases with
  | zero =>
    simp only [rt_shift_zero, Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  | succ k =>
    simp only [rt_shift_succ, Prod.mk.injEq] at h
    refine Prod.ext h.1 (funext fun j => ?_)
    have := congrFun h.2 j
    simpa [sshift] using this

theorem rt_shift_surj (μ : Fin 4) : Surjective fun x : RTorus n S => Lattice4D.shift x μ := by
  intro y
  induction μ using Fin.cases with
  | zero => exact ⟨(y.1 - 1, y.2), by simp [rt_shift_zero]⟩
  | succ k =>
    refine ⟨(y.1, fun j => y.2 j - if j = k then 1 else 0), ?_⟩
    simp only [rt_shift_succ]
    refine Prod.ext rfl (funext fun j => ?_)
    simp [sshift]

theorem rt_shift_ne (hn : 1 < n) (hS : ∀ k, 1 < S k) (x : RTorus n S) (μ : Fin 4) :
    Lattice4D.shift x μ ≠ x := by
  induction μ using Fin.cases with
  | zero =>
    haveI : Fact (1 < n) := ⟨hn⟩
    intro h
    rw [rt_shift_zero] at h
    have := congrArg Prod.fst h
    simp at this
  | succ k =>
    haveI : Fact (1 < S k) := ⟨hS k⟩
    intro h
    rw [rt_shift_succ] at h
    have := congrFun (congrArg Prod.snd h) k
    simp [sshift] at this

/-- Os tempos dos elos de uma plaqueta: `t_p` ou `t_p + 1`. -/
theorem time_of_mem_supp {p : Plaquette (RTorus n S)} {ℓ : Link (RTorus n S)}
    (h : ℓ ∈ plaqSupp p) : ℓ.site.1 = p.site.1 ∨ ℓ.site.1 = p.site.1 + 1 := by
  rw [mem_plaqSupp] at h
  rcases h with h | h | h | h <;> subst h <;> simp only [rt_shift_fst] <;>
    (try split_ifs) <;> simp

/-- Elos de uma mesma plaqueta diferem no tempo por `−1`, `0` ou `1`. -/
theorem time_diff_of_mem_supp {p : Plaquette (RTorus n S)} {ℓ ℓ' : Link (RTorus n S)}
    (h : ℓ ∈ plaqSupp p) (h' : ℓ' ∈ plaqSupp p) :
    ℓ'.site.1 = ℓ.site.1 ∨ ℓ'.site.1 = ℓ.site.1 + 1 ∨ ℓ'.site.1 = ℓ.site.1 - 1 := by
  rcases time_of_mem_supp h with h1 | h1 <;> rcases time_of_mem_supp h' with h2 | h2 <;>
    rw [h1, h2] <;> simp

/-! ### O mapa de recobrimento -/

variable {L : ℕ} [NeZero L]

instance neZero_two_mul : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩

theorem dvdL : L ∣ 2 * L := Dvd.intro_left 2 rfl

/-- `cov (t, y) = (t mod L, y)`. -/
def cov (x : RTorus (2 * L) S) : RTorus L S := (ZMod.castHom dvdL (ZMod L) x.1, x.2)

theorem cov_shift (x : RTorus (2 * L) S) (μ : Fin 4) :
    cov (Lattice4D.shift x μ) = Lattice4D.shift (cov x) μ := by
  induction μ using Fin.cases with
  | zero => simp [cov, rt_shift_zero, map_add, map_one]
  | succ k => rfl

/-- Soma sobre `ZMod (2L)` de uma função de `t mod L`. -/
theorem sum_zmod_double {M : Type*} [AddCommMonoid M] (h : ZMod L → M) :
    ∑ t : ZMod (2 * L), h (ZMod.castHom dvdL (ZMod L) t) = 2 • ∑ u : ZMod L, h u := by
  have hr : ∀ (m : ℕ) [NeZero m] (f : ZMod m → M),
      ∑ t : ZMod m, f t = ∑ i ∈ Finset.range m, f (i : ZMod m) := by
    intro m _ f
    symm
    apply Finset.sum_nbij' (fun i : ℕ => (i : ZMod m)) (fun t : ZMod m => t.val)
    · intro i _; exact Finset.mem_univ _
    · intro t _; simp [ZMod.val_lt]
    · intro i hi; simp only [Finset.mem_range] at hi; simp [ZMod.val_cast_of_lt hi]
    · intro t _; simp
    · intro i _; rfl
  rw [hr, hr, show Finset.range (2 * L) = Finset.range (L + L) by rw [two_mul],
    Finset.sum_range_add, two_nsmul]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; simp
  · apply Finset.sum_congr rfl; intro i _; simp

/-- **Fibras do recobrimento:** cada plaqueta de `L × S` tem duas pré-imagens. -/
theorem sum_cov_plaq {M : Type*} [AddCommMonoid M] (F : Plaquette (RTorus L S) → M) :
    ∑ p : Plaquette (RTorus (2 * L) S), F (homP cov p) = 2 • ∑ q : Plaquette (RTorus L S), F q := by
  let g : RTorus L S → M := fun b => ∑ dd : {d : Fin 4 × Fin 4 // d.1 < d.2},
    F ((plaqEquiv (RTorus L S)).symm (b, dd))
  have e1 : ∑ p : Plaquette (RTorus (2 * L) S), F (homP cov p) = ∑ a : RTorus (2 * L) S, g (cov a) := by
    rw [← (plaqEquiv (RTorus (2 * L) S)).symm.sum_comp, Fintype.sum_prod_type]; rfl
  have e2 : ∑ q : Plaquette (RTorus L S), F q = ∑ b : RTorus L S, g b := by
    rw [← (plaqEquiv (RTorus L S)).symm.sum_comp, Fintype.sum_prod_type]
  rw [e1, e2]
  calc ∑ a : RTorus (2 * L) S, g (cov a)
      = ∑ y : SSite S, ∑ t : ZMod (2 * L), g (ZMod.castHom dvdL (ZMod L) t, y) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
    _ = ∑ y : SSite S, 2 • ∑ u : ZMod L, g (u, y) := by
        apply Finset.sum_congr rfl; intro y _
        exact sum_zmod_double (fun u => g (u, y))
    _ = 2 • ∑ b : RTorus L S, g b := by
        rw [← Finset.smul_sum, Fintype.sum_prod_type, Finset.sum_comm]

/-! ### Contagem de vizinhos -/

variable {T : ℕ} [NeZero T]

theorem site_of_ne {p : Plaquette (RTorus T S)} {ℓ : Link (RTorus T S)} (h : ℓ ∈ plaqSupp p)
    (hs : p.site ≠ ℓ.site) :
    (ℓ.dir = p.dir2 ∧ ℓ.site = Lattice4D.shift p.site p.dir1) ∨
      (ℓ.dir = p.dir1 ∧ ℓ.site = Lattice4D.shift p.site p.dir2) := by
  rw [mem_plaqSupp] at h
  rcases h with h | h | h | h <;> subst h
  · exact absurd rfl hs
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩
  · exact absurd rfl hs

/-- No máximo 6 plaquetas contêm um elo. -/
theorem card_plaq_mem_le (ℓ : Link (RTorus T S)) :
    (Finset.univ.filter fun p : Plaquette (RTorus T S) => ℓ ∈ plaqSupp p).card ≤ 6 := by
  let D : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun d => d.1 < d.2 ∧ (d.1 = ℓ.dir ∨ d.2 = ℓ.dir)
  have hD : D.card = 3 := by
    have : ∀ μ : Fin 4, (Finset.univ.filter fun d : Fin 4 × Fin 4 =>
        d.1 < d.2 ∧ (d.1 = μ ∨ d.2 = μ)).card = 3 := by decide
    exact this ℓ.dir
  let key : Plaquette (RTorus T S) → (Fin 4 × Fin 4) × Bool :=
    fun p => ((p.dir1, p.dir2), decide (p.site = ℓ.site))
  calc _ ≤ (D ×ˢ (Finset.univ : Finset Bool)).card := by
        apply Finset.card_le_card_of_injOn key
        · intro p hp
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp
          simp only [Finset.coe_product, Finset.coe_filter, Finset.coe_univ, Set.mem_prod,
            Set.mem_setOf_eq, Set.mem_univ, and_true, key, D, Finset.mem_univ, true_and]
          refine ⟨p.h_lt, ?_⟩
          rw [mem_plaqSupp] at hp
          rcases hp with h | h | h | h <;> subst h <;> simp
        · intro p hp p' hp' he
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hp'
          simp only [key, Prod.mk.injEq, decide_eq_decide] at he
          obtain ⟨⟨h1, h2⟩, hf⟩ := he
          suffices hs : p.site = p'.site by cases p; cases p'; simp_all
          by_cases hps : p.site = ℓ.site
          · exact hps.trans (hf.mp hps).symm
          · have hps' : ¬ p'.site = ℓ.site := fun h => hps (hf.mpr h)
            have hd : p.dir1 ≠ p.dir2 := p.h_lt.ne
            rcases site_of_ne hp hps with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
              rcases site_of_ne hp' hps' with ⟨b1, b2⟩ | ⟨b1, b2⟩
            · rw [← h1] at b2; exact rt_shift_inj _ (a2.symm.trans b2)
            · exact absurd (a1.symm.trans (b1.trans h1.symm)).symm hd
            · exact absurd (a1.symm.trans (b1.trans h2.symm)) hd
            · rw [← h2] at b2; exact rt_shift_inj _ (a2.symm.trans b2)
    _ = 6 := by rw [Finset.card_product, hD]; rfl

/-! ### Influência total `≤ 18β` -/

theorem sum_mult_le (ℓ : Link (RTorus T S)) :
    ∑ j ∈ Finset.univ.erase ℓ, mult ℓ j ≤ 18 := by
  unfold mult
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ p : Plaquette (RTorus T S), ∑ j ∈ Finset.univ.erase ℓ,
        (if ℓ ∈ plaqSupp p ∧ j ∈ plaqSupp p then 1 else 0)
      ≤ ∑ p : Plaquette (RTorus T S), (if ℓ ∈ plaqSupp p then 3 else 0) := by
        apply Finset.sum_le_sum; intro p _
        by_cases hp : ℓ ∈ plaqSupp p
        · simp only [hp, true_and, if_true]
          rw [← Finset.card_filter]
          calc ((Finset.univ.erase ℓ).filter fun j => j ∈ plaqSupp p).card
              ≤ ((plaqSupp p).erase ℓ).card := by
                apply Finset.card_le_card
                intro j hj
                simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
                exact Finset.mem_erase.mpr hj
            _ ≤ 3 := by
                rw [Finset.card_erase_of_mem hp]
                have := card_plaqSupp_le p
                omega
        · simp [hp]
    _ = 3 * (Finset.univ.filter fun p : Plaquette (RTorus T S) => ℓ ∈ plaqSupp p).card := by
        rw [Finset.card_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp
    _ ≤ 3 * 6 := Nat.mul_le_mul_left 3 (card_plaq_mem_le ℓ)
    _ = 18 := by norm_num

theorem sum_coef_le {β : ℝ} (hβ : 0 ≤ β) (ℓ : Link (RTorus T S)) :
    ∑ j, coef β ℓ j ≤ 18 * β := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)]
  simp only [coef, if_true, zero_add]
  rw [Finset.sum_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj)), ← Finset.mul_sum]
  have h := sum_mult_le ℓ
  have : (∑ j ∈ Finset.univ.erase ℓ, (mult ℓ j : ℝ)) ≤ 18 := by exact_mod_cast h
  nlinarith

/-- `coef β i j ≠ 0` só entre elos com tempos vizinhos. -/
theorem time_of_coef_ne {β : ℝ} {i j : Link (RTorus T S)} (h : coef β i j ≠ 0) :
    j.site.1 = i.site.1 ∨ j.site.1 = i.site.1 + 1 ∨ j.site.1 = i.site.1 - 1 := by
  unfold coef at h
  split_ifs at h with hji
  · exact absurd rfl h
  · have hm : mult i j ≠ 0 := by
      intro h0; apply h; simp [h0]
    obtain ⟨p, hp⟩ := Finset.card_ne_zero.mp hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact time_diff_of_mem_supp hp.1 hp.2

/-! ### Núcleos dos dois toros -/

variable {L : ℕ} [NeZero L]

/-- **Recobrimento dos núcleos.** Se `V` coincide com `U ∘ cov` nos elos das plaquetas de `ℓ`,
o núcleo de Wilson em `ℓ` (toro `2L`) é o núcleo em `cov ℓ` (toro `L`). -/
theorem wilsonK_cover (hL : 1 < L) (hS : ∀ k, 1 < S k) (β : ℝ)
    (ℓ : Link (RTorus (2 * L) S)) (V : GaugeConfig G (RTorus (2 * L) S))
    (U : GaugeConfig G (RTorus L S))
    (hVU : ∀ p : Plaquette (RTorus (2 * L) S), ℓ ∈ plaqSupp p →
      ∀ ℓ' ∈ plaqSupp p, V ℓ' = U (homL cov ℓ')) :
    wilsonK (G := G) β ℓ V = wilsonK β (homL cov ℓ) U := by
  rw [wilsonK_eq_local, wilsonK_eq_local]
  apply condK_congr
  intro r
  unfold locV
  congr 1
  have hne : ∀ (y : RTorus L S) μ, Lattice4D.shift y μ ≠ y := rt_shift_ne hL hS
  calc ∑ p ∈ Finset.univ.filter (fun p : Plaquette (RTorus (2 * L) S) => ℓ ∈ plaqSupp p),
        plaqTerm (update V ℓ r) p
      = ∑ p ∈ Finset.univ.filter (fun p : Plaquette (RTorus (2 * L) S) => ℓ ∈ plaqSupp p),
        plaqTerm (fun ℓ' => update U (homL cov ℓ) r (homL cov ℓ')) p := by
        apply Finset.sum_congr rfl; intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        apply plaqTerm_congr; intro ℓ' hℓ'
        by_cases he : ℓ' = ℓ
        · subst he; simp
        · have hc : homL cov ℓ' ≠ homL cov ℓ := fun h =>
            he (homL_inj_supp cov_shift hne hℓ' hp h)
          rw [update_of_ne he, update_of_ne hc]
          exact hVU p hp ℓ' hℓ'
    _ = ∑ p ∈ Finset.univ.filter (fun p : Plaquette (RTorus (2 * L) S) => ℓ ∈ plaqSupp p),
        plaqTerm (update U (homL cov ℓ) r) (homP cov p) := by
        apply Finset.sum_congr rfl; intro p _
        exact plaqTerm_pullback cov_shift _ p
    _ = _ := sum_local cov_shift rt_shift_inj rt_shift_surj rt_shift_inj hne ℓ
        (fun q => plaqTerm (update U (homL cov ℓ) r) q)

end RT

end Dob.Geom

