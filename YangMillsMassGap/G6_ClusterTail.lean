import YangMillsMassGap.G6_Peierls
import YangMillsMassGap.G5C5_Influence
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Tree.Basic

/-!
# P2: exponential tail of clusters of bad plaquettes

Setting and constants as in `G6_Peierls`: the torus `(ℤ/L)^4`, `L = 2N`, `N` even, `N ≥ 2`;
`θ = ε²/4`; `q = e^{−βε²/8}/ν₁(B_ρ)^{64}`; `r = q^{1/5}` (`rP`), so that `Φ(S) ≤ r^{|S|}` for every
set `S` of plaquettes (G6.4).

**Plaquette graph.** Two distinct plaquettes are adjacent if they share a link (`nbrs`,
`mem_nbrs`). Every link lies in at most `6` plaquettes (`card_plaqsAt_le`), so every plaquette has
**at most `4 · 5 = 20` neighbours** (`card_nbrs_le`). The neighbours are enumerated by `Fin 20`
(`nb`, `nb_surj`).

**Animals.** A binary tree `t` with labels in `Fin 20` (left child = first child, right child =
next sibling) describes, from a root `p`, the set `animal p t` obtained by walking to the labelled
neighbours (`tset`). Every animal is connected (`animal_conn`).

1. **Counting** (`card_ltrees_le'`): there are at most `20^m · Catalan(m) ≤ 80^m` such trees with
   `m` nodes, so at most `80^{k−1}` animals of size `k` rooted at `p` (`(4Δ)^{k−1}`, `Δ = 20`).
2. **Extraction** (`extract`): a set `S ∋ p`, connected from `p` inside `S`, with `|S| ≥ k`
   contains an animal of size exactly `k` rooted at `p` (grown one boundary plaquette at a time,
   `exists_boundary`, `animal_grow`).
3. **Tail** (`cluster_tail`): for the connected cluster `C(p)` of bad plaquettes containing `p`,
   `μ_β(|C(p)| ≥ k) ≤ 80^{k−1} r^k`. Only the animals of size exactly `k` are needed, so no
   geometric series appears; the form `≤ (80r)^k/(1 − 80r)` follows when `80r < 1`
   (`cluster_tail_geom`).
4. **Explicit coupling** (`eighty_rP_lt_one`, `cluster_tail_of_beta`): `80 r < 1` as soon as
   `β ε² > 512 log(1/ν₁(B_ρ)) + 40 log 80`.

All constants are independent of `L`. Scope: rarity of large connected regions of bad
plaquettes; this says nothing about the good region (no mixing, no decay of correlations).
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

open Finset

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.G5C5

/-! ## 1. Labelled trees and their number -/

/-- The binary trees with `n` nodes and labels in `Fin 20`. -/
def ltrees : ℕ → Finset (BinaryTree (Fin 20))
  | 0 => {BinaryTree.nil}
  | n + 1 =>
    (antidiagonal n).attach.biUnion fun ijh =>
      ((Finset.univ : Finset (Fin 20)) ×ˢ (ltrees ijh.1.1 ×ˢ ltrees ijh.1.2)).image
        fun x => BinaryTree.node x.1 x.2.1 x.2.2
  decreasing_by
    · have := Finset.HasAntidiagonal.mem_antidiagonal.1 ijh.2
      simp_wf
      omega
    · have := Finset.HasAntidiagonal.mem_antidiagonal.1 ijh.2
      simp_wf
      omega

theorem ltrees_zero : ltrees 0 = {BinaryTree.nil} := by rw [ltrees]

theorem ltrees_succ (n : ℕ) :
    ltrees (n + 1) = (antidiagonal n).biUnion fun ij =>
      ((Finset.univ : Finset (Fin 20)) ×ˢ (ltrees ij.1 ×ˢ ltrees ij.2)).image
        fun x => BinaryTree.node x.1 x.2.1 x.2.2 := by
  rw [ltrees]
  ext
  simp

theorem mem_ltrees : ∀ t : BinaryTree (Fin 20), t ∈ ltrees t.numNodes
  | .nil => by
    rw [show (BinaryTree.nil : BinaryTree (Fin 20)).numNodes = 0 from rfl, ltrees_zero]
    exact Finset.mem_singleton_self _
  | .node a l r => by
    rw [show (BinaryTree.node a l r).numNodes = l.numNodes + r.numNodes + 1 from rfl, ltrees_succ]
    exact Finset.mem_biUnion.2 ⟨(l.numNodes, r.numNodes), Finset.HasAntidiagonal.mem_antidiagonal.2 rfl,
      Finset.mem_image.2 ⟨(a, (l, r)), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_product.2 ⟨mem_ltrees l, mem_ltrees r⟩⟩, rfl⟩⟩

/-- **Counting labelled trees**: `#ltrees n ≤ 20^n · Catalan(n)`. -/
theorem card_ltrees_le (n : ℕ) : (ltrees n).card ≤ 20 ^ n * catalan n := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  cases n with
  | zero =>
    rw [ltrees_zero, Finset.card_singleton, catalan_zero]
    norm_num
  | succ n =>
    rw [ltrees_succ, catalan_succ', Finset.mul_sum]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ij hij => ?_)
    have hij' := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have h1 := ih ij.1 (by omega)
    have h2 := ih ij.2 (by omega)
    calc 20 * ((ltrees ij.1).card * (ltrees ij.2).card)
        ≤ 20 * ((20 ^ ij.1 * catalan ij.1) * (20 ^ ij.2 * catalan ij.2)) := by gcongr
      _ = 20 ^ (n + 1) * (catalan ij.1 * catalan ij.2) := by
        rw [← hij']
        ring

theorem catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n :=
  calc catalan n ≤ (n + 1) * catalan n := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    _ = n.centralBinom := succ_mul_catalan_eq_centralBinom n
    _ ≤ 4 ^ n := Nat.centralBinom_le_four_pow n

/-- **At most `80^m` labelled trees with `m` nodes** (`(4Δ)^m`, `Δ = 20`). -/
theorem card_ltrees_le' (n : ℕ) : (ltrees n).card ≤ 80 ^ n :=
  (card_ltrees_le n).trans (by
    calc 20 ^ n * catalan n ≤ 20 ^ n * 4 ^ n := Nat.mul_le_mul_left _ (catalan_le_four_pow n)
      _ = 80 ^ n := by rw [← mul_pow] <;> norm_num)

variable {L : ℕ} [NeZero L] {N : ℕ} [NeZero N]

/-! ## 2. The plaquette graph -/

/-- Neighbours of `p`: the other plaquettes sharing a link with `p`. -/
def nbrs (p : Plaquette (Torus4D L)) : Finset (Plaquette (Torus4D L)) :=
  (plaqLinkSet p).biUnion fun ℓ => (plaqsAt ℓ).erase p

theorem mem_nbrs {p q : Plaquette (Torus4D L)} :
    q ∈ nbrs p ↔ q ≠ p ∧ ∃ ℓ ∈ plaqLinkSet p, ℓ ∈ plaqLinkSet q := by
  unfold nbrs
  simp only [Finset.mem_biUnion, Finset.mem_erase, plaqsAt, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨ℓ, hℓ, hne, hq⟩
    exact ⟨hne, ℓ, hℓ, hq⟩
  · rintro ⟨hne, ℓ, hℓ, hq⟩
    exact ⟨ℓ, hℓ, hne, hq⟩

/-- **Maximal degree of the plaquette graph**: every plaquette shares a link with at most `20`
other plaquettes (`4` links, each in at most `6` plaquettes). -/
theorem card_nbrs_le (p : Plaquette (Torus4D L)) : (nbrs p).card ≤ 20 := by
  unfold nbrs
  calc ((plaqLinkSet p).biUnion fun ℓ => (plaqsAt ℓ).erase p).card
      ≤ ∑ ℓ ∈ plaqLinkSet p, ((plaqsAt ℓ).erase p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ℓ ∈ plaqLinkSet p, 5 := Finset.sum_le_sum fun ℓ hℓ => by
        have hp : p ∈ plaqsAt ℓ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hℓ⟩
        rw [Finset.card_erase_of_mem hp]
        have := card_plaqsAt_le ℓ
        omega
    _ = 5 * (plaqLinkSet p).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 5 * 4 := Nat.mul_le_mul_left _ (card_plaqLinkSet_le p)

/-- Enumeration of the neighbours by `Fin 20` (padded with `p` itself). -/
def nb (p : Plaquette (Torus4D L)) (i : Fin 20) : Plaquette (Torus4D L) :=
  if h : i.val < (nbrs p).card then ((nbrs p).equivFin.symm ⟨i.val, h⟩).1 else p

theorem nb_spec (p : Plaquette (Torus4D L)) (i : Fin 20) : nb p i = p ∨ nb p i ∈ nbrs p := by
  unfold nb
  split_ifs with h
  · exact Or.inr ((nbrs p).equivFin.symm ⟨i.val, h⟩).2
  · exact Or.inl rfl

theorem nb_surj {p q : Plaquette (Torus4D L)} (hq : q ∈ nbrs p) : ∃ i : Fin 20, nb p i = q := by
  have hlt : ((nbrs p).equivFin ⟨q, hq⟩).val < (nbrs p).card := Fin.isLt _
  refine ⟨⟨((nbrs p).equivFin ⟨q, hq⟩).val, lt_of_lt_of_le hlt (card_nbrs_le p)⟩, ?_⟩
  simp [nb, hlt]

attribute [irreducible] nbrs nb

/-! ## 3. Animals described by trees -/

/-- The plaquettes reached from the parent `x` along a forest (left = first child, right = next
sibling, labels = neighbour indices). -/
def tset : Plaquette (Torus4D L) → BinaryTree (Fin 20) → Finset (Plaquette (Torus4D L))
  | _, .nil => ∅
  | x, .node i l r => insert (nb x i) (tset (nb x i) l ∪ tset x r)

/-- The animal rooted at `p` described by the tree `t`. -/
def animal (p : Plaquette (Torus4D L)) (t : BinaryTree (Fin 20)) :
    Finset (Plaquette (Torus4D L)) :=
  insert p (tset p t)

/-- Adding one plaquette adjacent to a plaquette of a forest. -/
theorem tset_grow (a : Plaquette (Torus4D L)) (i : Fin 20) :
    ∀ (t : BinaryTree (Fin 20)) (x : Plaquette (Torus4D L)), a ∈ tset x t →
      ∃ t' : BinaryTree (Fin 20), t'.numNodes = t.numNodes + 1 ∧
        tset x t' = insert (nb a i) (tset x t) := by
  intro t
  induction t with
  | nil =>
    intro x ha
    simp [tset] at ha
  | node j l r ihl ihr =>
    intro x ha
    simp only [tset, Finset.mem_insert, Finset.mem_union] at ha
    rcases ha with ha | ha | ha
    · refine ⟨BinaryTree.node j (BinaryTree.node i BinaryTree.nil l) r, ?_, ?_⟩
      · simp only [BinaryTree.numNodes]; omega
      · subst ha
        ext q
        simp only [tset, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, false_or]
        tauto
    · obtain ⟨l', hl1, hl2⟩ := ihl (nb x j) ha
      refine ⟨BinaryTree.node j l' r, ?_, ?_⟩
      · simp only [BinaryTree.numNodes, hl1]; omega
      · ext q
        simp only [tset, hl2, Finset.mem_insert, Finset.mem_union]
        tauto
    · obtain ⟨r', hr1, hr2⟩ := ihr x ha
      refine ⟨BinaryTree.node j l r', ?_, ?_⟩
      · simp only [BinaryTree.numNodes, hr1]; omega
      · ext q
        simp only [tset, hr2, Finset.mem_insert, Finset.mem_union]
        tauto

/-- **Growing an animal by one neighbouring plaquette** (one more tree node). -/
theorem animal_grow (p a : Plaquette (Torus4D L)) (i : Fin 20) (t : BinaryTree (Fin 20))
    (ha : a ∈ animal p t) :
    ∃ t' : BinaryTree (Fin 20), t'.numNodes = t.numNodes + 1 ∧
      animal p t' = insert (nb a i) (animal p t) := by
  unfold animal at ha ⊢
  rcases Finset.mem_insert.1 ha with rfl | ha
  · refine ⟨BinaryTree.node i BinaryTree.nil t, ?_, ?_⟩
    · simp only [BinaryTree.numNodes]; omega
    · ext q
      simp only [tset, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, false_or]
      tauto
  · obtain ⟨t', h1, h2⟩ := tset_grow a i t p ha
    exact ⟨t', h1, by rw [h2, Finset.insert_comm]⟩

/-- Paths in the plaquette graph staying inside `S`. -/
def PathIn (S : Finset (Plaquette (Torus4D L))) (a b : Plaquette (Torus4D L)) : Prop :=
  b ∈ S ∧ b ∈ nbrs a

theorem tset_reach (S : Finset (Plaquette (Torus4D L))) :
    ∀ (t : BinaryTree (Fin 20)) (x : Plaquette (Torus4D L)), insert x (tset x t) ⊆ S →
      ∀ q ∈ tset x t, Relation.ReflTransGen (PathIn S) x q := by
  intro t
  induction t with
  | nil =>
    intro x _ q hq
    simp [tset] at hq
  | node j l r ihl ihr =>
    intro x hS q hq
    have hy : nb x j ∈ S := hS (by simp [tset])
    have hxy : Relation.ReflTransGen (PathIn S) x (nb x j) := by
      rcases nb_spec x j with h | h
      · exact (congrArg (Relation.ReflTransGen (PathIn S) x) h).mpr Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨hy, h⟩
    simp only [tset, Finset.mem_insert, Finset.mem_union] at hq
    rcases hq with rfl | hq | hq
    · exact hxy
    · refine hxy.trans (ihl (nb x j) (fun z hz => hS ?_) q hq)
      simp only [tset, Finset.mem_insert, Finset.mem_union] at hz ⊢
      tauto
    · refine ihr x (fun z hz => hS ?_) q hq
      simp only [tset, Finset.mem_insert, Finset.mem_union] at hz ⊢
      tauto

/-- **Animals are connected**: every plaquette of `animal p t` is reached from `p` inside it. -/
theorem animal_conn (p : Plaquette (Torus4D L)) (t : BinaryTree (Fin 20)) :
    ∀ q ∈ animal p t, Relation.ReflTransGen (PathIn (animal p t)) p q := by
  intro q hq
  rcases Finset.mem_insert.1 hq with rfl | hq
  · exact Relation.ReflTransGen.refl
  · exact tset_reach (animal p t) t p (Finset.Subset.refl _) q hq

/-! ## 4. Extraction of an animal of prescribed size -/

/-- A path from `T` to the outside of `T` crosses the boundary of `T`. -/
theorem exists_boundary {S T : Finset (Plaquette (Torus4D L))} {p q : Plaquette (Torus4D L)}
    (hpT : p ∈ T) (h : Relation.ReflTransGen (PathIn S) p q) (hq : q ∉ T) :
    ∃ a ∈ T, ∃ b ∈ S, b ∉ T ∧ b ∈ nbrs a := by
  induction h with
  | refl => exact absurd hpT hq
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ T
    · exact ⟨c, hc, d, hcd.1, hq, hcd.2⟩
    · exact ih hc

/-- **Extraction**: if `S ∋ p` is connected from `p` inside `S` and `|S| ≥ m + 1`, then `S`
contains an animal rooted at `p` with exactly `m + 1` plaquettes, described by a tree with `m`
nodes. -/
theorem extract {S : Finset (Plaquette (Torus4D L))} {p : Plaquette (Torus4D L)} (hp : p ∈ S)
    (hconn : ∀ q ∈ S, Relation.ReflTransGen (PathIn S) p q) :
    ∀ m : ℕ, m + 1 ≤ S.card → ∃ t : BinaryTree (Fin 20), t.numNodes = m ∧
      animal p t ⊆ S ∧ (animal p t).card = m + 1 := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨BinaryTree.nil, rfl, ?_, ?_⟩
    · intro q hq
      simp only [animal, tset, Finset.mem_insert, Finset.notMem_empty, or_false] at hq
      rw [hq]
      exact hp
    · simp [animal, tset]
  | succ m ih =>
    intro hm
    obtain ⟨t, ht, hsub, hcard⟩ := ih (by omega)
    have hns : ¬ S ⊆ animal p t := fun h => by
      have := Finset.card_le_card h
      omega
    obtain ⟨q, hqS, hqT⟩ := Finset.not_subset.1 hns
    obtain ⟨a, haT, b, hbS, hbT, hab⟩ :=
      exists_boundary (Finset.mem_insert_self p (tset p t)) (hconn q hqS) hqT
    obtain ⟨i, rfl⟩ := nb_surj hab
    obtain ⟨t', ht', heq⟩ := animal_grow p a i t haT
    refine ⟨t', by omega, ?_, ?_⟩
    · rw [heq]
      exact Finset.insert_subset hbS hsub
    · have hbT' : nb a i ∉ animal p t := hbT
      rw [heq, Finset.card_insert_of_notMem hbT', hcard]

/-! ## 5. Clusters of bad plaquettes -/

/-- One step between bad plaquettes sharing a link. -/
def badRel (θ : ℝ) (U : GaugeConfig (Torus4D L)) (a b : Plaquette (Torus4D L)) : Prop :=
  b ∈ nbrs a ∧ θ ≤ plaqTerm U b

open Classical in
/-- The cluster `C(p)`: the bad plaquettes connected to `p` through bad plaquettes sharing links
(empty if `p` is good). -/
def cluster (θ : ℝ) (U : GaugeConfig (Torus4D L)) (p : Plaquette (Torus4D L)) :
    Finset (Plaquette (Torus4D L)) :=
  if θ ≤ plaqTerm U p then Finset.univ.filter fun q => Relation.ReflTransGen (badRel θ U) p q
  else ∅

theorem mem_cluster {θ : ℝ} {U : GaugeConfig (Torus4D L)} {p q : Plaquette (Torus4D L)} :
    q ∈ cluster θ U p ↔ θ ≤ plaqTerm U p ∧ Relation.ReflTransGen (badRel θ U) p q := by
  unfold cluster
  split_ifs with h <;> simp [h]

theorem cluster_bad {θ : ℝ} {U : GaugeConfig (Torus4D L)} {p q : Plaquette (Torus4D L)}
    (hq : q ∈ cluster θ U p) : θ ≤ plaqTerm U q := by
  obtain ⟨hp, h⟩ := mem_cluster.1 hq
  induction h with
  | refl => exact hp
  | tail _ hcd _ => exact hcd.2

theorem cluster_conn {θ : ℝ} {U : GaugeConfig (Torus4D L)} {p : Plaquette (Torus4D L)}
    (hp : θ ≤ plaqTerm U p) :
    ∀ q ∈ cluster θ U p, Relation.ReflTransGen (PathIn (cluster θ U p)) p q := by
  have key : ∀ q, Relation.ReflTransGen (badRel θ U) p q →
      Relation.ReflTransGen (PathIn (cluster θ U p)) p q := by
    intro q h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail hpc hcd ih => exact ih.tail ⟨mem_cluster.2 ⟨hp, hpc.tail hcd⟩, hcd.1⟩
  intro q hq
  exact key q (mem_cluster.1 hq).2

/-! ## 6. The tail of the cluster size -/

/-- `r = q^{1/5}`. -/
def rP (β ε ρ : ℝ) : ℝ := qP β ε ρ ^ ((1 : ℝ) / 5)

theorem rP_nonneg (β ε : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) : 0 ≤ rP β ε ρ :=
  Real.rpow_nonneg (qP_nonneg β ε hρ0) _

theorem rP_pow_five (β ε : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) : rP β ε ρ ^ 5 = qP β ε ρ := by
  unfold rP
  rw [← Real.rpow_natCast, ← Real.rpow_mul (qP_nonneg β ε hρ0)]
  norm_num

/-- G6.4 in the form `Φ(S) ≤ r^{|S|}`. -/
theorem bad_le_rP (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8) (hq1 : qP β ε ρ ≤ 1)
    (S : Finset (Plaquette (Torus4D L))) :
    (ymMeasure (Site := Torus4D L) β).real (badOf (ε ^ 2 / 4) S) ≤ rP β ε ρ ^ S.card := by
  have h := peierls_global hLN hN hN2 hβ hρ0 hρ hq1 S
  have e : qP β ε ρ ^ S.card = (rP β ε ρ ^ S.card) ^ 5 := by
    rw [← rP_pow_five β ε hρ0]
    ring
  rw [e] at h
  exact (pow_le_pow_iff_left₀ measureReal_nonneg (pow_nonneg (rP_nonneg β ε hρ0) _)
    (by norm_num)).1 h

/-- **Exponential tail of the cluster of bad plaquettes** (P2). For every plaquette `p` and every
`k`, `μ_β(|C(p)| ≥ k + 1) ≤ 80^k r^{k+1}`, with `r = q^{1/5}`, uniformly in `L`. -/
theorem cluster_tail (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8) (hq1 : qP β ε ρ ≤ 1)
    (p : Plaquette (Torus4D L)) (k : ℕ) :
    (ymMeasure (Site := Torus4D L) β).real
        {U | k + 1 ≤ (cluster (ε ^ 2 / 4) U p).card} ≤ 80 ^ k * rP β ε ρ ^ (k + 1) := by
  classical
  haveI := isProbabilityMeasure_ymMeasure (Site := Torus4D L) hβ
  let F := (ltrees k).filter fun t => (animal p t).card = k + 1
  have hsub : {U : GaugeConfig (Torus4D L) | k + 1 ≤ (cluster (ε ^ 2 / 4) U p).card} ⊆
      ⋃ t ∈ F, badOf (ε ^ 2 / 4) (animal p t) := by
    intro U hU
    have hU' : k + 1 ≤ (cluster (ε ^ 2 / 4) U p).card := hU
    have hpb : ε ^ 2 / 4 ≤ plaqTerm U p := by
      by_contra h
      have h0 : cluster (ε ^ 2 / 4) U p = ∅ := by
        unfold cluster
        rw [if_neg h]
      rw [h0, Finset.card_empty] at hU'
      omega
    obtain ⟨t, ht, hsubT, hcard⟩ :=
      extract (mem_cluster.2 ⟨hpb, Relation.ReflTransGen.refl⟩) (cluster_conn hpb) k hU'
    have htF : t ∈ F := Finset.mem_filter.2 ⟨by rw [← ht]; exact mem_ltrees t, hcard⟩
    refine Set.mem_iUnion₂_of_mem htF ?_
    simp only [badOf, Set.mem_iInter, Set.mem_setOf_eq]
    intro q hq
    exact cluster_bad (hsubT hq)
  have hF80 : (F.card : ℝ) ≤ 80 ^ k := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (card_ltrees_le' k)
  calc (ymMeasure (Site := Torus4D L) β).real {U | k + 1 ≤ (cluster (ε ^ 2 / 4) U p).card}
      ≤ (ymMeasure (Site := Torus4D L) β).real (⋃ t ∈ F, badOf (ε ^ 2 / 4) (animal p t)) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ t ∈ F, (ymMeasure (Site := Torus4D L) β).real (badOf (ε ^ 2 / 4) (animal p t)) :=
        measureReal_biUnion_finset_le F _
    _ ≤ ∑ _t ∈ F, rP β ε ρ ^ (k + 1) := Finset.sum_le_sum fun t ht => by
        have h := bad_le_rP hLN hN hN2 hβ hρ0 hρ hq1 (animal p t)
        rwa [(Finset.mem_filter.1 ht).2] at h
    _ = F.card * rP β ε ρ ^ (k + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 80 ^ k * rP β ε ρ ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hF80 (pow_nonneg (rP_nonneg β ε hρ0) _)

/-- **The geometric form**: if `80 r < 1`, `μ_β(|C(p)| ≥ k + 1) ≤ (80 r)^{k+1} / (1 − 80 r)`. -/
theorem cluster_tail_geom (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ}
    (hβ : 0 ≤ β) {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8) (hq1 : qP β ε ρ ≤ 1)
    (h80 : 80 * rP β ε ρ < 1) (p : Plaquette (Torus4D L)) (k : ℕ) :
    (ymMeasure (Site := Torus4D L) β).real {U | k + 1 ≤ (cluster (ε ^ 2 / 4) U p).card} ≤
      (80 * rP β ε ρ) ^ (k + 1) / (1 - 80 * rP β ε ρ) := by
  have hr0 := rP_nonneg β ε hρ0
  calc (ymMeasure (Site := Torus4D L) β).real {U | k + 1 ≤ (cluster (ε ^ 2 / 4) U p).card}
      ≤ 80 ^ k * rP β ε ρ ^ (k + 1) := cluster_tail hLN hN hN2 hβ hρ0 hρ hq1 p k
    _ ≤ 80 ^ (k + 1) * rP β ε ρ ^ (k + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
          (pow_nonneg hr0 _)
    _ = (80 * rP β ε ρ) ^ (k + 1) := (mul_pow _ _ _).symm
    _ ≤ (80 * rP β ε ρ) ^ (k + 1) / (1 - 80 * rP β ε ρ) :=
        le_div_self (pow_nonneg (mul_nonneg (by norm_num) hr0) _) (by linarith) (by linarith)

/-- `q < 80^{−5}` as soon as `β ε² > 512 log(1/ν₁(B_ρ)) + 40 log 80`. -/
theorem qP_lt_eighty {β ε ρ : ℝ} (hρ0 : 0 < ρ)
    (h : 512 * Real.log (1 / haarSU2.real (linkBall ρ)) + 40 * Real.log 80 < β * ε ^ 2) :
    qP β ε ρ < (1 / 80) ^ 5 := by
  have hv := haarSU2_real_linkBall_pos' hρ0
  unfold qP
  rw [div_lt_iff₀ (pow_pos hv 64)]
  have e1 : Real.exp (64 * Real.log (haarSU2.real (linkBall ρ))) =
      haarSU2.real (linkBall ρ) ^ 64 := by
    rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hv]
  have e2 : Real.exp (5 * Real.log (1 / 80)) = (1 / 80 : ℝ) ^ 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 80)]
  rw [← e1, ← e2, ← Real.exp_add, Real.exp_lt_exp]
  rw [one_div, Real.log_inv] at h
  rw [one_div (80 : ℝ), Real.log_inv]
  linarith

/-- **Explicit coupling for the cluster tail**: `β ε² > 512 log(1/ν₁(B_ρ)) + 40 log 80` gives
`80 q^{1/5} < 1`. -/
theorem eighty_rP_lt_one {β ε ρ : ℝ} (hρ0 : 0 < ρ)
    (h : 512 * Real.log (1 / haarSU2.real (linkBall ρ)) + 40 * Real.log 80 < β * ε ^ 2) :
    80 * rP β ε ρ < 1 := by
  have hq := qP_lt_eighty hρ0 h
  have hlt : rP β ε ρ < ((1 / 80 : ℝ) ^ 5) ^ ((1 : ℝ) / 5) :=
    Real.rpow_lt_rpow (qP_nonneg β ε hρ0) hq (by norm_num)
  have e3 : ((1 / 80 : ℝ) ^ 5) ^ ((1 : ℝ) / 5) = 1 / 80 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 80)]
    norm_num
  rw [e3] at hlt
  linarith

/-- **P2 with the explicit coupling condition.** If `β ε² > 512 log(1/ν₁(B_ρ)) + 40 log 80`, then
`80 r < 1` and `μ_β(|C(p)| ≥ k + 1) ≤ (80 r)^{k+1} / (1 − 80 r)` for every plaquette `p`, every
`k`, uniformly in `L`. -/
theorem cluster_tail_of_beta (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ}
    (hβ : 0 ≤ β) {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8)
    (h : 512 * Real.log (1 / haarSU2.real (linkBall ρ)) + 40 * Real.log 80 < β * ε ^ 2)
    (p : Plaquette (Torus4D L)) (k : ℕ) :
    80 * rP β ε ρ < 1 ∧
      (ymMeasure (Site := Torus4D L) β).real {U | k + 1 ≤ (cluster (ε ^ 2 / 4) U p).card} ≤
        (80 * rP β ε ρ) ^ (k + 1) / (1 - 80 * rP β ε ρ) := by
  have h80 := eighty_rP_lt_one hρ0 h
  have hq1 : qP β ε ρ ≤ 1 := (qP_lt_eighty hρ0 h).le.trans (by norm_num)
  exact ⟨h80, cluster_tail_geom hLN hN hN2 hβ hρ0 hρ hq1 h80 p k⟩

end YangMillsMassGap.G6
