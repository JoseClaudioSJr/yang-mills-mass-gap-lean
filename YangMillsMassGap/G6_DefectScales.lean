import YangMillsMassGap.G6_ClusterTail

/-!
# I1: how far the single-scale control of defects reaches

Setting and constants as in `G6_Peierls` and `G6_ClusterTail`: `θ = ε²/4`,
`q_P = e^{−βε²/8}/ν₁(B_ρ)^{64}` (`qP`) and `r = q_P^{1/5}` (`rP`), kept separate.

0. **One plaquette** (`single_bad_le_qP`): `μ_β(p bad) ≤ q_P` — not only `q_P^{1/5}`: a single
   plaquette always lies in one of the five grids, and the one-grid bound `peierls_grid` gives
   `q_P^{|S|}` with `|S| = 1`. The fifth root is only paid for sets spread over several grids.
1. **Graph balls** (`nball x d`): the plaquettes reached from `x` in at most `d` steps of the
   plaquette graph (shared links); `y ∉ nball x d` means graph distance `> d`.
   **Layers** (`card_ge_of_far`): a set connected from `x` that reaches graph distance `> d` has at
   least `d + 2` plaquettes (it meets every shell `0, …, d+1`).
2. **I1.a — radius and diameter tails** (`cluster_radius_tail`, `cluster_diam_tail`): if
   `q_P ≤ 1`, the cluster `C(p)` of bad plaquettes satisfies
   `μ_β(C(p) reaches graph distance > d from p) ≤ 80^{d+1} r^{d+2}` and
   `μ_β(diam_G C(p) > d) ≤ 80^{d+1} r^{d+2}`, i.e. `μ_β(diam_G C(p) ≥ D) ≤ 80^D r^{D+1}`.
3. **I1.b — clean boxes** (`card_boxPlaqs_le`, `box_bad_le`, `box_clean_ge`): the box `x + [0,ℓ)^4`
   carries at most `6ℓ^4` plaquettes (six orientations per site), so
   `μ_β(some plaquette of the box is bad) ≤ 6ℓ^4 q_P` and
   `μ_β(the box is clean) ≥ 1 − 6ℓ^4 q_P`; clean with probability `≥ 1 − δ` as soon as
   `6ℓ^4 q_P ≤ δ` (`box_clean_of_le`). The reach of one scale is therefore
   `ℓ ≍ q_P^{−1/4} = e^{βε²/32} ν₁(B_ρ)^{16}`, at most about `e^{β/4}` since `ε² ≤ 8` in SU(2).

Uniform in `L`. Scope: this quantifies where defects are absent; it says nothing about
contraction, mixing or a gap inside clean boxes.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

open Finset

namespace YangMillsMassGap.G6

open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.G5C5

variable {L : ℕ} [NeZero L] {N : ℕ} [NeZero N]

/-! ## 0. One plaquette -/

/-- **One plaquette is bad with probability at most `q_P`.** -/
theorem single_bad_le_qP (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ}
    (hβ : 0 ≤ β) {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8)
    (p : Plaquette (Torus4D L)) :
    (ymMeasure (Site := Torus4D L) β).real (badOf (ε ^ 2 / 4) {p}) ≤ qP β ε ρ := by
  obtain ⟨o, ho⟩ := exists_fits p
  have h := peierls_grid hLN hN hN2 hβ hρ0 hρ (offsets5 o) {p} (fun q hq => by
    rw [Finset.mem_singleton.1 hq]
    exact ho)
  rwa [Finset.card_singleton, pow_one] at h

/-! ## 1. Graph balls and layers -/

theorem mem_nbrs_symm {p q : Plaquette (Torus4D L)} (h : q ∈ nbrs p) : p ∈ nbrs q := by
  obtain ⟨hne, ℓ, h1, h2⟩ := mem_nbrs.1 h
  exact mem_nbrs.2 ⟨fun e => hne e.symm, ℓ, h2, h1⟩

theorem pathIn_mem {S : Finset (Plaquette (Torus4D L))} {x y : Plaquette (Torus4D L)}
    (hx : x ∈ S) (h : Relation.ReflTransGen (PathIn S) x y) : y ∈ S := by
  induction h with
  | refl => exact hx
  | tail _ hcd _ => exact hcd.1

/-- Paths inside `S` can be reversed. -/
theorem pathIn_symm {S : Finset (Plaquette (Torus4D L))} {x y : Plaquette (Torus4D L)}
    (hx : x ∈ S) (h : Relation.ReflTransGen (PathIn S) x y) :
    Relation.ReflTransGen (PathIn S) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d hxc hcd ih =>
    exact Relation.ReflTransGen.head ⟨pathIn_mem hx hxc, mem_nbrs_symm hcd.2⟩ ih

/-- The plaquettes at graph distance at most `d` from `x`. -/
def nball (x : Plaquette (Torus4D L)) : ℕ → Finset (Plaquette (Torus4D L))
  | 0 => {x}
  | k + 1 => nball x k ∪ (nball x k).biUnion nbrs

theorem nball_zero (x : Plaquette (Torus4D L)) : nball x 0 = {x} := rfl

theorem nball_succ (x : Plaquette (Torus4D L)) (k : ℕ) :
    nball x (k + 1) = nball x k ∪ (nball x k).biUnion nbrs := rfl

theorem self_mem_nball (x : Plaquette (Torus4D L)) : x ∈ nball x 0 := by
  rw [nball_zero]
  exact Finset.mem_singleton_self x

theorem nball_mono (x : Plaquette (Torus4D L)) {j k : ℕ} (h : j ≤ k) : nball x j ⊆ nball x k := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    rw [nball_succ]
    exact ih.trans Finset.subset_union_left

theorem mem_nball_succ {x a b : Plaquette (Torus4D L)} {j : ℕ} (ha : a ∈ nball x j)
    (hb : b ∈ nbrs a) : b ∈ nball x (j + 1) := by
  rw [nball_succ]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, ha, hb⟩)

/-- **Layers**: a set connected from `x` that reaches graph distance `> d` from `x` has at least
`d + 2` plaquettes. -/
theorem card_ge_of_far {S : Finset (Plaquette (Torus4D L))} {x y : Plaquette (Torus4D L)}
    (hx : x ∈ S) (hpath : Relation.ReflTransGen (PathIn S) x y) {d : ℕ}
    (hy : y ∉ nball x d) : d + 2 ≤ S.card := by
  have key : ∀ j, j ≤ d + 1 → j + 1 ≤ (S.filter (· ∈ nball x j)).card := by
    intro j
    induction j with
    | zero =>
      intro _
      exact Nat.succ_le_of_lt (Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, self_mem_nball x⟩⟩)
    | succ j ih =>
      intro hj
      have hyj : y ∉ nball x j := fun h => hy (nball_mono x (by omega) h)
      obtain ⟨a, ha, b, hbS, hbT, hab⟩ :=
        exists_boundary (nball_mono x (Nat.zero_le j) (self_mem_nball x)) hpath hyj
      have hsub : insert b (S.filter (· ∈ nball x j)) ⊆ S.filter (· ∈ nball x (j + 1)) := by
        intro z hz
        rcases Finset.mem_insert.1 hz with hz | hz
        · rw [hz]
          exact Finset.mem_filter.2 ⟨hbS, mem_nball_succ ha hab⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
          exact Finset.mem_filter.2 ⟨h1, nball_mono x (Nat.le_succ j) h2⟩
      have hb' : b ∉ S.filter (· ∈ nball x j) := fun h => hbT (Finset.mem_filter.1 h).2
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hb'] at h1
      have h2 := ih (by omega)
      omega
  exact (key (d + 1) le_rfl).trans (Finset.card_filter_le _ _)

/-! ## 2. I1.a: radius and diameter of the cluster -/

/-- **Radius tail**: `μ_β(C(p) reaches graph distance > d from p) ≤ 80^{d+1} r^{d+2}`. -/
theorem cluster_radius_tail (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ}
    (hβ : 0 ≤ β) {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8) (hq1 : qP β ε ρ ≤ 1)
    (p : Plaquette (Torus4D L)) (d : ℕ) :
    (ymMeasure (Site := Torus4D L) β).real
        {U | ∃ q ∈ cluster (ε ^ 2 / 4) U p, q ∉ nball p d} ≤
      80 ^ (d + 1) * rP β ε ρ ^ (d + 2) := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Torus4D L) hβ
  have hsub : {U : GaugeConfig (Torus4D L) | ∃ q ∈ cluster (ε ^ 2 / 4) U p, q ∉ nball p d} ⊆
      {U | d + 1 + 1 ≤ (cluster (ε ^ 2 / 4) U p).card} := by
    intro U hU
    obtain ⟨q, hq, hqd⟩ := hU
    have hp : ε ^ 2 / 4 ≤ plaqTerm U p := (mem_cluster.1 hq).1
    exact card_ge_of_far (mem_cluster.2 ⟨hp, Relation.ReflTransGen.refl⟩) (cluster_conn hp q hq) hqd
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (cluster_tail hLN hN hN2 hβ hρ0 hρ hq1 p (d + 1))

/-- **Diameter tail (I1.a)**: `μ_β(diam_G C(p) > d) ≤ 80^{d+1} r^{d+2}`, where the diameter is
measured in the plaquette graph; equivalently `μ_β(diam_G C(p) ≥ D) ≤ 80^D r^{D+1}`. -/
theorem cluster_diam_tail (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ}
    (hβ : 0 ≤ β) {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8) (hq1 : qP β ε ρ ≤ 1)
    (p : Plaquette (Torus4D L)) (d : ℕ) :
    (ymMeasure (Site := Torus4D L) β).real
        {U | ∃ q₁ ∈ cluster (ε ^ 2 / 4) U p, ∃ q₂ ∈ cluster (ε ^ 2 / 4) U p, q₂ ∉ nball q₁ d} ≤
      80 ^ (d + 1) * rP β ε ρ ^ (d + 2) := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Torus4D L) hβ
  have hsub : {U : GaugeConfig (Torus4D L) |
      ∃ q₁ ∈ cluster (ε ^ 2 / 4) U p, ∃ q₂ ∈ cluster (ε ^ 2 / 4) U p, q₂ ∉ nball q₁ d} ⊆
      {U | d + 1 + 1 ≤ (cluster (ε ^ 2 / 4) U p).card} := by
    intro U hU
    obtain ⟨q₁, h1, q₂, h2, hfar⟩ := hU
    have hp : ε ^ 2 / 4 ≤ plaqTerm U p := (mem_cluster.1 h1).1
    have hc := cluster_conn hp
    have hpath : Relation.ReflTransGen (PathIn (cluster (ε ^ 2 / 4) U p)) q₁ q₂ :=
      (pathIn_symm (mem_cluster.2 ⟨hp, Relation.ReflTransGen.refl⟩) (hc q₁ h1)).trans (hc q₂ h2)
    exact card_ge_of_far h1 hpath hfar
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (cluster_tail hLN hN hN2 hβ hρ0 hρ hq1 p (d + 1))

/-! ## 3. I1.b: clean boxes -/

/-- The plaquettes based in the box `x + [0, ℓ)^4`, with all six orientations. -/
def boxPlaqs (x : Torus4D L) (ℓ : ℕ) : Finset (Plaquette (Torus4D L)) :=
  (Finset.univ : Finset ((Fin 4 → Fin ℓ) × {e : Fin 4 × Fin 4 // e.1 < e.2})).image
    fun w => ⟨x + fun κ => ((w.1 κ : ℕ) : ZMod L), w.2.1.1, w.2.1.2, w.2.2⟩

theorem card_dirPairs : Fintype.card {e : Fin 4 × Fin 4 // e.1 < e.2} = 6 := by decide

omit [NeZero L] in
/-- **A box of side `ℓ` carries at most `6ℓ^4` plaquettes.** -/
theorem card_boxPlaqs_le (x : Torus4D L) (ℓ : ℕ) : (boxPlaqs x ℓ).card ≤ 6 * ℓ ^ 4 := by
  unfold boxPlaqs
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    card_dirPairs]
  exact (mul_comm _ _).le

/-- **I1.b, union bound**: `μ_β(some plaquette of the box is bad) ≤ 6ℓ^4 q_P`. -/
theorem box_bad_le (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8) (x : Torus4D L) (ℓ : ℕ) :
    (ymMeasure (Site := Torus4D L) β).real
        {U | ∃ p ∈ boxPlaqs x ℓ, ε ^ 2 / 4 ≤ plaqTerm U p} ≤ 6 * ℓ ^ 4 * qP β ε ρ := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Torus4D L) hβ
  have hsub : {U : GaugeConfig (Torus4D L) | ∃ p ∈ boxPlaqs x ℓ, ε ^ 2 / 4 ≤ plaqTerm U p} ⊆
      ⋃ p ∈ boxPlaqs x ℓ, badOf (ε ^ 2 / 4) {p} := by
    intro U hU
    obtain ⟨p, hp, hb⟩ := hU
    refine Set.mem_iUnion₂_of_mem hp ?_
    simp only [badOf, Set.mem_iInter, Set.mem_setOf_eq, Finset.mem_singleton]
    intro q hq
    rw [hq]
    exact hb
  have hcard : ((boxPlaqs x ℓ).card : ℝ) ≤ 6 * (ℓ : ℝ) ^ 4 := by
    exact_mod_cast card_boxPlaqs_le x ℓ
  calc (ymMeasure (Site := Torus4D L) β).real
        {U | ∃ p ∈ boxPlaqs x ℓ, ε ^ 2 / 4 ≤ plaqTerm U p}
      ≤ (ymMeasure (Site := Torus4D L) β).real (⋃ p ∈ boxPlaqs x ℓ, badOf (ε ^ 2 / 4) {p}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ boxPlaqs x ℓ, (ymMeasure (Site := Torus4D L) β).real (badOf (ε ^ 2 / 4) {p}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ boxPlaqs x ℓ, qP β ε ρ :=
        Finset.sum_le_sum fun p _ => single_bad_le_qP hLN hN hN2 hβ hρ0 hρ p
    _ = (boxPlaqs x ℓ).card * qP β ε ρ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 6 * ℓ ^ 4 * qP β ε ρ := mul_le_mul_of_nonneg_right hcard (qP_nonneg β ε hρ0)

/-- **I1.b, clean box**: `μ_β(every plaquette of the box is good) ≥ 1 − 6ℓ^4 q_P`. -/
theorem box_clean_ge (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8) (x : Torus4D L) (ℓ : ℕ) :
    1 - 6 * ℓ ^ 4 * qP β ε ρ ≤ (ymMeasure (Site := Torus4D L) β).real
      {U | ∀ p ∈ boxPlaqs x ℓ, plaqTerm U p < ε ^ 2 / 4} := by
  haveI := isProbabilityMeasure_ymMeasure (Site := Torus4D L) hβ
  have hcov : (Set.univ : Set (GaugeConfig (Torus4D L))) ⊆
      {U | ∀ p ∈ boxPlaqs x ℓ, plaqTerm U p < ε ^ 2 / 4} ∪
        {U | ∃ p ∈ boxPlaqs x ℓ, ε ^ 2 / 4 ≤ plaqTerm U p} := by
    intro U _
    by_cases h : ∀ p ∈ boxPlaqs x ℓ, plaqTerm U p < ε ^ 2 / 4
    · exact Or.inl h
    · refine Or.inr ?_
      push Not at h
      exact h
  have h1 : (1 : ℝ) = (ymMeasure (Site := Torus4D L) β).real Set.univ := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have h2 := measureReal_mono (μ := ymMeasure (Site := Torus4D L) β) hcov (measure_ne_top _ _)
  have h3 := measureReal_union_le (μ := ymMeasure (Site := Torus4D L) β)
    {U : GaugeConfig (Torus4D L) | ∀ p ∈ boxPlaqs x ℓ, plaqTerm U p < ε ^ 2 / 4}
    {U | ∃ p ∈ boxPlaqs x ℓ, ε ^ 2 / 4 ≤ plaqTerm U p}
  have h4 := box_bad_le hLN hN hN2 hβ hρ0 hρ x ℓ
  linarith

/-- **Scale of one clean box**: if `6ℓ^4 q_P ≤ δ`, the box `x + [0,ℓ)^4` is clean with probability
at least `1 − δ`. -/
theorem box_clean_of_le (hLN : L = 2 * N) (hN : N % 2 = 0) (hN2 : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 384 * ρ ^ 2 ≤ ε ^ 2 / 8) (x : Torus4D L) (ℓ : ℕ) {δ : ℝ}
    (h : 6 * ℓ ^ 4 * qP β ε ρ ≤ δ) :
    1 - δ ≤ (ymMeasure (Site := Torus4D L) β).real
      {U | ∀ p ∈ boxPlaqs x ℓ, plaqTerm U p < ε ^ 2 / 4} := by
  have := box_clean_ge hLN hN hN2 hβ hρ0 hρ x ℓ
  linarith

end YangMillsMassGap.G6
