import YangMillsMassGap.PublicBridge
import YangMills.Existence

/-!
# Phase C: the seed on the public family, Lemma P, lattice gap, Lemma E

Everything refers to a public `g : YangMills.GaugeGroup` and a public construction
`run : YangMills.Wilson.Construction g` (04/11, c1bb5a55), with `C = run.family`:
mesh `a_N = C.mesh N`, coupling `β_{N,p} = C.beta N p`, lattice side
`n_{N,p} = period p · denominator N`.

* `wilsonOneLoop_nonneg`, `beta_pos`: along a `WilsonTrajectory` every bare coupling is `> 0`
  (the Lie algebra is skew-Hermitian, so the one-loop coefficient is `≥ 0`). No new hypothesis.
* `Seed C`: the rectangular seed 𝐒 of the Master Reduction (§2), stated with the project
  free energy `Fw` of the transported group (`toUGroup g`); `SeedG g`: 𝐒(G).
* Lemma E (`mesh_mul_side`) and Lemma P (`two_mul_le_side`, `good_infinite`, `lemma_P`).
* `lattice_gap`: the consequence of Lemma R′ in lattice units on the family torus.

The seed itself is a hypothesis throughout: nothing here proves it.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped Matrix

namespace YangMillsMassGap.SeedPublic

open YangMills YangMills.Wilson YangMillsMassGap.PublicBridge

/-! ## Skew-Hermitian Lie algebra and positivity of the bare couplings -/

section Skew

variable {n : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- If `exp(tX)` is unitary for every real `t`, then `Xᴴ = −X`. -/
theorem skew_of_exp_unitary (X : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ Matrix.unitaryGroup (Fin n) ℂ) : Xᴴ = -X := by
  have hstar : ∀ t : ℝ, (NormedSpace.exp (t • X))ᴴ = NormedSpace.exp (t • Xᴴ) := by
    intro t
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial]
  have hconst : (fun t : ℝ => NormedSpace.exp (t • Xᴴ) * NormedSpace.exp (t • X)) =
      fun _ => (1 : Matrix (Fin n) (Fin n) ℂ) := by
    funext t
    rw [← hstar]
    exact (Matrix.mem_unitaryGroup_iff'.1 (h t))
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Xᴴ) * NormedSpace.exp (t • X))
      (NormedSpace.exp ((0 : ℝ) • Xᴴ) * Xᴴ * NormedSpace.exp ((0 : ℝ) • X) +
        NormedSpace.exp ((0 : ℝ) • Xᴴ) * (NormedSpace.exp ((0 : ℝ) • X) * X)) 0 :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) Xᴴ 0).mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0)
  rw [hconst] at hd
  have h0 := hd.unique (hasDerivAt_const (0 : ℝ) (1 : Matrix (Fin n) (Fin n) ℂ))
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- `Re tr(Kᴴ K) ≥ 0`. -/
theorem re_trace_conjTranspose_mul_self_nonneg (K : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (Kᴴ * K).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (K j i).re, sq_nonneg (K j i).im]

end Skew

variable {g : GaugeGroup}

theorem lieAlgebra_skew {X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ}
    (hX : X ∈ g.lieAlgebra) : Xᴴ = -X := by
  refine skew_of_exp_unitary X fun t => ?_
  obtain ⟨u, hu⟩ := (g.generates X).1 hX t
  rw [← hu]
  exact u.1.2

/-- The one-loop coefficient of the public trajectory is nonnegative. -/
theorem wilsonOneLoop_nonneg (B : Maxwell.Reference g) : 0 ≤ wilsonOneLoop B := by
  unfold wilsonOneLoop
  refine div_nonneg (mul_nonneg (by norm_num) (div_nonneg ?_ ?_)) (by positivity)
  · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    set Ei := B.matrix (EuclideanSpace.single i 1)
    set Ej := B.matrix (EuclideanSpace.single j 1)
    have hmem : ∀ c, B.matrix c ∈ g.lieAlgebra := fun c => by
      rw [← B.colors]; exact LinearMap.mem_range_self _ c
    have hi := lieAlgebra_skew (hmem (EuclideanSpace.single i 1))
    have hj := lieAlgebra_skew (hmem (EuclideanSpace.single j 1))
    have hK : (Ei * Ej - Ej * Ei)ᴴ = -(Ei * Ej - Ej * Ei) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hi, hj]
      noncomm_ring
    have := re_trace_conjTranspose_mul_self_nonneg (Ei * Ej - Ej * Ei)
    rw [hK, neg_mul, Matrix.trace_neg, Complex.neg_re] at this
    exact this
  · positivity

/-- **Every bare coupling of a Wilson trajectory is positive.** -/
theorem beta_pos {B : Maxwell.Reference g} {C : WilsonFamily g} (hT : WilsonTrajectory B C)
    (N p : ℕ) : 0 < C.beta N p := by
  obtain ⟨r, hr, -, hI⟩ := hT.bare
  have hlog : 0 ≤ Real.log ((C.denominator N).val : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (C.denominator N).pos)
  have hc : 0 < wilsonBareCenter B C r N := by
    unfold wilsonBareCenter
    have := wilsonOneLoop_nonneg B
    positivity
  linarith [(hI N p).1]

/-! ## The seed 𝐒 on the public family (Master Reduction §2) -/

/-- The lattice side `n_{N,p} = period p · denominator N`. -/
def side (C : WilsonFamily g) (N p : ℕ) : ℕ := (C.period p).val * (C.denominator N).val

/-- Project free energy `F_β = log Z_β` of the transported gauge group. -/
abbrev Fw (g : GaugeGroup) (β : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ :=
  YangMillsMassGap.R5.FwG (toUGroup g) β

/-- The four rectangular seed defects at `(β, b)` are `≤ δ`. -/
def SeedAt (g : GaugeGroup) (β : ℝ) (b : ℕ) (δ : ℝ) : Prop :=
  YangMillsMassGap.E8.seed0 (Fw g β) b ≤ δ ∧ YangMillsMassGap.E8.seed1 (Fw g β) b ≤ δ ∧
    YangMillsMassGap.E8.seed2 (Fw g β) b ≤ δ ∧ YangMillsMassGap.E8.seed3 (Fw g β) b ≤ δ

/-- The data of the rectangular seed 𝐒 (§2): `δ ∈ (0, 0.008]`, `ℓ_* > 0`, an infinite set `Π`
of period indices, `N₀(p)` and `b₀(N,p) ≥ 2` with the seed and `a_N b₀ ≤ ℓ_*` for `p ∈ Π`,
`N ≥ N₀(p)`. -/
structure SeedData (C : WilsonFamily g) where
  δ : ℝ
  ell : ℝ
  Pi : Set ℕ
  N0 : ℕ → ℕ
  b0 : ℕ → ℕ → ℕ
  δ_pos : 0 < δ
  δ_le : δ ≤ 0.008
  ell_pos : 0 < ell
  infinite : Pi.Infinite
  seed : ∀ p ∈ Pi, ∀ N, N0 p ≤ N →
    2 ≤ b0 N p ∧ SeedAt g (C.beta N p) (b0 N p) δ ∧ C.mesh N * b0 N p ≤ ell

/-- **𝐒(g, run).** -/
def Seed (C : WilsonFamily g) : Prop := Nonempty (SeedData C)

/-- **𝐒(G)** (E13): some public witness realizes the construction and satisfies the seed. -/
def SeedG (g : GaugeGroup) : Prop :=
  ∃ (run : Construction g) (B : Maxwell.Reference g), run.Realizes B ∧ Seed run.family

/-! ## Lemma E (lattice units) and Lemma P (choice of the periods) -/

/-- **Lemma E.** `a_N · n_{N,p} = ℓ_p`. -/
theorem mesh_mul_side (C : WilsonFamily g) (N p : ℕ) :
    C.mesh N * side C N p = (C.period p).val := by
  have hD : ((C.denominator N).val : ℝ) ≠ 0 := by exact_mod_cast (C.denominator N).ne_zero
  unfold WilsonFamily.mesh side
  push_cast
  field_simp

/-- **Lemma P (arithmetic).** If `ℓ_p ≥ 2ℓ_*` and `a_N b ≤ ℓ_*`, then `n_{N,p} ≥ 2b`. -/
theorem two_mul_le_side (C : WilsonFamily g) {N p b : ℕ} {ell : ℝ}
    (hper : 2 * ell ≤ (C.period p).val) (hb : C.mesh N * b ≤ ell) : 2 * b ≤ side C N p := by
  have hD : (0 : ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
  have hb' : (b : ℝ) ≤ ell * (C.denominator N).val := by
    unfold WilsonFamily.mesh at hb
    rw [inv_mul_eq_div, div_le_iff₀ hD] at hb
    exact hb
  have : ((2 * b : ℕ) : ℝ) ≤ (side C N p : ℝ) := by
    unfold side
    push_cast
    nlinarith
  exact_mod_cast this

/-- Infinitely many indices of `Π` have `ℓ_p ≥ 2ℓ_*`. -/
theorem good_infinite {C : WilsonFamily g} (S : SeedData C) :
    {p | p ∈ S.Pi ∧ 2 * S.ell ≤ (C.period p).val}.Infinite := by
  have hfin : {p : ℕ | ¬ 2 * S.ell ≤ (C.period p).val}.Finite := by
    refine (Set.finite_lt_nat ⌈2 * S.ell⌉₊).subset fun p hp => ?_
    simp only [Set.mem_setOf_eq, not_le] at hp ⊢
    have h1 : p ≤ (C.period p).val := C.periodStrict.id_le p
    have h2 : ((C.period p).val : ℝ) < ⌈2 * S.ell⌉₊ := hp.trans_le (Nat.le_ceil _)
    exact_mod_cast (Nat.cast_le.2 h1).trans_lt h2
  have := S.infinite.diff hfin
  refine this.mono fun p hp => ⟨hp.1, ?_⟩
  simpa using hp.2

/-- **Lemma P.** For a realized construction with seed data, there is a strictly increasing
sequence of period indices in `Π` with `ℓ_p ≥ 2ℓ_*`, and the public continuum limit exists along a
subsequence of it (so the seed holds along the limiting sequence). -/
theorem lemma_P {run : Construction g} {B : Maxwell.Reference g} (hR : run.Realizes B)
    (S : SeedData run.family) :
    ∃ (p : ℕ → ℕ) (hp : StrictMono p),
      (∀ k, p k ∈ S.Pi ∧ 2 * S.ell ≤ (run.family.period (p k)).val) ∧
      ∃ (lattice : WilsonData B run.family) (values : PeriodPointTable run.family),
        ContinuumLimit lattice values (p ∘ (run.refine p hp).indices) (run.refine p hp).hierarchy := by
  have hinf := good_infinite S
  refine ⟨Nat.nth _, Nat.nth_strictMono hinf, fun k => Nat.nth_mem_of_infinite hinf k, ?_⟩
  obtain ⟨lattice, values, -, hall⟩ := hR.2
  exact ⟨lattice, values, hall _ _⟩

/-! ## The uniform lattice gap on the family torus -/

/-- **Consequence of Lemma R′ in lattice units** (Master Reduction §I.3). Under the seed, for
`p ∈ Π` with `ℓ_p ≥ 2ℓ_*` and `N ≥ N₀(p)`, the transfer spectrum `(μ_i)` of the family torus
`n⁴` (`n = n_{N,p}`), whose `n`-th power sum is the normalizer of the public Wilson law, has
`μ_j/μ_{j0} ≤ e^{−a_N m_*}` and `X_n ≤ e^{−m_* ℓ_p}/39`, with `m_* = −log(78δ)/ℓ_*`. -/
theorem lattice_gap {B : Maxwell.Reference g} {C : WilsonFamily g} (hT : WilsonTrajectory B C)
    (S : SeedData C) {p : ℕ} (hp : p ∈ S.Pi) (hper : 2 * S.ell ≤ (C.period p).val) {N : ℕ}
    (hN : S.N0 p ≤ N) :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
      HasSum (fun i => μ i ^ side C N p)
        (∫ V, Real.exp (-C.beta N p * wilsonEnergy V)
          ∂(Measure.pi fun _ : Site (C.period p * C.denominator N) × Axis => C.haar)) ∧
      (∀ j, j ≠ j0 → μ j / μ j0 ≤ Real.exp (-(C.mesh N * (-Real.log (78 * S.δ) / S.ell)))) ∧
      YangMillsMassGap.RPrime.X (YangMillsMassGap.R5.exRatio μ j0) (side C N p) ≤
        (1 / 39) * Real.exp (-((-Real.log (78 * S.δ) / S.ell) * (C.period p).val)) := by
  obtain ⟨hb2, ⟨h0, h1, h2, h3⟩, hmesh⟩ := S.seed p hp N hN
  set b := S.b0 N p
  set n := side C N p
  have hn : 2 * b ≤ n := two_mul_le_side C hper hmesh
  obtain ⟨ι, μ, j0, hμ0, hmax, hpos, hsum, hrat, k, -, hkn, -, hX⟩ :=
    lema_R_prime_seed_public g (beta_pos hT N p).le hb2 hn S.δ_pos S.δ_le h0 h1 h2 h3
  have h78 : 0 < 78 * S.δ := by linarith [S.δ_pos]
  have h78' : 78 * S.δ < 1 := by linarith [S.δ_le]
  set m := -Real.log (78 * S.δ) with hm
  have hm0 : 0 ≤ m := by rw [hm, neg_nonneg]; exact (Real.log_neg h78 h78').le
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hkey : C.mesh N / S.ell ≤ 1 / b := by
    rw [div_le_div_iff₀ S.ell_pos hbpos]; linarith
  refine ⟨ι, μ, j0, hμ0, hmax, hpos, ?_, ?_, ?_⟩
  · -- the n-th power sum is the public normalizer (O-G11)
    have h := hsum n (by omega)
    have hv : (![n, n, n, n] : Fin 4 → ℕ) =
        fun _ => ((C.period p * C.denominator N : ℕ+) : ℕ) := by
      funext i; fin_cases i <;> simp [n, side]
    rw [hv, ← public_normalizer_eq_Zq g (C.period p * C.denominator N) C] at h
    exact h
  · intro j hj
    have hpow := hrat j hj
    have hle : μ j / μ j0 ≤ Real.exp (-m / b) := by
      by_contra hlt
      push_neg at hlt
      have : Real.exp (-m / b) ^ b < (μ j / μ j0) ^ b :=
        pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by omega)
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hbpos.ne', hm, neg_neg,
        Real.exp_log h78] at this
      linarith
    refine hle.trans (Real.exp_le_exp.2 ?_)
    have : C.mesh N * (m / S.ell) ≤ m / b := by
      have := mul_le_mul_of_nonneg_left hkey hm0
      calc C.mesh N * (m / S.ell) = m * (C.mesh N / S.ell) := by ring
        _ ≤ m * (1 / b) := this
        _ = m / b := by ring
    linarith [show -m / (b : ℝ) = -(m / b) by ring]
  · have h := hX n hkn
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
    have hE := mesh_mul_side C N p
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have : (m / S.ell) * (C.period p).val ≤ m * n / b := by
      rw [← hE]
      have := mul_le_mul_of_nonneg_left hkey (mul_nonneg hm0 hn0)
      calc m / S.ell * (C.mesh N * n) = m * n * (C.mesh N / S.ell) := by ring
        _ ≤ m * n * (1 / b) := this
        _ = m * n / b := by ring
    have e : -(-Real.log (78 * S.δ)) * (n : ℝ) / b = -(m * n / b) := by rw [hm]; ring
    rw [e]
    linarith

end YangMillsMassGap.SeedPublic
