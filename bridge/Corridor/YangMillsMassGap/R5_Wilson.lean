import YangMillsMassGap.R5_HS
import YangMillsMassGap.LatticeSymm
import YangMillsMassGap.G5C2_EigenTrace

/-!
# The Wilson free energy of rectangular tori satisfies the transfer hypotheses of Lemma R′

* `QTorus N = Π_μ ℤ/N_μ`, the rectangular 4D torus with side vector `N`, and `Zq β N` its
  partition function (set to `1` if a side vanishes).
* `Zq_perm`: `Zq β (N ∘ π) = Zq β N` for every permutation `π` of the axes
  (`LSymm.partition_eq_of_iso`).
* `partition_rtorus_eq_Zq`: the time-sliced torus `RTorus n S` of the R5 files is `QTorus (n, S)`.
* `transferOp_eigen_trace`, `partition_eq_eigen_sum`: for the transfer operator of the
  rectangular slice `S`, `tr T^(m+2) = Σ μᵢ^(m+2)`, `Z(RTorus (m+2) S) = Σ μᵢ^(m+2)`, with `μ ≥ 0`
  and largest entry `μ j0 = ‖T‖ > 0`.
* `ordSpectralRep_wilson`: `F a b c d = log Z_β((ℤ/a)×(ℤ/b)×(ℤ/c)×(ℤ/d))` satisfies
  `RPrime.OrdSpectralRep` (all sides `≥ 2`).
* `lema_R_prime_wilson`: Lemma R′ for the SU(2) Wilson action, with only the rectangular seed and
  the spectral form on the family torus as hypotheses.

No mass gap is assumed: the seed is a hypothesis.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
  YangMillsMassGap.EigenBasis

namespace YangMillsMassGap.R5
variable {dG : ℕ} {G : YangMillsMassGap.G5A.UGroup dG}

local notation "SU2" => G.carrier

local notation "partition" => YangMillsMassGap.G5B.partitionG G

local notation "transferOp" => YangMillsMassGap.R5.transferOpG G

local notation "kpow" => YangMillsMassGap.R5.kpowG G

local notation "sHaar" => YangMillsMassGap.R5.sHaarG G


/-! ## Rectangular tori with a side vector -/

/-- The rectangular 4D torus `Π_μ ℤ/N_μ`. -/
abbrev QTorus (N : Fin 4 → ℕ) := (μ : Fin 4) → ZMod (N μ)

def qshift {N : Fin 4 → ℕ} (x : QTorus N) (μ : Fin 4) : QTorus N :=
  fun ν => x ν + if ν = μ then 1 else 0

instance instLattice4DQTorus (N : Fin 4 → ℕ) : Lattice4D (QTorus N) where
  shift := qshift
  shift_comm x μ ν := by
    funext i
    simp only [qshift]
    abel

theorem shift_qtorus {N : Fin 4 → ℕ} (x : QTorus N) (μ : Fin 4) :
    Lattice4D.shift x μ = qshift x μ := rfl

/-- Relabelling the axes by a permutation `π`. -/
def qperm (N : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) : QTorus N ≃ QTorus (N ∘ π) :=
  Equiv.piCongrLeft' (fun μ => ZMod (N μ)) π.symm

theorem qperm_apply (N : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) (x : QTorus N) (μ : Fin 4) :
    qperm N π x μ = x (π μ) := rfl

theorem qperm_shift (N : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) (x : QTorus N) (μ : Fin 4) :
    qperm N π (Lattice4D.shift x μ) = Lattice4D.shift (qperm N π x) (π.symm μ) := by
  funext ν
  simp only [shift_qtorus, qshift, qperm_apply]
  congr 1
  by_cases h : π ν = μ
  · have h' : ν = π.symm μ := by rw [← h]; simp
    (simp [h']; rfl)
  · have h' : ν ≠ π.symm μ := by intro e; apply h; rw [e]; simp
    (simp [h, h']; rfl)

variable (G) in
/-- Partition function of `QTorus N` (`1` if some side vanishes). -/
def ZqG (β : ℝ) (N : Fin 4 → ℕ) : ℝ :=
  if h : ∀ μ, 0 < N μ then
    haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    (YangMillsMassGap.G5B.partitionG G (Site := QTorus N)) β
  else 1

local notation "Zq" => ZqG G

theorem Zq_eq (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Zq β N = (YangMillsMassGap.G5B.partitionG G (Site := QTorus N)) β := by
  have h : ∀ μ, 0 < N μ := fun μ => Nat.pos_of_ne_zero (NeZero.ne _)
  rw [ZqG, dif_pos h]

/-- **Permutation symmetry**: `Z(N ∘ π) = Z(N)`. -/
theorem Zq_perm (β : ℝ) (N : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) : Zq β (N ∘ π) = Zq β N := by
  by_cases h : ∀ μ, 0 < N μ
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    haveI : ∀ μ, NeZero ((N ∘ π) μ) := fun μ => ⟨(h (π μ)).ne'⟩
    rw [Zq_eq, Zq_eq]
    exact (LSymm.partition_eq_of_iso (qperm N π) π.symm (qperm_shift N π) β).symm
  · have h' : ¬ ∀ μ, 0 < (N ∘ π) μ := by
      intro h2; apply h; intro μ
      have := h2 (π.symm μ); simpa using this
    rw [ZqG, ZqG, dif_neg h, dif_neg h']

/-! ## The time-sliced torus is a `QTorus` -/

variable {n : ℕ} [NeZero n] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

instance neZero_cons : ∀ μ, NeZero ((Fin.cons n S : Fin 4 → ℕ) μ) := fun μ => by
  induction μ using Fin.cases with
  | zero => simpa using (inferInstance : NeZero n)
  | succ k => simpa using (inferInstance : NeZero (S k))

/-- `RTorus n S ≃ QTorus (n, S)`. -/
def rq (n : ℕ) (S : Fin 3 → ℕ) : RTorus n S ≃ QTorus (Fin.cons n S : Fin 4 → ℕ) where
  toFun x := Fin.cons (α := fun μ => ZMod ((Fin.cons n S : Fin 4 → ℕ) μ)) x.1 x.2
  invFun q := (q 0, fun k => q k.succ)
  left_inv x := by
    obtain ⟨t, y⟩ := x
    simp only [Fin.cons_zero, Fin.cons_succ]
  right_inv q := by
    funext μ
    induction μ using Fin.cases with
    | zero => simp only [Fin.cons_zero]
    | succ k => simp only [Fin.cons_succ]

omit [NeZero n] in
theorem rq_shift (x : RTorus n S) (μ : Fin 4) :
    rq n S (Lattice4D.shift x μ) = Lattice4D.shift (rq n S x) ((Equiv.refl (Fin 4)) μ) := by
  obtain ⟨t, y⟩ := x
  funext ν
  show (rq n S (rshift (t, y) μ)) ν = qshift (rq n S (t, y)) μ ν
  induction μ using Fin.cases with
  | zero =>
    induction ν using Fin.cases with
    | zero =>
      simp only [rq, rshift, qshift, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cons_zero, if_true]
      rfl
    | succ j =>
      simp only [rq, rshift, qshift, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cons_succ,
        Fin.succ_ne_zero j, if_false, add_zero]
  | succ k =>
    induction ν using Fin.cases with
    | zero =>
      simp only [rq, rshift, qshift, Equiv.coe_fn_mk, Fin.cases_succ, Fin.cons_zero,
        (Fin.succ_ne_zero k).symm, if_false, add_zero]
    | succ j =>
      simp only [rq, rshift, qshift, sshift, Equiv.coe_fn_mk, Fin.cases_succ, Fin.cons_succ,
        Fin.succ_inj]
      rfl

theorem partition_rtorus_eq_Zq (β : ℝ) :
    (YangMillsMassGap.G5B.partitionG G (Site := RTorus n S)) β = Zq β (Fin.cons n S : Fin 4 → ℕ) := by
  rw [Zq_eq]
  exact LSymm.partition_eq_of_iso (rq n S) (Equiv.refl _) rq_shift β

/-! ## Spectrum of the rectangular transfer operator -/

/-- **`tr T^(m+2) = Σ μᵢ^(m+2)`** for the transfer operator of the rectangular slice `S`. -/
theorem transferOp_eigen_trace {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧
      μ j0 = ‖(YangMillsMassGap.R5.transferOpG G (S := S)) hβ‖ ∧ 0 < μ j0 ∧
      ∀ m : ℕ, HasSum (fun i => μ i ^ (m + 2)) (∫ a, kpow β (m + 1) (a, a) ∂((YangMillsMassGap.R5.sHaarG G (S := S)))) := by
  obtain ⟨ι, b, μ, h0, hle, hb⟩ := exists_pos_eigen_hilbertBasis ((YangMillsMassGap.R5.transferOpG G (S := S)) hβ)
    (transferOp_isCompactOperator hβ) (transferOp_isPositive hβ)
  obtain ⟨hlam, e, he1, he, -, -⟩ := transferOp_spectral_gap (S := S) hβ
  have he0 : e ≠ 0 := by
    intro h; rw [h, norm_zero] at he1; exact zero_ne_one he1
  obtain ⟨j0, hj0⟩ := exists_index_of_eigen _ (transferOp_isSymmetric hβ) b μ hb he0 he
  refine ⟨ι, μ, j0, h0, fun i => hj0 ▸ hle i, hj0, hj0 ▸ hlam, fun m => ?_⟩
  have hn : ∀ i, inner ℂ (b i) (b i) = 1 := fun i => by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hs := hasSum_trace_transferOp_pow hβ b m
  have hf : (fun i => inner ℂ (b i) ((((YangMillsMassGap.R5.transferOpG G (S := S)) hβ) ^ (m + 2)) (b i))) =
      fun i => ((μ i ^ (m + 2) : ℝ) : ℂ) := by
    funext i
    rw [pow_apply_eigen _ (hb i), inner_smul_right, hn i, mul_one]
    push_cast; rfl
  rw [hf] at hs
  exact Complex.hasSum_ofReal.1 hs

omit [NeZero n] in
/-- **`Z_β(RTorus (m+2) S) = Σ μᵢ^(m+2)`**, with `μ` depending only on the slice `S`. -/
theorem partition_eq_eigen_sum {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧
      μ j0 = ‖(YangMillsMassGap.R5.transferOpG G (S := S)) hβ‖ ∧ 0 < μ j0 ∧
      ∀ m : ℕ, HasSum (fun i => μ i ^ (m + 2)) ((YangMillsMassGap.G5B.partitionG G (Site := RTorus (m + 2) S)) β) := by
  obtain ⟨ι, μ, j0, h0, hmax, hj0, hpos, hs⟩ := transferOp_eigen_trace (S := S) hβ
  refine ⟨ι, μ, j0, h0, hmax, hj0, hpos, fun m => ?_⟩
  rw [partition_eq_trace (n := m + 1) hβ]
  exact hs m

/-! ## The Wilson free energy and the transfer hypotheses of Lemma R′ -/

variable (G) in
/-- `F_β(a, b, c, d) = log Z_β((ℤ/a) × (ℤ/b) × (ℤ/c) × (ℤ/d))`. -/
def FwG (β : ℝ) (a b c d : ℕ) : ℝ := Real.log (Zq β ![a, b, c, d])

local notation "Fw" => FwG G

omit [NeZero n] [∀ k, NeZero (S k)] in
theorem vec_cons_eq (t b c d : ℕ) : (![t, b, c, d] : Fin 4 → ℕ) = Fin.cons t ![b, c, d] := rfl

/-- The eigenvalue family of the slice `(b, c, d)`: `Z(t, b, c, d) = Σ μᵢᵗ` for every `t ≥ 2`. -/
theorem eigen_family {β : ℝ} (hβ : 0 ≤ β) {b c d : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
      ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (Zq β ![t, b, c, d]) := by
  haveI : ∀ k, NeZero ((![b, c, d] : Fin 3 → ℕ) k) := fun k => by
    fin_cases k
    · exact ⟨by simp; omega⟩
    · exact ⟨by simp; omega⟩
    · exact ⟨by simp; omega⟩
  obtain ⟨ι, μ, j0, h0, hmax, -, hpos, hs⟩ := partition_eq_eigen_sum (S := ![b, c, d]) hβ
  refine ⟨ι, μ, j0, h0, hmax, hpos, fun t ht => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  rw [vec_cons_eq, ← partition_rtorus_eq_Zq]
  exact hs m

/-- Time direction: `t ↦ F(t, b, c, d)` is an ordered positive trace for `b, c, d ≥ 2`. -/
theorem ordTraceRep_time {β : ℝ} (hβ : 0 ≤ β) {b c d : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    RPrime.OrdTraceRep (fun t => Fw β t b c d) := by
  obtain ⟨ι, μ, j0, h0, hmax, hpos, key⟩ := eigen_family hβ hb hc hd
  exact ⟨ι, μ, j0, h0, hmax, hpos, fun t ht => (key t ht).summable,
    fun t ht => by unfold FwG; rw [(key t ht).tsum_eq]⟩

omit [NeZero n] [∀ k, NeZero (S k)] in
theorem Fw_swap1 (β : ℝ) (a t c d : ℕ) : Fw β a t c d = Fw β t a c d := by
  unfold FwG
  congr 1
  rw [← Zq_perm β ![t, a, c, d] (Equiv.swap 0 1)]
  congr 1
  funext μ; fin_cases μ <;> rfl

omit [NeZero n] [∀ k, NeZero (S k)] in
theorem Fw_swap2 (β : ℝ) (a b t d : ℕ) : Fw β a b t d = Fw β t b a d := by
  unfold FwG
  congr 1
  rw [← Zq_perm β ![t, b, a, d] (Equiv.swap 0 2)]
  congr 1
  funext μ; fin_cases μ <;> rfl

omit [NeZero n] [∀ k, NeZero (S k)] in
theorem Fw_swap3 (β : ℝ) (a b c t : ℕ) : Fw β a b c t = Fw β t b c a := by
  unfold FwG
  congr 1
  rw [← Zq_perm β ![t, b, c, a] (Equiv.swap 0 3)]
  congr 1
  funext μ; fin_cases μ <;> rfl

omit [NeZero n] [∀ k, NeZero (S k)] in
/-- **The Wilson free energy satisfies the transfer hypotheses of Lemma R′** in all four
directions (sides `≥ 2`). -/
theorem ordSpectralRep_wilson {β : ℝ} (hβ : 0 ≤ β) : RPrime.OrdSpectralRep (Fw β) where
  r0 b c d hb hc hd := ordTraceRep_time hβ hb hc hd
  r1 a c d ha hc hd := by
    have := ordTraceRep_time (G := G) hβ ha hc hd
    simpa only [Fw_swap1 β a] using this
  r2 a b d ha hb hd := by
    have := ordTraceRep_time (G := G) hβ hb ha hd
    simpa only [Fw_swap2 β a b] using this
  r3 a b c ha hb hc := by
    have := ordTraceRep_time (G := G) hβ hb hc ha
    simpa only [Fw_swap3 β a b c] using this

omit [NeZero n] [∀ k, NeZero (S k)] in
/-- **Lemma R′ for the SU(2) Wilson action.** The E8 hypotheses and the monotonicity of the free
energy per site are now derived from the transfer structure of the Wilson measure on rectangular
tori. Remaining hypotheses: the rectangular seed `δᵢ(b₀) ≤ δ` and the spectral form of
`F(t, n, n, n)` on the family torus. -/
theorem lema_R_prime_wilson {β : ℝ} (hβ : 0 ≤ β) {b₀ n : ℕ} (hb₀ : 2 ≤ b₀)
    (hn : 2 * b₀ ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.008)
    (h0 : E8.seed0 (Fw β) b₀ ≤ δ) (h1 : E8.seed1 (Fw β) b₀ ≤ δ) (h2 : E8.seed2 (Fw β) b₀ ≤ δ)
    (h3 : E8.seed3 (Fw β) b₀ ≤ δ)
    {ι : Type*} {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1)
    (hs : ∀ t, 2 ≤ t → Summable (fun j => r j ^ t)) {lam0 : ℝ}
    (hspec : ∀ t, 2 ≤ t → Fw β t n n n = t * Real.log lam0 + Real.log (1 + RPrime.X r t)) :
    (∀ j, r j ^ b₀ ≤ 78 * δ) ∧
      ∃ k : ℕ, 1 ≤ k ∧ 2 ^ k * b₀ ≤ n ∧ n < 2 * (2 ^ k * b₀) ∧
        ∀ t, 2 ^ k * b₀ ≤ t →
          RPrime.X r t ≤ (1 / 39) * Real.exp (-(-Real.log (78 * δ)) * t / b₀) :=
  RPrime.lema_R_prime_transfer (ordSpectralRep_wilson hβ) hb₀ hn hδ0 hδ h0 h1 h2 h3 hr hr1 hs hspec

/-! ## The spectral form on the family torus -/

open scoped Classical in
/-- Excited ratios `r j = μ j / μ j0` (`j ≠ j0`), `r j0 = 0`. -/
def exRatio {ι : Type} (μ : ι → ℝ) (j0 : ι) (j : ι) : ℝ := if j = j0 then 0 else μ j / μ j0

omit [NeZero n] [∀ k, NeZero (S k)] in
/-- **Spectral form**: `log Σ' μᵢᵗ = t log μ_{j0} + log(1 + X t)` with `X t = Σ' rⱼᵗ`. -/
theorem log_tsum_eq_spectral {ι : Type} {μ : ι → ℝ} {j0 : ι} (h0 : ∀ i, 0 ≤ μ i)
    (hpos : 0 < μ j0) {t : ℕ} (ht : 1 ≤ t) (hs : Summable (fun i => μ i ^ t)) :
    Real.log (∑' i, μ i ^ t) = t * Real.log (μ j0) + Real.log (1 + RPrime.X (exRatio μ j0) t) := by
  classical
  have hsplit := hs.tsum_eq_add_tsum_ite j0
  have hterm : (fun j => exRatio μ j0 j ^ t) =
      fun j => (if j = j0 then 0 else μ j ^ t) / μ j0 ^ t := by
    funext j
    unfold exRatio
    split_ifs
    · rw [zero_pow (by omega), zero_div]
    · rw [div_pow]
  have hX : RPrime.X (exRatio μ j0) t = (∑' j, if j = j0 then 0 else μ j ^ t) / μ j0 ^ t := by
    unfold RPrime.X
    rw [hterm, tsum_div_const]
  have hpt : 0 < μ j0 ^ t := pow_pos hpos t
  have hrest : 0 ≤ ∑' j, (if j = j0 then 0 else μ j ^ t) :=
    tsum_nonneg fun j => by split_ifs <;> simp [pow_nonneg (h0 j)]
  have e : ∑' i, μ i ^ t = μ j0 ^ t * (1 + RPrime.X (exRatio μ j0) t) := by
    rw [hsplit, hX, mul_add, mul_one, mul_div_cancel₀ _ hpt.ne']
  have h1 : 0 < 1 + RPrime.X (exRatio μ j0) t := by
    rw [hX]; have := div_nonneg hrest hpt.le; linarith
  rw [e, Real.log_mul hpt.ne' h1.ne', Real.log_pow]

omit [NeZero n] [∀ k, NeZero (S k)] in
/-- **Lemma R′ for the SU(2) Wilson action, with only the seed as hypothesis.** Let `μ` be the
spectrum (with multiplicity, in an eigenbasis) of the transfer operator of the spatial torus
`(ℤ/n)³`, with top eigenvalue `μ j0`, so that `Z_β((ℤ/t) × (ℤ/n)³) = Σ μᵢᵗ`. If the rectangular
seeds at scale `b₀ ≥ 2` are `≤ δ ≤ 0.008` and `n ≥ 2 b₀`, then every excited ratio satisfies
`(μⱼ/μ_{j0})^{b₀} ≤ 78 δ`, and the excited weight `X t = Σ_{j ≠ j0} (μⱼ/μ_{j0})ᵗ` decays like
`(1/39) e^{−μ t/b₀}`, `μ = −log(78 δ)`, for `t ≥ 2^k b₀`. -/
theorem lema_R_prime_wilson_seed {β : ℝ} (hβ : 0 ≤ β) {b₀ n : ℕ} (hb₀ : 2 ≤ b₀)
    (hn : 2 * b₀ ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.008)
    (h0 : E8.seed0 (Fw β) b₀ ≤ δ) (h1 : E8.seed1 (Fw β) b₀ ≤ δ) (h2 : E8.seed2 (Fw β) b₀ ≤ δ)
    (h3 : E8.seed3 (Fw β) b₀ ≤ δ) :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
      (∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (Zq β ![t, n, n, n])) ∧
      (∀ j, j ≠ j0 → (μ j / μ j0) ^ b₀ ≤ 78 * δ) ∧
      ∃ k : ℕ, 1 ≤ k ∧ 2 ^ k * b₀ ≤ n ∧ n < 2 * (2 ^ k * b₀) ∧
        ∀ t, 2 ^ k * b₀ ≤ t →
          RPrime.X (exRatio μ j0) t ≤ (1 / 39) * Real.exp (-(-Real.log (78 * δ)) * t / b₀) := by
  classical
  have hn2 : 2 ≤ n := by omega
  obtain ⟨ι, μ, j0, hμ0, hmax, hpos, key⟩ := eigen_family hβ hn2 hn2 hn2
  have hr : ∀ j, 0 ≤ exRatio μ j0 j := fun j => by
    unfold exRatio; split_ifs
    · exact le_rfl
    · exact div_nonneg (hμ0 j) hpos.le
  have hr1 : ∀ j, exRatio μ j0 j ≤ 1 := fun j => by
    unfold exRatio; split_ifs
    · exact zero_le_one
    · exact (div_le_one hpos).2 (hmax j)
  have hs : ∀ t, 2 ≤ t → Summable (fun j => exRatio μ j0 j ^ t) := by
    intro t ht
    refine Summable.of_nonneg_of_le (fun j => pow_nonneg (hr j) t) (fun j => ?_)
      ((key t ht).summable.div_const (μ j0 ^ t))
    unfold exRatio; split_ifs
    · rw [zero_pow (by omega)]; exact div_nonneg (pow_nonneg (hμ0 j) t) (pow_pos hpos t).le
    · rw [div_pow]
  have hspec : ∀ t, 2 ≤ t →
      Fw β t n n n = t * Real.log (μ j0) + Real.log (1 + RPrime.X (exRatio μ j0) t) := by
    intro t ht
    unfold FwG
    rw [← (key t ht).tsum_eq]
    exact log_tsum_eq_spectral hμ0 hpos (by omega) (key t ht).summable
  obtain ⟨hi, hk⟩ := lema_R_prime_wilson hβ hb₀ hn hδ0 hδ h0 h1 h2 h3 hr hr1 hs hspec
  refine ⟨ι, μ, j0, hμ0, hmax, hpos, key, fun j hj => ?_, hk⟩
  have := hi j
  unfold exRatio at this
  rwa [if_neg hj] at this

/-- **SU(2) case** of `lema_R_prime_wilson_seed` (`G = UGroup.su2`, `d = 2`): the statement of the
original SU(2) corridor, recovered from the general gauge-group version. -/
theorem lema_R_prime_wilson_seed_su2 {β : ℝ} (hβ : 0 ≤ β) {b₀ n : ℕ} (hb₀ : 2 ≤ b₀)
    (hn : 2 * b₀ ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.008)
    (h0 : E8.seed0 (FwG UGroup.su2 β) b₀ ≤ δ) (h1 : E8.seed1 (FwG UGroup.su2 β) b₀ ≤ δ) (h2 : E8.seed2 (FwG UGroup.su2 β) b₀ ≤ δ)
    (h3 : E8.seed3 (FwG UGroup.su2 β) b₀ ≤ δ) :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
      (∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (ZqG UGroup.su2 β ![t, n, n, n])) ∧
      (∀ j, j ≠ j0 → (μ j / μ j0) ^ b₀ ≤ 78 * δ) ∧
      ∃ k : ℕ, 1 ≤ k ∧ 2 ^ k * b₀ ≤ n ∧ n < 2 * (2 ^ k * b₀) ∧
        ∀ t, 2 ^ k * b₀ ≤ t →
          RPrime.X (exRatio μ j0) t ≤ (1 / 39) * Real.exp (-(-Real.log (78 * δ)) * t / b₀) :=
  lema_R_prime_wilson_seed (G := UGroup.su2) hβ hb₀ hn hδ0 hδ h0 h1 h2 h3

end YangMillsMassGap.R5
