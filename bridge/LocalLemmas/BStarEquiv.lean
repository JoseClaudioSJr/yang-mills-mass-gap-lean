import YangMillsMassGap.R5_Wilson
import SylInd

/-!
# BSTAR-EQUIV-01: the rectangular seed and hypothesis (B*) of 4Y-M, version 1

Source of (B*): D. Bhattacharjee et al., *The Yang–Mills mass gap from one bound at one scale*,
Preprints 202611.1282, **version 1** (posted 12 Nov 2026), Section 1.4 and Theorem 7.56. The
conventions were read in the PDF that the authors committed on 12 Nov 2026 (`anaxia-research/4Y-M`,
commit `857591f`, sha256 `8b35a463…d81b`; their own release label is v5.0.0, which is not the
version 5 of the preprint). See `README.md` for what was and was not compared. Nothing here is
about later versions of the preprint.

(B*) there: `T₀ ≥ 3` is an integer; `Z_s(T)` is the partition function of the torus `s × ℤ/T`
divided by the `T`-th power of the leading eigenvalue of the transfer matrix of `s`; and
`log Z_s(T₀) ≤ γ V(s)` for every spatial torus `s` with all sides in `[2T₀, 48T₀)`, where
`2γ(96T₀)³ ≤ 1/20`. The definition `BStarV1` does not record `T₀ ≥ 3` nor `0 ≤ γ`: the first
implication therefore holds under a weaker hypothesis, and the converse produces `γ > 0` and
`T₀ ≥ 64`. Their coupling is normalised differently from ours; every statement below is at
one fixed coupling `β ≥ 0`, so this does not matter.

* `defect_rect_le_dyadic_sum` (geometric lemma, any aspect ratio, finite sum).
* `bstar_v1_implies_seed`: (B*) at `T` ⇒ the four rectangular defects at `T` are `≤ 0.008`.
* `seed_implies_bstar_v1_scale32`: defects `≤ 0.008` at `L ≥ 2` ⇒ (B*) at `32 L`.
* `relaxed_seed_implies_bstar_v1`: defects `≤ 0.058` at `L ≥ 256` ⇒ (B*) at `17920 L = 32·560·L`
  (uses SYLforge's purity theorem, `Syl.purity_abstract`).

**Unconditional**: these implications, for every gauge group `G : UGroup d` and every `β ≥ 0`.
**Not proved here, and open at weak coupling**: the seed and (B*) themselves.
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace LocalLemmas.BStar

open YangMillsMassGap YangMillsMassGap.E8 YangMillsMassGap.RPrime

/-! ## 1. The geometric lemma -/

variable {F : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- One dyadic step of the free energy per site: `f(L⁴) − f((2L)⁴) = D(L)/(16 L⁴)`. -/
theorem fsite_sub_double (F : ℕ → ℕ → ℕ → ℕ → ℝ) {L : ℕ} (hL : 0 < L) :
    fsite F L L L L - fsite F (2 * L) (2 * L) (2 * L) (2 * L)
      = Ddef F L / (16 * (L : ℝ) ^ 4) := by
  have h : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold fsite Ddef
  push_cast
  field_simp
  ring

/-- Telescoped form: `f(T⁴) − f((2^m T)⁴) = (16 T⁴)⁻¹ Σ_{j<m} D(2^j T)/16^j`. -/
theorem fsite_telescope (F : ℕ → ℕ → ℕ → ℕ → ℝ) {T : ℕ} (hT : 0 < T) (m : ℕ) :
    fsite F T T T T - fsite F (2 ^ m * T) (2 ^ m * T) (2 ^ m * T) (2 ^ m * T)
      = (∑ j ∈ range m, Ddef F (2 ^ j * T) / 16 ^ j) / (16 * (T : ℝ) ^ 4) := by
  have h : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := fsite_sub_double F (L := 2 ^ m * T) (by positivity)
    have e : 2 ^ (m + 1) * T = 2 * (2 ^ m * T) := by ring
    rw [sum_range_succ, add_div, ← ih, e]
    have h2 : Ddef F (2 ^ m * T) / (16 * ((2 ^ m * T : ℕ) : ℝ) ^ 4)
        = Ddef F (2 ^ m * T) / 16 ^ m / (16 * (T : ℝ) ^ 4) := by
      have : (16 : ℝ) ^ m = (2 ^ m) ^ 4 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this]; push_cast; field_simp
    rw [← h2, ← h1]; ring

/-- **Geometric lemma, arbitrary proportions.** If the free energy per site is non-increasing in
each side, then for `T ≥ 2` and sides `b, c, d ∈ [T, 2^m T]`,
`2F(T,b,c,d) − F(2T,b,c,d) ≤ (bcd / 8T³) · Σ_{j<m} D(2^j T)/16^j`. -/
theorem defect_rect_le_dyadic_sum (hm : MonoSite F) {T m b c d : ℕ} (hT : 2 ≤ T) (h1 : 1 ≤ m)
    (hb : T ≤ b) (hb' : b ≤ 2 ^ m * T) (hc : T ≤ c) (hc' : c ≤ 2 ^ m * T)
    (hd : T ≤ d) (hd' : d ≤ 2 ^ m * T) :
    2 * F T b c d - F (2 * T) b c d
      ≤ ((b : ℝ) * c * d) / (8 * (T : ℝ) ^ 3) *
          ∑ j ∈ range m, Ddef F (2 ^ j * T) / 16 ^ j := by
  have hT0 : 0 < T := by omega
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT0
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hcR : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h2N : 2 * T ≤ 2 ^ m * T := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h1
    exact Nat.mul_le_mul_right T (by simpa using this)
  have b2 : 2 ≤ b := by omega
  have c2 : 2 ≤ c := by omega
  have d2 : 2 ≤ d := by omega
  have t2 : 2 ≤ 2 * T := by omega
  set N := 2 ^ m * T with hN
  have n2 : 2 ≤ N := by omega
  have hA : fsite F T b c d ≤ fsite F T T T T :=
    (hm.m1 T T b c d hT hT hb c2 d2).trans
      ((hm.m2 T T T c d hT hT hT hc d2).trans (hm.m3 T T T T d hT hT hT hT hd))
  have hB : fsite F N N N N ≤ fsite F (2 * T) b c d :=
    (hm.m0 (2 * T) N N N N t2 h2N n2 n2 n2).trans
      ((hm.m3 (2 * T) N N d N t2 n2 n2 d2 hd').trans
        ((hm.m2 (2 * T) N c N d t2 n2 c2 hc' d2).trans (hm.m1 (2 * T) b N c d t2 b2 hb' c2 d2)))
  have ht := fsite_telescope F hT0 m
  rw [← hN] at ht
  have e1 := F_eq_fsite F hT0 (by omega : 0 < b) (by omega : 0 < c) (by omega : 0 < d)
  have e2 := F_eq_fsite F (by omega : 0 < 2 * T) (by omega : 0 < b) (by omega : 0 < c)
    (by omega : 0 < d)
  have hV : (0 : ℝ) < 2 * (T : ℝ) * (b * c * d) := by positivity
  calc 2 * F T b c d - F (2 * T) b c d
      = 2 * (T : ℝ) * (b * c * d) * (fsite F T b c d - fsite F (2 * T) b c d) := by
        rw [e1, e2]; push_cast; ring
    _ ≤ 2 * (T : ℝ) * (b * c * d) * (fsite F T T T T - fsite F N N N N) :=
        mul_le_mul_of_nonneg_left (by linarith) hV.le
    _ = _ := by rw [ht]; field_simp; ring

/-! ## 2. Iterating the seed: `D(2^{j+1} L)` is tiny -/

/-- From four rectangular defects `≤ 0.008` at `L ≥ 2`: `78·D(2^{n+1}L) ≤ (78²·0.008²)^{2^n}`. -/
theorem cubic_after_seed (h : Hyp2 F) {L : ℕ} (hL : 2 ≤ L)
    (h0 : seed0 F L ≤ 0.008) (h1 : seed1 F L ≤ 0.008) (h2 : seed2 F L ≤ 0.008)
    (h3 : seed3 F L ≤ 0.008) (n : ℕ) :
    78 * Ddef F (2 ^ n * (2 * L)) ≤ (0.389376 : ℝ) ^ (2 ^ n) := by
  have hs := E8_step2 h L hL le_rfl h0 h1 h2 h3
  have h2L : 2 ≤ 2 * L := by omega
  have hn := D_nonneg2 h (2 * L) h2L
  have hle : Ddef F (2 * L) ≤ 0.008 := hs.trans (by norm_num)
  refine (E8_iterate2 h (2 * L) h2L hle n).trans ?_
  refine pow_le_pow_left₀ (by linarith) ?_ _
  calc 78 * Ddef F (2 * L) ≤ 78 * (78 * 0.008 ^ 2) := by linarith
    _ = 0.389376 := by norm_num

/-- At scale `32 L` and above the cubic defect is at most `4·10⁻⁹`. -/
theorem cubic_scale32 (h : Hyp2 F) {L : ℕ} (hL : 2 ≤ L)
    (h0 : seed0 F L ≤ 0.008) (h1 : seed1 F L ≤ 0.008) (h2 : seed2 F L ≤ 0.008)
    (h3 : seed3 F L ≤ 0.008) (j : ℕ) :
    Ddef F (2 ^ j * (32 * L)) ≤ 4 / 10 ^ 9 := by
  have hc := cubic_after_seed h hL h0 h1 h2 h3 (4 + j)
  have e : 2 ^ (4 + j) * (2 * L) = 2 ^ j * (32 * L) := by rw [pow_add]; ring
  rw [e] at hc
  have h16 : 16 ≤ 2 ^ (4 + j) := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_add_right 4 j)
    simpa using this
  have hp : (0.389376 : ℝ) ^ (2 ^ (4 + j)) ≤ 0.389376 ^ 16 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h16
  have hv : (0.389376 : ℝ) ^ 16 ≤ 78 * (4 / 10 ^ 9) := by norm_num
  linarith

/-! ## 3. The normalised thermal partition function of the Wilson theory -/

section Wilson

open YangMillsMassGap.R5

variable {dG : ℕ} (G : G5A.UGroup dG)

/-- The leading eigenvalue of the transfer matrix of the spatial torus `S`: the operator norm of
the (compact, positive) transfer operator. -/
def leadEig {β : ℝ} (hβ : 0 ≤ β) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] : ℝ :=
  ‖transferOpG G (S := S) hβ‖

/-- `log Z_S(T) = log ( Z(S × ℤ/T) / λ₀(S)^T )`. -/
def logZnorm {β : ℝ} (hβ : 0 ≤ β) (T : ℕ) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] : ℝ :=
  Real.log (ZqG G β ![T, S 0, S 1, S 2] / leadEig G hβ S ^ T)

/-- The volume of the spatial torus. -/
def vol (S : Fin 3 → ℕ) : ℝ := (S 0 : ℝ) * S 1 * S 2

/-- **Hypothesis (B*) of version 1 at the time extent `T`** (`T ≥ 3` is a separate hypothesis of
the source; it is not needed for the implications below). -/
def BStarV1 {β : ℝ} (hβ : 0 ≤ β) (T : ℕ) : Prop :=
  ∃ γ : ℝ, 2 * γ * (96 * (T : ℝ)) ^ 3 ≤ 1 / 20 ∧
    ∀ (S : Fin 3 → ℕ) [∀ k, NeZero (S k)], (∀ k, 2 * T ≤ S k ∧ S k < 48 * T) →
      logZnorm G hβ T S ≤ γ * vol S

/-- The four rectangular defects at scale `L` are at most `δ` (the seed inequality, for one torus
shape in its four orientations). -/
def SeedAt (β : ℝ) (L : ℕ) (δ : ℝ) : Prop :=
  seed0 (FwG G β) L ≤ δ ∧ seed1 (FwG G β) L ≤ δ ∧ seed2 (FwG G β) L ≤ δ ∧ seed3 (FwG G β) L ≤ δ

theorem cons_eq_vec (T : ℕ) (S : Fin 3 → ℕ) :
    (Fin.cons T S : Fin 4 → ℕ) = ![T, S 0, S 1, S 2] := by
  funext i; refine Fin.cases rfl (fun k => ?_) i; fin_cases k <;> rfl

/-- Trace formula with the actual leading eigenvalue. -/
theorem spectral_lead {β : ℝ} (hβ : 0 ≤ β) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧
      μ j0 = leadEig G hβ S ∧ 0 < μ j0 ∧
      ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (ZqG G β ![t, S 0, S 1, S 2]) := by
  obtain ⟨ι, μ, j0, h0, hmax, hj, hpos, hs⟩ := partition_eq_eigen_sum (G := G) (S := S) hβ
  refine ⟨ι, μ, j0, h0, hmax, hj, hpos, fun t ht => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  have := hs m
  rwa [partition_rtorus_eq_Zq, cons_eq_vec] at this

/-- `log Z_S(T) ≤ ψ_S(T) ≤ 2 log Z_S(T)`, `ψ_S(T) = 2F(T,S) − F(2T,S)` (Prop. 7.57 of the source). -/
theorem logZnorm_le_defect_le {β : ℝ} (hβ : 0 ≤ β) {T : ℕ} (hT : 2 ≤ T) (S : Fin 3 → ℕ)
    [∀ k, NeZero (S k)] :
    logZnorm G hβ T S ≤ 2 * FwG G β T (S 0) (S 1) (S 2) - FwG G β (2 * T) (S 0) (S 1) (S 2) ∧
    2 * FwG G β T (S 0) (S 1) (S 2) - FwG G β (2 * T) (S 0) (S 1) (S 2) ≤ 2 * logZnorm G hβ T S := by
  obtain ⟨ι, μ, j0, h0, hmax, hj, hpos, hs⟩ := spectral_lead G hβ S
  have a := hs T hT
  have b := hs (2 * T) (by omega)
  have hZ : 0 < ZqG G β ![T, S 0, S 1, S 2] :=
    lt_of_lt_of_le (pow_pos hpos T) (le_hasSum a j0 fun i _ => pow_nonneg (h0 i) _)
  have hZ2ge : μ j0 ^ (2 * T) ≤ ZqG G β ![2 * T, S 0, S 1, S 2] :=
    le_hasSum b j0 fun i _ => pow_nonneg (h0 i) _
  have hZ2 : 0 < ZqG G β ![2 * T, S 0, S 1, S 2] := lt_of_lt_of_le (pow_pos hpos _) hZ2ge
  have hZ2le : ZqG G β ![2 * T, S 0, S 1, S 2] ≤ μ j0 ^ T * ZqG G β ![T, S 0, S 1, S 2] := by
    refine hasSum_le (fun i => ?_) b (a.mul_left (μ j0 ^ T))
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (hmax i) T) (pow_nonneg (h0 i) T)
  have l1 := Real.log_le_log (pow_pos hpos _) hZ2ge
  have l2 := Real.log_le_log hZ2 hZ2le
  rw [Real.log_mul (pow_pos hpos T).ne' hZ.ne', Real.log_pow] at l2
  rw [Real.log_pow] at l1
  push_cast at l1
  unfold logZnorm FwG
  rw [← hj, Real.log_div hZ.ne' (pow_pos hpos T).ne', Real.log_pow]
  constructor <;> linarith

/-! ## 4. (B*) ⇒ seed, at the same scale -/

/-- By symmetry of the torus the four orientations of the seed box have the same defect. -/
theorem seedAt_of_seed0 {β : ℝ} {L : ℕ} {δ : ℝ} (h : seed0 (FwG G β) L ≤ δ) : SeedAt G β L δ := by
  refine ⟨h, ?_, ?_, ?_⟩
  · unfold seed1; unfold seed0 at h; rwa [Fw_swap1]
  · unfold seed2; unfold seed0 at h; rwa [Fw_swap2]
  · unfold seed3; unfold seed0 at h; rwa [Fw_swap3]

/-- Quantitative form: (B*) at `T ≥ 2` gives defects `≤ 8/(20·96³) < 4.6·10⁻⁷` at `T`. -/
theorem bstar_v1_implies_seed_sharp {β : ℝ} (hβ : 0 ≤ β) {T : ℕ} (hT : 2 ≤ T)
    (h : BStarV1 G hβ T) : SeedAt G β T (8 / (20 * 96 ^ 3)) := by
  obtain ⟨γ, hγ, hB⟩ := h
  haveI : NeZero (2 * T) := ⟨by omega⟩
  have h1 := hB (fun _ => 2 * T) fun _ => ⟨le_rfl, by show 2 * T < 48 * T; omega⟩
  have h2 := (logZnorm_le_defect_le G hβ hT (fun _ : Fin 3 => 2 * T)).2
  refine seedAt_of_seed0 G ?_
  unfold seed0
  have hv : vol (fun _ : Fin 3 => 2 * T) = 8 * (T : ℝ) ^ 3 := by unfold vol; push_cast; ring
  rw [hv] at h1
  have h3 : γ * (T : ℝ) ^ 3 * (2 * 96 ^ 3) ≤ 1 / 20 := by
    calc γ * (T : ℝ) ^ 3 * (2 * 96 ^ 3) = 2 * γ * (96 * (T : ℝ)) ^ 3 := by ring
      _ ≤ 1 / 20 := hγ
  have h4 : γ * (T : ℝ) ^ 3 ≤ 1 / 20 / (2 * 96 ^ 3) := (le_div_iff₀ (by norm_num)).2 h3
  calc _ ≤ 2 * logZnorm G hβ T (fun _ : Fin 3 => 2 * T) := h2
    _ ≤ 16 * (γ * (T : ℝ) ^ 3) := by linarith
    _ ≤ 16 * (1 / 20 / (2 * 96 ^ 3)) := by linarith
    _ = 8 / (20 * 96 ^ 3) := by norm_num

/-- **(B*) of version 1 implies the seed at the same scale**, with threshold `0.008`
(hence also `0.058`). -/
theorem bstar_v1_implies_seed {β : ℝ} (hβ : 0 ≤ β) {T : ℕ} (hT : 2 ≤ T)
    (h : BStarV1 G hβ T) : SeedAt G β T 0.008 := by
  obtain ⟨a, b, c, d⟩ := bstar_v1_implies_seed_sharp G hβ hT h
  have e : (8 / (20 * 96 ^ 3) : ℝ) ≤ 0.008 := by norm_num
  exact ⟨a.trans e, b.trans e, c.trans e, d.trans e⟩

/-! ## 5. Seed ⇒ (B*), at scale `32 L` -/

/-- **The seed at `L ≥ 2` (threshold `0.008`) implies (B*) of version 1 at `T₀ = 32 L`**, for all
aspect ratios allowed there. -/
theorem seed_implies_bstar_v1_scale32 {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L)
    (h : SeedAt G β L 0.008) : BStarV1 G hβ (32 * L) := by
  have hO := ordSpectralRep_wilson (G := G) hβ
  have hH := hyp_of_ordSpectral hO
  have hM := monoSite_of_spectral hO.toSpectralRep
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hD := cubic_scale32 hH hL h0 h1 h2 h3
  set T := 32 * L with hTdef
  have hT : 2 ≤ T := by omega
  have hTR : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  refine ⟨1 / (40 * (96 * (T : ℝ)) ^ 3), ?_, ?_⟩
  · have : (96 * (T : ℝ)) ^ 3 ≠ 0 := by positivity
    refine le_of_eq ?_
    field_simp
    norm_num
  · intro S _ hS
    have r : ∀ k, T ≤ S k ∧ S k ≤ 2 ^ 6 * T := fun k => by
      obtain ⟨p, q⟩ := hS k
      constructor <;> omega
    have hg := defect_rect_le_dyadic_sum hM (m := 6) hT (by norm_num)
      (r 0).1 (r 0).2 (r 1).1 (r 1).2 (r 2).1 (r 2).2
    have hsum : ∑ j ∈ range 6, Ddef (FwG G β) (2 ^ j * T) / 16 ^ j ≤ 24 / 10 ^ 9 := by
      calc ∑ j ∈ range 6, Ddef (FwG G β) (2 ^ j * T) / 16 ^ j
          ≤ ∑ _j ∈ range 6, (4 / 10 ^ 9 : ℝ) := by
            refine sum_le_sum fun j _ => ?_
            refine (div_le_iff₀ (by positivity)).2 ((hD j).trans ?_)
            exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
        _ = 24 / 10 ^ 9 := by norm_num
    have hvol : 0 ≤ vol S := by unfold vol; positivity
    refine (logZnorm_le_defect_le G hβ hT S).1.trans (hg.trans ?_)
    calc ((S 0 : ℝ) * S 1 * S 2) / (8 * (T : ℝ) ^ 3) *
          ∑ j ∈ range 6, Ddef (FwG G β) (2 ^ j * T) / 16 ^ j
        ≤ vol S / (8 * (T : ℝ) ^ 3) * (24 / 10 ^ 9) := by
          unfold vol; exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = vol S / (T : ℝ) ^ 3 * (3 / 10 ^ 9) := by field_simp; ring
      _ ≤ vol S / (T : ℝ) ^ 3 * (1 / (40 * 96 ^ 3)) :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = 1 / (40 * (96 * (T : ℝ)) ^ 3) * vol S := by field_simp

/-! ## 6. The current seed threshold `0.058` -/

/-- The Wilson partition function satisfies the hypotheses of SYLforge's purity theorem. (Same
argument as `SylWilson.symSpec`; repeated so that this file does not import the main bridge.) -/
theorem symSpec {β : ℝ} (hβ : 0 ≤ β) : Syl.SymSpec (fun a b c d => ZqG G β ![a, b, c, d]) where
  s01 a b c d := by
    show ZqG G β _ = ZqG G β _
    rw [← Zq_perm β ![b, a, c, d] (Equiv.swap 0 1)]; congr 1; funext i; fin_cases i <;> rfl
  s12 a b c d := by
    show ZqG G β _ = ZqG G β _
    rw [← Zq_perm β ![a, c, b, d] (Equiv.swap 1 2)]; congr 1; funext i; fin_cases i <;> rfl
  s23 a b c d := by
    show ZqG G β _ = ZqG G β _
    rw [← Zq_perm β ![a, b, d, c] (Equiv.swap 2 3)]; congr 1; funext i; fin_cases i <;> rfl
  spec b c d hb hc hd := by
    obtain ⟨ι, μ, j0, h0, hmax, hpos, key⟩ := eigen_family (G := G) hβ hb hc hd
    exact ⟨ι, μ, j0, h0, hmax, hpos, key⟩

theorem two_exp_neg_le : 2 * Real.exp (-5.6) ≤ 0.008 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.6 by norm_num)
  have h5 : (2.7182818283 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h1.le 5
  have he : Real.exp 5.6 = Real.exp 1 ^ 5 * Real.exp 0.6 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h250 : (250 : ℝ) ≤ Real.exp 5.6 := by
    rw [he]
    have hp : (0 : ℝ) ≤ Real.exp 1 ^ 5 := by positivity
    nlinarith
  rw [Real.exp_neg]
  have : (Real.exp 5.6)⁻¹ ≤ (250 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h250
  linarith [show (250 : ℝ)⁻¹ = 0.004 by norm_num]

/-- Pre-gain (SYLforge): defects `≤ 0.058` at `L ≥ 256` give defects `≤ 0.008` at `560 L`. -/
theorem relaxed_pregain {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 256 ≤ L) (h : SeedAt G β L 0.058) :
    SeedAt G β (560 * L) 0.008 := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hP := Syl.purity_abstract (symSpec G hβ) hL h.1 (560 * L) (by omega)
  refine seedAt_of_seed0 G (hP.trans ?_)
  have hx : ((560 * L : ℕ) : ℝ) / (100 * L) = 5.6 := by push_cast; field_simp; norm_num
  rw [hx]
  exact two_exp_neg_le

/-- **Current seed threshold.** Defects `≤ 0.058` at `L ≥ 256` imply (B*) of version 1 at
`T₀ = 32·560·L = 17920 L`. -/
theorem relaxed_seed_implies_bstar_v1 {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 256 ≤ L)
    (h : SeedAt G β L 0.058) : BStarV1 G hβ (17920 * L) := by
  have := seed_implies_bstar_v1_scale32 G hβ (by omega) (relaxed_pregain G hβ hL h)
  rwa [show 32 * (560 * L) = 17920 * L by ring] at this

end Wilson

end LocalLemmas.BStar

end
