import YangMillsMassGap.G6_Orbit

/-!
# G6.3-D (part 1): the one-dimensional chessboard inequality, abstract form

Slabs are indexed by `ZMod n`, `n` even, `n ≥ 2`. For `a ∈ ZMod n`, the reflection
`ρ_a(j) = 2a − 1 − j` has its planes between slabs `a − 1 | a` and `a + n/2 − 1 | a + n/2`;
its positive half is `P_a = {j : (j − a).val < n/2}`, and `ρ_a` exchanges `P_a` and its complement
(`refl_mem_iff`). For an assignment `h : ZMod n → C` (contents of the slabs):

* `symP a h` keeps `h` on `P_a` and mirrors it onto the complement;
* `symM a h` keeps `h` on the complement and mirrors it onto `P_a`.

**Theorem** (`chess1D`). Let `Ψ ≥ 0` be a functional on assignments satisfying, for every `a` and
`h`, the reflection Cauchy–Schwarz inequality `Ψ(h)² ≤ Ψ(symP a h) · Ψ(symM a h)`. Then
`Ψ(h)^n ≤ ∏_j Ψ(const h_j)`.

Proof (Fröhlich–Israel–Lieb–Simon, maximization argument):
1. *Normalization identity* (`prod_sym`): for every `w`,
   `∏_j w(symP a h)_j · ∏_j w(symM a h)_j = (∏_j w(h_j))²` (each half is counted twice).
2. *A path to a constant* (`hseq_const`): the successive symmetrizations `symP a`, `symP (a+1)`,
   …, `symP (a + n/2 − 1)` turn any `h` into the constant `h(a + n/2 − 1)`; at step `i` the
   positive half only sees `h` on `{a+i, …, a+n/2−1}` (`hseq_spec`).
3. If some `Ψ(const h_j) = 0`, follow the path ending at that value: `Ψ = 0` propagates backwards
   (`Ψ(h)² ≤ 0`), so `Ψ(h) = 0`.
4. Otherwise `Q(k) = Ψ(k)^n / ∏_j Ψ(const k_j)` is defined on the finite set of assignments with
   values among those of `h`; by 1., `Q(k)² ≤ Q(symP a k) Q(symM a k)`, so the maximizers of `Q`
   are closed under every `symP a`; by 2., a constant is a maximizer, and `Q(const) = 1`.

No probability here: this is the combinatorial core of the chessboard estimate, to be applied
direction by direction to `Ψ(g) = Φ(⋃_j copies of g_j)`.
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace YangMillsMassGap.G6.Chess1D

variable {C : Type*} {n : ℕ} [NeZero n]

/-- Keep `h` on the positive half of `ρ_a`, mirror it onto the other half. -/
def symP (a : ZMod n) (h : ZMod n → C) : ZMod n → C :=
  fun j => if (j - a).val < n / 2 then h j else h (2 * a - 1 - j)

/-- Keep `h` on the negative half of `ρ_a`, mirror it onto the positive half. -/
def symM (a : ZMod n) (h : ZMod n → C) : ZMod n → C :=
  fun j => if (j - a).val < n / 2 then h (2 * a - 1 - j) else h j

theorem val_refl (b j : ZMod n) : (2 * b - 1 - j - b).val = n - 1 - (j - b).val := by
  have hs := ZMod.val_lt (j - b)
  have hn := NeZero.pos n
  have e : 2 * b - 1 - j - b = ((n - 1 - (j - b).val : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (show (j - b).val ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega),
      ZMod.natCast_self, ZMod.natCast_zmod_val]
    push_cast
    ring
  rw [e, ZMod.val_natCast_of_lt (show n - 1 - (j - b).val < n by omega)]

/-- **`ρ_b` exchanges the two halves.** -/
theorem refl_mem_iff (hn : n % 2 = 0) (b j : ZMod n) :
    (2 * b - 1 - j - b).val < n / 2 ↔ ¬ (j - b).val < n / 2 := by
  rw [val_refl]
  have := ZMod.val_lt (j - b)
  omega

omit [NeZero n] in
theorem refl_refl (b j : ZMod n) : 2 * b - 1 - (2 * b - 1 - j) = j := by ring

/-! ## 1. Normalization identity -/

/-- **Each half is counted twice**: `∏ w(symP a h) · ∏ w(symM a h) = (∏ w(h))²`. -/
theorem prod_sym (hn : n % 2 = 0) (w : C → ℝ) (a : ZMod n) (h : ZMod n → C) :
    (∏ j, w (symP a h j)) * (∏ j, w (symM a h j)) = (∏ j, w (h j)) ^ 2 := by
  classical
  have reidx : ∀ f : ZMod n → ℝ,
      ∏ j ∈ univ.filter (fun j => ¬ (j - a).val < n / 2), f (2 * a - 1 - j) =
        ∏ j ∈ univ.filter (fun j => (j - a).val < n / 2), f j := fun f =>
    Finset.prod_nbij' (fun j => 2 * a - 1 - j) (fun j => 2 * a - 1 - j)
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (refl_mem_iff hn a j).2 hj)
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        intro hc
        exact ((refl_mem_iff hn a j).1 hc) hj)
      (fun j _ => refl_refl a j) (fun j _ => refl_refl a j) (fun j _ => rfl)
  have reidx' : ∀ f : ZMod n → ℝ,
      ∏ j ∈ univ.filter (fun j => (j - a).val < n / 2), f (2 * a - 1 - j) =
        ∏ j ∈ univ.filter (fun j => ¬ (j - a).val < n / 2), f j := fun f =>
    Finset.prod_nbij' (fun j => 2 * a - 1 - j) (fun j => 2 * a - 1 - j)
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        intro hc
        exact ((refl_mem_iff hn a j).1 hc) hj)
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (refl_mem_iff hn a j).2 hj)
      (fun j _ => refl_refl a j) (fun j _ => refl_refl a j) (fun j _ => rfl)
  have split : ∀ g : ZMod n → ℝ, ∏ j, g j =
      (∏ j ∈ univ.filter (fun j => (j - a).val < n / 2), g j) *
        ∏ j ∈ univ.filter (fun j => ¬ (j - a).val < n / 2), g j :=
    fun g => (Finset.prod_filter_mul_prod_filter_not univ _ g).symm
  have hP : ∏ j, w (symP a h j) =
      (∏ j ∈ univ.filter (fun j => (j - a).val < n / 2), w (h j)) *
        ∏ j ∈ univ.filter (fun j => (j - a).val < n / 2), w (h j) := by
    rw [split]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [symP, if_pos hj]
    · rw [← reidx (fun j => w (h j))]
      refine Finset.prod_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [symP, if_neg hj]
  have hM : ∏ j, w (symM a h j) =
      (∏ j ∈ univ.filter (fun j => ¬ (j - a).val < n / 2), w (h j)) *
        ∏ j ∈ univ.filter (fun j => ¬ (j - a).val < n / 2), w (h j) := by
    rw [split]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← reidx' (fun j => w (h j))]
      refine Finset.prod_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [symM, if_pos hj]
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [symM, if_neg hj]
  rw [hP, hM, split (fun j => w (h j))]
  ring

/-! ## 2. A path of symmetrizations to a constant -/

/-- Successive symmetrizations `symP a`, `symP (a+1)`, … -/
def hseq (a : ZMod n) (h : ZMod n → C) : ℕ → ZMod n → C
  | 0 => h
  | i + 1 => symP (a + i) (hseq a h i)

omit [NeZero n] in
theorem half_add_half (hn : n % 2 = 0) :
    ((n / 2 : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n) = 0 := by
  rw [← Nat.cast_add, show n / 2 + n / 2 = n by omega, ZMod.natCast_self]

omit [NeZero n] in
/-- At step `i`, on its positive half, the configuration only sees `h` on
`{a+i, …, a+n/2−1}`. -/
theorem hseq_spec (hn : n % 2 = 0) (a : ZMod n) (h : ZMod n → C) :
    ∀ i : ℕ, i + 1 ≤ n / 2 → ∀ r : ℕ, i ≤ r → r < i + n / 2 →
      hseq a h i (a + r) = h (a + ((min r (n / 2 - 1) : ℕ) : ZMod n)) := by
  intro i
  induction i with
  | zero =>
    intro _ r _ hr
    show h (a + r) = _
    rw [Nat.min_eq_left (show r ≤ n / 2 - 1 by omega)]
  | succ i ih =>
    intro hi r hr1 hr2
    show symP (a + (i : ZMod n)) (hseq a h i) (a + r) = _
    have hv : (a + (r : ZMod n) - (a + (i : ZMod n))).val = r - i := by
      rw [show a + (r : ZMod n) - (a + (i : ZMod n)) = ((r - i : ℕ) : ZMod n) by
        rw [Nat.cast_sub (show i ≤ r by omega)]
        ring]
      exact ZMod.val_natCast_of_lt (show r - i < n by omega)
    unfold symP
    rw [hv]
    split_ifs with hP
    · rw [ih (by omega) r (by omega) (by omega)]
    · have hr : r = i + n / 2 := by omega
      have e : 2 * (a + (i : ZMod n)) - 1 - (a + (r : ZMod n)) =
          a + ((i + n / 2 - 1 : ℕ) : ZMod n) := by
        rw [hr, Nat.cast_sub (show 1 ≤ i + n / 2 by omega)]
        push_cast
        linear_combination (-1 : ZMod n) * half_add_half hn
      rw [e, ih (by omega) (i + n / 2 - 1) (by omega) (by omega),
        Nat.min_eq_right (show n / 2 - 1 ≤ i + n / 2 - 1 by omega),
        Nat.min_eq_right (show n / 2 - 1 ≤ r by omega)]

theorem hseq_inP (hn : n % 2 = 0) {m : ℕ} (hm : n / 2 = m + 1) (a : ZMod n) (h : ZMod n → C)
    (x : ZMod n) (hx : (x - (a + (m : ZMod n))).val < n / 2) :
    hseq a h m x = h (a + (m : ZMod n)) := by
  obtain ⟨r', hr'1, hr'2⟩ : ∃ r' : ℕ, (r' : ZMod n) = x - (a + (m : ZMod n)) ∧ r' < n / 2 :=
    ⟨_, ZMod.natCast_zmod_val _, hx⟩
  have hx' : x = a + ((m + r' : ℕ) : ZMod n) := by
    rw [Nat.cast_add, hr'1]
    ring
  rw [hx', hseq_spec hn a h m (by omega) (m + r') (by omega) (by omega),
    Nat.min_eq_right (show n / 2 - 1 ≤ m + r' by omega), show n / 2 - 1 = m by omega]

/-- **The path ends at a constant**: after `n/2` symmetrizations, `h` becomes the constant
`h(a + n/2 − 1)`. -/
theorem hseq_const (hn : n % 2 = 0) {m : ℕ} (hm : n / 2 = m + 1) (a : ZMod n)
    (h : ZMod n → C) : hseq a h (m + 1) = fun _ => h (a + (m : ZMod n)) := by
  funext x
  show symP (a + (m : ZMod n)) (hseq a h m) x = h (a + (m : ZMod n))
  unfold symP
  split_ifs with hP
  · exact hseq_inP hn hm a h x hP
  · exact hseq_inP hn hm a h _ ((refl_mem_iff hn _ x).2 hP)

/-! ## 3–4. The chessboard inequality -/

/-- Assignments with values in a finite set, viewed as assignments in `C`. -/
def coeF {V : Finset C} (k : ZMod n → V) : ZMod n → C := fun j => (k j : C)

omit [NeZero n] in
theorem coeF_symP {V : Finset C} (a : ZMod n) (k : ZMod n → V) :
    coeF (symP a k) = symP a (coeF k) := by
  funext j
  unfold coeF symP
  split_ifs <;> rfl

omit [NeZero n] in
theorem coeF_symM {V : Finset C} (a : ZMod n) (k : ZMod n → V) :
    coeF (symM a k) = symM a (coeF k) := by
  funext j
  unfold coeF symM
  split_ifs <;> rfl

/-- The ratio `Ψ(k)^n / ∏_j Ψ(const k_j)`. -/
def Qf (Ψ : (ZMod n → C) → ℝ) {V : Finset C} (k : ZMod n → V) : ℝ :=
  Ψ (coeF k) ^ n / ∏ j, Ψ (fun _ => coeF k j)

/-- **One-dimensional chessboard inequality.** -/
theorem chess1D (hn : n % 2 = 0) (hn2 : 2 ≤ n) (Ψ : (ZMod n → C) → ℝ) (hΨ0 : ∀ g, 0 ≤ Ψ g)
    (hCS : ∀ (a : ZMod n) (g : ZMod n → C), Ψ g ^ 2 ≤ Ψ (symP a g) * Ψ (symM a g))
    (h : ZMod n → C) : Ψ h ^ n ≤ ∏ j, Ψ (fun _ => h j) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, n / 2 = m + 1 := ⟨n / 2 - 1, by omega⟩
  by_cases hz : ∃ j₀, Ψ (fun _ => h j₀) = 0
  · -- a vanishing factor: Ψ(h) = 0 by following the path to that constant
    obtain ⟨j₀, hj₀⟩ := hz
    obtain ⟨a, ha⟩ : ∃ a : ZMod n, a + (m : ZMod n) = j₀ := ⟨j₀ - m, by ring⟩
    have hback : ∀ i, Ψ (hseq a h (i + 1)) = 0 → Ψ (hseq a h i) = 0 := by
      intro i hzi
      have h1 := hCS (a + i) (hseq a h i)
      have h2 : Ψ (symP (a + (i : ZMod n)) (hseq a h i)) = 0 := hzi
      rw [h2, zero_mul] at h1
      exact (pow_eq_zero_iff (n := 2) (by norm_num)).1
        (le_antisymm h1 (sq_nonneg _))
    have hzero : ∀ i, i ≤ m + 1 → Ψ (hseq a h (m + 1 - i)) = 0 := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [Nat.sub_zero, hseq_const hn hm a h, ha]
        exact hj₀
      | succ i ih =>
        intro hi
        have := ih (by omega)
        rw [show m + 1 - i = (m + 1 - (i + 1)) + 1 by omega] at this
        exact hback _ this
    have hΨh : Ψ h = 0 := by
      have := hzero (m + 1) le_rfl
      rwa [Nat.sub_self] at this
    rw [hΨh, zero_pow (by omega)]
    exact Finset.prod_nonneg fun j _ => hΨ0 _
  · -- all factors positive: maximization argument
    push Not at hz
    have hpos : ∀ j, 0 < Ψ (fun _ => h j) := fun j => lt_of_le_of_ne (hΨ0 _) (Ne.symm (hz j))
    set V : Finset C := Finset.univ.image h
    have hwpos : ∀ v : V, 0 < Ψ (fun _ => (v : C)) := fun v => by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 v.2
      rw [← hj]
      exact hpos j
    have hW : ∀ k : ZMod n → V, 0 < ∏ j, Ψ (fun _ => coeF k j) := fun k =>
      Finset.prod_pos fun j _ => hwpos (k j)
    have hQ0 : ∀ k : ZMod n → V, 0 ≤ Qf Ψ k := fun k =>
      div_nonneg (pow_nonneg (hΨ0 _) _) (hW k).le
    -- the ratio is log-midpoint-convex along reflections
    have hQ : ∀ (a : ZMod n) (k : ZMod n → V), Qf Ψ k ^ 2 ≤ Qf Ψ (symP a k) * Qf Ψ (symM a k) := by
      intro a k
      have hcs := hCS a (coeF k)
      have hw : (∏ j, Ψ (fun _ => symP a (coeF k) j)) * (∏ j, Ψ (fun _ => symM a (coeF k) j)) =
          (∏ j, Ψ (fun _ => coeF k j)) ^ 2 := prod_sym hn (fun c => Ψ (fun _ => c)) a (coeF k)
      have hW0 := hW k
      unfold Qf
      rw [coeF_symP, coeF_symM]
      have e1 : (Ψ (coeF k) ^ n / ∏ j, Ψ (fun _ => coeF k j)) ^ 2 =
          (Ψ (coeF k) ^ 2) ^ n / (∏ j, Ψ (fun _ => coeF k j)) ^ 2 := by
        rw [div_pow, ← pow_mul, ← pow_mul, mul_comm]
      have e2 : Ψ (symP a (coeF k)) ^ n / (∏ j, Ψ (fun _ => symP a (coeF k) j)) *
          (Ψ (symM a (coeF k)) ^ n / ∏ j, Ψ (fun _ => symM a (coeF k) j)) =
          (Ψ (symP a (coeF k)) * Ψ (symM a (coeF k))) ^ n /
            ((∏ j, Ψ (fun _ => symP a (coeF k) j)) * ∏ j, Ψ (fun _ => symM a (coeF k) j)) := by
        rw [div_mul_div_comm, mul_pow]
      rw [e1, e2, hw]
      exact (div_le_div_iff_of_pos_right (pow_pos hW0 2)).2
        (pow_le_pow_left₀ (sq_nonneg _) hcs n)
    -- a maximizer
    let k₀ : ZMod n → V := fun j => ⟨h j, Finset.mem_image_of_mem h (Finset.mem_univ j)⟩
    obtain ⟨kstar, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod n → V))
      (Qf Ψ) ⟨k₀, Finset.mem_univ _⟩
    have hle1 : Qf Ψ kstar ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hstar0 : 0 < Qf Ψ kstar := lt_trans one_pos hgt
      -- maximizers are closed under `symP`
      have hclosed : ∀ (a : ZMod n) (k : ZMod n → V), Qf Ψ k = Qf Ψ kstar →
          Qf Ψ (symP a k) = Qf Ψ kstar := by
        intro a k hk
        have h1 := hQ a k
        have hP := hmax (symP a k) (Finset.mem_univ _)
        have hM := hmax (symM a k) (Finset.mem_univ _)
        have hP0 := hQ0 (symP a k)
        rw [hk] at h1
        refine le_antisymm hP ?_
        nlinarith [mul_le_mul_of_nonneg_left hM hP0, hstar0]
      have hpath : ∀ i, Qf Ψ (hseq 0 kstar i) = Qf Ψ kstar := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih => exact hclosed _ _ ih
      have hc := hpath (m + 1)
      rw [hseq_const hn hm 0 kstar] at hc
      have hone : Qf Ψ (fun _ : ZMod n => kstar (0 + (m : ZMod n))) = 1 := by
        simp only [Qf, coeF]
        rw [Finset.prod_const, Finset.card_univ, ZMod.card]
        exact div_self (pow_pos (hwpos _) n).ne'
      rw [hone] at hc
      linarith
    have h0 := (hmax k₀ (Finset.mem_univ _)).trans hle1
    have hcoe : coeF k₀ = h := rfl
    unfold Qf at h0
    rw [hcoe] at h0
    rwa [div_le_one (Finset.prod_pos fun j _ => hpos j)] at h0

end YangMillsMassGap.G6.Chess1D
