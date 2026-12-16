import MassGapBridge.HeatCalculus

/-!
# Phase 2.5, step 3 (part 1): words with letter-by-letter time translations

For a word `u = [(l₀,h₀), …]` and real shifts `c : ℕ → ℝ`, `shiftWord c u` translates the
test of letter `i` by `c i` in time. This file proves the word algebra (adjoints, reversal,
concatenation, global translations) and identifies

`⟨vector(shiftWord c u), U(t e₀) vector(shiftWord c' u')⟩`

with the public `surface` value of the joint test of `adj(u)ʳᵉᵛ ++ u'` translated letter by
letter, i.e. with `extO` at a **real** offset (`inner_shiftWord_eq_extO`). Seed-independent.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open Complex MeasureTheory Filter Topology Set Real YangMills YangMills.Hierarchy
  YangMillsMassGap MassGapBridge.Tube

/-! ## Letter-by-letter translations -/

section Shift

variable {H : HilbertSpace} {Labels : FieldLabels} (B : WightmanTheory H Labels)

/-- Time translation of a test by `t`. -/
def trT (t : ℝ) (h : TestFunction) : TestFunction :=
  B.poincare.onTests (B.poincare.pureTranslation (timeVec t)) h

theorem trT_apply (t : ℝ) (h : TestFunction) (y : Spacetime) :
    trT B t h y = h (y - timeVec t) :=
  onTests_translation B _ _ _

theorem trT_trT (s t : ℝ) (h : TestFunction) : trT B t (trT B s h) = trT B (s + t) h := by
  ext y
  rw [trT_apply, trT_apply, trT_apply, ← timeVec_add, sub_sub, add_comm (timeVec t)]

theorem conj_trT (t : ℝ) (h : TestFunction) :
    conjugateTest (trT B t h) = trT B t (conjugateTest h) := by
  ext y
  simp [conjugateTest, trT_apply]

/-- Translate the test of letter `i` by `c i`. -/
def shiftWord (c : ℕ → ℝ) : List (Labels.carrier × TestFunction) →
    List (Labels.carrier × TestFunction)
  | [] => []
  | a :: u => (a.1, trT B (c 0) a.2) :: shiftWord (fun i => c (i + 1)) u

theorem length_shiftWord (c : ℕ → ℝ) (u : List (Labels.carrier × TestFunction)) :
    (shiftWord B c u).length = u.length := by
  induction u generalizing c with
  | nil => rfl
  | cons a u ih => simp [shiftWord, ih]

theorem getElem_shiftWord (c : ℕ → ℝ) (u : List (Labels.carrier × TestFunction)) (i : ℕ)
    (hi : i < u.length) :
    (shiftWord B c u)[i]'(by rw [length_shiftWord]; exact hi) = ((u[i]).1, trT B (c i) (u[i]).2) := by
  induction u generalizing c i with
  | nil => simp at hi
  | cons a u ih =>
    cases i with
    | zero => simp [shiftWord]
    | succ i =>
      simp only [shiftWord, List.getElem_cons_succ]
      exact ih _ i (by simpa using hi)

theorem shiftWord_congr {c c' : ℕ → ℝ} (u : List (Labels.carrier × TestFunction))
    (h : ∀ i < u.length, c i = c' i) : shiftWord B c u = shiftWord B c' u := by
  apply List.ext_getElem (by simp [length_shiftWord])
  intro i h1 h2
  have hi : i < u.length := by simpa [length_shiftWord] using h1
  simp [getElem_shiftWord B _ u i hi, h i hi]

theorem shiftWord_zero (u : List (Labels.carrier × TestFunction)) :
    shiftWord B (fun _ => 0) u = u := by
  apply List.ext_getElem (length_shiftWord _ _ _)
  intro i h1 h2
  have hi : i < u.length := by simpa [length_shiftWord] using h1
  have h0 : timeVec 0 = 0 := by simp [timeVec]
  have : ∀ h : TestFunction, trT B 0 h = h := fun h => by
    ext y; rw [trT_apply, h0, sub_zero]
  simp [getElem_shiftWord B _ u i hi, this]

theorem adjWord_shiftWord (c : ℕ → ℝ) (u : List (Labels.carrier × TestFunction)) :
    adjWord B (shiftWord B c u) = shiftWord B c (adjWord B u) := by
  apply List.ext_getElem (by simp [adjWord, length_shiftWord])
  intro i h1 h2
  have hi : i < u.length := by simpa [adjWord, length_shiftWord] using h1
  have hi' : i < (adjWord B u).length := by simpa [adjWord] using hi
  simp only [adjWord, List.getElem_map] at *
  rw [getElem_shiftWord B _ u i hi]
  rw [getElem_shiftWord B _ _ i (by simpa using hi)]
  simp [conj_trT]

theorem reverse_shiftWord (c : ℕ → ℝ) (u : List (Labels.carrier × TestFunction)) :
    (shiftWord B c u).reverse = shiftWord B (fun p => c (u.length - 1 - p)) u.reverse := by
  apply List.ext_getElem (by simp [length_shiftWord])
  intro i h1 h2
  have hi : i < u.length := by simpa [length_shiftWord] using h1
  rw [List.getElem_reverse]
  rw [getElem_shiftWord B _ u _ (by rw [length_shiftWord]; omega)]
  rw [getElem_shiftWord B _ u.reverse i (by simpa using hi)]
  simp [List.getElem_reverse, length_shiftWord]

theorem append_shiftWord (c₁ c₂ : ℕ → ℝ) (L R : List (Labels.carrier × TestFunction)) :
    shiftWord B c₁ L ++ shiftWord B c₂ R =
      shiftWord B (fun p => if p < L.length then c₁ p else c₂ (p - L.length)) (L ++ R) := by
  apply List.ext_getElem (by simp [length_shiftWord])
  intro i h1 h2
  have hLR : i < (L ++ R).length := by simpa [length_shiftWord] using h2
  rw [getElem_shiftWord B _ _ i hLR]
  by_cases hi : i < L.length
  · rw [List.getElem_append_left (by rwa [length_shiftWord]), getElem_shiftWord B _ L i hi]
    simp [List.getElem_append_left hi, hi]
  · have hi' : (shiftWord B c₁ L).length ≤ i := by rw [length_shiftWord]; omega
    have hR : i - L.length < R.length := by simp at hLR; omega
    rw [List.getElem_append_right hi']
    simp only [length_shiftWord]
    rw [getElem_shiftWord B _ R _ hR]
    simp [List.getElem_append_right (not_lt.1 hi), hi]

theorem transWord_shiftWord
    (hlab : ∀ (x : Spacetime) (l : Labels.carrier),
      B.poincare.onLabels (B.poincare.pureTranslation x) l = l)
    (c : ℕ → ℝ) (t : ℝ) (u : List (Labels.carrier × TestFunction)) :
    transWord B (timeVec t) (shiftWord B c u) = shiftWord B (fun i => c i + t) u := by
  apply List.ext_getElem (by simp [transWord, length_shiftWord])
  intro i h1 h2
  have hi : i < u.length := by simpa [transWord, length_shiftWord] using h1
  simp only [transWord, List.getElem_map]
  rw [getElem_shiftWord B _ u i hi, getElem_shiftWord B _ u i hi]
  simp only [hlab]
  rw [show B.poincare.onTests (B.poincare.pureTranslation (timeVec t)) _ =
    trT B t _ from rfl, trT_trT]

/-- **Two shifted words.** `⟨vector(shiftWord c u), U(t e₀) vector(shiftWord c' u')⟩` is the
vacuum expectation of `adj(u)ʳᵉᵛ ++ u'` shifted letter by letter. -/
theorem inner_shiftWord (hT : B.Axioms)
    (hlab : ∀ (x : Spacetime) (l : Labels.carrier),
      B.poincare.onLabels (B.poincare.pureTranslation x) l = l)
    (u u' : List (Labels.carrier × TestFunction)) (c c' : ℕ → ℝ) (t : ℝ) :
    inner ℂ (B.fields.vector (shiftWord B c u)).1
        (B.translations.operator (timeVec t) (B.fields.vector (shiftWord B c' u')).1) =
      inner ℂ B.fields.vacuum.1 (B.fields.vector (shiftWord B
        (fun p => if p < u.length then c (u.length - 1 - p) else c' (p - u.length) + t)
        (leftWord B u ++ u'))).1 := by
  rw [inner_vector_translate B hT, adjWord_shiftWord, reverse_shiftWord,
    transWord_shiftWord B hlab, append_shiftWord]
  have hlen : (adjWord B u).reverse.length = u.length := by simp [adjWord]
  simp only [hlen, leftWord]
  congr 4
  funext p
  split_ifs <;> simp [adjWord]

end Shift

/-! ## Joint tests of words and `extO` at real offsets -/

section JointTest

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {χ : T.Character}
  {H : HilbertSpace} {A : WightmanTheory H T.labels}
  (S : Reconstruction.PhaseSource T χ H A)

/-- Labels of a word. -/
def wLabels (W : List (T.labels.carrier × TestFunction)) : Fin W.length → T.labels.carrier :=
  fun i => (W.get i).1

/-- Tests of a word. -/
def wTests (W : List (T.labels.carrier × TestFunction)) : Fin W.length → TestFunction :=
  fun i => (W.get i).2

/-- The joint test of a word (public `tensor`). -/
def wTest (W : List (T.labels.carrier × TestFunction)) : Reconstruction.JointTest W.length :=
  (S.tensor _ (wLabels W) (wTests W)).choose

/-- Extension of `Fin`-indexed shifts by `0`. -/
def extShift {N : ℕ} (d : Fin N → ℝ) : ℕ → ℝ := fun i => if h : i < N then d ⟨i, h⟩ else 0

theorem timeShift_apply {N : ℕ} (x : Points N) (d : Fin N → ℝ) (j : Fin N) :
    (x - timeShift d).ofLp j = x.ofLp j - timeVec (d j) := by
  simp [timeShift, timeVec]

/-- `surface` of the letter-by-letter translate of the joint test of `W`. -/
theorem surface_wTest_shift (W : List (T.labels.carrier × TestFunction))
    (d : Fin W.length → ℝ) :
    S.surface _ (wLabels W) (SchwartzMap.compSubConstCLM ℂ (timeShift d) (wTest S W)) =
      inner ℂ A.fields.vacuum.1 (A.fields.vector (shiftWord A (extShift d) W)).1 := by
  obtain ⟨f', hf', hs⟩ := S.tensor _ (wLabels W) (fun i => trT A (d i) (wTests W i))
  have h0 := (S.tensor _ (wLabels W) (wTests W)).choose_spec.1
  have heq : SchwartzMap.compSubConstCLM ℂ (timeShift d) (wTest S W) = f' := by
    ext x
    rw [SchwartzMap.compSubConstCLM_apply, hf']
    show wTest S W (x - timeShift d) = _
    rw [wTest, h0]
    unfold tensorTest
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [timeShift_apply, trT_apply]
  rw [heq, hs, FieldSystem.vacuumExpectation]
  congr 3
  apply List.ext_getElem (by simp [length_shiftWord])
  intro i h1 h2
  have hi : i < W.length := by simpa using h1
  rw [getElem_shiftWord A _ W i hi]
  simp [wLabels, wTests, extShift, hi]

/-- **Real-offset values of `extO` are Wightman values of shifted words.** -/
theorem extO_wTest_real (W : List (T.labels.carrier × TestFunction)) (d : Fin W.length → ℝ) :
    extO S (wLabels W) (wTest S W) (fun j => (d j : ℂ)) =
      inner ℂ A.fields.vacuum.1 (A.fields.vector (shiftWord A (extShift d) W)).1 := by
  rw [extO_real, surface_wTest_shift]

/-- **Two shifted words as `extO` at a real offset.** -/
theorem inner_shiftWord_eq_extO (u u' : List (T.labels.carrier × TestFunction))
    (c c' : ℕ → ℝ) (t : ℝ) :
    inner ℂ (A.fields.vector (shiftWord A c u)).1
        (A.translations.operator (timeVec t) (A.fields.vector (shiftWord A c' u')).1) =
      extO S (wLabels (leftWord A u ++ u')) (wTest S (leftWord A u ++ u'))
        (fun j => ((if (j : ℕ) < u.length then c (u.length - 1 - j)
          else c' (j - u.length) + t : ℝ) : ℂ)) := by
  rw [inner_shiftWord A S.axioms S.translations, extO_wTest_real]
  congr 3
  refine shiftWord_congr A _ fun p hp => ?_
  have hp' : p < (leftWord A u).length + u'.length := by simpa using hp
  simp [extShift, hp']

end JointTest

end MassGapBridge.Euclid
