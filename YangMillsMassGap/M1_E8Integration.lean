import YangMillsMassGap.M1_SpectralBridge

/-! M1.6: abstract integration of rectangular spectral sums with E8.Hyp.
The spectral representations are hypotheses, not yet established for Wilson. -/
set_option autoImplicit false
noncomputable section
namespace YangMillsMassGap.M1

def AxisSpectral (f : ℕ → ℝ) : Prop :=
  ∃ lam : ℕ → ℝ, (∀ j, 0 ≤ lam j) ∧ 0 < lam 0 ∧ Antitone lam ∧
    (∀ t : ℕ, 0 < t → Summable (fun j => lam j ^ t)) ∧
    (∀ t : ℕ, 0 < t → f t = Real.log (Zinf lam t))

/-- A zero value at t=0 is not required: both doubling inequalities
at t=0 follow if f 0 is nonnegative, since their defect is f 0.
For the second inequality we instead explicitly use f 0 = 0. -/
theorem axis_bounds {f : ℕ → ℝ} (hz : f 0 = 0) (h : AxisSpectral f) :
    (∀ t, f (2*t) ≤ 2*f t) ∧
    (∀ t, 2*f t - f (2*t) ≤ 0.07 →
      2*f (2*t) - f (2*(2*t)) ≤ 0.581*(2*f t - f (2*t))^2) := by
  obtain ⟨lam, hn, hp, ho, hs, he⟩ := h
  constructor
  · intro t
    by_cases ht : t = 0
    · subst t
      simp [hz]
    · have ht' : 0 < t := Nat.pos_of_ne_zero ht
      have hspec := (spectral_infinite hn hp ho t ht' (hs t ht')).1
      unfold defect at hspec
      rw [he t ht', he (2*t) (by omega)]
      linarith
  · intro t hd
    by_cases ht : t = 0
    · subst t
      simp [hz]
    · have ht' : 0 < t := Nat.pos_of_ne_zero ht
      have hspec := (spectral_infinite hn hp ho t ht' (hs t ht')).2
      unfold defect at hspec
      rw [he t ht', he (2*t) (by omega)] at hd
      rw [he (2*(2*t)) (by omega), he (2*t) (by omega), he t ht']
      exact hspec hd

/-- All nondegenerate axis sections have a spectral representation. -/
structure RectSpectral (F : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  zero : ∀ a b c d, (a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0) → F a b c d = 0
  axis0 : ∀ b c d, 0 < b → 0 < c → 0 < d → AxisSpectral (fun t => F t b c d)
  axis1 : ∀ a c d, 0 < a → 0 < c → 0 < d → AxisSpectral (fun t => F a t c d)
  axis2 : ∀ a b d, 0 < a → 0 < b → 0 < d → AxisSpectral (fun t => F a b t d)
  axis3 : ∀ a b c, 0 < a → 0 < b → 0 < c → AxisSpectral (fun t => F a b c t)

/-- Uniformly handle the artificially zero degenerate sections. -/
theorem axis_bounds_zero {f : ℕ → ℝ} (hz : ∀ t, f t = 0) :
    (∀ t, f (2*t) ≤ 2*f t) ∧
    (∀ t, 2*f t - f (2*t) ≤ 0.07 →
      2*f (2*t) - f (2*(2*t)) ≤ 0.581*(2*f t - f (2*t))^2) := by
  simp [hz]

theorem rect_axis0 {F : ℕ → ℕ → ℕ → ℕ → ℝ} (h : RectSpectral F) (b c d : ℕ) :
    (∀ t, F (2*t) b c d ≤ 2*F t b c d) ∧
    (∀ t, 2*F t b c d - F (2*t) b c d ≤ 0.07 →
      2*F (2*t) b c d - F (2*(2*t)) b c d ≤
        0.581*(2*F t b c d - F (2*t) b c d)^2) := by
  by_cases hp : 0 < b ∧ 0 < c ∧ 0 < d
  · exact axis_bounds (h.zero 0 b c d (Or.inl rfl)) (h.axis0 b c d hp.1 hp.2.1 hp.2.2)
  · apply axis_bounds_zero (f := fun t => F t b c d)
    intro t
    apply h.zero
    omega

theorem rect_axis1 {F : ℕ → ℕ → ℕ → ℕ → ℝ} (h : RectSpectral F) (a c d : ℕ) :
    (∀ t, F a (2*t) c d ≤ 2*F a t c d) ∧
    (∀ t, 2*F a t c d - F a (2*t) c d ≤ 0.07 →
      2*F a (2*t) c d - F a (2*(2*t)) c d ≤
        0.581*(2*F a t c d - F a (2*t) c d)^2) := by
  by_cases hp : 0 < a ∧ 0 < c ∧ 0 < d
  · exact axis_bounds (h.zero a 0 c d (Or.inr (Or.inl rfl))) (h.axis1 a c d hp.1 hp.2.1 hp.2.2)
  · apply axis_bounds_zero (f := fun t => F a t c d)
    intro t
    apply h.zero
    omega

theorem rect_axis2 {F : ℕ → ℕ → ℕ → ℕ → ℝ} (h : RectSpectral F) (a b d : ℕ) :
    (∀ t, F a b (2*t) d ≤ 2*F a b t d) ∧
    (∀ t, 2*F a b t d - F a b (2*t) d ≤ 0.07 →
      2*F a b (2*t) d - F a b (2*(2*t)) d ≤
        0.581*(2*F a b t d - F a b (2*t) d)^2) := by
  by_cases hp : 0 < a ∧ 0 < b ∧ 0 < d
  · exact axis_bounds (h.zero a b 0 d (Or.inr (Or.inr (Or.inl rfl)))) (h.axis2 a b d hp.1 hp.2.1 hp.2.2)
  · apply axis_bounds_zero (f := fun t => F a b t d)
    intro t
    apply h.zero
    omega

theorem rect_axis3 {F : ℕ → ℕ → ℕ → ℕ → ℝ} (h : RectSpectral F) (a b c : ℕ) :
    (∀ t, F a b c (2*t) ≤ 2*F a b c t) ∧
    (∀ t, 2*F a b c t - F a b c (2*t) ≤ 0.07 →
      2*F a b c (2*t) - F a b c (2*(2*t)) ≤
        0.581*(2*F a b c t - F a b c (2*t))^2) := by
  by_cases hp : 0 < a ∧ 0 < b ∧ 0 < c
  · exact axis_bounds (h.zero a b c 0 (Or.inr (Or.inr (Or.inr rfl)))) (h.axis3 a b c hp.1 hp.2.1 hp.2.2)
  · apply axis_bounds_zero (f := fun t => F a b c t)
    intro t
    apply h.zero
    omega

/-- Abstract bridge only: Wilson must separately satisfy RectSpectral. -/
theorem rect_e8_hyp {F : ℕ → ℕ → ℕ → ℕ → ℝ} (h : RectSpectral F) : E8.Hyp F where
  sub0 a b c d := (rect_axis0 h b c d).1 a
  sub1 a b c d := (rect_axis1 h a c d).1 b
  sub2 a b c d := (rect_axis2 h a b d).1 c
  sub3 a b c d := (rect_axis3 h a b c).1 d
  dbl0 t b c d := (rect_axis0 h b c d).2 t
  dbl1 a t c d := (rect_axis1 h a c d).2 t
  dbl2 a b t d := (rect_axis2 h a b d).2 t
  dbl3 a b c t := (rect_axis3 h a b c).2 t

end YangMillsMassGap.M1

#print axioms YangMillsMassGap.M1.rect_e8_hyp
