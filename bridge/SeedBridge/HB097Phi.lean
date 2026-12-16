import HB097Family

/-! # HB-097 (A.1–A.4): the test `φ_s` as a `SeparatedTest`, and its tensor factorization

`φ_s = PhiT_s(times) · margF F` is HB-092's `phiS` (whose support/continuity lemmas are reused,
not duplicated). Here: smoothness, the `SeparatedTest` structure (A.1, A.2), and for a tensor
test `F = ⊗ fᵢ` the factorization `φ_s(xL ++ xR) = ψ_L(xL) · ψ_{R,s}(xR)` (A.4). -/

set_option autoImplicit false

noncomputable section

namespace HB097

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C HB092

section PhiTest

variable {m : ℕ} (G : (Fin (m + 1) → ℝ) → ℂ) (F : Points (m + 1 + (m + 1)) → ℂ) (s : ℝ)

theorem contDiff_PhiT (hG : ContDiff ℝ (⊤ : ℕ∞) G) : ContDiff ℝ (⊤ : ℕ∞) (PhiT G s) := by
  unfold PhiT
  have hconj : ContDiff ℝ (⊤ : ℕ∞) fun z : ℂ => (starRingEnd ℂ) z :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff
  refine (hconj.comp (hG.comp ?_)).mul (hG.comp ?_)
  · exact contDiff_pi.2 fun j => (contDiff_apply ℝ ℝ _).neg
  · exact contDiff_pi.2 fun k => (contDiff_apply ℝ ℝ _).sub contDiff_const

theorem contDiff_phiS (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) : ContDiff ℝ (⊤ : ℕ∞) (phiS G F s) :=
  ((contDiff_PhiT G s hG).comp (contDiff_timesOf _)).mul (contDiff_margF F hF hFc)

theorem tsupport_phiS_separated {s : ℝ} (hs : 0 ≤ s) (hGc : HasCompactSupport G)
    (hFc : HasCompactSupport F) (hGg : tsupport G ⊆ Good m) :
    tsupport (phiS G F s) ⊆ (WilsonFamily.separated (m + 1 + (m + 1)) : Set _) := by
  intro x hx
  obtain ⟨τ, hτ, y, rfl⟩ := phiK_ordered G F hs hGg (tsupport_phiS_subset G F hs hGc hFc hGg hx)
  exact eucPt_mem_separated hτ.injective y

/-- **A.1–A.2. The reflection-paired test `φ_s` as a `SeparatedTest`** (port of HB-090 `phiTest`
onto HB-092 `phiS`). -/
def phiTestS (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G) (hGg : tsupport G ⊆ Good m)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) {s : ℝ} (hs : 0 ≤ s) :
    SeparatedTest (m + 1 + (m + 1)) where
  toFun := phiS G F s
  contDiff' := contDiff_phiS G F s hG hF hFc
  hasCompactSupport' := hasCompactSupport_phiS G F s hGc hFc
  tsupport_subset' := tsupport_phiS_separated G F hs hGc hFc hGg

theorem phiTestS_apply (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    {s : ℝ} (hs : 0 ≤ s) (x : Points (m + 1 + (m + 1))) :
    phiTestS G F hG hGc hGg hF hFc hs x = phiS G F s x := rfl

end PhiTest

/-! ## A.4. Tensor factorization -/

section Factor

variable {m : ℕ}

/-- Time-marginal of one test function at one point (depends only on the spatial position). -/
def mfac (f : TestFunction) (q : Spacetime) : ℂ :=
  ∫ t : ℝ, f (q - EuclideanSpace.single timeAxis t)

theorem mfac_add_time (f : TestFunction) (q : Spacetime) (c : ℝ) :
    mfac f (q + EuclideanSpace.single timeAxis c) = mfac f q := by
  unfold mfac
  have e : ∀ t : ℝ, q + EuclideanSpace.single timeAxis c - EuclideanSpace.single timeAxis t =
      q - EuclideanSpace.single timeAxis (t - c) := fun t => by
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, EuclideanSpace.single_apply]
    split_ifs <;> ring
  simp_rw [e]
  exact integral_sub_right_eq_self (fun t => f (q - EuclideanSpace.single timeAxis t)) c

/-- Left factor `ψ_L(xL) = ḡ(−τᴸ ∘ rev) Πᵢ mfac fᵢ(xᴸᵢ)`. -/
def psiL (G : (Fin (m + 1) → ℝ) → ℂ) (f : Fin (m + 1 + (m + 1)) → TestFunction)
    (xL : Fin (m + 1) → Spacetime) : ℂ :=
  (starRingEnd ℂ) (G fun j => -time (xL (Fin.rev j))) *
    ∏ i, mfac (f (Fin.castAdd (m + 1) i)) (xL i)

/-- Right factor `ψ_{R,s}(xR) = g(τᴿ − s) Πⱼ mfac f_{m+1+j}(xᴿⱼ)`. -/
def psiR (G : (Fin (m + 1) → ℝ) → ℂ) (f : Fin (m + 1 + (m + 1)) → TestFunction) (s : ℝ)
    (xR : Fin (m + 1) → Spacetime) : ℂ :=
  (G fun k => time (xR k) - s) * ∏ j, mfac (f (Fin.natAdd (m + 1) j)) (xR j)

/-- **A.4.** `φ_s(xL ++ xR) = ψ_L(xL) · ψ_{R,s}(xR)` for a tensor test. -/
theorem phiS_tensor_append (G : (Fin (m + 1) → ℝ) → ℂ) (f : Fin (m + 1 + (m + 1)) → TestFunction)
    (s : ℝ) (xL xR : Fin (m + 1) → Spacetime) :
    phiS G (tensorTest f) s (WithLp.toLp 2 (Fin.append xL xR)) = psiL G f xL * psiR G f s xR := by
  unfold phiS PhiT psiL psiR
  rw [HB094.margF_tensorTest, Fin.prod_univ_add]
  simp only [timesOf, Fin.append_left, Fin.append_right]
  unfold mfac
  ring

end Factor

end HB097
