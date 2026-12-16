import HB114H

/-! # HB-114 (items 3–4): `tokR` and `Fj` are the HB-097 word, by definition

* `labR w hl j = tokJ (m+1+j)`, `labL w hl i = ⋆ labR (rev i)`; `tokR = Fin.append labL labR` (`rfl`),
  and `labL i = ⋆ labR (rev i)` (`rfl`) is the hypothesis `hlab` of `left_adjoint_eq_right`.
* `Fj = tensorTest (fJ …)` (`Fj_eq_tensor`, `rfl`) and the left tests are the conjugated right tests
  reversed (`fJ_left`): the hypotheses `hFf`, `hf` of `smear_phi_sym`. -/

set_option autoImplicit false

noncomputable section

namespace HB114

open YangMills YangMills.Hierarchy YangMills.Wilson MassGapBridge HB08 R4Final

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g} {T : Hierarchy C}

/-- Right tokens of the paired word. -/
def labR (hR : T.Reconstructed) (w : List (T.labels.carrier × TestFunction)) {m : ℕ}
    (hl : w.length = m + 1) : Fin (m + 1) → C.Token :=
  fun j => tokJ hR w hl (Fin.natAdd (m + 1) j)

/-- Left tokens: the lattice reflection of the right tokens, reversed. -/
def labL (hR : T.Reconstructed) (D : WilsonData B C) (w : List (T.labels.carrier × TestFunction))
    {m : ℕ} (hl : w.length = m + 1) : Fin (m + 1) → C.Token :=
  fun i => D.starToken (labR hR w hl (Fin.rev i))

theorem tokR_eq_append (hR : T.Reconstructed) (D : WilsonData B C)
    (w : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : w.length = m + 1) :
    tokR hR D w hl = Fin.append (labL hR D w hl) (labR hR w hl) := rfl

theorem labL_eq (hR : T.Reconstructed) (D : WilsonData B C)
    (w : List (T.labels.carrier × TestFunction)) {m : ℕ} (hl : w.length = m + 1) (i : Fin (m + 1)) :
    labL hR D w hl i = D.starToken (labR hR w hl (Fin.rev i)) := rfl

end HB114
