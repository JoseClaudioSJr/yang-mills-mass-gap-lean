import DobSeed
import Pure3
import MassGapBridge.RectangularWilson

/-!
# Integração com a PURE-3 (FECHO)

`strong_rect`: na família de Wilson pública, se `0 ≤ β_{N,p} ≤ 1/100`, então
`concreteRectangularDefect C N p 512 ≤ 8/1000` (a semente retangular do V4 em `L = 512`).

`strong_S1_S2`: com a PURE-3, as duas desigualdades S1∧S2 nos setores em `4L = 2048`.

Acoplamento forte apenas: **não** é a semente na trajetória contínua (`β_N → ∞`).
-/

set_option autoImplicit false

open YangMills YangMills.Wilson YangMillsMassGap YangMillsMassGap.PublicBridge MassGapBridge

namespace Dob.Final

variable {g : GaugeGroup}

theorem strong_rect (C : WilsonFamily g) (N p : ℕ) (hβ0 : 0 ≤ C.beta N p)
    (hβ1 : C.beta N p ≤ 1 / 100) :
    concreteRectangularDefect C N p 512 ≤ 8 / 1000 := by
  rw [rectDefect_eq_seed0]
  exact (le_abs_self _).trans (Dob.Seed.seed0_strong hβ0 hβ1)

theorem strong_S1_S2 (C : WilsonFamily g) (N p : ℕ) (hβ0 : 0 ≤ C.beta N p)
    (hβ1 : C.beta N p ≤ 1 / 100) {z : ↥(toUGroup g).carrier} (hz : Pure3.CentralInv z)
    (n : ℕ) [NeZero n] (hn : n = 2 * (4 * 512)) :
    1 - Pure3.ZsecW z n hβ0 0 (4 * 512) /
        R5.ZqG (toUGroup g) (C.beta N p) ![4 * 512, n, n, n] ≤ 1 / 1000 ∧
      2 * Real.log (Pure3.ZsecW z n hβ0 0 (4 * 512)) -
          Real.log (Pure3.ZsecW z n hβ0 0 (2 * (4 * 512))) ≤ 59 / 10000 :=
  Pure3.wilson_S1_S2_sectors C N p hβ0 512 (by norm_num) (strong_rect C N p hβ0 hβ1) hz n hn

end Dob.Final

