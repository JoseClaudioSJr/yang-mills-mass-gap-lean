import MassGapBridge.InsertionMulti
import MassGapBridge.ReplicaWilson

/-!
# MassGapBridge.PublicReplica — Phase 2.3c: public insertions, window by translation, and `H`

Two refinements closing limits recorded in `PHASE2_3C_REPORT.md` §4.3–§4.4 and §6.2.

1. **Window by translation** (`exists_slab_finiteMoment_translate`). The explicit hypothesis "the
   support lies in the window `[r, r+m+1]`" is replaced by the geometric hypothesis "the time
   coordinates of all translated stencils lie (cyclically) in some interval `[a, a+m+1]`". A common
   time translation (`WilsonData.translate` + translation invariance) moves them into the window.
2. **`H` for the public insertions** (`public_Hq_le`). On the public lattice of side
   `l = period p · denominator N = r + m + 2`, with the eigenbasis of the normalized Wilson transfer
   operator of the slice `(ℤ/l)³`: the slab observable `F` of a public multi-point insertion
   satisfies both `Zpub · finiteMoment = Σᵢ ⟪bᵢ, T^{r+1} A_F bᵢ⟫` and `H(Â_F) ≤ 16 K⁴`, where `K`
   bounds `|∏ C.insertion|` on that lattice.

`K` is per lattice; nothing is claimed uniform in `N, p`; no smallness is claimed.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C
open YangMillsMassGap.R5

noncomputable section

namespace MassGapBridge.Public

open MassGapBridge.TransferKernel
open YangMillsMassGap.PublicBridge

variable (g : YangMills.GaugeGroup)

/-! ## Time coordinates after the shift -/

theorem val_shift_window {n r m : ℕ} [NeZero n] (hn : n = r + (m + 2)) (c a : ZMod n)
    (h : (c - a).val ≤ m + 1) :
    r ≤ (c + ((r : ZMod n) - a)).val ∧ (c + ((r : ZMod n) - a)).val ≤ r + m + 1 := by
  have e : c + ((r : ZMod n) - a) = (c - a) + (r : ZMod n) := by ring
  have hr : (r : ZMod n).val = r := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [e, ZMod.val_add, hr, Nat.mod_eq_of_lt (by omega)]
  omega

theorem tshift_tshift_neg {l : ℕ+} (b : YangMills.Site l) (V : YangMills.Configuration g l) :
    tshift g l b (tshift g l (-b) V) = V := by
  funext e
  simp only [tshift, add_neg_cancel_right]

/-! ## Window by translation -/

/-- **Moment = trace, the window being reached by a common time translation.** There are stencils
`st v` (from `WilsonRegularity.localSupport`) such that: if on the public lattice of side
`l = r + m + 2` (`1 ≤ r`) the time coordinates `z_t + (x i)_t` of all translated stencils lie in a
cyclic interval `[a, a+m+1]`, then `Zpub · finiteMoment N p labels x` is the trace of
`T^{r+1} A_F` for one bounded measurable slab observable `F` (bound `K` of the product), in any
Hilbert basis. -/
theorem exists_slab_finiteMoment_translate {B : YangMills.Maxwell.Reference g}
    {C : YangMills.WilsonFamily g} (D : YangMills.Wilson.WilsonData B C)
    (hreg : YangMills.WilsonRegularity C) :
    ∃ st : C.Token → Finset (YangMills.Axis → ℤ),
      (∀ (v : C.Token) (N p : ℕ) (x : YangMills.Site (C.period p * C.denominator N)),
        PublicLocal g _ ((st v).image fun z =>
          (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x)) ∧
      ∀ {r m : ℕ} (_ : 1 ≤ r) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
        (_ : C.period p * C.denominator N = lw r m) {n : ℕ} (labels : Fin n → C.Token)
        (x : Fin n → YangMills.Site (C.period p * C.denominator N))
        (a : ZMod (C.period p * C.denominator N).val)
        (_ : ∀ i, ∀ z ∈ st (labels i),
          (((z YangMills.timeAxis : ℤ) : ZMod (C.period p * C.denominator N).val) +
            x i YangMills.timeAxis - a).val ≤ m + 1)
        {ι : Type*} (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
          ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val])),
        ∃ (K : ℝ) (F : Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] m → ℂ)
          (hF : Measurable F) (hFK : ∀ y, ‖F y‖ ≤ K),
          (∀ V, ‖∏ i, C.insertion N p (labels i) (x i) V‖ ≤ K) ∧
          HasSum (fun i => inner ℂ (b i)
              (((YangMillsMassGap.R5.transferOpG (toUGroup g)
                (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val,
                  (C.period p * C.denominator N).val]) hβ) ^ (r + 1))
                (Slab.slabOpC hβ hF hFK (b i))))
            ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
              C.finiteMoment N p labels x) := by
  choose st hst using fun v => publicLocal_insertion g C hreg v
  refine ⟨st, fun v N p x => hst v N p x, ?_⟩
  intro r m hr N p hβ hl n labels x a hfit ι b
  have hLval : (C.period p * C.denominator N).val = r + (m + 2) := congrArg PNat.val hl
  set bv : YangMills.Site (C.period p * C.denominator N) := Pi.single YangMills.timeAxis ((r : ZMod (C.period p * C.denominator N).val) - a) with hbv
  set x' : Fin n → YangMills.Site (C.period p * C.denominator N) := fun i => x i + bv with hx'
  have hs : ∀ i, ∀ s ∈ (st (labels i)).image (fun z => (fun j => (z j : ZMod (C.period p * C.denominator N).val)) + x' i),
      r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m + 1 := by
    intro i s hsi
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hsi
    have hcoord : ((fun j => (z j : ZMod (C.period p * C.denominator N).val)) + x' i) YangMills.timeAxis =
        (((z YangMills.timeAxis : ℤ) : ZMod (C.period p * C.denominator N).val) + x i YangMills.timeAxis) +
          ((r : ZMod (C.period p * C.denominator N).val) - a) := by
      simp only [Pi.add_apply, hx', hbv, Pi.single_eq_same]
      ring
    rw [hcoord]
    exact val_shift_window hLval _ a (hfit i z hz)
  have h1 := exists_slab_finiteMoment g C hreg hr N p hβ hl labels x'
    (fun i => (st (labels i)).image
      (fun z => (fun j => (z j : ZMod (C.period p * C.denominator N).val)) + x' i))
    (fun i => hst (labels i) N p (x' i)) hs b
  obtain ⟨K, F, hF, hFK, hK, hsum⟩ := h1
  have htr : ∀ V, (∏ i, C.insertion N p (labels i) (x i) V) =
      ∏ i, C.insertion N p (labels i) (x' i) (tshift g (C.period p * C.denominator N) (-bv) V) := fun V => by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hx', D.translate]
    exact congrArg _ (tshift_tshift_neg g bv V).symm
  refine ⟨K, F, hF, hFK, fun V => (htr V).symm ▸ hK _, ?_⟩
  have hmom : (Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) * C.finiteMoment N p labels x =
      (Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) * C.finiteMoment N p labels x' := by
    rw [Zpub_mul_finiteMoment_prod g C hreg N p hβ labels x,
      Zpub_mul_finiteMoment_prod g C hreg N p hβ labels x',
      integral_prod_insertion_translate g D (C.beta N p) N p labels x bv Complex.re,
      integral_prod_insertion_translate g D (C.beta N p) N p labels x bv Complex.im]
  have key : ∀ {f : ι → ℂ}, HasSum f ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
      C.finiteMoment N p labels x') →
      HasSum f ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
        C.finiteMoment N p labels x) := fun h => hmom ▸ h
  exact key hsum

/-! ## `H` for the public insertions -/

/-- **`H ≤ 16 K⁴` for the slab observable of a public multi-point insertion.** On the public lattice
of side `l = period p · denominator N = r + m + 2`, with the eigenbasis `b` of the normalized
Wilson transfer operator of the slice `(ℤ/l)³` (`λ_{j0} = 1`): if the supports lie in the window,
there are `K ≥ ‖∏ C.insertion‖` and a slab observable `F` (`‖F‖ ≤ K`) such that
`Zpub · finiteMoment N p labels x = Σᵢ ⟪bᵢ, T^{r+1} A_F bᵢ⟫` **and**, for `A = Â_F`, `H ≤ 16 K⁴`
for all admissible `u, v, w ≥ 2, w'`. `K` is per lattice. -/
theorem public_Hq_le (C : YangMills.WilsonFamily g) (hreg : YangMills.WilsonRegularity C)
    {r m : ℕ} (hr : 1 ≤ r) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (hl : C.period p * C.denominator N = lw r m) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g (C.period p * C.denominator N).val))
      (lam : ι → ℝ) (j0 : ι),
      (∀ i, normalizedTransfer g (C.period p * C.denominator N).val hβ (b i) = (lam i : ℂ) • b i) ∧
      lam j0 = 1 ∧ Replica.Spec lam ∧
      ∀ {n : ℕ} (labels : Fin n → C.Token)
        (x : Fin n → YangMills.Site (C.period p * C.denominator N))
        (S : Fin n → Finset (YangMills.Site (C.period p * C.denominator N))),
        (∀ i, PublicLocal g _ (S i) (C.insertion N p (labels i) (x i))) →
        (∀ i, ∀ s ∈ S i, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m + 1) →
        ∃ (K : ℝ) (F : Slab.SlabObs (toUGroup g) ![(C.period p * C.denominator N).val,
            (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] m → ℂ)
          (hF : Measurable F) (hFK : ∀ y, ‖F y‖ ≤ K),
          (∀ V, ‖∏ i, C.insertion N p (labels i) (x i) V‖ ≤ K) ∧
          HasSum (fun i => inner ℂ (b i)
              (((wilsonTransfer g (C.period p * C.denominator N).val hβ) ^ (r + 1))
                (Slab.slabOpC hβ hF hFK (b i))))
            ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
              C.finiteMoment N p labels x) ∧
          ∀ (u v w w' : ℕ), 2 ≤ w → 2 * (m + 1) + u + v + w + w' = 2 * v →
            Replica.Hq b ((((‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ ^ (m + 1))⁻¹ :
                ℝ) : ℂ) • Slab.slabOpC hβ hF hFK) lam (m + 1) u v w w' ≤ 16 * K ^ 4 := by
  obtain ⟨ι, b, lam, j0, hK, h1, hl', hH⟩ :=
    Replica.Hq_le_wilson (g := g) (C.period p * C.denominator N).val hβ
  refine ⟨ι, b, lam, j0, hK, h1, hl', fun labels x S hloc hs => ?_⟩
  have h2 := exists_slab_finiteMoment g C hreg hr N p hβ hl labels x S hloc hs b
  obtain ⟨K, F, hF, hFK, hKb, hsum⟩ := h2
  exact ⟨K, F, hF, hFK, hKb, hsum, fun u v w w' hw hM => hH m F hF K hFK u v w w' hw hM⟩

end MassGapBridge.Public
