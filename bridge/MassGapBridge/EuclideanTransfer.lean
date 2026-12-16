import MassGapBridge.MixedSharp
import YangMills.Existence

/-!
# Phase 2.4: passage of lattice bounds to continuum Euclidean correlations

The public continuum limit (`WilsonFamily.Converges`, used by `ContinuumLimit.smeared`)
takes the smeared lattice moments `C.smear N p v t` first to `row p` as `N → ∞` (mesh limit
at fixed suitable volume `p`), then `row (volumes k) → ∫ t · U v` as `k → ∞` (volume limit),
where `U = T.correlation none ∘ …` is the **unselected** continuum Euclidean correlation.

This file proves, with no further hypothesis, that bounds pass through this ordered double
limit:

* `norm_le_of_doubleLimit`: an eventual bound (eventually in `k`, then eventually in `N`)
  passes to the double limit;
* `norm_integral_le_of_lattice`: the smeared continuum correlation inherits any such bound
  on the smeared lattice moments;
* `norm_trunc_le_of_lattice`: the same for **truncated** smeared correlations
  `⟨joint⟩ - ⟨left⟩⟨right⟩`;
* `trunc_decay_of_lattice`: an exponential bound `A e^{-Δ s}` on the lattice truncated
  moments, **uniform in `N` and in the volume** for each separation parameter `s`, gives the
  same bound for the continuum unselected Euclidean truncated correlation.

Order of limits (Phase 2.4, obligation 3): `N → ∞` at fixed `p`, then the volume, both at
fixed separation `s`; the large-`s` behaviour is read off afterwards, in the continuum. The
uniformity of `A, Δ` in `N` and in the volume is a **hypothesis** here (it is the seed-level
input); nothing in this file proves it. The passage from the unselected correlation
(`none`) to the selected phase used by `MixedSharp` is a separate step (phase concentration,
`TrainClustering`), not done here. Nothing here bridges Euclidean correlations to the mixed
object `G_w(i s)`.
-/

set_option autoImplicit false

noncomputable section

namespace MassGapBridge.Euclid

open YangMills YangMills.Wilson Filter Topology

/-! ## Ordered double limits -/

/-- **Bounds pass through the ordered double limit.** -/
theorem norm_le_of_doubleLimit {a : ℕ → ℕ → ℂ} {row : ℕ → ℂ} {L : ℂ} {B : ℝ}
    (h1 : ∀ᶠ k in atTop, Tendsto (a k) atTop (𝓝 (row k)))
    (h2 : Tendsto row atTop (𝓝 L))
    (hb : ∀ᶠ k in atTop, ∀ᶠ N in atTop, ‖a k N‖ ≤ B) : ‖L‖ ≤ B := by
  have hrow : ∀ᶠ k in atTop, ‖row k‖ ≤ B := by
    filter_upwards [h1, hb] with k hk hbk
    exact le_of_tendsto hk.norm hbk
  exact le_of_tendsto h2.norm hrow

/-! ## The public continuum limit -/

section Public

variable {g : GaugeGroup} {C : WilsonFamily g} {volumes : ℕ → ℕ}
  {U : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ}

/-- Double-limit form of `Converges` for one smeared moment. -/
theorem exists_doubleLimit (hC : C.Converges volumes U) {n : ℕ} (v : Fin n → C.Token)
    (t : SeparatedTest n) :
    ∃ row : ℕ → ℂ,
      (∀ᶠ k in atTop, Tendsto (fun N => C.smear N (volumes k) v t) atTop (𝓝 (row k))) ∧
      Tendsto row atTop (𝓝 (∫ x, t x * U v x)) := by
  obtain ⟨hsuit, row, hrow, hlim⟩ := hC n v t
  exact ⟨fun k => row (volumes k), hsuit.mono fun k hk => hrow _ hk, hlim⟩

/-- **Smeared continuum correlations inherit uniform lattice bounds.** -/
theorem norm_integral_le_of_lattice (hC : C.Converges volumes U) {n : ℕ}
    (v : Fin n → C.Token) (t : SeparatedTest n) {B : ℝ}
    (hb : ∀ᶠ k in atTop, ∀ᶠ N in atTop, ‖C.smear N (volumes k) v t‖ ≤ B) :
    ‖∫ x, t x * U v x‖ ≤ B := by
  obtain ⟨row, h1, h2⟩ := exists_doubleLimit hC v t
  exact norm_le_of_doubleLimit h1 h2 hb

/-- Lattice truncated smeared moment `⟨joint⟩ - ⟨left⟩⟨right⟩`. -/
def latticeTrunc (N p : ℕ) {n nL nR : ℕ} (v : Fin n → C.Token) (t : SeparatedTest n)
    (vL : Fin nL → C.Token) (tL : SeparatedTest nL) (vR : Fin nR → C.Token)
    (tR : SeparatedTest nR) : ℂ :=
  C.smear N p v t - C.smear N p vL tL * C.smear N p vR tR

/-- Continuum truncated smeared correlation of `U`. -/
def contTrunc (U : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) {n nL nR : ℕ}
    (v : Fin n → C.Token) (t : SeparatedTest n) (vL : Fin nL → C.Token)
    (tL : SeparatedTest nL) (vR : Fin nR → C.Token) (tR : SeparatedTest nR) : ℂ :=
  (∫ x, t x * U v x) - (∫ x, tL x * U vL x) * (∫ x, tR x * U vR x)

/-- **Truncated version.** -/
theorem norm_trunc_le_of_lattice (hC : C.Converges volumes U) {n nL nR : ℕ}
    (v : Fin n → C.Token) (t : SeparatedTest n) (vL : Fin nL → C.Token)
    (tL : SeparatedTest nL) (vR : Fin nR → C.Token) (tR : SeparatedTest nR) {B : ℝ}
    (hb : ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      ‖latticeTrunc (C := C) N (volumes k) v t vL tL vR tR‖ ≤ B) :
    ‖contTrunc U v t vL tL vR tR‖ ≤ B := by
  obtain ⟨r, h1, h2⟩ := exists_doubleLimit hC v t
  obtain ⟨rL, h1L, h2L⟩ := exists_doubleLimit hC vL tL
  obtain ⟨rR, h1R, h2R⟩ := exists_doubleLimit hC vR tR
  refine norm_le_of_doubleLimit (row := fun k => r k - rL k * rR k) ?_
    (h2.sub (h2L.mul h2R)) hb
  filter_upwards [h1, h1L, h1R] with k hk hkL hkR
  exact hk.sub (hkL.mul hkR)

/-- **Uniform lattice exponential decay passes to the continuum** (unselected phase). For a
family of tests indexed by the separation `s`, if the lattice truncated moments satisfy
`‖·‖ ≤ A e^{-Δ s}` eventually in the volume and then eventually in `N`, **with `A, Δ`
independent of `N` and of the volume**, the continuum truncated correlation satisfies the same
bound for every `s`. -/
theorem trunc_decay_of_lattice (hC : C.Converges volumes U) {n nL nR : ℕ}
    (v : Fin n → C.Token) (t : ℝ → SeparatedTest n) (vL : Fin nL → C.Token)
    (tL : SeparatedTest nL) (vR : Fin nR → C.Token) (tR : ℝ → SeparatedTest nR) {A Δ : ℝ}
    (hb : ∀ s : ℝ, 0 ≤ s → ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      ‖latticeTrunc (C := C) N (volumes k) v (t s) vL tL vR (tR s)‖ ≤
        A * Real.exp (-(Δ * s))) :
    ∀ s : ℝ, 0 ≤ s → ‖contTrunc U v (t s) vL tL vR (tR s)‖ ≤ A * Real.exp (-(Δ * s)) :=
  fun s hs => norm_trunc_le_of_lattice hC v (t s) vL tL vR (tR s) (hb s hs)

end Public

/-! ## Specialization to the public `ContinuumLimit` -/

section Existence

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ}
  {T : Hierarchy C}

/-- **Continuum unselected Euclidean truncated decay from uniform lattice decay**, for the
public `ContinuumLimit`. -/
theorem continuum_trunc_decay (L : ContinuumLimit lattice values volumes T) {n nL nR : ℕ}
    (v : Fin n → C.Token) (t : ℝ → SeparatedTest n) (vL : Fin nL → C.Token)
    (tL : SeparatedTest nL) (vR : Fin nR → C.Token) (tR : ℝ → SeparatedTest nR) {A Δ : ℝ}
    (hb : ∀ s : ℝ, 0 ≤ s → ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      ‖latticeTrunc (C := C) N (volumes k) v (t s) vL tL vR (tR s)‖ ≤
        A * Real.exp (-(Δ * s))) (s : ℝ) (hs : 0 ≤ s) :
    ‖contTrunc (fun v => T.correlation none (T.project ∘ v)) v (t s) vL tL vR (tR s)‖ ≤
      A * Real.exp (-(Δ * s)) :=
  trunc_decay_of_lattice L.smeared v t vL tL vR tR hb s hs

end Existence

end MassGapBridge.Euclid
