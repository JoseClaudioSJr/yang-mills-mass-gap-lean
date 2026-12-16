import Pure1
import MassGapBridge.TransferKernel
import YangMillsMassGap.LemaRPrime

/-!
# PURE-2 — Instanciação do PURE-1 no Wilson concreto

Apenas composição sobre módulos aprovados e compilados, **sem alterá-los**:

* `MassGapBridge.Contract` — `concreteRectangularDefect`, `RectangularSeedAt`;
* `MassGapBridge.RectangularWilson` — `rectDefect_eq_seed0..3` (as quatro direções);
* `MassGapBridge.TransferKernel` — `wilson_eigenbasis` (autobase de `T` com `Σ μᵗ = Z`);
* `YangMillsMassGap.R5.ordSpectralRep_wilson` e `RPrime.hyp_of_ordSpectral` (`Hyp2`);
* `YangMillsMassGap.E8` — `E8_step2`, `E8_D_step2`, `seed_le_D2`, `D_nonneg2`;
* `Pure1` (ENVIAR_pure1).

Vale para todo `g : GaugeGroup` (grupo unitário compacto), não só para SU(2).

## Interfaces fechadas

1. **`Hyp` / `Hyp2`.** Usa-se `Hyp2` (lados `≥ 2`), obtida de `ordSpectralRep_wilson`. Exige
   `L ≥ 2`, como o contrato `RectangularSeedAt` (`2 ≤ L₀ N`).
2. **Simetria das quatro direções.** Reutiliza `rectDefect_eq_seed0..3`.
3. **Representação espectral.** `wilson_eigenbasis` na fatia cúbica `(2L′)³` dá pesos
   normalizados `xᵢ = (μᵢ/μ_{j0})^{L′} ∈ [0,1]` com `D_ret(L′) = Pure1.Dret x ∅`.

## O que continua aberto (ver `RELATORIO_pure2.md`)

A identificação dos setores de centro do V4 (`Ω_k`, `P_e`, `Z_e`) com uma partição da autobase,
e a neutralidade do vácuo por Perron–Frobenius, **não** estão no corredor. Aqui provamos o
máximo que independe delas: para **toda** partição da autobase com o vácuo `j0` do lado
"neutro", valem `pel ≤ 0,001` e `D0 ≤ 0,0059` (`wilson_S1_S2_any_split`).
-/

set_option autoImplicit false

noncomputable section

open YangMills YangMills.Wilson
open YangMillsMassGap YangMillsMassGap.PublicBridge
open MassGapBridge MassGapBridge.TransferKernel

namespace Pure2

variable {g : GaugeGroup}

/-! ## 1. E8 concreta: semente retangular única em `L` ⇒ `D_ret(4L) ≤ 0,001998` -/

/-- `Hyp2` para a energia livre de Wilson (lados `≥ 2`). -/
theorem hyp2_wilson {β : ℝ} (hβ : 0 ≤ β) : E8.Hyp2 (SeedPublic.Fw g β) :=
  RPrime.hyp_of_ordSpectral (R5.ordSpectralRep_wilson (G := toUGroup g) hβ)

lemma coe_four (L : ℕ+) : (((2 * (2 * L) : ℕ+)) : ℕ) = 2 * (2 * (L : ℕ)) := by
  simp [PNat.mul_coe]

/-- **E8 concreta.** Para a família pública, se `D_ret(L) ≤ 0,008` com `L ≥ 2`, então
`D_ret(4L) ≤ 0,001998`. -/
theorem wilson_rect_to_4L (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p) (L : ℕ+)
    (hL : 2 ≤ (L : ℕ)) (hD : concreteRectangularDefect C N p L ≤ (8 : ℝ) / 1000) :
    concreteRectangularDefect C N p (2 * (2 * L)) ≤ 1998 / 1000000 := by
  set F := SeedPublic.Fw g (C.beta N p) with hF
  have h2 : E8.Hyp2 F := hyp2_wilson hβ
  set D := concreteRectangularDefect C N p L with hDdef
  have e0 := rectDefect_eq_seed0 g C N p L
  have e1 := rectDefect_eq_seed1 g C N p L
  have e2 := rectDefect_eq_seed2 g C N p L
  have e3 := rectDefect_eq_seed3 g C N p L
  have hδ : D ≤ 0.008 := by norm_num; linarith
  have hD0 : 0 ≤ D := by
    rw [hDdef, e0]; unfold E8.seed0
    linarith [h2.sub0 (L : ℕ) (2 * L) (2 * L) (2 * L) hL (by omega) (by omega) (by omega)]
  have hA := E8.E8_step2 h2 L hL hδ (e0 ▸ le_refl _) (e1 ▸ le_refl _) (e2 ▸ le_refl _)
    (e3 ▸ le_refl _)
  have hsq : D ^ 2 ≤ (0.008 : ℝ) ^ 2 := pow_le_pow_left₀ hD0 hδ 2
  have hA' : E8.Ddef F (2 * L) ≤ 4992 / 1000000 := by norm_num at hA hsq ⊢; nlinarith
  have hDn := E8.D_nonneg2 h2 (2 * L) (by omega)
  have hB := E8.E8_D_step2 h2 (2 * L) (by omega) (by norm_num at hA' ⊢; linarith)
  have hsq2 : E8.Ddef F (2 * L) ^ 2 ≤ (4992 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ hDn hA' 2
  have hC := (E8.seed_le_D2 h2 (2 * (2 * L)) (by omega)).1
  rw [rectDefect_eq_seed0 g C N p (2 * (2 * L)), coe_four]
  norm_num at hB hsq2 ⊢
  nlinarith

/-! ## 2. Representação espectral normalizada (independente de setores) -/

/-- `D_ret(L′)` de Wilson é o `Pure1.Dret` dos pesos normalizados da autobase da fatia `(2L′)³`.
Também devolve `Pure1.Model` (vácuo `j0`, nenhum peso "carregado"). -/
theorem wilson_spectral_Dret {β : ℝ} (hβ : 0 ≤ β) (L' : ℕ) (hL' : 2 ≤ L') :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι),
      (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
      HasSum (fun i => μ i ^ L') (R5.ZqG (toUGroup g) β ![L', 2 * L', 2 * L', 2 * L']) ∧
      Pure1.Model (fun i => (μ i / μ j0) ^ L') j0 (fun _ : Empty => (0 : ℝ)) ∧
      E8.seed0 (SeedPublic.Fw g β) L' =
        Pure1.Dret (fun i => (μ i / μ j0) ^ L') (fun _ : Empty => (0 : ℝ)) := by
  haveI : NeZero (2 * L') := ⟨by omega⟩
  obtain ⟨ι, b, μ, j0, -, hμ0, hmax, -, hpos, hkey⟩ := wilson_eigenbasis (g := g) (2 * L') hβ
  have hs1 := (hkey L' hL').2
  have hs2 := (hkey (2 * L') (by omega)).2
  have hx0 : ∀ i, 0 ≤ (μ i / μ j0) ^ L' := fun i => pow_nonneg (div_nonneg (hμ0 i) hpos.le) _
  have hx1 : ∀ i, (μ i / μ j0) ^ L' ≤ 1 := fun i =>
    pow_le_one₀ (div_nonneg (hμ0 i) hpos.le) ((div_le_one hpos).2 (hmax i))
  have hmL : 0 < μ j0 ^ L' := pow_pos hpos _
  have hxs : HasSum (fun i => (μ i / μ j0) ^ L')
      (R5.ZqG (toUGroup g) β ![L', 2 * L', 2 * L', 2 * L'] / μ j0 ^ L') := by
    simpa [div_pow] using hs1.div_const (μ j0 ^ L')
  have hxs2 : HasSum (fun i => ((μ i / μ j0) ^ L') ^ 2)
      (R5.ZqG (toUGroup g) β ![2 * L', 2 * L', 2 * L', 2 * L'] / (μ j0 ^ L') ^ 2) := by
    refine (hs2.div_const ((μ j0 ^ L') ^ 2)).congr_fun (fun i => ?_)
    rw [div_pow, div_pow]; ring
  have hvac : (μ j0 / μ j0) ^ L' = 1 := by rw [div_self hpos.ne', one_pow]
  have hM : Pure1.Model (fun i => (μ i / μ j0) ^ L') j0 (fun _ : Empty => (0 : ℝ)) :=
    { a_nonneg := hx0, a_le_one := hx1, a_summable := hxs.summable, vac := hvac,
      c_nonneg := (fun e => e.elim), c_le_one := (fun e => e.elim),
      c_summable := summable_empty }
  -- positividade das funções de partição (contêm o termo do vácuo)
  have hZ1 : 0 < R5.ZqG (toUGroup g) β ![L', 2 * L', 2 * L', 2 * L'] := by
    have := hs1.summable.le_tsum j0 (fun i _ => pow_nonneg (hμ0 i) _)
    rw [hs1.tsum_eq] at this; exact lt_of_lt_of_le hmL this
  have hZ2 : 0 < R5.ZqG (toUGroup g) β ![2 * L', 2 * L', 2 * L', 2 * L'] := by
    have := hs2.summable.le_tsum j0 (fun i _ => pow_nonneg (hμ0 i) _)
    rw [hs2.tsum_eq] at this; exact lt_of_lt_of_le (pow_pos hpos _) this
  refine ⟨ι, μ, j0, hμ0, hmax, hpos, hs1, hM, ?_⟩
  unfold Pure1.Dret E8.seed0 SeedPublic.Fw R5.FwG
  simp only [tsum_empty, add_zero]
  rw [hxs.tsum_eq, hxs2.tsum_eq, Real.log_div hZ1.ne' hmL.ne',
    Real.log_div hZ2.ne' (by positivity)]
  simp only [Real.log_pow]
  push_cast; ring

/-! ## 3. Partição arbitrária da autobase -/

/-- Reparticionar os pesos de `Pure1.Model x j0 ∅` em `s` (com `j0 ∈ s`) e `sᶜ` preserva `Dret`
e dá um novo `Pure1.Model`. -/
theorem split_model {ι : Type} {x : ι → ℝ} {j0 : ι}
    (hM : Pure1.Model x j0 (fun _ : Empty => (0 : ℝ))) (s : Set ι) (hj0 : j0 ∈ s) :
    Pure1.Model (fun i : s => x i) ⟨j0, hj0⟩ (fun i : (sᶜ : Set ι) => x i) ∧
      Pure1.Dret (fun i : s => x i) (fun i : (sᶜ : Set ι) => x i) =
        Pure1.Dret x (fun _ : Empty => (0 : ℝ)) := by
  have hsq : Summable (fun i => x i ^ 2) :=
    Pure1.summable_sq_of hM.a_nonneg hM.a_le_one hM.a_summable
  have hM' : Pure1.Model (fun i : s => x i) ⟨j0, hj0⟩ (fun i : (sᶜ : Set ι) => x i) :=
    ⟨fun i => hM.a_nonneg i, fun i => hM.a_le_one i, hM.a_summable.subtype s, hM.vac,
      fun i => hM.a_nonneg i, fun i => hM.a_le_one i, hM.a_summable.subtype sᶜ⟩
  refine ⟨hM', ?_⟩
  unfold Pure1.Dret
  simp only [tsum_empty, add_zero]
  rw [hM.a_summable.tsum_subtype_add_tsum_subtype_compl s,
    hsq.tsum_subtype_add_tsum_subtype_compl s]

/-! ## 4. Teorema final -/

/-- **PURE-2.** Wilson, família pública, qualquer grupo de calibre `g`. Se `D_ret(L) ≤ 0,008`
com `L ≥ 2`, então na escala `L′ = 4L` existe uma autobase do operador de transferência da fatia
`(2L′)³`, com vácuo `j0`, tal que:

* a pureza vale `Tr ρ² ≥ e^{−0,001998}` (forma: `D_ret(L′) = Pure1.Dret x ∅ ≤ 0,001998`);
* para **toda** partição `s` da autobase com `j0 ∈ s` ("neutro"), os pesos de `s` e de `sᶜ`
  satisfazem `pel ≤ 0,001` e `D0 ≤ 0,0059`.

A identificação de `s` com o setor neutro do V4 (`P_0`) é a obrigação aberta. -/
theorem wilson_S1_S2_any_split (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p) (L : ℕ+)
    (hL : 2 ≤ (L : ℕ)) (hD : concreteRectangularDefect C N p L ≤ (8 : ℝ) / 1000) :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι),
      (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
      HasSum (fun i => μ i ^ (4 * (L : ℕ)))
        (R5.ZqG (toUGroup g) (C.beta N p)
          ![4 * (L : ℕ), 2 * (4 * (L : ℕ)), 2 * (4 * (L : ℕ)), 2 * (4 * (L : ℕ))]) ∧
      Pure1.Dret (fun i => (μ i / μ j0) ^ (4 * (L : ℕ))) (fun _ : Empty => (0 : ℝ)) ≤
        1998 / 1000000 ∧
      ∀ s : Set ι, j0 ∈ s →
        Pure1.pel (fun i : s => (μ i / μ j0) ^ (4 * (L : ℕ)))
            (fun i : (sᶜ : Set ι) => (μ i / μ j0) ^ (4 * (L : ℕ))) ≤ 1 / 1000 ∧
          Pure1.D0 (fun i : s => (μ i / μ j0) ^ (4 * (L : ℕ))) ≤ 59 / 10000 := by
  have h4 := wilson_rect_to_4L C N p hβ L hL hD
  rw [rectDefect_eq_seed0 g C N p (2 * (2 * L)), coe_four] at h4
  have e4 : 2 * (2 * (L : ℕ)) = 4 * (L : ℕ) := by ring
  rw [e4] at h4
  obtain ⟨ι, μ, j0, hμ0, hmax, hpos, hs, hM, heq⟩ :=
    wilson_spectral_Dret (g := g) hβ (4 * (L : ℕ)) (by omega)
  refine ⟨ι, μ, j0, hμ0, hmax, hpos, hs, heq ▸ h4, fun s hj0 => ?_⟩
  obtain ⟨hM', hD'⟩ := split_model hM s hj0
  exact Pure1.pure1 hM' (hD' ▸ heq ▸ h4)

end Pure2

#print axioms Pure2.hyp2_wilson
#print axioms Pure2.wilson_rect_to_4L
#print axioms Pure2.wilson_spectral_Dret
#print axioms Pure2.split_model
#print axioms Pure2.wilson_S1_S2_any_split
