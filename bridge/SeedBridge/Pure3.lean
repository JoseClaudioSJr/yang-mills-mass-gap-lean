import Pure2
import Pure3Center

/-!
# PURE-3 — setores elétricos físicos no Wilson concreto

Junta:
* `Pure3Sectors` — projetores `P_e`, traço independente da base, autobase por setor;
* `Pure3Center` — `Ω_k` das torções de centro na fatia R5, `T Ω_k = Ω_k T`, vácuo neutro;
* `Pure2.wilson_rect_to_4L` — E8 concreta (`D_ret(L) ≤ 0,008 ⇒ D_ret(4L) ≤ 0,001998`);
* `Pure1.pure1`.

## Definições físicas (V4)
Na fatia `(ℤ/n)³` com `T = wilsonTransfer g n hβ` e `Ω_k = omegaW z n k`:
* `P_e = 2⁻³ Σ_k (−1)^{e·k} Ω_k` (`proj`);
* `Z_e(t) = Tr(P_e Tᵗ)` (`ZsecW`), e `wilson_sector_traces` mostra que essa soma diagonal é a
  mesma em **toda** base de Hilbert;
* `Z^{(k)}(t) = Tr(Ω_k Tᵗ) = Σ_e (−1)^{e·k} Z_e(t)` e `Σ_e Z_e(t) = Z(t, n, n, n)`
  (a função de partição pública `R5.ZqG`);
* `p_el = 1 − Z_0(L)/Z(L)`, `D₀ = 2 log Z_0(L) − log Z_0(2L)`.

## Teorema final
`wilson_S1_S2_sectors`: para todo grupo de calibre com um `z` central involutivo (SU(2): `z = −1`,
ver `wilson_S1_S2_neg_one`), se `D_ret(L) ≤ 0,008` com `L ≥ 2`, então em `4L` (fatia
`(ℤ/8L)³`) valem **S1** `p_el ≤ 0,001` e **S2** `D₀ ≤ 0,0059`, com os setores físicos.
-/

set_option autoImplicit false

noncomputable section

open YangMills YangMills.Wilson
open YangMillsMassGap YangMillsMassGap.PublicBridge
open MassGapBridge MassGapBridge.TransferKernel

namespace Pure3

/-! ## 1. Do modelo setorial ao `Pure1.Model` (abstrato) -/

section Abstract

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ω : K3 → E →L[ℂ] E} {T : E →L[ℂ] E} {ιw : Type} {w : HilbertBasis ιw ℂ E}
  {ν : ιw → ℝ}

/-- `Z_e(t) = Tr(P_e Tᵗ)` (parte real; o traço é real, ver `sector_eigen`). -/
def Zsec (ω : K3 → E →L[ℂ] E) (T : E →L[ℂ] E) (e : K3) (t : ℕ) : ℝ :=
  (trace (proj ω e * T ^ t)).re

lemma sum_ite_zero (f : K3 → ℝ) :
    ∑ e, (if e = 0 then 0 else f e) = ∑ e, f e - f 0 := by
  have h : ∀ e, f e = (if e = 0 then f e else 0) + (if e = 0 then 0 else f e) := by
    intro e; split_ifs <;> simp
  conv_rhs => rw [Finset.sum_congr rfl fun e _ => h e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- **Modelo setorial.** Pesos do setor neutro `a_i = (μ⁰_i/‖T‖)^L` e dos setores carregados
`c_{(e,i)} = (μᵉ_i/‖T‖)^L` (`e ≠ 0`) formam um `Pure1.Model`, com
`Σ a = Z_0(L)/‖T‖^L`, `Σ a² = Z_0(2L)/‖T‖^{2L}`, `Σ a + Σ c = Σ_e Z_e(L)/‖T‖^L`, etc. -/
theorem SectorData.pure_model (hS : SectorData T ω w ν) (hT : 0 < ‖T‖) {v : E} (hv0 : v ≠ 0)
    (hv : T v = (‖T‖ : ℂ) • v) (hvn : ∀ k, ω k v = v) (m : ℕ) :
    ∃ (ι : Type) (a : ι → ℝ) (j0 : ι) (κ : Type) (c : κ → ℝ),
      Pure1.Model a j0 c ∧
      ∑' i, a i = Zsec ω T 0 (m + 2) / ‖T‖ ^ (m + 2) ∧
      ∑' i, a i ^ 2 = Zsec ω T 0 (2 * m + 2 + 2) / ‖T‖ ^ (2 * m + 2 + 2) ∧
      ∑' i, a i + ∑' k, c k = (∑ e, Zsec ω T e (m + 2)) / ‖T‖ ^ (m + 2) ∧
      ∑' i, a i ^ 2 + ∑' k, c k ^ 2 =
        (∑ e, Zsec ω T e (2 * m + 2 + 2)) / ‖T‖ ^ (2 * m + 2 + 2) := by
  have H := fun e => hS.sector_eigen e
  choose ι b μ hb hμ0 hμle _hadapt htr using H
  obtain ⟨j0, hj0⟩ := hS.vacuum_index hv0 hv hvn (b 0) (μ 0) (hb 0)
  set lam := ‖T‖ with hlam
  set wgt : ∀ e, ι e → ℝ := fun e i => (μ e i / lam) ^ (m + 2) with hwgt
  have hw0 : ∀ e i, 0 ≤ wgt e i := fun e i => pow_nonneg (div_nonneg (hμ0 e i) hT.le) _
  have hw1 : ∀ e i, wgt e i ≤ 1 := fun e i =>
    pow_le_one₀ (div_nonneg (hμ0 e i) hT.le) ((div_le_one hT).2 (hμle e i))
  have hs1 : ∀ e, HasSum (wgt e) (Zsec ω T e (m + 2) / lam ^ (m + 2)) := by
    intro e
    have h := ((htr e m).2).div_const (lam ^ (m + 2))
    refine h.congr_fun fun i => ?_
    simp only [hwgt, div_pow]
  have hexp : (m + 2) * 2 = 2 * m + 2 + 2 := by ring
  have hs2 : ∀ e, HasSum (fun i => wgt e i ^ 2)
      (Zsec ω T e (2 * m + 2 + 2) / lam ^ (2 * m + 2 + 2)) := by
    intro e
    have h := ((htr e (2 * m + 2)).2).div_const (lam ^ (2 * m + 2 + 2))
    refine h.congr_fun fun i => ?_
    simp only [hwgt]
    rw [← pow_mul, hexp, div_pow]
  -- pesos carregados
  set c : (Σ e : K3, ι e) → ℝ := fun p => if p.1 = 0 then 0 else wgt p.1 p.2 with hc
  have hc0 : ∀ p, 0 ≤ c p := fun p => by
    simp only [hc]; split_ifs
    · exact le_rfl
    · exact hw0 _ _
  have hc1 : ∀ p, c p ≤ 1 := fun p => by
    simp only [hc]; split_ifs
    · exact zero_le_one
    · exact hw1 _ _
  have hcf : ∀ e, HasSum (fun i => c ⟨e, i⟩)
      (if e = 0 then 0 else Zsec ω T e (m + 2) / lam ^ (m + 2)) := by
    intro e
    by_cases he : e = 0
    · simp only [hc, he, if_true]; exact hasSum_zero
    · simp only [hc, he, if_false]; exact hs1 e
  have hcf2 : ∀ e, HasSum (fun i => c ⟨e, i⟩ ^ 2)
      (if e = 0 then 0 else Zsec ω T e (2 * m + 2 + 2) / lam ^ (2 * m + 2 + 2)) := by
    intro e
    by_cases he : e = 0
    · simp only [hc, he, if_true]; simpa using (hasSum_zero : HasSum (fun _ : ι e => (0 : ℝ)) 0)
    · simp only [hc, he, if_false]; exact hs2 e
  have hcs : Summable c :=
    (summable_sigma_of_nonneg hc0).2 ⟨fun e => (hcf e).summable, Summable.of_finite⟩
  have hcs2 : Summable fun p => c p ^ 2 :=
    (summable_sigma_of_nonneg fun p => sq_nonneg (c p)).2
      ⟨fun e => (hcf2 e).summable, Summable.of_finite⟩
  have htc : ∑' p, c p = (∑ e, Zsec ω T e (m + 2)) / lam ^ (m + 2) -
      Zsec ω T 0 (m + 2) / lam ^ (m + 2) := by
    rw [hcs.tsum_sigma, tsum_fintype]
    simp_rw [fun e => (hcf e).tsum_eq]
    rw [sum_ite_zero (fun e => Zsec ω T e (m + 2) / lam ^ (m + 2)), Finset.sum_div]
  have htc2 : ∑' p, c p ^ 2 = (∑ e, Zsec ω T e (2 * m + 2 + 2)) / lam ^ (2 * m + 2 + 2) -
      Zsec ω T 0 (2 * m + 2 + 2) / lam ^ (2 * m + 2 + 2) := by
    rw [hcs2.tsum_sigma, tsum_fintype]
    simp_rw [fun e => (hcf2 e).tsum_eq]
    rw [sum_ite_zero (fun e => Zsec ω T e (2 * m + 2 + 2) / lam ^ (2 * m + 2 + 2)),
      Finset.sum_div]
  have hvac : wgt 0 j0 = 1 := by
    simp only [hwgt, hj0, div_self hT.ne', one_pow]
  refine ⟨ι 0, wgt 0, j0, (Σ e : K3, ι e), c,
    ⟨hw0 0, hw1 0, (hs1 0).summable, hvac, hc0, hc1, hcs⟩,
    (hs1 0).tsum_eq, (hs2 0).tsum_eq, ?_, ?_⟩
  · rw [(hs1 0).tsum_eq, htc]; ring
  · rw [(hs2 0).tsum_eq, htc2]; ring

end Abstract

/-! ## 2. O Wilson concreto -/

variable {g : GaugeGroup}

/-- `Ω_k` na fatia cúbica `(ℤ/n)³`. -/
def omegaW (z : ↥(toUGroup g).carrier) (n : ℕ) [NeZero n] :
    K3 → SliceSpace g n →L[ℂ] SliceSpace g n :=
  omega (S := ![n, n, n]) z

/-- `Z_e(t) = Tr(P_e Tᵗ)` para o operador de Wilson da fatia `(ℤ/n)³`. -/
def ZsecW (z : ↥(toUGroup g).carrier) (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) (e : K3)
    (t : ℕ) : ℝ :=
  Zsec (omegaW z n) (wilsonTransfer g n hβ) e t

/-- Os dados de setor do Wilson: `T` compacto e positivo, autobase de `wilson_eigenbasis`,
ação de centro `Ω`, comutação. -/
theorem wilson_sectorData {z : ↥(toUGroup g).carrier} (hz : CentralInv z) (n : ℕ) [NeZero n]
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ιw : Type) (w : HilbertBasis ιw ℂ (SliceSpace g n)) (ν : ιw → ℝ),
      SectorData (wilsonTransfer g n hβ) (omegaW z n) w ν ∧
      ∀ t, 2 ≤ t →
        HasSum (fun i => inner ℂ (w i) ((wilsonTransfer g n hβ ^ t) (w i)))
          ((R5.ZqG (toUGroup g) β ![t, n, n, n] : ℝ) : ℂ) := by
  obtain ⟨ιw, w, ν, -, hw, hν0, -, -, -, hkey⟩ := wilson_eigenbasis (g := g) n hβ
  refine ⟨ιw, w, ν, ⟨centerAction_omega hz, fun k => ?_, ?_, ?_, hw, hν0, ?_⟩,
    fun t ht => (hkey t ht).1⟩
  · unfold wilsonTransfer omegaW
    exact commute_transfer_omega hz hβ k
  · exact R5.transferOp_isCompactOperator hβ
  · exact R5.transferOp_isPositive hβ
  · exact (hkey 2 le_rfl).2.summable

/-- **Identificação dos traços setoriais com as definições do V4.**
1. `Z_e(t) = Tr(P_e Tᵗ)`: a diagonal de `P_e Tᵗ` soma `Z_e(t)` em **toda** base de Hilbert;
2. `Z^{(k)}(t) = Tr(Ω_k Tᵗ) = Σ_e (−1)^{e·k} Z_e(t)`, em toda base;
3. `Σ_e Z_e(t) = Z(t, n, n, n)` (a função de partição pública);
4. `Z_e(t) ≥ 0`;
5. o vetor principal é neutro: `P_0 v = v`, `Ω_k v = v`. -/
theorem wilson_sector_traces {z : ↥(toUGroup g).carrier} (hz : CentralInv z) (n : ℕ) [NeZero n]
    {β : ℝ} (hβ : 0 ≤ β) :
    (∀ (e : K3) (m : ℕ) {ι : Type} (b : HilbertBasis ι ℂ (SliceSpace g n)),
      HasSum (fun i => inner ℂ (b i) ((proj (omegaW z n) e * wilsonTransfer g n hβ ^ (m + 2))
        (b i))) ((ZsecW z n hβ e (m + 2) : ℝ) : ℂ)) ∧
    (∀ (k : K3) (m : ℕ) {ι : Type} (b : HilbertBasis ι ℂ (SliceSpace g n)),
      HasSum (fun i => inner ℂ (b i) ((omegaW z n k * wilsonTransfer g n hβ ^ (m + 2)) (b i)))
        ((∑ e, (chi e k : ℝ) * ZsecW z n hβ e (m + 2) : ℝ) : ℂ)) ∧
    (∀ m : ℕ, ∑ e, ZsecW z n hβ e (m + 2) = R5.ZqG (toUGroup g) β ![m + 2, n, n, n]) ∧
    (∀ (e : K3) (m : ℕ), 0 ≤ ZsecW z n hβ e (m + 2)) ∧
    (∃ v : SliceSpace g n, ‖v‖ = 1 ∧
      wilsonTransfer g n hβ v = (‖wilsonTransfer g n hβ‖ : ℂ) • v ∧
      proj (omegaW z n) 0 v = v ∧ ∀ k, omegaW z n k v = v) := by
  obtain ⟨ιw, w, ν, hS, hZ⟩ := wilson_sectorData hz n hβ
  have hreal : ∀ e m, trace (proj (omegaW z n) e * wilsonTransfer g n hβ ^ (m + 2)) =
      ((ZsecW z n hβ e (m + 2) : ℝ) : ℂ) := by
    intro e m
    obtain ⟨_ι, _b, _μ, _h1, _h2, _h3, _h4, h⟩ := hS.sector_eigen e
    exact (h m).1
  have hsec : ∀ (e : K3) (m : ℕ) {ι : Type} (b : HilbertBasis ι ℂ (SliceSpace g n)),
      HasSum (fun i => inner ℂ (b i) ((proj (omegaW z n) e * wilsonTransfer g n hβ ^ (m + 2))
        (b i))) ((ZsecW z n hβ e (m + 2) : ℝ) : ℂ) := by
    intro e m ι b
    rw [← hreal]
    exact hS.hasSum_trace_sector e m b
  refine ⟨hsec, fun k m ι b => ?_, fun m => ?_, fun e m => ?_, ?_⟩
  · have h := hS.hasSum_trace_twist k m b
    simp_rw [hreal] at h
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
    exact h
  · have h1 := hS.hasSum_trace_total m w
    have h2 := hZ (m + 2) (by omega)
    simp_rw [hreal] at h1
    have := h1.unique h2
    exact_mod_cast this
  · obtain ⟨_ι, _b, μ, _h1, hμ0, _h3, _h4, h⟩ := hS.sector_eigen e
    have := (h m).2
    unfold ZsecW Zsec
    exact this.nonneg fun i => pow_nonneg (hμ0 i) _
  · obtain ⟨v, hv1, hv, -, hvn⟩ := ground_state_neutral (S := ![n, n, n]) hz hβ
    exact ⟨v, hv1, hv, hS.proj_zero_of_neutral hvn, hvn⟩

/-- Núcleo do teorema final, em `L' = m + 2` e `n = 2L'`. -/
theorem wilson_core {z : ↥(toUGroup g).carrier} (hz : CentralInv z) {β : ℝ} (hβ : 0 ≤ β)
    (m : ℕ) (n : ℕ) [NeZero n] (hn : n = 2 * (m + 2))
    (hseed : E8.seed0 (SeedPublic.Fw g β) (m + 2) ≤ 1998 / 1000000) :
    1 - ZsecW z n hβ 0 (m + 2) / R5.ZqG (toUGroup g) β ![m + 2, n, n, n] ≤ 1 / 1000 ∧
      2 * Real.log (ZsecW z n hβ 0 (m + 2)) - Real.log (ZsecW z n hβ 0 (2 * (m + 2))) ≤
        59 / 10000 := by
  obtain ⟨ιw, w, ν, hS, -⟩ := wilson_sectorData hz n hβ
  obtain ⟨-, -, hsum, -, -⟩ := wilson_sector_traces hz n hβ
  obtain ⟨hT, v, hv1, hv, -, -⟩ :=
    R5.transferOp_spectral_gap (G := toUGroup g) (S := ![n, n, n]) hβ
  obtain ⟨v, hv1, hv, -, hvn⟩ := ground_state_neutral (S := ![n, n, n]) hz hβ
  have hv0 : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hv1; exact zero_ne_one hv1
  obtain ⟨ι, a, j0, κ, c, hM, ha1, ha2, hac1, hac2⟩ :=
    hS.pure_model (T := wilsonTransfer g n hβ) hT hv0 hv hvn m
  have e2 : 2 * m + 2 + 2 = 2 * (m + 2) := by ring
  have hs1 : ∑ e, Zsec (omegaW z n) (wilsonTransfer g n hβ) e (m + 2) =
      R5.ZqG (toUGroup g) β ![m + 2, n, n, n] := hsum m
  have hs2 : ∑ e, Zsec (omegaW z n) (wilsonTransfer g n hβ) e (2 * m + 2 + 2) =
      R5.ZqG (toUGroup g) β ![2 * m + 2 + 2, n, n, n] := hsum (2 * m + 2)
  rw [hs1] at hac1
  rw [hs2] at hac2
  rw [e2] at ha2 hac2
  have ha1' : ∑' i, a i = ZsecW z n hβ 0 (m + 2) / ‖wilsonTransfer g n hβ‖ ^ (m + 2) := ha1
  have ha2' : ∑' i, a i ^ 2 =
      ZsecW z n hβ 0 (2 * (m + 2)) / ‖wilsonTransfer g n hβ‖ ^ (2 * (m + 2)) := ha2
  clear ha1 ha2
  set lam := ‖wilsonTransfer g n hβ‖ with hlam
  set Z1 := R5.ZqG (toUGroup g) β ![m + 2, n, n, n] with hZ1
  set Z2 := R5.ZqG (toUGroup g) β ![2 * (m + 2), n, n, n] with hZ2
  set A1 := ZsecW z n hβ 0 (m + 2) with hA1
  set A2 := ZsecW z n hβ 0 (2 * (m + 2)) with hA2
  obtain ⟨hA, hB, -, -, ht, hv', -, -⟩ := hM.basic
  have hT' : 0 < lam := hT
  have hL1 : 0 < lam ^ (m + 2) := pow_pos hT' _
  have hL2 : 0 < lam ^ (2 * (m + 2)) := pow_pos hT' _
  -- positividade
  have hA1p : 0 < A1 := by
    have : 1 ≤ A1 / lam ^ (m + 2) := by
      rw [← ha1']; exact hA
    have := (le_div_iff₀ hL1).1 this; linarith
  have hA2p : 0 < A2 := by
    have : 1 ≤ A2 / lam ^ (2 * (m + 2)) := by
      rw [← ha2']; exact hB
    have := (le_div_iff₀ hL2).1 this; linarith
  have hZ1p : 0 < Z1 := by
    have h : 1 ≤ Z1 / lam ^ (m + 2) := by rw [← hac1]; linarith
    have := (le_div_iff₀ hL1).1 h; linarith
  have hZ2p : 0 < Z2 := by
    have h : 1 ≤ Z2 / lam ^ (2 * (m + 2)) := by rw [← hac2]; linarith
    have := (le_div_iff₀ hL2).1 h; linarith
  -- D_ret = seed0
  have hDret : Pure1.Dret a c = E8.seed0 (SeedPublic.Fw g β) (m + 2) := by
    unfold Pure1.Dret E8.seed0 SeedPublic.Fw R5.FwG
    rw [hac1, hac2, Real.log_div hZ1p.ne' hL1.ne', Real.log_div hZ2p.ne' hL2.ne',
      Real.log_pow, Real.log_pow]
    rw [hn] at hZ1 hZ2
    rw [hZ1, hZ2]
    push_cast
    ring
  obtain ⟨hpel, hD0⟩ := Pure1.pure1 hM (hDret ▸ hseed)
  constructor
  · unfold Pure1.pel at hpel
    rw [hac1, ha1'] at hpel
    rwa [div_div_div_cancel_right₀ hL1.ne'] at hpel
  · unfold Pure1.D0 at hD0
    rw [ha1', ha2', Real.log_div hA1p.ne' hL1.ne', Real.log_div hA2p.ne' hL2.ne', Real.log_pow,
      Real.log_pow] at hD0
    have : 2 * Real.log A1 - Real.log A2 =
        2 * (Real.log A1 - ((m + 2 : ℕ) : ℝ) * Real.log lam) -
          (Real.log A2 - ((2 * (m + 2) : ℕ) : ℝ) * Real.log lam) := by
      push_cast; ring
    rw [this]
    exact hD0

/-- **PURE-3, teorema final.** Para todo grupo de calibre `g` e todo `z` central involutivo:
se a semente retangular vale em `L ≥ 2` (`D_ret(L) ≤ 0,008`), então em `4L`, na fatia
`(ℤ/n)³` com `n = 8L`, os **setores físicos** satisfazem
* **S1** `p_el = 1 − Z_0(4L)/Z(4L) ≤ 0,001`;
* **S2** `D₀ = 2 log Z_0(4L) − log Z_0(8L) ≤ 0,0059`,
com `Z_e(t) = Tr(P_e Tᵗ)`, `P_e = 2⁻³ Σ_k (−1)^{e·k} Ω_k`. A semente **não** é assumida
demonstrada: é a hipótese `hD`. -/
theorem wilson_S1_S2_sectors (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p) (L : ℕ+)
    (hL : 2 ≤ (L : ℕ)) (hD : concreteRectangularDefect C N p L ≤ (8 : ℝ) / 1000)
    {z : ↥(toUGroup g).carrier} (hz : CentralInv z) (n : ℕ) [NeZero n]
    (hn : n = 2 * (4 * (L : ℕ))) :
    1 - ZsecW z n hβ 0 (4 * (L : ℕ)) /
        R5.ZqG (toUGroup g) (C.beta N p) ![4 * (L : ℕ), n, n, n] ≤ 1 / 1000 ∧
      2 * Real.log (ZsecW z n hβ 0 (4 * (L : ℕ))) -
          Real.log (ZsecW z n hβ 0 (2 * (4 * (L : ℕ)))) ≤ 59 / 10000 := by
  have h4 := Pure2.wilson_rect_to_4L C N p hβ L hL hD
  rw [rectDefect_eq_seed0 g C N p (2 * (2 * L)), Pure2.coe_four] at h4
  have e4 : 2 * (2 * (L : ℕ)) = 4 * (L : ℕ) := by ring
  rw [e4] at h4
  obtain ⟨m, hm⟩ : ∃ m, 4 * (L : ℕ) = m + 2 := ⟨4 * (L : ℕ) - 2, by omega⟩
  rw [hm] at h4 hn ⊢
  exact wilson_core hz hβ m n hn h4

/-! ## 3. SU(2): `z = −1` -/

/-- Se `−1 ∈ g` (por exemplo SU(2)), então `z = −1` é central e involutivo. -/
theorem neg_one_centralInv (h : (-1 : UnitaryRepresentation g.n) ∈ g.image) :
    ∃ z : ↥(toUGroup g).carrier, CentralInv z ∧
      (z : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) = -1 := by
  set u : UnitaryRepresentation g.n := -1
  have hmem : ((u : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)) ∈ (toUGroup g).carrier :=
    Submonoid.mem_map.2 ⟨u, h, rfl⟩
  have hu : ((u : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)) = -1 := by
    simp only [u]
    rw [Unitary.coe_neg]
    rfl
  refine ⟨⟨_, hmem⟩, ⟨fun v => ?_, ?_⟩, hu⟩
  · apply Subtype.ext
    simp only [Submonoid.coe_mul, hu, neg_one_mul, mul_neg_one]
  · apply Subtype.ext
    simp only [Submonoid.coe_mul, hu, neg_mul_neg, mul_one, Submonoid.coe_one]

/-- **Wilson SU(2)** (e todo grupo com `−1`): `D_ret(L) ≤ 0,008` com `L ≥ 2` implica S1 e S2 em
`4L`, com os setores elétricos físicos de `z = −1`. -/
theorem wilson_S1_S2_neg_one (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p) (L : ℕ+)
    (hL : 2 ≤ (L : ℕ)) (hD : concreteRectangularDefect C N p L ≤ (8 : ℝ) / 1000)
    (hneg : (-1 : UnitaryRepresentation g.n) ∈ g.image) (n : ℕ) [NeZero n]
    (hn : n = 2 * (4 * (L : ℕ))) :
    ∃ z : ↥(toUGroup g).carrier,
      (z : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) = -1 ∧
      1 - ZsecW z n hβ 0 (4 * (L : ℕ)) /
          R5.ZqG (toUGroup g) (C.beta N p) ![4 * (L : ℕ), n, n, n] ≤ 1 / 1000 ∧
        2 * Real.log (ZsecW z n hβ 0 (4 * (L : ℕ))) -
            Real.log (ZsecW z n hβ 0 (2 * (4 * (L : ℕ)))) ≤ 59 / 10000 := by
  obtain ⟨z, hz, hz1⟩ := neg_one_centralInv hneg
  exact ⟨z, hz1, wilson_S1_S2_sectors C N p hβ L hL hD hz n hn⟩

end Pure3

#print axioms Pure3.sum_proj
#print axioms Pure3.proj_mul_proj
#print axioms Pure3.omega_eq_sum
#print axioms Pure3.hasSum_trace_indep
#print axioms Pure3.SectorData.sector_eigen
#print axioms Pure3.SectorData.hasSum_trace_twist
#print axioms Pure3.SectorData.vacuum_index
#print axioms Pure3.SectorData.pure_model
#print axioms Pure3.kernel_twist
#print axioms Pure3.centerAction_omega
#print axioms Pure3.commute_transfer_omega
#print axioms Pure3.ground_state_neutral
#print axioms Pure3.wilson_sector_traces
#print axioms Pure3.wilson_core
#print axioms Pure3.wilson_S1_S2_sectors
#print axioms Pure3.neg_one_centralInv
#print axioms Pure3.wilson_S1_S2_neg_one
