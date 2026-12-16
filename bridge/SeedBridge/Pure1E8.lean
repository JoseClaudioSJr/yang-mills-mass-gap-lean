import Pure1
import YangMillsMassGap.E8_Machine

/-!
# PURE-1 + E8 — da semente retangular única a S1 ∧ S2

Composição com a máquina E8 do Corridor (`YangMillsMassGap.E8`, sem alterações).

* `seed0 F L = 2F(L,2L,2L,2L) − F(2L,2L,2L,2L)` é exatamente o `D_ret` do V4
  na geometria `L × (2L)³`.
* `rect_seed_to_4L`: as quatro sementes retangulares `≤ δ ≤ 0,008` ⇒ `seed0 F (4L) ≤ 0,001998`.
* `cubic_seed_to_4L`: `Ddef F L ≤ 0,008` ⇒ `seed0 F (4L) ≤ 0,001998`.
* `rect_seed_S1_S2`: se, além disso, `seed0 F (4L)` admite a representação espectral setorial
  do PURE-1, então `pel ≤ 0,001` e `D0 ≤ 0,0059` na escala `4L`.

A instância `Hyp F` para Wilson **não** é fornecida aqui; é uma hipótese.
A representação espectral setorial em `4L` também é hipótese (`hrep`).
-/

open YangMillsMassGap.E8

namespace Pure1

variable {F : ℕ → ℕ → ℕ → ℕ → ℝ}

lemma seed0_nonneg (h : Hyp F) (L : ℕ) : 0 ≤ seed0 F L := by
  unfold seed0; linarith [h.sub0 L (2 * L) (2 * L) (2 * L)]

/-- Duas duplicações a partir de `Ddef(2L) ≤ 0,004992`. -/
lemma from_D2 (h : Hyp F) (L : ℕ) (hD2 : Ddef F (2 * L) ≤ 4992 / 1000000) :
    seed0 F (2 * (2 * L)) ≤ 1998 / 1000000 := by
  have hD0 := D_nonneg h (2 * L)
  have hstep := E8_D_step h (2 * L) (by norm_num at hD2 ⊢; linarith)
  have hsq : Ddef F (2 * L) ^ 2 ≤ (4992 / 1000000) ^ 2 := pow_le_pow_left₀ hD0 hD2 2
  have hs := (seed_le_D h (2 * (2 * L))).1
  norm_num at hstep hsq ⊢
  nlinarith

/-- **Semente retangular única → escala `4L`.** -/
theorem rect_seed_to_4L (h : Hyp F) (L : ℕ) {δ : ℝ} (hδ : δ ≤ 0.008)
    (h0 : seed0 F L ≤ δ) (h1 : seed1 F L ≤ δ) (h2 : seed2 F L ≤ δ) (h3 : seed3 F L ≤ δ) :
    seed0 F (2 * (2 * L)) ≤ 1998 / 1000000 := by
  have hδ0 : 0 ≤ δ := le_trans (seed0_nonneg h L) h0
  have hstep := E8_step h L hδ h0 h1 h2 h3
  have hsq : δ ^ 2 ≤ (0.008 : ℝ) ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
  apply from_D2 h L
  norm_num at hstep hsq ⊢
  nlinarith

/-- **Semente cúbica → escala `4L`.** -/
theorem cubic_seed_to_4L (h : Hyp F) (L : ℕ) (hD : Ddef F L ≤ 0.008) :
    seed0 F (2 * (2 * L)) ≤ 1998 / 1000000 := by
  have hD0 := D_nonneg h L
  have hstep := E8_D_step h L hD
  have hsq : Ddef F L ^ 2 ≤ (0.008 : ℝ) ^ 2 := pow_le_pow_left₀ hD0 hD 2
  apply from_D2 h L
  norm_num at hstep hsq ⊢
  nlinarith

/-- **PURE-1 + E8.** Semente retangular única `≤ 0,008` em `L` e representação espectral
setorial de `seed0 F (4L)` ⇒ S1 e S2 em `4L`. -/
theorem rect_seed_S1_S2 {ι κ : Type*} (h : Hyp F) (L : ℕ) {δ : ℝ} (hδ : δ ≤ 0.008)
    (h0 : seed0 F L ≤ δ) (h1 : seed1 F L ≤ δ) (h2 : seed2 F L ≤ δ) (h3 : seed3 F L ≤ δ)
    {a : ι → ℝ} {j0 : ι} {c : κ → ℝ} (hM : Model a j0 c)
    (hrep : seed0 F (2 * (2 * L)) = Dret a c) :
    pel a c ≤ 1 / 1000 ∧ D0 a ≤ 59 / 10000 :=
  pure1 hM (hrep ▸ rect_seed_to_4L h L hδ h0 h1 h2 h3)

/-- Mesma conclusão a partir da semente cúbica. -/
theorem cubic_seed_S1_S2 {ι κ : Type*} (h : Hyp F) (L : ℕ) (hD : Ddef F L ≤ 0.008)
    {a : ι → ℝ} {j0 : ι} {c : κ → ℝ} (hM : Model a j0 c)
    (hrep : seed0 F (2 * (2 * L)) = Dret a c) :
    pel a c ≤ 1 / 1000 ∧ D0 a ≤ 59 / 10000 :=
  pure1 hM (hrep ▸ cubic_seed_to_4L h L hD)

end Pure1

#print axioms Pure1.rect_seed_to_4L
#print axioms Pure1.cubic_seed_to_4L
#print axioms Pure1.rect_seed_S1_S2
#print axioms Pure1.cubic_seed_S1_S2
