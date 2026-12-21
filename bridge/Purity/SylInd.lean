import SylSpec

/-!
# Indução retangular — SYL-ONEBOX, linha `L ≥ 256`

Crédito: SYLforge (one-box.tex, commit 6235f22), seção 4. Formulação usada aqui:
* `Inv s`: para todo box de tempo `s` com lados transversais em `[2L, 2s]`, `a ≤ φ(B_s)`, com
  `B_s = exp(−(m s + c + c/s))`, `m = 0.01/L`, `c = 3.4835`;
* de `s` a `s+1`: alonga os três lados transversais um por vez até `2s+2` (cada passo custa
  `e^{C/s}`, `C = c/3`) e aplica o lema "time".

A função `Z` é abstrata: simétrica pelas permutações dos eixos e com representação espectral
na direção `0` para lados transversais `≥ 2`.
-/

open Real

namespace Syl

/-- Hipóteses abstratas sobre `Z`. -/
structure SymSpec (Z : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  s01 : ∀ a b c d, Z a b c d = Z b a c d
  s12 : ∀ a b c d, Z a b c d = Z a c b d
  s23 : ∀ a b c d, Z a b c d = Z a b d c
  spec : ∀ b c d, 2 ≤ b → 2 ≤ c → 2 ≤ d → Spec (fun t => Z t b c d)

/-- Defeito na direção `0`. -/
noncomputable def A4 (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (t b c d : ℕ) : ℝ :=
  Af (fun t => Z t b c d) t

/-- `B_s`. -/
noncomputable def Bs (L s : ℕ) : ℝ := Real.exp (-((0.01 / L) * s + cc + cc / s))

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ}

lemma A4_swap12 (hZ : SymSpec Z) (t b c d : ℕ) : A4 Z t b c d = A4 Z t c b d := by
  simp only [A4, Af]; rw [hZ.s12 t b c d, hZ.s12 (2 * t) b c d]

lemma A4_rot3 (hZ : SymSpec Z) (t b c d : ℕ) : A4 Z t b c d = A4 Z t d b c := by
  simp only [A4, Af]
  rw [hZ.s23 t b c d, hZ.s12 t b d c, hZ.s23 (2 * t) b c d, hZ.s12 (2 * t) b d c]

lemma bb_le_quarter : bb ≤ 1 / 4 := by linarith [bb_le]

lemma cc_pos : 0 < cc := by unfold cc; norm_num

/-- Cruzamento no eixo `1`, com custo `e^{C/s}`. -/
lemma cross1 (hZ : SymSpec Z) {s w c d : ℕ} (hs : 2 ≤ s) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hw1 : 2 * s ≤ w) (hw2 : w ≤ 2 * s + 2) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρb : ρ * Real.exp (cc / 3 / s) ≤ bb) (hA : A4 Z s (2 * s) c d ≤ phi ρ) :
    A4 Z s w c d ≤ phi (ρ * Real.exp (cc / 3 / s)) := by
  have hs0 : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hv : ((w : ℝ) / (2 * s) - 1) * (cc / 3) ≤ cc / 3 / s := by
    have : (w : ℝ) / (2 * s) - 1 ≤ 1 / s := by
      rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) hs0]
      have : (w : ℝ) ≤ 2 * s + 2 := by exact_mod_cast hw2
      nlinarith
    calc ((w : ℝ) / (2 * s) - 1) * (cc / 3) ≤ 1 / s * (cc / 3) :=
          mul_le_mul_of_nonneg_right this (by linarith [cc_pos])
      _ = cc / 3 / s := by ring
  have hmono : ρ * Real.exp (((w : ℝ) / (2 * s) - 1) * (cc / 3)) ≤ ρ * Real.exp (cc / 3 / s) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hv) hρ0
  have hX := cross (fun a x => Z a x c d) (fun a b => hZ.s01 a b c d)
    (fun x hx => hZ.spec x c d hx hc hd) hs hw1 hρ0 (by linarith [cc_pos]) bb_le_quarter
    (hmono.trans hρb) (fun r hr hrb => hC_num hr hrb) hA
  exact hX.trans (phi_mono (by positivity) hmono (hρb.trans (by linarith [bb_le_quarter])))

/-- Invariante da indução. -/
def Inv (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (L s : ℕ) : Prop :=
  ∀ b c d, 2 * L ≤ b → b ≤ 2 * s → 2 * L ≤ c → c ≤ 2 * s → 2 * L ≤ d → d ≤ 2 * s →
    A4 Z s b c d ≤ phi (Bs L s)

lemma Bs_pos (L s : ℕ) : 0 < Bs L s := Real.exp_pos _

/-- Passo da indução: `Inv s → Inv (s+1)` para `s ≥ L ≥ 1`. -/
theorem inv_step (hZ : SymSpec Z) {L s : ℕ} (hL : 1 ≤ L) (hLs : L ≤ s) (hs : 2 ≤ s)
    (hI : Inv Z L s) : Inv Z L (s + 1) := by
  have hs0 : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set e := Real.exp (cc / 3 / s) with he
  have he1 : 1 ≤ e := Real.one_le_exp (by have := cc_pos; positivity)
  set ρ0 := Bs L s
  have hρ0 : 0 < ρ0 := Bs_pos L s
  have hρ3 : ρ0 * e * e * e = Real.exp (-((0.01 / L) * s + cc)) := by
    simp only [ρ0, Bs, he, ← Real.exp_add]; congr 1; field_simp; ring
  have hms : (0.01 : ℝ) ≤ (0.01 / L) * s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
    have : (L : ℝ) ≤ s := by exact_mod_cast hLs
    nlinarith
  have hρ3b : ρ0 * e * e * e ≤ bb := by
    rw [hρ3]; unfold bb; exact Real.exp_le_exp.2 (by linarith)
  have hpos : 0 < e := Real.exp_pos _
  have h1b : ρ0 * e * e ≤ bb := le_trans (le_mul_of_one_le_right (by positivity) he1) hρ3b
  have h0b : ρ0 * e ≤ bb := le_trans (le_mul_of_one_le_right (by positivity) he1) h1b
  have h00 : ρ0 ≤ bb := le_trans (le_mul_of_one_le_right (by positivity) he1) h0b
  have hq := bb_le_quarter
  -- stage 1: first side up to 2s+2
  have st1 : ∀ b c d, 2 * L ≤ b → b ≤ 2 * s + 2 → 2 * L ≤ c → c ≤ 2 * s → 2 * L ≤ d →
      d ≤ 2 * s → A4 Z s b c d ≤ phi (ρ0 * e) := by
    intro b c d hb1 hb2 hc1 hc2 hd1 hd2
    by_cases hb : b ≤ 2 * s
    · exact (hI b c d hb1 hb hc1 hc2 hd1 hd2).trans
        (phi_mono hρ0.le (le_mul_of_one_le_right hρ0.le he1) (by linarith))
    · push Not at hb
      exact cross1 hZ hs (by omega) (by omega) hb.le hb2 hρ0.le h0b
        (hI (2 * s) c d (by omega) le_rfl hc1 hc2 hd1 hd2)
  -- stage 2
  have st2 : ∀ b c d, 2 * L ≤ b → b ≤ 2 * s + 2 → 2 * L ≤ c → c ≤ 2 * s + 2 → 2 * L ≤ d →
      d ≤ 2 * s → A4 Z s b c d ≤ phi (ρ0 * e * e) := by
    intro b c d hb1 hb2 hc1 hc2 hd1 hd2
    by_cases hc : c ≤ 2 * s
    · exact (st1 b c d hb1 hb2 hc1 hc hd1 hd2).trans
        (phi_mono (by positivity) (le_mul_of_one_le_right (by positivity) he1) (by linarith))
    · push Not at hc
      rw [A4_swap12 hZ]
      refine cross1 hZ hs (by omega) (by omega) hc.le hc2 (by positivity) h1b ?_
      rw [← A4_swap12 hZ]
      exact st1 b (2 * s) d hb1 hb2 (by omega) le_rfl hd1 hd2
  -- stage 3
  have st3 : ∀ b c d, 2 * L ≤ b → b ≤ 2 * s + 2 → 2 * L ≤ c → c ≤ 2 * s + 2 → 2 * L ≤ d →
      d ≤ 2 * s + 2 → A4 Z s b c d ≤ phi (ρ0 * e * e * e) := by
    intro b c d hb1 hb2 hc1 hc2 hd1 hd2
    by_cases hd : d ≤ 2 * s
    · exact (st2 b c d hb1 hb2 hc1 hc2 hd1 hd).trans
        (phi_mono (by positivity) (le_mul_of_one_le_right (by positivity) he1) (by linarith))
    · push Not at hd
      rw [A4_rot3 hZ]
      refine cross1 hZ hs (by omega) (by omega) hd.le hd2 (by positivity) hρ3b ?_
      rw [← A4_rot3 hZ]
      exact st2 b c (2 * s) hb1 hb2 hc1 hc2 (by omega) le_rfl
  -- time step
  intro b c d hb1 hb2 hc1 hc2 hd1 hd2
  have hS := hZ.spec b c d (by omega) (by omega) (by omega)
  have hT := hS.time_step hs (by positivity) (by linarith)
    (st3 b c d hb1 (by omega) hc1 (by omega) hd1 (by omega))
  have hB1 : Bs L (s + 1) ≤ 1 := by
    unfold Bs
    rw [← Real.exp_zero]
    refine Real.exp_le_exp.2 (neg_nonpos.2 ?_)
    have h1 : 0 ≤ (0.01 / (L:ℝ)) * ((s + 1 : ℕ) : ℝ) := by positivity
    have h2 : 0 ≤ cc / ((s + 1 : ℕ) : ℝ) := div_nonneg cc_pos.le (by positivity)
    linarith [cc_pos]
  refine hT.trans (phi_mono (by positivity) ?_ hB1)
  rw [hρ3, ← Real.exp_mul]
  unfold Bs
  refine Real.exp_le_exp.2 ?_
  push_cast
  have e1 : -((0.01 / (L:ℝ)) * s + cc) * ((s + 1) / s) =
      -((0.01 / L) * (s + 1) + cc + cc / s) := by field_simp; ring
  rw [e1]
  have : cc / ((s:ℝ) + 1) ≤ cc / s := div_le_div_of_nonneg_left cc_pos.le hs0 (by linarith)
  linarith

/-- Base da indução. -/
theorem inv_base (hZ : SymSpec Z) {L : ℕ} (hL : 256 ≤ L)
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ 0.058) : Inv Z L L := by
  intro b c d hb1 hb2 hc1 hc2 hd1 hd2
  obtain rfl : b = 2 * L := by omega
  obtain rfl : c = 2 * L := by omega
  obtain rfl : d = 2 * L := by omega
  refine h0.trans (base_num ?_ ?_)
  · unfold Bs
    refine Real.exp_le_exp.2 ?_
    have hL0 : (256:ℝ) ≤ L := by exact_mod_cast hL
    have e1 : (0.01 / (L:ℝ)) * L = 0.01 := by field_simp
    rw [e1]
    have : cc / (L:ℝ) ≤ cc / 256 := div_le_div_of_nonneg_left cc_pos.le (by norm_num) hL0
    linarith
  · unfold Bs
    have : Real.exp (-((0.01 / (L:ℝ)) * L + cc + cc / L)) ≤ bb := by
      unfold bb; refine Real.exp_le_exp.2 ?_
      have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      have e1 : (0.01 / (L:ℝ)) * L = 0.01 := by field_simp
      rw [e1]; have := div_pos cc_pos hL0; linarith
    linarith [bb_le_quarter]

/-- **Teorema de pureza (SYLforge), linha `L ≥ 256`, forma abstrata.** Se `a_L ≤ 0.058`, então para
todo `S ≥ L` o defeito isotrópico em `S` é `≤ 2·exp(−S/(100 L))`. -/
theorem purity_abstract (hZ : SymSpec Z) {L : ℕ} (hL : 256 ≤ L)
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ 0.058) :
    ∀ S, L ≤ S → A4 Z S (2 * S) (2 * S) (2 * S) ≤ 2 * Real.exp (-((S : ℝ) / (100 * L))) := by
  have hInv : ∀ S, L ≤ S → Inv Z L S := by
    intro S hS
    induction S, hS using Nat.le_induction with
    | base => exact inv_base hZ hL h0
    | succ n hn ih => exact inv_step hZ (by omega) hn (by omega) ih
  intro S hS
  have h := hInv S hS (2 * S) (2 * S) (2 * S) (by omega) le_rfl (by omega) le_rfl (by omega) le_rfl
  refine h.trans ((phi_le_two_mul (Bs_pos L S).le).trans ?_)
  have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hS0 : (0:ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  unfold Bs
  have : Real.exp (-((0.01 / (L:ℝ)) * S + cc + cc / S)) ≤ Real.exp (-((S : ℝ) / (100 * L))) := by
    refine Real.exp_le_exp.2 ?_
    have e1 : (0.01 / (L:ℝ)) * S = S / (100 * L) := by field_simp; norm_num
    rw [e1]; have := div_pos cc_pos hS0; linarith [cc_pos]
  linarith

end Syl
