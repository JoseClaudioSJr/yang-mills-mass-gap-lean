import Mathlib

/-!
# PURE-1 — Unificação das sementes S1 e S2

Lema auxiliar. **Não altera o protocolo V4 e não demonstra a semente.**

Modelo espectral abstrato, normalizado pelo autovalor do vácuo:

* `a i ∈ [0,1]` são os pesos térmicos `λᵢ^L / λ₀^L` dos estados do setor **neutro**;
  o vácuo `j0` está nesse setor e tem peso `1`. O vácuo não precisa ser simples.
* `c k ∈ [0,1]` são os pesos dos estados de **todos os demais setores**, reunidos numa
  única família.
* No tempo `2L` os pesos são os quadrados.

Grandezas, com `Z(L) = ∑a + ∑c` e `Z(2L) = ∑a² + ∑c²`:

* `Dret = 2 log Z(L) − log Z(2L) = −log Tr(ρ_L²)` (`Dret_eq_neg_log_purity`);
* `D0   = 2 log Z₀(L) − log Z₀(2L)`, com `Z₀(L) = ∑a` e `Z₀(2L) = ∑a²`;
* `pel  = 1 − Z₀(L)/Z(L)`.

Resultados:

* `D0_le_Dret`: `Dret < log 2 ⇒ D0 ≤ Dret`;
* `pure1`: `Dret ≤ 0,001998 ⇒ pel ≤ 0,001 ∧ D0 ≤ 0,0059`.

Para Wilson, a hipótese "vácuo no setor neutro com peso máximo" vem de Perron–Frobenius:
`T` melhora positividade e `Ω_k` preserva positividade. Essa ligação **não** está
formalizada aqui.
-/

open Real

noncomputable section

namespace Pure1

variable {ι κ : Type*}

/-- Hipóteses espectrais do modelo PURE-1. -/
structure Model (a : ι → ℝ) (j0 : ι) (c : κ → ℝ) : Prop where
  a_nonneg : ∀ i, 0 ≤ a i
  a_le_one : ∀ i, a i ≤ 1
  a_summable : Summable a
  vac : a j0 = 1
  c_nonneg : ∀ k, 0 ≤ c k
  c_le_one : ∀ k, c k ≤ 1
  c_summable : Summable c

/-- Defeito retangular total `2 log Z(L) − log Z(2L)`. -/
def Dret (a : ι → ℝ) (c : κ → ℝ) : ℝ :=
  2 * Real.log (∑' i, a i + ∑' k, c k) - Real.log (∑' i, a i ^ 2 + ∑' k, c k ^ 2)

/-- Defeito neutro `2 log Z₀(L) − log Z₀(2L)`. -/
def D0 (a : ι → ℝ) : ℝ := 2 * Real.log (∑' i, a i) - Real.log (∑' i, a i ^ 2)

/-- Peso elétrico `1 − Z₀(L)/Z(L)`. -/
def pel (a : ι → ℝ) (c : κ → ℝ) : ℝ := 1 - (∑' i, a i) / (∑' i, a i + ∑' k, c k)

/-! ## Desigualdades elementares sobre as somas -/

lemma summable_sq_of {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1)
    (hs : Summable f) : Summable (fun i => f i ^ 2) :=
  hs.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => by
    have := h0 i; have := h1 i; nlinarith)

/-- `∑ f² ≤ ∑ f` para pesos em `[0,1]`. -/
lemma tsum_sq_le_tsum {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1)
    (hs : Summable f) : ∑' i, f i ^ 2 ≤ ∑' i, f i :=
  hasSum_le (fun i => by have := h0 i; have := h1 i; nlinarith)
    (summable_sq_of h0 h1 hs).hasSum hs.hasSum

/-- `∑ f² ≤ (∑ f)²` para pesos não negativos. -/
lemma tsum_sq_le_sq {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1)
    (hs : Summable f) : ∑' i, f i ^ 2 ≤ (∑' i, f i) ^ 2 := by
  have hle : ∀ i, f i ^ 2 ≤ (∑' j, f j) * f i := fun i => by
    have hi : f i ≤ ∑' j, f j := hs.le_tsum i (fun j _ => h0 j)
    have := h0 i; nlinarith
  have := hasSum_le hle (summable_sq_of h0 h1 hs).hasSum (hs.hasSum.mul_left (∑' j, f j))
  nlinarith [this]

/-- Pacote das desigualdades usadas: `A = ∑a`, `B = ∑a²`, `t = ∑c`, `v = ∑c²`. -/
lemma Model.basic {a : ι → ℝ} {j0 : ι} {c : κ → ℝ} (h : Model a j0 c) :
    1 ≤ ∑' i, a i ∧ 1 ≤ ∑' i, a i ^ 2 ∧ ∑' i, a i ^ 2 ≤ ∑' i, a i ∧
    ∑' i, a i ^ 2 ≤ (∑' i, a i) ^ 2 ∧ 0 ≤ ∑' k, c k ∧ 0 ≤ ∑' k, c k ^ 2 ∧
    ∑' k, c k ^ 2 ≤ ∑' k, c k ∧ ∑' k, c k ^ 2 ≤ (∑' k, c k) ^ 2 := by
  refine ⟨?_, ?_, tsum_sq_le_tsum h.a_nonneg h.a_le_one h.a_summable,
    tsum_sq_le_sq h.a_nonneg h.a_le_one h.a_summable, tsum_nonneg h.c_nonneg,
    tsum_nonneg (fun k => sq_nonneg _), tsum_sq_le_tsum h.c_nonneg h.c_le_one h.c_summable,
    tsum_sq_le_sq h.c_nonneg h.c_le_one h.c_summable⟩
  · have := h.a_summable.le_tsum j0 (fun i _ => h.a_nonneg i)
    rwa [h.vac] at this
  · have := (summable_sq_of h.a_nonneg h.a_le_one h.a_summable).le_tsum j0
      (fun i _ => sq_nonneg (a i))
    rw [h.vac] at this; simpa using this

/-! ## Álgebra escalar -/

/-- Núcleo algébrico do fator 1: `(A+t)² < 2(B+v)` ⇒ `A+t < 2` e `A²(B+v) ≤ (A+t)²B`. -/
lemma alg_core {A B t v : ℝ} (hA1 : 1 ≤ A) (hB1 : 1 ≤ B) (ht : 0 ≤ t) (_hv : 0 ≤ v)
    (hBA : B ≤ A) (hvt : v ≤ t) (hvt2 : v ≤ t ^ 2) (h : (A + t) ^ 2 < 2 * (B + v)) :
    A + t < 2 ∧ A ^ 2 * (B + v) ≤ (A + t) ^ 2 * B := by
  have hs : A + t < 2 := by
    have h2 : (A + t) ^ 2 < 2 * (A + t) := by linarith
    nlinarith
  refine ⟨hs, ?_⟩
  have hAt0 : 0 ≤ A * t := by positivity
  have hAt1 : A * t ≤ 1 := by nlinarith [sq_nonneg (1 - t)]
  have h1 : A ^ 2 * v ≤ A ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left hvt2 (by positivity)
  have h2 : (A * t) ^ 2 ≤ A * t := by nlinarith
  have h3 : A * t ≤ 2 * (A * t) * B := by nlinarith
  have h4 : 0 ≤ t ^ 2 * B := by positivity
  nlinarith

/-- Núcleo algébrico de S1: `1 − (B+v)/(A+t)² ≤ 0,001998`, `B ≤ A²`, `v ≤ t²`, `t < 1 ≤ A`
⇒ `t/(A+t) ≤ 0,001`. -/
lemma alg_pel {A B t v : ℝ} (hA1 : 1 ≤ A) (ht : 0 ≤ t) (hBA2 : B ≤ A ^ 2) (hvt2 : v ≤ t ^ 2)
    (ht1 : t < 1) (_hZ2 : 0 < B + v) (h1y : 1 - (B + v) / (A + t) ^ 2 ≤ 1998 / 1000000) :
    t / (A + t) ≤ 1 / 1000 := by
  have hS : 0 < A + t := by linarith
  have hS2 : 0 < (A + t) ^ 2 := by positivity
  have hpoly : 2 * A * t ≤ 1998 / 1000000 * (A + t) ^ 2 := by
    have hq : (B + v) / (A + t) ^ 2 * (A + t) ^ 2 = B + v := div_mul_cancel₀ _ hS2.ne'
    have hm := mul_le_mul_of_nonneg_right h1y hS2.le
    rw [sub_mul, one_mul, hq] at hm
    nlinarith
  set p := t / (A + t) with hpdef
  have hp0 : 0 ≤ p := by positivity
  have hpt : p * (A + t) = t := by rw [hpdef]; field_simp
  have hpA : (1 - p) * (A + t) = A := by linarith
  have hp_half : p < 1 / 2 := by
    rw [hpdef, div_lt_iff₀ hS]; linarith
  have heq : 2 * A * t = 2 * p * (1 - p) * (A + t) ^ 2 := by
    linear_combination (-2 * (1 - p) * (A + t)) * hpt + (-2 * t) * hpA
  have h2p : 2 * p * (1 - p) ≤ 1998 / 1000000 :=
    le_of_mul_le_mul_right (by linarith) hS2
  by_contra hc
  have hc : 1 / 1000 < p := not_le.1 hc
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0:ℝ) < 999 / 1000 - p)]

/-! ## Teoremas -/

/-- Pureza: `Dret = −log Tr(ρ_L²)`, com `Tr(ρ_L²) = Z(2L)/Z(L)²`. -/
theorem Dret_eq_neg_log_purity {a : ι → ℝ} {j0 : ι} {c : κ → ℝ} (h : Model a j0 c) :
    Dret a c = -Real.log ((∑' i, a i ^ 2 + ∑' k, c k ^ 2) / (∑' i, a i + ∑' k, c k) ^ 2) := by
  obtain ⟨hA1, hB1, -, -, ht, hv, -, -⟩ := h.basic
  unfold Dret
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
  push_cast; ring

/-- **Fator 1.** `Dret < log 2 ⇒ D0 ≤ Dret`. -/
theorem D0_le_Dret {a : ι → ℝ} {j0 : ι} {c : κ → ℝ} (h : Model a j0 c)
    (hD : Dret a c < Real.log 2) : D0 a ≤ Dret a c := by
  obtain ⟨hA1, hB1, hBA, -, ht, hv, hvt, hvt2⟩ := h.basic
  set A := ∑' i, a i
  set B := ∑' i, a i ^ 2
  set t := ∑' k, c k
  set v := ∑' k, c k ^ 2
  have hZ1 : 0 < A + t := by linarith
  have hZ2 : 0 < B + v := by linarith
  have eR : Dret a c = Real.log ((A + t) ^ 2 / (B + v)) := by
    unfold Dret; rw [Real.log_div (by positivity) hZ2.ne', Real.log_pow]; push_cast; ring
  have e0 : D0 a = Real.log (A ^ 2 / B) := by
    unfold D0; rw [Real.log_div (by positivity) (by linarith), Real.log_pow]; push_cast; ring
  rw [eR] at hD
  have hlt : (A + t) ^ 2 / (B + v) < 2 :=
    (Real.log_lt_log_iff (by positivity) (by norm_num)).1 hD
  rw [div_lt_iff₀ hZ2] at hlt
  obtain ⟨-, hkey⟩ := alg_core hA1 hB1 ht hv hBA hvt hvt2 (by linarith)
  rw [eR, e0]
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ (by linarith) hZ2]
  linarith

/-- **PURE-1.** `Dret ≤ 0,001998 ⇒ pel ≤ 0,001 ∧ D0 ≤ 0,0059`. -/
theorem pure1 {a : ι → ℝ} {j0 : ι} {c : κ → ℝ} (h : Model a j0 c)
    (hD : Dret a c ≤ 1998 / 1000000) :
    pel a c ≤ 1 / 1000 ∧ D0 a ≤ 59 / 10000 := by
  have hlog2 : (1998 / 1000000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hDl : Dret a c < Real.log 2 := lt_of_le_of_lt hD hlog2
  refine ⟨?_, by linarith [D0_le_Dret h hDl]⟩
  obtain ⟨hA1, hB1, hBA, hBA2, ht, hv, hvt, hvt2⟩ := h.basic
  set A := ∑' i, a i
  set B := ∑' i, a i ^ 2
  set t := ∑' k, c k
  set v := ∑' k, c k ^ 2
  have hZ1 : 0 < A + t := by linarith
  have hZ2 : 0 < B + v := by linarith
  -- `A + t < 2`, portanto `t < 1 ≤ A`
  have eR : Dret a c = Real.log ((A + t) ^ 2 / (B + v)) := by
    unfold Dret; rw [Real.log_div (by positivity) hZ2.ne', Real.log_pow]; push_cast; ring
  have hlt : (A + t) ^ 2 / (B + v) < 2 := by
    rw [eR] at hDl; exact (Real.log_lt_log_iff (by positivity) (by norm_num)).1 hDl
  rw [div_lt_iff₀ hZ2] at hlt
  obtain ⟨hs, -⟩ := alg_core hA1 hB1 ht hv hBA hvt hvt2 (by linarith)
  -- `1 − Z(2L)/Z(L)² ≤ Dret`, via `log y ≤ y − 1`
  have hy0 : 0 < (B + v) / (A + t) ^ 2 := by positivity
  have hDy : Dret a c = -Real.log ((B + v) / (A + t) ^ 2) := by
    rw [eR, Real.log_div (by positivity) hZ2.ne', Real.log_div hZ2.ne' (by positivity)]
    ring
  have h1y : 1 - (B + v) / (A + t) ^ 2 ≤ 1998 / 1000000 := by
    have := Real.log_le_sub_one_of_pos hy0; linarith
  have hpel : pel a c = t / (A + t) := by
    show 1 - A / (A + t) = t / (A + t)
    field_simp; ring
  rw [hpel]
  exact alg_pel hA1 ht hBA2 hvt2 (by linarith) hZ2 h1y

end Pure1

#print axioms Pure1.Dret_eq_neg_log_purity
#print axioms Pure1.D0_le_Dret
#print axioms Pure1.pure1
