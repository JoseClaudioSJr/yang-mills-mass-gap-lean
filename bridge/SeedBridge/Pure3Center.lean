import Pure3Sectors

/-!
# PURE-3 (centro) — torções espaciais do centro no operador de transferência R5

Fatia espacial `(ℤ/S₀) × (ℤ/S₁) × (ℤ/S₂)` do corredor R5 (o operador de `wilsonTransfer`),
grupo `G` qualquer, `z ∈ G` **central** com `z² = 1` (para SU(2), `z = −1`).

Para `k ∈ (ℤ₂)³`, a torção `τ_k` multiplica por `z` cada elo espacial `(y, i)` com `k_i = 1` que
atravessa o corte `y_i = −1 → 0`. É a transformação de calibre torcida (periódica a menos de `z`
na direção `i`) do V4, escrita no seu representante de corte.

**Teoremas.**
* `sHol_twist`, `tTerm_twist`: toda plaqueta espacial e toda plaqueta temporal (com `V`, `V'`
  torcidos juntos) é invariante — `z` é central e cada plaqueta atravessa o corte zero ou duas
  vezes, em sentidos opostos;
* `kernel_twist`: `K_β(τ_k V, τ_k V') = K_β(V, V')` (sem mudança nos elos temporais);
* `omega`: `(Ω_k f)(V) = f(τ_k V)` é uma isometria linear de `L²`, `Ω_0 = 1`,
  `Ω_{k+h} = Ω_k Ω_h` (`centerAction_omega`);
* `commute_transfer_omega`: `T Ω_k = Ω_k T`;
* `ground_state_neutral`: o vetor principal `e` (unitário, real, estritamente positivo,
  `T e = ‖T‖ e`) satisfaz `Ω_k e = e` para todo `k`, por simplicidade de `‖T‖` e positividade.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace Pure3

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d}

local notation "SU2" => G.carrier

local notation "haarSU2" => YangMillsMassGap.G5B.haarG G

local notation "SConfig" => YangMillsMassGap.R5.SConfigG G

local notation "TConfig" => YangMillsMassGap.R5.TConfigG G

local notation "reTr" => YangMillsMassGap.R5.reTrG G

local notation "sAction" => YangMillsMassGap.R5.sActionG G

local notation "sHaar" => YangMillsMassGap.R5.sHaarG G

local notation "tHaar" => YangMillsMassGap.R5.tHaarG G

local notation "applyFun" => YangMillsMassGap.R5.applyFunG G

local notation "transferOp" => YangMillsMassGap.R5.transferOpG G

local notation "SliceHilbert" => YangMillsMassGap.R5.SliceHilbertG G

/-! ## Lemas de grupo com elementos centrais -/

theorem hol_central {M : Type} [Group M] {c1 c2 : M} (h1 : ∀ u, c1 * u = u * c1)
    (h2 : ∀ u, c2 * u = u * c2) (x1 x2 x3 x4 : M) :
    c1 * x1 * (c2 * x2) * (c1 * x3)⁻¹ * (c2 * x4)⁻¹ = x1 * x2 * x3⁻¹ * x4⁻¹ := by
  calc c1 * x1 * (c2 * x2) * (c1 * x3)⁻¹ * (c2 * x4)⁻¹
      = (c1 * (x1 * c2 * x2 * x3⁻¹)) * c1⁻¹ * (x4⁻¹ * c2⁻¹) := by group
    _ = ((x1 * c2 * x2 * x3⁻¹) * c1) * c1⁻¹ * (x4⁻¹ * c2⁻¹) := by rw [h1]
    _ = x1 * (c2 * (x2 * x3⁻¹ * x4⁻¹)) * c2⁻¹ := by group
    _ = x1 * ((x2 * x3⁻¹ * x4⁻¹) * c2) * c2⁻¹ := by rw [h2]
    _ = x1 * x2 * x3⁻¹ * x4⁻¹ := by group

theorem tterm_central {M : Type} [Group M] {c : M} (h : ∀ u, c * u = u * c) (w x w' v : M) :
    w * (c * x) * w'⁻¹ * (c * v)⁻¹ = w * x * w'⁻¹ * v⁻¹ := by
  calc w * (c * x) * w'⁻¹ * (c * v)⁻¹ = w * (c * (x * w'⁻¹ * v⁻¹)) * c⁻¹ := by group
    _ = w * ((x * w'⁻¹ * v⁻¹) * c) * c⁻¹ := by rw [h]
    _ = w * x * w'⁻¹ * v⁻¹ := by group

/-! ## A torção -/

/-- `z` central e involutivo. -/
structure CentralInv (z : SU2) : Prop where
  central : ∀ u : SU2, z * u = u * z
  sq : z * z = 1

variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- Fator da torção no elo `e = (y, i)`: `z` se `k_i = 1` e `y_i = −1` (o elo atravessa o corte). -/
def tfac (z : SU2) (k : K3) (e : SLink S) : SU2 :=
  if k e.2 = 1 ∧ e.1 e.2 = -1 then z else 1

/-- `(τ_k V)_e = tfac_k(e) V_e`. -/
def twist (z : SU2) (k : K3) (V : SConfig S) : SConfig S := fun e => tfac z k e * V e

variable {z : ↥G.carrier}

theorem tfac_central (hz : CentralInv z) (k : K3) (e : SLink S) (u : SU2) :
    tfac z k e * u = u * tfac z k e := by
  unfold tfac
  split_ifs
  · exact hz.central u
  · rw [one_mul, mul_one]

theorem tfac_sshift (k : K3) (y : SSite S) {a b : Fin 3} (hab : a ≠ b) :
    tfac z k (sshift y b, a) = tfac z k (y, a) := by
  unfold tfac
  have : sshift y b a = y a := by simp [sshift, hab]
  simp only [this]

theorem tfac_mul (hz : CentralInv z) (k h : K3) (e : SLink S) :
    tfac z h e * tfac z k e = tfac z (k + h) e := by
  unfold tfac
  simp only [Pi.add_apply]
  by_cases hc : e.1 e.2 = -1
  · simp only [hc, and_true]
    generalize k e.2 = a
    generalize h e.2 = b
    revert a b
    have h1 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
    intro a b
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · subst ha; subst hb; simp [hz.sq]
    · rw [h1 b hb]; simp [ha]
    · rw [h1 a ha]; simp [hb]
    · rw [h1 a ha, h1 b hb]; simp
  · simp [hc]

theorem tfac_zero (e : SLink S) : tfac z 0 e = 1 := by
  simp [tfac]

theorem twist_twist (hz : CentralInv z) (k h : K3) (V : SConfig S) :
    twist z h (twist z k V) = twist z (k + h) V := by
  funext e
  simp only [twist, ← mul_assoc, tfac_mul hz]

theorem twist_zero (V : SConfig S) : twist z 0 V = V := by
  funext e
  simp [twist, tfac_zero]

/-! ## Invariância das ações e do núcleo -/

theorem sHol_twist (hz : CentralInv z) (k : K3) (V : SConfig S) (q : SPlaq S) :
    sHol (twist z k V) q = sHol V q := by
  have hab : q.2.1.1 ≠ q.2.1.2 := ne_of_lt q.2.2
  simp only [sHol, twist]
  rw [tfac_sshift k q.1 hab, ← tfac_sshift k q.1 (Ne.symm hab) (b := q.2.1.1)]
  exact hol_central (tfac_central hz k _) (tfac_central hz k _) _ _ _ _

theorem sAction_twist (hz : CentralInv z) (k : K3) (V : SConfig S) :
    sAction (twist z k V) = sAction V := by
  unfold sActionG
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sHol_twist hz]

theorem tTerm_twist (hz : CentralInv z) (k : K3) (V V' : SConfig S) (W : TConfig S)
    (e : SLink S) : tTerm (twist z k V) (twist z k V') W e = tTerm V V' W e := by
  unfold tTerm
  simp only [twist]
  rw [tterm_central (tfac_central hz k e)]

theorem tAction_twist (hz : CentralInv z) (k : K3) (V V' : SConfig S) (W : TConfig S) :
    tAction (twist z k V) (twist z k V') W = tAction V V' W := by
  unfold tAction
  exact Finset.sum_congr rfl fun e _ => tTerm_twist hz k V V' W e

/-- **`K_β(τ_k V, τ_k V') = K_β(V, V')`.** -/
theorem kernel_twist (hz : CentralInv z) (β : ℝ) (k : K3) (V V' : SConfig S) :
    kernel β (twist z k V) (twist z k V') = kernel β V V' := by
  have hI : (∫ W, Real.exp (-β * tAction (twist z k V) (twist z k V') W) ∂tHaar) =
      ∫ W, Real.exp (-β * tAction V V' W) ∂tHaar := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    show Real.exp (-β * tAction (twist z k V) (twist z k V') W) = Real.exp (-β * tAction V V' W)
    rw [tAction_twist hz]
  unfold kernel
  rw [sAction_twist hz, sAction_twist hz, hI]

/-! ## Invariância da medida de Haar e o operador `Ω_k` -/

theorem measurable_twist (k : K3) : Measurable (twist z k : SConfig S → SConfig S) :=
  measurable_pi_lambda _ fun e =>
    (continuous_const.mul continuous_id).measurable.comp (measurable_pi_apply e)

theorem sHaar_map_twist (k : K3) :
    ((YangMillsMassGap.R5.sHaarG G (S := S))).map (twist z k) = sHaar := by
  have hf : ∀ e : SLink S, AEMeasurable (fun u : SU2 => tfac z k e * u * 1) haarSU2 :=
    fun e => ((continuous_const.mul continuous_id).mul continuous_const).measurable.aemeasurable
  have hact : (twist z k : SConfig S → SConfig S) =
      fun V e => (fun u : SU2 => tfac z k e * u * 1) (V e) := by
    funext V e
    simp [twist]
  unfold sHaarG
  rw [hact, Measure.pi_map_pi hf]
  congr 1
  funext e
  exact haarSU2_map_mul_mul _ _

theorem mp_twist (k : K3) :
    MeasurePreserving (twist z k : SConfig S → SConfig S)
      ((YangMillsMassGap.R5.sHaarG G (S := S))) sHaar :=
  ⟨measurable_twist k, sHaar_map_twist k⟩

/-- `(Ω_k f)(V) = f(τ_k V)`, isometria linear de `L²`. -/
def omegaIso (z : SU2) (k : K3) : SliceHilbert S →ₗᵢ[ℂ] SliceHilbert S :=
  Lp.compMeasurePreservingₗᵢ ℂ (twist z k) (mp_twist k)

/-- `Ω_k` como operador contínuo. -/
def omega (z : SU2) (k : K3) : SliceHilbert S →L[ℂ] SliceHilbert S :=
  (omegaIso z k).toContinuousLinearMap

theorem coeFn_omega (k : K3) (f : SliceHilbert S) :
    ⇑(omega z k f) =ᵐ[(YangMillsMassGap.R5.sHaarG G (S := S))] ⇑f ∘ twist z k :=
  Lp.coeFn_compMeasurePreserving f (mp_twist k)

/-- **Ação unitária**: `Ω_0 = 1`, `Ω_{k+h} = Ω_k Ω_h`, `⟪Ω_k f, Ω_k g⟫ = ⟪f, g⟫`. -/
theorem centerAction_omega (hz : CentralInv z) :
    CenterAction (omega z : K3 → SliceHilbert S →L[ℂ] SliceHilbert S) where
  zero := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [coeFn_omega 0 f] with V hV
    rw [hV, Function.comp_apply, twist_zero]
    rfl
  add := by
    intro k h
    ext1 f
    refine Lp.ext ?_
    filter_upwards [coeFn_omega (k + h) f, coeFn_omega k (omega z h f),
      (mp_twist k).quasiMeasurePreserving.ae_eq (coeFn_omega h f)] with V e1 e2 e3
    rw [ContinuousLinearMap.mul_apply, e2, e1]
    simp only [Function.comp_apply] at e3 ⊢
    rw [e3, twist_twist hz, add_comm]
  inner := fun k f g => LinearIsometry.inner_map_map _ _ _

/-- **`Ω_k T = T Ω_k`.** -/
theorem omega_transfer (hz : CentralInv z) {β : ℝ} (hβ : 0 ≤ β) (k : K3)
    (f : SliceHilbert S) : omega z k (transferOp hβ f) = transferOp hβ (omega z k f) := by
  refine Lp.ext ?_
  have h1 : ⇑(omega z k (transferOp hβ f)) =ᵐ[(YangMillsMassGap.R5.sHaarG G (S := S))]
      fun V => applyFun β f (twist z k V) := by
    filter_upwards [coeFn_omega k (transferOp hβ f),
      (mp_twist k).quasiMeasurePreserving.ae_eq (coeFn_transferOp hβ f)] with V e1 e2
    rw [e1]
    exact e2
  have h2 : ∀ V, applyFun β f (twist z k V) = applyFun β (omega z k f) V := by
    intro V
    have hφ : AEStronglyMeasurable (fun V' => (kernel β (twist z k V) V' : ℂ) * f V')
        (((YangMillsMassGap.R5.sHaarG G (S := S))).map (twist z k)) := by
      rw [sHaar_map_twist]
      exact (integrable_kernel_mul hβ (twist z k V) f).aestronglyMeasurable
    have hm := integral_map (measurable_twist k).aemeasurable hφ
    rw [sHaar_map_twist] at hm
    show ∫ V', (kernel β (twist z k V) V' : ℂ) * f V' ∂((YangMillsMassGap.R5.sHaarG G (S := S))) =
      ∫ V', (kernel β V V' : ℂ) * (omega z k f) V' ∂((YangMillsMassGap.R5.sHaarG G (S := S)))
    rw [hm]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_omega k f] with V' hV'
    rw [hV', kernel_twist hz, Function.comp_apply]
  filter_upwards [h1, coeFn_transferOp hβ (omega z k f)] with V e1 e2
  rw [e1, e2, h2]

theorem commute_transfer_omega (hz : CentralInv z) {β : ℝ} (hβ : 0 ≤ β) (k : K3) :
    Commute ((YangMillsMassGap.R5.transferOpG G (S := S)) hβ) (omega z k) := by
  ext1 f
  simp only [ContinuousLinearMap.mul_apply]
  exact (omega_transfer hz hβ k f).symm

/-! ## Neutralidade do vetor principal -/

/-- Simplicidade de `λ₀` para um estado fundamental dado (cópia literal do argumento de
`G5C2.eigen_eq_smul_ground`, para o operador R5). -/
theorem eigen_eq_smul_ground {β : ℝ} (hβ : 0 ≤ β) {e : SliceHilbert S} (he1 : ‖e‖ = 1)
    (he : transferOp hβ e = (‖(YangMillsMassGap.R5.transferOpG G (S := S)) hβ‖ : ℂ) • e)
    {lam1 : ℝ} (hlt : lam1 < ‖(YangMillsMassGap.R5.transferOpG G (S := S)) hβ‖)
    (hbd : ∀ f : SliceHilbert S, inner ℂ e f = 0 →
      RCLike.re (inner ℂ (transferOp hβ f) f) ≤ lam1 * ‖f‖ ^ 2)
    (f : SliceHilbert S)
    (hf : transferOp hβ f = (‖(YangMillsMassGap.R5.transferOpG G (S := S)) hβ‖ : ℂ) • f) :
    f = inner ℂ e f • e := by
  obtain ⟨g, hg⟩ : ∃ g : SliceHilbert S, g = f - inner ℂ e f • e := ⟨_, rfl⟩
  have hTg : transferOp hβ g =
      (‖(YangMillsMassGap.R5.transferOpG G (S := S)) hβ‖ : ℂ) • g := by
    rw [hg, map_sub, map_smul, hf, he, smul_sub, smul_comm (inner ℂ e f)]
  have heg : inner ℂ e g = 0 := by
    rw [hg, inner_sub_right, inner_smul_right, inner_self_one he1, mul_one, sub_self]
  have h1 := hbd g heg
  rw [hTg, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq] at h1
  have hg0 : ‖g‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖g‖]) (sq_nonneg _)
  have hgz : g = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hg0)
  rw [hg, sub_eq_zero] at hgz
  exact hgz

/-- **Neutralidade do vácuo.** O vetor principal `e` (unitário, `T e = ‖T‖ e`, real e
estritamente positivo q.t.p.) satisfaz `Ω_k e = e` para todo `k ∈ (ℤ₂)³`. Prova: `Ω_k e` é
autovetor de `‖T‖` (comutação), logo `Ω_k e = c e` (simplicidade); `Ω_k e` e `e` são reais
positivos, logo `c > 0`; `‖Ω_k e‖ = 1`, logo `c = 1`. Não usa nenhuma lacuna uniforme. -/
theorem ground_state_neutral (hz : CentralInv z) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ e : SliceHilbert S, ‖e‖ = 1 ∧
      transferOp hβ e = (‖(YangMillsMassGap.R5.transferOpG G (S := S)) hβ‖ : ℂ) • e ∧
      (∀ᵐ V ∂((YangMillsMassGap.R5.sHaarG G (S := S))), 0 < (e V).re ∧ (e V).im = 0) ∧
      ∀ k : K3, omega z k e = e := by
  obtain ⟨-, e, he1, he, hepos, lam1, -, hlt, hbd⟩ := transferOp_spectral_gap (S := S) hβ
  refine ⟨e, he1, he, hepos, fun k => ?_⟩
  have hUe : transferOp hβ (omega z k e) =
      (‖(YangMillsMassGap.R5.transferOpG G (S := S)) hβ‖ : ℂ) • omega z k e := by
    rw [← omega_transfer hz hβ k e, he, map_smul]
  obtain ⟨c, hcs⟩ : ∃ c : ℂ, omega z k e = c • e :=
    ⟨_, eigen_eq_smul_ground hβ he1 he hlt hbd _ hUe⟩
  have hnorm : ‖c‖ = 1 := by
    have h := congrArg norm hcs
    rw [show ‖omega z k e‖ = ‖e‖ from LinearIsometry.norm_map _ _, norm_smul, he1,
      mul_one] at h
    exact h.symm
  have hpos' : ∀ᵐ V ∂((YangMillsMassGap.R5.sHaarG G (S := S))),
      0 < (e (twist z k V)).re ∧ (e (twist z k V)).im = 0 :=
    (mp_twist k).quasiMeasurePreserving.ae hepos
  have hae : ∀ᵐ V ∂((YangMillsMassGap.R5.sHaarG G (S := S))), e (twist z k V) = c * e V ∧
      (0 < (e V).re ∧ (e V).im = 0) ∧
      (0 < (e (twist z k V)).re ∧ (e (twist z k V)).im = 0) := by
    filter_upwards [coeFn_omega k e, Lp.coeFn_smul c e, hepos, hpos'] with V e1 e2 e3 e4
    refine ⟨?_, e3, e4⟩
    have h := e1.symm.trans
      ((congrArg (fun h : SliceHilbert S => (h : SConfig S → ℂ) V) hcs).trans e2)
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h
  obtain ⟨V, hV, ⟨ha, hai⟩, ⟨hb, hbi⟩⟩ := hae.exists
  have hre := congrArg Complex.re hV
  have him := congrArg Complex.im hV
  rw [Complex.mul_re, hai] at hre
  rw [Complex.mul_im, hai, hbi] at him
  have hcim : c.im = 0 := by
    have h : c.im * (e V).re = 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_right ha.ne'
  have hcre : 0 < c.re := by nlinarith
  have hc : c = (c.re : ℂ) := Complex.ext rfl (by simp [hcim])
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcre] at hnorm
  have hc1 : c = 1 := Complex.ext (by simpa using hnorm) (by simp [hcim])
  rw [hcs, hc1, one_smul]

end Pure3

#print axioms Pure3.kernel_twist
#print axioms Pure3.centerAction_omega
#print axioms Pure3.commute_transfer_omega
#print axioms Pure3.ground_state_neutral
