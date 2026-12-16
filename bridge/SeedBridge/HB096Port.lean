import PonteHb095Base

/-! # HB-096 (port of HB-094): two-slab (three-block) factorization of the public trace

`exists_slab_finiteMoment` gives one existential slab observable `F` for the whole window.
Here: if the insertions split into a left block (times `[r, r+m₁+1]`) and a right block
(times `≥ r + m₁ + m₀ + 2`), the slab observable is `F_L ⊠ (1 ⊠ F_R)`, hence

  `Zpub · finiteMoment = Σᵢ ⟪bᵢ, T^{r+1} (A_{F_L} ∘ T^{m₀+1} ∘ A_{F_R}) bᵢ⟫`

on the public torus of side `l = r + M + 2`, `M = m₁ + ((m₀ + (m₂ + 1)) + 1)`. -/

set_option autoImplicit false

noncomputable section

namespace HB096

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  MassGapBridge MassGapBridge.Slab

/-! ## 1. Index lemmas on `fillConfig` -/

section Index

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ}

/-- `x`, `x'` agree on the slices `0..c+1` and on the temporal layers `0..c`. -/
def AgreeHead {M : ℕ} (c : ℕ) (x x' : SlabObs G S M) : Prop :=
  (∀ k : Fin (M + 2), k.val ≤ c + 1 → x.1 k = x'.1 k) ∧
    (∀ k : Fin (M + 1), k.val ≤ c → x.2 k = x'.2 k)

/-- `x`, `x'` agree on the slices and temporal layers of index `≥ c`. -/
def AgreeTail {M : ℕ} (c : ℕ) (x x' : SlabObs G S M) : Prop :=
  (∀ k : Fin (M + 2), c ≤ k.val → x.1 k = x'.1 k) ∧
    (∀ k : Fin (M + 1), c ≤ k.val → x.2 k = x'.2 k)

theorem fill_head {r M c : ℕ} {x x' : SlabObs G S M} (h : AgreeHead c x x')
    (ℓ : Link (RTorus (r + (M + 2)) S)) (h1 : r ≤ ℓ.site.1.val)
    (h2 : ℓ.site.1.val ≤ r + c + 1) (h3 : ℓ.dir = 0 → ℓ.site.1.val ≤ r + c) :
    fillConfig r M x ℓ = fillConfig r M x' ℓ := by
  unfold fillConfig
  rw [dif_pos h1, dif_pos h1]
  by_cases h0 : ℓ.dir = 0
  · rw [dif_pos h0, dif_pos h0]
    by_cases hk : ℓ.site.1.val - r < M + 1
    · rw [dif_pos hk, dif_pos hk, h.2 _ (show ℓ.site.1.val - r ≤ c by have := h3 h0; omega)]
    · rw [dif_neg hk, dif_neg hk]
  · rw [dif_neg h0, dif_neg h0, h.1 _ (show ℓ.site.1.val - r ≤ c + 1 by omega)]

theorem fill_tail {r M c : ℕ} {x x' : SlabObs G S M} (h : AgreeTail c x x')
    (ℓ : Link (RTorus (r + (M + 2)) S)) (h1 : r + c ≤ ℓ.site.1.val) :
    fillConfig r M x ℓ = fillConfig r M x' ℓ := by
  have h1' : r ≤ ℓ.site.1.val := by omega
  unfold fillConfig
  rw [dif_pos h1', dif_pos h1']
  by_cases h0 : ℓ.dir = 0
  · rw [dif_pos h0, dif_pos h0]
    by_cases hk : ℓ.site.1.val - r < M + 1
    · rw [dif_pos hk, dif_pos hk, h.2 _ (show c ≤ ℓ.site.1.val - r by omega)]
    · rw [dif_neg hk, dif_neg hk]
  · rw [dif_neg h0, dif_neg h0, h.1 _ (show c ≤ ℓ.site.1.val - r by omega)]

/-! ## 2. Padding a sub-slab into the full slab -/

/-- `y` on the first slices/layers, `1` elsewhere. -/
def padHead {M : ℕ} (m : ℕ) (y : SlabObs G S m) : SlabObs G S M :=
  (fun k => if h : k.val < m + 2 then y.1 ⟨k.val, h⟩ else 1,
    fun k => if h : k.val < m + 1 then y.2 ⟨k.val, h⟩ else 1)

/-- `y` from index `c` on, `1` before. -/
def padTail {M : ℕ} (c m : ℕ) (hcm : c + m = M) (y : SlabObs G S m) : SlabObs G S M :=
  (fun k => if h : c ≤ k.val then y.1 ⟨k.val - c, by have := k.isLt; omega⟩ else 1,
    fun k => if h : c ≤ k.val then y.2 ⟨k.val - c, by have := k.isLt; omega⟩ else 1)

theorem measurable_padHead {M : ℕ} (m : ℕ) :
    Measurable (padHead (G := G) (S := S) (M := M) m) := by
  refine Measurable.prodMk (measurable_pi_lambda _ fun k => ?_) (measurable_pi_lambda _ fun k => ?_)
  · by_cases h : k.val < m + 2
    · simp only [dif_pos h]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [dif_neg h]; exact measurable_const
  · by_cases h : k.val < m + 1
    · simp only [dif_pos h]; exact (measurable_pi_apply _).comp measurable_snd
    · simp only [dif_neg h]; exact measurable_const

theorem measurable_padTail {M : ℕ} (c m : ℕ) (hcm : c + m = M) :
    Measurable (padTail (G := G) (S := S) (M := M) c m hcm) := by
  refine Measurable.prodMk (measurable_pi_lambda _ fun k => ?_) (measurable_pi_lambda _ fun k => ?_)
  · by_cases h : c ≤ k.val
    · simp only [dif_pos h]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [dif_neg h]; exact measurable_const
  · by_cases h : c ≤ k.val
    · simp only [dif_pos h]; exact (measurable_pi_apply _).comp measurable_snd
    · simp only [dif_neg h]; exact measurable_const

theorem agreeHead_padHead {m₁ m' : ℕ} (x : SlabObs G S (m₁ + (m' + 1))) :
    AgreeHead m₁ x (padHead m₁ (splitL x)) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · simp only [padHead, splitL, dif_pos (show k.val < m₁ + 2 by omega)]
  · simp only [padHead, splitL, dif_pos (show k.val < m₁ + 1 by omega)]

theorem agreeTail_padTail {m₁ m₀ m₂ : ℕ} (x : SlabObs G S (m₁ + ((m₀ + (m₂ + 1)) + 1))) :
    AgreeTail (m₁ + 1 + (m₀ + 1)) x
      (padTail (m₁ + 1 + (m₀ + 1)) m₂ (by omega) (splitR (splitR x))) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · simp only [padTail, splitR, dif_pos hk]
    exact congrArg x.1 (Fin.ext (by simp only; omega))
  · simp only [padTail, splitR, dif_pos hk]
    exact congrArg x.2 (Fin.ext (by simp only; omega))

/-- **Three-block factorization of a window observable** (pure index bookkeeping). -/
theorem fill_factor {r m₁ m₀ m₂ : ℕ}
    (IL IR : GaugeConfig G (RTorus (r + (m₁ + ((m₀ + (m₂ + 1)) + 1) + 2)) S) → ℂ)
    (hL : ∀ U U', (∀ ℓ : Link (RTorus (r + (m₁ + ((m₀ + (m₂ + 1)) + 1) + 2)) S),
        r ≤ ℓ.site.1.val → ℓ.site.1.val ≤ r + m₁ + 1 → (ℓ.dir = 0 → ℓ.site.1.val ≤ r + m₁) →
          U ℓ = U' ℓ) → IL U = IL U')
    (hR : ∀ U U', (∀ ℓ : Link (RTorus (r + (m₁ + ((m₀ + (m₂ + 1)) + 1) + 2)) S),
        r + (m₁ + 1 + (m₀ + 1)) ≤ ℓ.site.1.val → U ℓ = U' ℓ) → IR U = IR U')
    (x : SlabObs G S (m₁ + ((m₀ + (m₂ + 1)) + 1))) :
    IL (fillConfig r _ x) * IR (fillConfig r _ x) =
      prodObsC (fun y => IL (fillConfig r _ (padHead m₁ y)))
        (prodObsC (fun _ : SlabObs G S m₀ => (1 : ℂ))
          (fun y => IR (fillConfig r _ (padTail (m₁ + 1 + (m₀ + 1)) m₂ (by omega) y)))) x := by
  simp only [prodObsC, one_mul]
  congr 1
  · exact hL _ _ fun ℓ h1 h2 h3 => fill_head (agreeHead_padHead x) ℓ h1 (by omega) h3
  · exact hR _ _ fun ℓ h1 => fill_tail (agreeTail_padTail x) ℓ (by omega)

end Index

/-! ## 3. Public locality on a time interval -/

section Public

open MassGapBridge.Public YangMillsMassGap.PublicBridge

variable (g : YangMills.GaugeGroup)

/-- **Public locality ⇒ locality on an interval of times** `[a, b]` (`1 ≤ a`): temporal links
read are those leaving times `≤ b − 1` (no wrap, since `1 ≤ a`). -/
theorem local_of_publicLocal {l : ℕ+} (hl2 : 2 ≤ l.val) {a b : ℕ} (ha : 1 ≤ a)
    {sites : Finset (YangMills.Site l)}
    (hs : ∀ s ∈ sites, a ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ b)
    {E : Type*} {I : YangMills.Configuration g l → E} (hI : PublicLocal g l sites I)
    (U U' : GaugeConfig (toUGroup g) (RT l))
    (h : ∀ ℓ : Link (RT l), a ≤ ℓ.site.1.val → ℓ.site.1.val ≤ b →
      (ℓ.dir = 0 → ℓ.site.1.val + 1 ≤ b) → U ℓ = U' ℓ) :
    I (toPublic g l U) = I (toPublic g l U') := by
  apply hI
  rintro ⟨s, i⟩ hs1 hs2
  apply (imageEquiv g).injective
  rw [toPublic_apply, toPublic_apply]
  refine h _ (hs s hs1).1 (hs s hs1).2 fun h0 => ?_
  have h0' : axisPerm.symm i = 0 := h0
  have hi : i = YangMills.timeAxis := by
    clear h0 hs2 h hs1
    revert h0'; fin_cases i <;> decide
  subst hi
  have hs2' : s + Pi.single YangMills.timeAxis (1 : ZMod l.val) ∈ sites := hs2
  have h2 := hs _ hs2'
  have e : ((s + Pi.single YangMills.timeAxis (1 : ZMod l.val) : YangMills.Site l)
      YangMills.timeAxis) = s YangMills.timeAxis + 1 := by simp
  rw [e] at h2
  show (s YangMills.timeAxis).val + 1 ≤ b
  have hlt := ZMod.val_lt (s YangMills.timeAxis)
  by_cases hv : (s YangMills.timeAxis).val = l.val - 1
  · have := val_add_one_last (n := l.val) hl2 _ hv
    omega
  · have hv' : (s YangMills.timeAxis + 1).val = (s YangMills.timeAxis).val + 1 := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < l.val),
        Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## 4. The split trace on the public torus -/

theorem publicLocal_mul {l : ℕ+} {sL sR : Finset (YangMills.Site l)}
    {IL IR : YangMills.Configuration g l → ℂ} (hL : PublicLocal g l sL IL)
    (hR : PublicLocal g l sR IR) : PublicLocal g l (sL ∪ sR) (IL * IR) := by
  intro V V' h
  simp only [Pi.mul_apply]
  rw [hL V V' fun e h1 h2 => h e (Finset.mem_union_left _ h1) (Finset.mem_union_left _ h2),
    hR V V' fun e h1 h2 => h e (Finset.mem_union_right _ h1) (Finset.mem_union_right _ h2)]

/-- **Split trace, `l = lw r M`.** Left block in times `[r, r+m₁+1]`, right block in times
`≥ r + m₁ + m₀ + 2`: the trace of the whole window is
`Σᵢ ⟪bᵢ, T^{r+1} (A_{F_L} ∘ T^{m₀+1} ∘ A_{F_R}) bᵢ⟫`. -/
theorem hasSum_trace_split (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    {r m₁ m₀ m₂ : ℕ} (hr : 1 ≤ r)
    {sL sR : Finset (YangMills.Site (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))))}
    (hsL : ∀ s ∈ sL, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1)
    (hsR : ∀ s ∈ sR, r + (m₁ + 1 + (m₀ + 1)) ≤ (s YangMills.timeAxis).val)
    {IL IR : YangMills.Configuration g (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))) → ℂ}
    (hIL : PublicLocal g _ sL IL) (hIR : PublicLocal g _ sR IR)
    (hmL : Measurable IL) (hmR : Measurable IR) {KL KR : ℝ}
    (hKL : ∀ V, ‖IL V‖ ≤ KL) (hKR : ∀ V, ‖IR V‖ ≤ KR) {ι : Type*}
    (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
      ![(lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val, (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val,
        (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val])) :
    ∃ (FL : SlabObs (toUGroup g) ![(lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val,
          (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val, (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val] m₁ → ℂ)
      (hFL : Measurable FL) (hFLK : ∀ y, ‖FL y‖ ≤ KL)
      (FR : SlabObs (toUGroup g) ![(lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val,
          (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val, (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val] m₂ → ℂ)
      (hFR : Measurable FR) (hFRK : ∀ y, ‖FR y‖ ≤ KR),
      HasSum (fun i => inner ℂ (b i)
          (((YangMillsMassGap.R5.transferOpG (toUGroup g)
              (S := ![(lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val,
                (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val,
                (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val]) hβ) ^ (r + 1))
            (((slabOpC hβ hFL hFLK).comp
              (((YangMillsMassGap.R5.transferOpG (toUGroup g)
                (S := ![(lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val,
                  (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val,
                  (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val]) hβ) ^ (m₀ + 1)).comp
                (slabOpC hβ hFR hFRK))) (b i))))
        (((∫ V, ((IL * IR) V).re * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))) ×
              YangMills.Axis => C.haar) : ℝ) : ℂ) +
          Complex.I * ((∫ V, ((IL * IR) V).im * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))) ×
              YangMills.Axis => C.haar) : ℝ) : ℂ)) := by
  have hl2 : 2 ≤ (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val := by show 2 ≤ r + ((m₁ + ((m₀ + (m₂ + 1)) + 1)) + 2); omega
  -- the whole window
  have hs : ∀ s ∈ sL ∪ sR, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + (m₁ + ((m₀ + (m₂ + 1)) + 1)) + 1 := by
    intro s hs
    have hlt := ZMod.val_lt (s YangMills.timeAxis)
    have hlt' : (s YangMills.timeAxis).val < r + ((m₁ + ((m₀ + (m₂ + 1)) + 1)) + 2) := hlt
    rcases Finset.mem_union.1 hs with h | h
    · have := hsL s h; omega
    · have := hsR s h; omega
  have hK : ∀ V, ‖(IL * IR) V‖ ≤ KL * KR := fun V => by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hKL V) (hKR V) (norm_nonneg _) ((norm_nonneg _).trans (hKL V))
  have htr := hasSum_trace_public g C hβ hr hs (publicLocal_mul g hIL hIR) (hmL.mul hmR) hK b
  -- the factors
  set FL : SlabObs (toUGroup g) ![(lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val, (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val, (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val] m₁ → ℂ :=
    fun y => IL (toPublic g (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))) (fillConfig r (m₁ + ((m₀ + (m₂ + 1)) + 1)) (padHead m₁ y))) with hFLdef
  set FR : SlabObs (toUGroup g) ![(lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val, (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val, (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val] m₂ → ℂ :=
    fun y => IR (toPublic g (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1)))
      (fillConfig r (m₁ + ((m₀ + (m₂ + 1)) + 1)) (padTail (m₁ + 1 + (m₀ + 1)) m₂ (by omega) y))) with hFRdef
  have hFL : Measurable FL :=
    ((hmL.comp (toPublic g (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1)))).measurable).comp (measurable_fillConfig r (m₁ + ((m₀ + (m₂ + 1)) + 1)))).comp
      (measurable_padHead m₁)
  have hFR : Measurable FR :=
    ((hmR.comp (toPublic g (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1)))).measurable).comp (measurable_fillConfig r (m₁ + ((m₀ + (m₂ + 1)) + 1)))).comp
      (measurable_padTail _ m₂ _)
  have hFLK : ∀ y, ‖FL y‖ ≤ KL := fun y => hKL _
  have hFRK : ∀ y, ‖FR y‖ ≤ KR := fun y => hKR _
  refine ⟨FL, hFL, hFLK, FR, hFR, hFRK, ?_⟩
  -- factorization of the slab observable
  have hfac : (fun x => (IL * IR) (toPublic g (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))) (fillConfig r (m₁ + ((m₀ + (m₂ + 1)) + 1)) x))) =
      prodObsC FL (prodObsC (fun _ => (1 : ℂ)) FR) := by
    funext x
    exact fill_factor (fun U => IL (toPublic g (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))) U)) (fun U => IR (toPublic g (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))) U))
      (fun U U' h => local_of_publicLocal g hl2 (by omega : 1 ≤ r) hsL hIL U U'
        fun ℓ h1 h2 h3 => h ℓ h1 h2 fun h0 => Nat.le_of_succ_le_succ (h3 h0))
      (fun U U' h => local_of_publicLocal g hl2 (by omega : 1 ≤ r + (m₁ + 1 + (m₀ + 1)))
        (b := r + (m₁ + ((m₀ + (m₂ + 1)) + 1)) + 1) (fun s hs => ⟨hsR s hs, by
          have hlt : (s YangMills.timeAxis).val < r + ((m₁ + ((m₀ + (m₂ + 1)) + 1)) + 2) := ZMod.val_lt _
          omega⟩) hIR U U' fun ℓ h1 _ _ => h ℓ h1) x
  have h1 : (measurable_const : Measurable fun _ : SlabObs (toUGroup g)
      ![(lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val, (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val, (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val] m₀ => (1 : ℂ)) = measurable_const := rfl
  have hop : slabOpC hβ (((hmL.mul hmR).comp (toPublic g (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1)))).measurable).comp
        (measurable_fillConfig r (m₁ + ((m₀ + (m₂ + 1)) + 1)))) (fun _ => hK _) =
      (slabOpC hβ hFL hFLK).comp
        (((YangMillsMassGap.R5.transferOpG (toUGroup g)
          (S := ![(lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val, (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val, (lw r (m₁ + ((m₀ + (m₂ + 1)) + 1))).val]) hβ) ^ (m₀ + 1)).comp
          (slabOpC hβ hFR hFRK)) := by
    rw [← slabOpC_one hβ m₀, slabOpC_comp, slabOpC_comp]
    exact slabOpC_congr hβ hfac _ _ _ _
  rw [hop] at htr
  exact htr

/-- `hasSum_trace_split` for any public side `l = lw r M`. -/
theorem exists_trace_split (C : YangMills.WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    {r m₁ m₀ m₂ : ℕ} (hr : 1 ≤ r) {l : ℕ+} (hl : l = lw r (m₁ + ((m₀ + (m₂ + 1)) + 1)))
    {sL sR : Finset (YangMills.Site l)}
    (hsL : ∀ s ∈ sL, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1)
    (hsR : ∀ s ∈ sR, r + (m₁ + 1 + (m₀ + 1)) ≤ (s YangMills.timeAxis).val)
    {IL IR : YangMills.Configuration g l → ℂ}
    (hIL : PublicLocal g _ sL IL) (hIR : PublicLocal g _ sR IR)
    (hmL : Measurable IL) (hmR : Measurable IR) {KL KR : ℝ}
    (hKL : ∀ V, ‖IL V‖ ≤ KL) (hKR : ∀ V, ‖IR V‖ ≤ KR) {ι : Type*}
    (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g) ![l.val, l.val, l.val])) :
    ∃ (FL : SlabObs (toUGroup g) ![l.val, l.val, l.val] m₁ → ℂ)
      (hFL : Measurable FL) (hFLK : ∀ y, ‖FL y‖ ≤ KL)
      (FR : SlabObs (toUGroup g) ![l.val, l.val, l.val] m₂ → ℂ)
      (hFR : Measurable FR) (hFRK : ∀ y, ‖FR y‖ ≤ KR),
      HasSum (fun i => inner ℂ (b i)
          (((YangMillsMassGap.R5.transferOpG (toUGroup g) (S := ![l.val, l.val, l.val]) hβ) ^ (r + 1))
            (((slabOpC hβ hFL hFLK).comp
              (((YangMillsMassGap.R5.transferOpG (toUGroup g)
                (S := ![l.val, l.val, l.val]) hβ) ^ (m₀ + 1)).comp
                (slabOpC hβ hFR hFRK))) (b i))))
        (((∫ V, ((IL * IR) V).re * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ) +
          Complex.I * ((∫ V, ((IL * IR) V).im * Real.exp (-β * YangMills.wilsonEnergy V)
            ∂(Measure.pi fun _ : YangMills.Site l × YangMills.Axis => C.haar) : ℝ) : ℂ)) := by
  subst hl
  exact hasSum_trace_split g C hβ hr hsL hsR hIL hIR hmL hmR hKL hKR b

/-- **`exists_slab_finiteMoment_split` (HB-094, item A).** On the public torus of side
`l = period p · denominator N = r + M + 2`, `M = m₁ + ((m₀ + (m₂ + 1)) + 1)`, `1 ≤ r`: if the
left insertions (`labL`, `xL`) are supported in times `[r, r+m₁+1]` and the right insertions
(`labR`, `xR`) in times `≥ r + m₁ + m₀ + 2`, then there are bounded measurable slab
observables `F_L` (width `m₁`) and `F_R` (width `m₂`) with
`Zpub · finiteMoment N p (labL ++ labR) (xL ++ xR) = Σᵢ ⟪bᵢ, T^{r+1} A_{F_L} T^{m₀+1} A_{F_R} bᵢ⟫`
in any Hilbert basis of the slice space. `K_L`, `K_R` bound the two products (per lattice). -/
theorem exists_slab_finiteMoment_split (C : YangMills.WilsonFamily g)
    (hreg : YangMills.WilsonRegularity C) {r m₁ m₀ m₂ : ℕ} (hr : 1 ≤ r) (N p : ℕ)
    (hβ : 0 ≤ C.beta N p) (hl : (C.period p * C.denominator N) = lw r (m₁ + ((m₀ + (m₂ + 1)) + 1)))
    {n₁ n₂ : ℕ} (labL : Fin n₁ → C.Token) (labR : Fin n₂ → C.Token)
    (xL : Fin n₁ → YangMills.Site (C.period p * C.denominator N)) (xR : Fin n₂ → YangMills.Site (C.period p * C.denominator N))
    (SL : Fin n₁ → Finset (YangMills.Site (C.period p * C.denominator N))) (SR : Fin n₂ → Finset (YangMills.Site (C.period p * C.denominator N)))
    (hlocL : ∀ i, PublicLocal g _ (SL i) (C.insertion N p (labL i) (xL i)))
    (hlocR : ∀ j, PublicLocal g _ (SR j) (C.insertion N p (labR j) (xR j)))
    (hsL : ∀ i, ∀ s ∈ SL i, r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1)
    (hsR : ∀ j, ∀ s ∈ SR j, r + (m₁ + 1 + (m₀ + 1)) ≤ (s YangMills.timeAxis).val)
    {ι : Type*} (b : HilbertBasis ι ℂ (YangMillsMassGap.R5.SliceHilbertG (toUGroup g)
      ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val, (C.period p * C.denominator N).val])) :
    ∃ (KL KR : ℝ) (FL : SlabObs (toUGroup g) ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] m₁ → ℂ)
      (hFL : Measurable FL) (hFLK : ∀ y, ‖FL y‖ ≤ KL)
      (FR : SlabObs (toUGroup g) ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val, (C.period p * C.denominator N).val] m₂ → ℂ)
      (hFR : Measurable FR) (hFRK : ∀ y, ‖FR y‖ ≤ KR),
      (∀ V, ‖∏ i, C.insertion N p (labL i) (xL i) V‖ ≤ KL) ∧
      (∀ V, ‖∏ j, C.insertion N p (labR j) (xR j) V‖ ≤ KR) ∧
      HasSum (fun i => inner ℂ (b i)
          (((YangMillsMassGap.R5.transferOpG (toUGroup g)
              (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val, (C.period p * C.denominator N).val]) hβ) ^ (r + 1))
            (((slabOpC hβ hFL hFLK).comp
              (((YangMillsMassGap.R5.transferOpG (toUGroup g)
                (S := ![(C.period p * C.denominator N).val, (C.period p * C.denominator N).val, (C.period p * C.denominator N).val]) hβ) ^ (m₀ + 1)).comp
                (slabOpC hβ hFR hFRK))) (b i))))
        ((Zpub g (C.period p * C.denominator N) C (C.beta N p) : ℂ) *
          C.finiteMoment N p (Fin.append labL labR) (Fin.append xL xR)) := by
  obtain ⟨KL, hKL⟩ := exists_bound_prod_insertion g C hreg N p labL xL
  obtain ⟨KR, hKR⟩ := exists_bound_prod_insertion g C hreg N p labR xR
  have hsL' : ∀ s ∈ Finset.univ.biUnion SL,
      r ≤ (s YangMills.timeAxis).val ∧ (s YangMills.timeAxis).val ≤ r + m₁ + 1 := fun s hs => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hs
    exact hsL i s hi
  have hsR' : ∀ s ∈ Finset.univ.biUnion SR,
      r + (m₁ + 1 + (m₀ + 1)) ≤ (s YangMills.timeAxis).val := fun s hs => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hs
    exact hsR i s hi
  obtain ⟨FL, hFL, hFLK, FR, hFR, hFRK, hsum⟩ := exists_trace_split g C hβ hr hl hsL' hsR'
    (publicLocal_prod g SL hlocL) (publicLocal_prod g SR hlocR)
    (measurable_prod_insertion g C hreg N p labL xL)
    (measurable_prod_insertion g C hreg N p labR xR) hKL hKR b
  refine ⟨KL, KR, FL, hFL, hFLK, FR, hFR, hFRK, hKL, hKR, ?_⟩
  rw [Zpub_mul_finiteMoment_prod g C hreg N p hβ]
  have hprod : ∀ V, ∏ i, C.insertion N p (Fin.append labL labR i) (Fin.append xL xR i) V =
      (∏ i, C.insertion N p (labL i) (xL i) V) * ∏ j, C.insertion N p (labR j) (xR j) V := by
    intro V
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  simp_rw [hprod]
  simpa only [Pi.mul_apply] using hsum

end Public

/-! ## 5. Sesquilinear periodic split (item C, analytic part) -/

section Sesq

variable {ι : Type*} {lam : ι → ℝ} {M : ℕ}

/-- Term of the mixed periodic form `Σ λᵢ^{M−u} λⱼ^u conj(αᵢⱼ) βᵢⱼ`. -/
def cP (lam : ι → ℝ) (M : ℕ) (α β : ι → ι → ℂ) (u : ℕ) (p : ι × ι) : ℂ :=
  ((lam p.1 ^ (M - u) * lam p.2 ^ u : ℝ) : ℂ) * ((starRingEnd ℂ) (α p.1 p.2) * β p.1 p.2)

/-- The positive weights `|αᵢⱼ|²`. -/
def sq (α : ι → ι → ℂ) : ι → ι → ℝ := fun i j => ‖α i j‖ ^ 2

theorem norm_cP_le (hl0 : ∀ i, 0 ≤ lam i) (α β : ι → ι → ℂ) (u : ℕ) (p : ι × ι) :
    ‖cP lam M α β u p‖ ≤ (HB09.gP lam (sq α) M u p + HB09.gP lam (sq β) M u p) / 2 := by
  have hw : 0 ≤ lam p.1 ^ (M - u) * lam p.2 ^ u :=
    mul_nonneg (pow_nonneg (hl0 _) _) (pow_nonneg (hl0 _) _)
  simp only [cP, HB09.gP, sq, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs]
  rw [abs_of_nonneg (pow_nonneg (hl0 _) _), abs_of_nonneg (pow_nonneg (hl0 _) _)]
  nlinarith [mul_nonneg hw (sq_nonneg (‖α p.1 p.2‖ - ‖β p.1 p.2‖))]

/-- **Pointwise sesquilinear split.** -/
theorem norm_cP_sub_le (hl0 : ∀ i, 0 ≤ lam i) (hl1 : ∀ i, lam i ≤ 1) {j0 : ι}
    (htop : lam j0 = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ i, i ≠ j0 → lam i ≤ r)
    (α β : ι → ι → ℂ) {s0 s t : ℕ} (h0 : s0 ≤ s) (hst : s ≤ t) (p : ι × ι) :
    ‖cP lam M α β s p - cP lam M α β t p‖ ≤
      r ^ (s - s0) * ((HB09.gP lam (sq α) M s0 p + HB09.gP lam (sq β) M s0 p) / 2) +
        (HB09.thP lam (sq α) M j0 s p + HB09.thP lam (sq β) M j0 s p +
          HB09.thP lam (sq α) M j0 t p + HB09.thP lam (sq β) M j0 t p) / 2 := by
  classical
  obtain ⟨i, j⟩ := p
  have hgα := HB09.gP_nonneg (M := M) hl0 (fun a b => sq_nonneg ‖α a b‖) s0 (i, j)
  have hgβ := HB09.gP_nonneg (M := M) hl0 (fun a b => sq_nonneg ‖β a b‖) s0 (i, j)
  have hrp : 0 ≤ r ^ (s - s0) := pow_nonneg hr0 _
  have hth : ∀ γ : ι → ι → ℂ, ∀ u, 0 ≤ HB09.thP lam (sq γ) M j0 u (i, j) := fun γ u =>
    HB09.thP_nonneg hl0 (fun a b => sq_nonneg ‖γ a b‖) j0 u (i, j)
  by_cases hi : i = j0
  · subst hi
    have e : ∀ u, cP lam M α β u (i, j) =
        ((lam j ^ u : ℝ) : ℂ) * ((starRingEnd ℂ) (α i j) * β i j) := fun u => by
      simp only [cP, htop, one_pow, one_mul]
    rw [e, e, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, norm_mul,
      Complex.norm_conj, Real.norm_eq_abs]
    have hpow : lam j ^ t ≤ lam j ^ s := pow_le_pow_of_le_one (hl0 j) (hl1 j) hst
    rw [abs_of_nonneg (sub_nonneg.2 hpow)]
    have hAB : ‖α i j‖ * ‖β i j‖ ≤ (‖α i j‖ ^ 2 + ‖β i j‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖α i j‖ - ‖β i j‖)]
    have hAB0 : 0 ≤ ‖α i j‖ * ‖β i j‖ := by positivity
    have hT := add_nonneg (add_nonneg (add_nonneg (hth α s) (hth β s)) (hth α t)) (hth β t)
    have hmain : (lam j ^ s - lam j ^ t) * (‖α i j‖ * ‖β i j‖) ≤
        r ^ (s - s0) * ((HB09.gP lam (sq α) M s0 (i, j) + HB09.gP lam (sq β) M s0 (i, j)) / 2) := by
      simp only [HB09.gP, sq, htop, one_pow, one_mul]
      by_cases hj : j = i
      · subst hj; rw [htop, one_pow, one_pow, sub_self, zero_mul]
        positivity
      · have ee : lam j ^ s = lam j ^ s0 * lam j ^ (s - s0) := by
          rw [← pow_add]; congr 1; omega
        have h1 : lam j ^ (s - s0) ≤ r ^ (s - s0) := pow_le_pow_left₀ (hl0 j) (hr j hj) _
        have h2 : 0 ≤ lam j ^ s0 := pow_nonneg (hl0 j) _
        have h3 : 0 ≤ lam j ^ t := pow_nonneg (hl0 j) _
        have h4 : lam j ^ s - lam j ^ t ≤ r ^ (s - s0) * lam j ^ s0 := by
          rw [ee]; nlinarith [mul_le_mul_of_nonneg_left h1 h2]
        calc (lam j ^ s - lam j ^ t) * (‖α i j‖ * ‖β i j‖)
            ≤ (r ^ (s - s0) * lam j ^ s0) * ((‖α i j‖ ^ 2 + ‖β i j‖ ^ 2) / 2) :=
              mul_le_mul h4 hAB hAB0 (by positivity)
          _ = _ := by ring
    linarith
  · have et : ∀ γ : ι → ι → ℂ, ∀ u, HB09.thP lam (sq γ) M j0 u (i, j) =
        HB09.gP lam (sq γ) M u (i, j) := fun γ u => by
      simp only [HB09.thP, if_neg hi]
    rw [et, et, et, et]
    have hs := norm_cP_le (M := M) hl0 α β s (i, j)
    have ht := norm_cP_le (M := M) hl0 α β t (i, j)
    have := norm_sub_le (cP lam M α β s (i, j)) (cP lam M α β t (i, j))
    have hv : 0 ≤ r ^ (s - s0) * ((HB09.gP lam (sq α) M s0 (i, j) +
        HB09.gP lam (sq β) M s0 (i, j)) / 2) := by positivity
    linarith

/-- **Sesquilinear periodic split** (`periodic_diff` without positivity). For the mixed form
`B(u) = Σ_{i,j} λᵢ^{M−u} λⱼ^u conj(αᵢⱼ) βᵢⱼ`:
`‖B(s) − B(t)‖ ≤ r^{s−s₀} (P_α(s₀) + P_β(s₀))/2 + (Th_α(s) + Th_β(s) + Th_α(t) + Th_β(t))/2`,
with `P_γ`, `Th_γ` the positive periodic form of `|γ|²` and its excited-row (thermal) part. -/
theorem periodic_diff_sesq (hl0 : ∀ i, 0 ≤ lam i) (hl1 : ∀ i, lam i ≤ 1) {j0 : ι}
    (htop : lam j0 = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ i, i ≠ j0 → lam i ≤ r)
    (α β : ι → ι → ℂ) {s0 s t : ℕ} (h0 : s0 ≤ s) (hst : s ≤ t)
    (hsα : ∀ u, u ≤ t → Summable (HB09.gP lam (sq α) M u))
    (hsβ : ∀ u, u ≤ t → Summable (HB09.gP lam (sq β) M u)) :
    ‖(∑' p, cP lam M α β s p) - ∑' p, cP lam M α β t p‖ ≤
      r ^ (s - s0) * (((∑' p, HB09.gP lam (sq α) M s0 p) + ∑' p, HB09.gP lam (sq β) M s0 p) / 2) +
        ((∑' p, HB09.thP lam (sq α) M j0 s p) + (∑' p, HB09.thP lam (sq β) M j0 s p) +
          (∑' p, HB09.thP lam (sq α) M j0 t p) + (∑' p, HB09.thP lam (sq β) M j0 t p)) / 2 := by
  classical
  have hthS : ∀ γ : ι → ι → ℂ, (∀ u, u ≤ t → Summable (HB09.gP lam (sq γ) M u)) →
      ∀ u, u ≤ t → Summable (HB09.thP lam (sq γ) M j0 u) := fun γ hγ u hu =>
    Summable.of_nonneg_of_le (HB09.thP_nonneg hl0 (fun a b => sq_nonneg ‖γ a b‖) j0 u)
      (fun p => by
        unfold HB09.thP; split_ifs
        · exact HB09.gP_nonneg hl0 (fun a b => sq_nonneg ‖γ a b‖) u p
        · exact le_rfl) (hγ u hu)
  have hts : s ≤ t := hst
  have h0t : s0 ≤ t := h0.trans hst
  have hcS : ∀ u, u ≤ t → Summable fun p => ‖cP lam M α β u p‖ := fun u hu =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_cP_le hl0 α β u)
      (((hsα u hu).add (hsβ u hu)).div_const 2)
  have hR : Summable fun p =>
      r ^ (s - s0) * ((HB09.gP lam (sq α) M s0 p + HB09.gP lam (sq β) M s0 p) / 2) +
        (HB09.thP lam (sq α) M j0 s p + HB09.thP lam (sq β) M j0 s p +
          HB09.thP lam (sq α) M j0 t p + HB09.thP lam (sq β) M j0 t p) / 2 :=
    ((((hsα s0 h0t).add (hsβ s0 h0t)).div_const 2).mul_left _).add
      (((((hthS α hsα s hts).add (hthS β hsβ s hts)).add (hthS α hsα t le_rfl)).add
        (hthS β hsβ t le_rfl)).div_const 2)
  have hdS : Summable fun p => ‖cP lam M α β s p - cP lam M α β t p‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (norm_cP_sub_le hl0 hl1 htop hr0 hr α β h0 hst) hR
  rw [← (hcS s hts).of_norm.tsum_sub (hcS t le_rfl).of_norm]
  refine (norm_tsum_le_tsum_norm hdS).trans ?_
  refine (hdS.tsum_le_tsum (norm_cP_sub_le hl0 hl1 htop hr0 hr α β h0 hst) hR).trans (le_of_eq ?_)
  exact (((((hsα s0 h0t).hasSum.add (hsβ s0 h0t).hasSum).div_const 2).mul_left
    (r ^ (s - s0))).add
    (((((hthS α hsα s hts).hasSum.add (hthS β hsβ s hts).hasSum).add
      (hthS α hsα t le_rfl).hasSum).add (hthS β hsβ t le_rfl).hasSum).div_const 2)).tsum_eq

end Sesq

/-! ## 6. Traces of `K^{M−u} X K^u Y†` as mixed periodic forms -/

section TraceSesq

open MassGapBridge.Replica

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type} (b : HilbertBasis ι ℂ E) {K : E →L[ℂ] E} {lam : ι → ℝ}

/-- `Tr(K^{M−u} X K^u Y†)` is the mixed periodic form with `α = coef Y`, `β = coef X`. -/
theorem hasSum_trace_cP (hl : Spec lam) (hs : K.IsSymmetric)
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (X Y : E →L[ℂ] E) {M u : ℕ} (hu : u + 2 ≤ M) :
    HasSum (fun i => inner ℂ (b i) (((K ^ (M - u)).comp (X.comp ((K ^ u).comp
        (ContinuousLinearMap.adjoint Y)))) (b i)))
      (∑' p, cP lam M (coef b Y) (coef b X) u p) := by
  have h := hasSum_trace_Rw b hl hs hK (by omega : 2 ≤ M - u) u X Y
  have e : Rw lam (M - u) u (coef b X) (coef b Y) = ∑' p, cP lam M (coef b Y) (coef b X) u p := by
    unfold Rw
    refine tsum_congr fun p => ?_
    simp only [rwTerm, cP]
    ring
  rwa [e] at h

/-- The positive form: `Tr(K^{M−u} X K^u X†) = Σ λᵢ^{M−u} λⱼ^u |coef X|²`. -/
theorem hasSum_trace_gP (hl : Spec lam) (hs : K.IsSymmetric)
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) (X : E →L[ℂ] E) {M u : ℕ} (hu : u + 2 ≤ M) :
    HasSum (fun i => inner ℂ (b i) (((K ^ (M - u)).comp (X.comp ((K ^ u).comp
        (ContinuousLinearMap.adjoint X)))) (b i)))
      (((∑' p, HB09.gP lam (sq (coef b X)) M u p : ℝ)) : ℂ) := by
  have h := hasSum_trace_cP b hl hs hK X X hu
  have hS : Summable (HB09.gP lam (sq (coef b X)) M u) :=
    Summable.of_nonneg_of_le (HB09.gP_nonneg hl.nonneg (fun a b' => sq_nonneg _) u)
      (fun q => by
        simp only [HB09.gP, sq]
        have h1 : lam q.2 ^ u ≤ 1 := pow_le_one₀ (hl.nonneg _) (hl.le_one _)
        have h2 : 0 ≤ lam q.1 ^ (M - u) * ‖coef b X q.1 q.2‖ ^ 2 :=
          mul_nonneg (pow_nonneg (hl.nonneg _) _) (sq_nonneg _)
        nlinarith [pow_nonneg (hl.nonneg q.2) u, pow_nonneg (hl.nonneg q.1) (M - u),
          sq_nonneg ‖coef b X q.1 q.2‖])
      (summable_wrow hl (by omega : 2 ≤ M - u) (rowL2_coef b X))
  have e : ∑' p, cP lam M (coef b X) (coef b X) u p =
      ((∑' p, HB09.gP lam (sq (coef b X)) M u p : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun p => ?_
    simp only [cP, HB09.gP, sq, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rwa [e] at h

/-- **Sesquilinear trace split.** For `t + 2 ≤ M`:
`‖Tr(K^{M−s} X K^s Y†) − Tr(K^{M−t} X K^t Y†)‖ ≤ r^{s−s₀} (P_Y(s₀) + P_X(s₀))/2 + thermal`,
where `P_Z(u) = Tr(K^{M−u} Z K^u Z†) ≥ 0` (`hasSum_trace_gP`) and the thermal part is the
excited-row part of these positive forms at `s` and `t`. -/
theorem trace_diff_sesq (hl : Spec lam) (hs : K.IsSymmetric)
    (hK : ∀ i, K (b i) = (lam i : ℂ) • b i) {j0 : ι} (htop : lam j0 = 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ i, i ≠ j0 → lam i ≤ r) (X Y : E →L[ℂ] E) {M s0 s t : ℕ} (h0 : s0 ≤ s) (hst : s ≤ t)
    (hM : t + 2 ≤ M) :
    ‖(∑' i, inner ℂ (b i) (((K ^ (M - s)).comp (X.comp ((K ^ s).comp
        (ContinuousLinearMap.adjoint Y)))) (b i))) -
      ∑' i, inner ℂ (b i) (((K ^ (M - t)).comp (X.comp ((K ^ t).comp
        (ContinuousLinearMap.adjoint Y)))) (b i))‖ ≤
      r ^ (s - s0) * (((∑' p, HB09.gP lam (sq (coef b Y)) M s0 p) +
          ∑' p, HB09.gP lam (sq (coef b X)) M s0 p) / 2) +
        ((∑' p, HB09.thP lam (sq (coef b Y)) M j0 s p) +
          (∑' p, HB09.thP lam (sq (coef b X)) M j0 s p) +
          (∑' p, HB09.thP lam (sq (coef b Y)) M j0 t p) +
          (∑' p, HB09.thP lam (sq (coef b X)) M j0 t p)) / 2 := by
  rw [(hasSum_trace_cP b hl hs hK X Y (by omega : s + 2 ≤ M)).tsum_eq,
    (hasSum_trace_cP b hl hs hK X Y hM).tsum_eq]
  have hsum : ∀ Z : E →L[ℂ] E, ∀ u, u ≤ t → Summable (HB09.gP lam (sq (coef b Z)) M u) :=
    fun Z u hu => Summable.of_nonneg_of_le
      (HB09.gP_nonneg hl.nonneg (fun a b' => sq_nonneg _) u)
      (fun q => by
        simp only [HB09.gP, sq]
        nlinarith [pow_nonneg (hl.nonneg q.2) u, pow_nonneg (hl.nonneg q.1) (M - u),
          sq_nonneg ‖coef b Z q.1 q.2‖, pow_le_one₀ (n := u) (hl.nonneg q.2) (hl.le_one q.2),
          mul_nonneg (pow_nonneg (hl.nonneg q.1) (M - u)) (sq_nonneg ‖coef b Z q.1 q.2‖)])
      (summable_wrow hl (by omega : 2 ≤ M - u) (rowL2_coef b Z))
  exact periodic_diff_sesq hl.nonneg hl.le_one htop hr0 hr (coef b Y) (coef b X) h0 hst
    (hsum Y) (hsum X)

end TraceSesq

/-! ## 7. Polarization: the mixed form is a combination of four positive forms -/

section Polar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Summand of the word `K^w X K^u Y†`. -/
def wordTerm (Kw Ku X Y : E →L[ℂ] E) (v : E) : ℂ :=
  inner ℂ v ((Kw.comp (X.comp (Ku.comp (ContinuousLinearMap.adjoint Y)))) v)

theorem wordTerm_add_smul (Kw Ku X Y : E →L[ℂ] E) (c : ℂ) (v : E) :
    wordTerm Kw Ku (X + c • Y) (X + c • Y) v =
      wordTerm Kw Ku X X v + (starRingEnd ℂ) c * wordTerm Kw Ku X Y v +
        c * wordTerm Kw Ku Y X v + c * (starRingEnd ℂ) c * wordTerm Kw Ku Y Y v := by
  simp only [wordTerm, map_add, map_smulₛₗ, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
    inner_smul_right, RingHom.id_apply]
  ring

/-- **Polarization.** `⟪v, K^w X K^u Y† v⟫ = ¼ Σ_{k<4} iᵏ ⟪v, K^w A_k K^u A_k† v⟫`,
`A_k = X + iᵏ Y`. -/
theorem wordTerm_polar (Kw Ku X Y : E →L[ℂ] E) (v : E) :
    wordTerm Kw Ku X Y v = (1 / 4 : ℂ) * ∑ k : Fin 4, Complex.I ^ (k : ℕ) *
      wordTerm Kw Ku (X + Complex.I ^ (k : ℕ) • Y) (X + Complex.I ^ (k : ℕ) • Y) v := by
  simp only [wordTerm_add_smul, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  simp only [pow_zero, pow_one, map_one, Complex.conj_I, one_mul, mul_one]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  rw [hI2, hI3]
  simp only [map_neg, map_one, Complex.conj_I, neg_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

end Polar

end HB096
