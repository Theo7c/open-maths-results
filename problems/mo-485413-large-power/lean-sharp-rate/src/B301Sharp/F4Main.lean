/- Bridge F4, the main event: `P(M)` against `4 E[κ Ã² ; B]` (`mainI`), `M = B ∩ {gap ≤ 2 Ã}`.
Statements and route: F4-HANDOFF.md, with the corrections of C-SUFFICES-CORRECTIONS-20261226.md: the
threshold of the sharp gap law is clipped at 1/2, and its error exponent `L` is bounded only where
`1 - μ₂/μ₃ > ε`. Instead of a second moment of `L`, the good set asks for `S < K` and `X₀ ≤ a`,
so that `2 Ã L ≤ τ` holds pointwise; the rest has small probability by Markov. -/
import B301Sharp.F4Events
import B301Fin.MainAvg

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal BigOperators
open B301Fin (kw measurable_kw kE kE_mono kE_mul kE_add kE_le pE_eq iB measurable_iB)

namespace B301Sharp

variable {k m : ℕ}

/-! ### `E[κ F]` over pairs `(b, O)` -/

/-- `E[κ F(b, O)]`. -/
noncomputable def kO (F : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ O, kE (fun b => F b O) ∂haarO (k + 1 + 1)

lemma kO_mono {F G : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ≥0∞}
    (h : ∀ b ∈ ordPos (k + 1), ∀ O, F b O ≤ G b O) : kO F ≤ kO G := by
  have h1 : ∀ O : OGrp (k + 1 + 1), kE (fun b => F b O) ≤ kE (fun b => G b O) :=
    fun O => kE_mono fun b hb => h b hb O
  exact lintegral_mono h1

lemma kO_mul {a : ℝ≥0∞} (ha : a ≠ ∞) (F : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ≥0∞) :
    kO (fun b O => a * F b O) = a * kO F := by
  have h1 : ∀ O : OGrp (k + 1 + 1), kE (fun b => a * F b O) = a * kE (fun b => F b O) :=
    fun O => kE_mul ha fun b => F b O
  have h2 : ∫⁻ O, a * kE (fun b => F b O) ∂haarO (k + 1 + 1) =
      a * ∫⁻ O, kE (fun b => F b O) ∂haarO (k + 1 + 1) :=
    lintegral_const_mul' a (fun O : OGrp (k + 1 + 1) => kE (fun b => F b O)) ha
  exact (lintegral_congr h1).trans h2

lemma measurable_kE_right {F : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ≥0∞}
    (hF : Measurable fun q : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) => F q.1 q.2) :
    Measurable fun O : OGrp (k + 1 + 1) => ∫⁻ b in ordPos (k + 1), kw b * F b O := by
  have hk : Measurable fun q : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) => kw q.1 :=
    measurable_kw.comp measurable_fst
  have h1 : Measurable fun q : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) => kw q.1 * F q.1 q.2 :=
    hk.mul hF
  exact h1.lintegral_prod_left'

lemma measurable_kE {F : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ≥0∞}
    (hF : Measurable fun q : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) => F q.1 q.2) :
    Measurable fun O : OGrp (k + 1 + 1) => kE (fun b => F b O) := by
  have h1 : Measurable fun O : OGrp (k + 1 + 1) =>
      wishC (k + 1 + 1) (k + 1 + 1) * ∫⁻ b in ordPos (k + 1), kw b * F b O :=
    (measurable_kE_right hF).const_mul _
  exact h1

lemma kO_add (F : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ≥0∞)
    {G : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ≥0∞}
    (hG : Measurable fun q : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) => G q.1 q.2) :
    kO (fun b O => F b O + G b O) = kO F + kO G := by
  have h1 : ∀ O : OGrp (k + 1 + 1),
      kE (fun b => F b O + G b O) = kE (fun b => F b O) + kE (fun b => G b O) := by
    intro O
    have hGO : Measurable fun b => G b O := hG.comp measurable_prodMk_right
    exact kE_add (fun b => F b O) hGO
  have h2 : ∫⁻ O, (kE (fun b => F b O) + kE (fun b => G b O)) ∂haarO (k + 1 + 1) =
      ∫⁻ O, kE (fun b => F b O) ∂haarO (k + 1 + 1) +
        ∫⁻ O, kE (fun b => G b O) ∂haarO (k + 1 + 1) :=
    lintegral_add_right (fun O : OGrp (k + 1 + 1) => kE (fun b => F b O)) (measurable_kE hG)
  exact (lintegral_congr h1).trans h2

lemma measurable_iBq :
    Measurable fun q : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) => iB q.1 :=
  measurable_iB.comp measurable_fst

lemma mainI_eq_kO (k : ℕ) :
    mainI k = kO fun (b : Fin (k + 1) → ℝ) (O : OGrp (k + 1 + 1)) =>
      ENNReal.ofReal (Ab b O ^ 2) * iB b := by
  have hF : Measurable fun q : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) =>
      ENNReal.ofReal (Ab q.1 q.2 ^ 2) * iB q.1 :=
    (measurable_Ab.pow_const 2).ennreal_ofReal.mul measurable_iBq
  have h1 : Measurable fun O : OGrp (k + 1 + 1) =>
      ∫⁻ b in ordPos (k + 1), kw b * (ENNReal.ofReal (Ab b O ^ 2) * iB b) :=
    measurable_kE_right (F := fun b O => ENNReal.ofReal (Ab b O ^ 2) * iB b) hF
  have h2 : ∫⁻ O : OGrp (k + 1 + 1), wishC (k + 1 + 1) (k + 1 + 1) *
        (∫⁻ b in ordPos (k + 1), kw b * (ENNReal.ofReal (Ab b O ^ 2) * iB b))
          ∂haarO (k + 1 + 1) =
      wishC (k + 1 + 1) (k + 1 + 1) * ∫⁻ O : OGrp (k + 1 + 1),
        (∫⁻ b in ordPos (k + 1), kw b * (ENNReal.ofReal (Ab b O ^ 2) * iB b))
          ∂haarO (k + 1 + 1) :=
    lintegral_const_mul _ h1
  exact h2.symm

/-! ### The gap law on pairs, with the sharp constant -/

lemma eigO_swap {d : ℕ} {F : (Fin d → ℝ) × OGrp d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂eigO d = ∫⁻ O, ∫⁻ μ, F (μ, O) ∂eigD d ∂haarO d :=
  lintegral_prod_symm' F hF

lemma eigD_gap {X : (Fin (k + 1) → ℝ) → ℝ} (hX : Measurable X)
    {H : (Fin (k + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ μ, (gapSet X).indicator (fun a => H (tl a)) μ ∂eigD (k + 1 + 1) =
      wishC (k + 1 + 1) (k + 1 + 1) * ∫⁻ a in ordPos (k + 1 + 1) ∩ gapSet X,
        ENNReal.ofReal (wishW (-1 / 2) a) * H (tl a) := by
  have hp : (((k + 1 + 1 : ℕ) : ℝ) - ((k + 1 + 1 : ℕ) : ℝ) - 1) / 2 = -1 / 2 := by
    rw [sub_self, zero_sub]
  have hK : Measurable fun a : Fin (k + 1 + 1) → ℝ => H (tl a) := hH.comp measurable_tl
  have hS := measurableSet_gapSet hX
  have h1 := lint_eigD (F := (gapSet X).indicator fun a => H (tl a)) (hK.indicator hS)
  have h2 := eig_event (le_refl (k + 1 + 1)) hS hK
  rw [hp] at h2
  exact h1.trans h2

/-- A fibre of the gap event on pairs. -/
lemma gapP_fiber (X : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ)
    (H : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ≥0∞) (O : OGrp (k + 1 + 1))
    (μ : Fin (k + 1 + 1) → ℝ) :
    (gapP X).indicator (fun p => H (tl p.1) p.2) (μ, O) =
      (gapSet fun b => X b O).indicator (fun a => H (tl a) O) μ := by
  by_cases h : (μ, O) ∈ gapP X
  · have h' : μ ∈ gapSet fun b => X b O := h
    exact (Set.indicator_of_mem h fun p => H (tl p.1) p.2).trans
      (Set.indicator_of_mem h' fun a => H (tl a) O).symm
  · have h' : μ ∉ gapSet fun b => X b O := h
    exact (Set.indicator_of_notMem h fun p => H (tl p.1) p.2).trans
      (Set.indicator_of_notMem h' fun a => H (tl a) O).symm

lemma gapP_int {X : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ}
    (hX : Measurable fun q : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) => X q.1 q.2)
    {H : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ≥0∞}
    (hH : Measurable fun q : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) => H q.1 q.2) :
    ∫⁻ p, (gapP X).indicator (fun p => H (tl p.1) p.2) p ∂eigO (k + 1 + 1) =
      ∫⁻ O : OGrp (k + 1 + 1), wishC (k + 1 + 1) (k + 1 + 1) *
        (∫⁻ a in ordPos (k + 1 + 1) ∩ gapSet (fun b => X b O),
          ENNReal.ofReal (wishW (-1 / 2) a) * H (tl a) O) ∂haarO (k + 1 + 1) := by
  have hHp : Measurable fun p : (Fin (k + 1 + 1) → ℝ) × OGrp (k + 1 + 1) => H (tl p.1) p.2 :=
    meas_tl hH
  refine (eigO_swap (hHp.indicator (measurableSet_gapP hX))).trans (lintegral_congr fun O => ?_)
  have hXO : Measurable fun b => X b O := hX.comp measurable_prodMk_right
  have hHO : Measurable fun b => H b O := hH.comp measurable_prodMk_right
  exact (lintegral_congr (gapP_fiber X H O)).trans (eigD_gap hXO hHO)

/-- **B3 on pairs, upper bound.** The threshold is at most 1/2. -/
theorem gap_upper {X : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ}
    (hX : Measurable fun q : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) => X q.1 q.2)
    (h0 : ∀ b O, 0 ≤ X b O) (h1 : ∀ b O, X b O ≤ 1 / 2)
    {H : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ≥0∞}
    (hH : Measurable fun q : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) => H q.1 q.2) :
    ∫⁻ p, (gapP X).indicator (fun p => H (tl p.1) p.2) p ∂eigO (k + 1 + 1) ≤
      kO fun b O => ENNReal.ofReal (X b O ^ 2) *
        (ENNReal.ofReal (Real.exp (X b O * gapL (-1 / 2) b)) * H b O) := by
  rw [gapP_int hX hH]
  refine lintegral_mono fun O => ?_
  have hXO : Measurable fun b => X b O := hX.comp measurable_prodMk_right
  have hHO : Measurable fun b => H b O := hH.comp measurable_prodMk_right
  have h2 := gap_le_kap (by norm_num : (-1 / 2 : ℝ) ≤ 0) hXO (fun b => h0 b O)
    (fun b => h1 b O) hHO
  have h3 : ∫⁻ b in ordPos (k + 1), ENNReal.ofReal (X b O ^ 2) * (ENNReal.ofReal
        (kapW (-1 / 2) b) * (ENNReal.ofReal (Real.exp (X b O * gapL (-1 / 2) b)) * H b O)) =
      ∫⁻ b in ordPos (k + 1), kw b * (ENNReal.ofReal (X b O ^ 2) *
        (ENNReal.ofReal (Real.exp (X b O * gapL (-1 / 2) b)) * H b O)) :=
    lintegral_congr fun b => mul_left_comm _ _ _
  have h4 := mul_le_mul' (le_refl (wishC (k + 1 + 1) (k + 1 + 1))) (h2.trans h3.le)
  exact h4

/-- **B3 on pairs, lower bound.** -/
theorem gap_lower {X : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ}
    (hX : Measurable fun q : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) => X q.1 q.2)
    (h0 : ∀ b O, 0 ≤ X b O) (h1 : ∀ b O, X b O ≤ 1)
    {H : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ≥0∞}
    (hH : Measurable fun q : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) => H q.1 q.2) :
    (kO fun b O => ENNReal.ofReal (X b O ^ 2) * H b O) ≤
      ∫⁻ p, (gapP X).indicator (fun p => H (tl p.1) p.2) p ∂eigO (k + 1 + 1) := by
  rw [gapP_int hX hH]
  refine lintegral_mono fun O => ?_
  have hXO : Measurable fun b => X b O := hX.comp measurable_prodMk_right
  have hHO : Measurable fun b => H b O := hH.comp measurable_prodMk_right
  have h2 := gap_ge_kap (by norm_num : (-1 / 2 : ℝ) ≤ 0) hXO (fun b => h0 b O)
    (fun b => h1 b O) hHO
  have h3 : ∫⁻ b in ordPos (k + 1), kw b * (ENNReal.ofReal (X b O ^ 2) * H b O) =
      ∫⁻ b in ordPos (k + 1), ENNReal.ofReal (X b O ^ 2) *
        (ENNReal.ofReal (kapW (-1 / 2) b) * H b O) :=
    lintegral_congr fun b => mul_left_comm _ _ _
  have h4 := mul_le_mul' (le_refl (wishC (k + 1 + 1) (k + 1 + 1))) (h3.le.trans h2)
  exact h4

/-- `κ ≤ 1` on pairs. -/
lemma kO_le {F : (Fin (k + 1) → ℝ) → OGrp (k + 1 + 1) → ℝ≥0∞}
    (hF : Measurable fun q : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) => F q.1 q.2) :
    kO F ≤ ∫⁻ p, F (tl p.1) p.2 ∂eigO (k + 1 + 1) := by
  have hFp : Measurable fun p : (Fin (k + 1 + 1) → ℝ) × OGrp (k + 1 + 1) => F (tl p.1) p.2 :=
    meas_tl hF
  have h1 : ∀ O : OGrp (k + 1 + 1),
      kE (fun b => F b O) ≤ ∫⁻ μ, F (tl μ) O ∂eigD (k + 1 + 1) := by
    intro O
    have hFO : Measurable fun b => F b O := hF.comp measurable_prodMk_right
    have hFt : Measurable fun μ : Fin (k + 1 + 1) → ℝ => F (tl μ) O := hFO.comp measurable_tl
    exact (kE_le hFO).trans ((pE_eq hFO).trans (lint_eigD hFt).symm).le
  have h2 : kO F ≤ ∫⁻ O, ∫⁻ μ, F (tl μ) O ∂eigD (k + 1 + 1) ∂haarO (k + 1 + 1) :=
    lintegral_mono h1
  exact h2.trans (eigO_swap hFp).symm.le

/-! ### Indicators -/

lemma iB_one {b : Fin (k + 1) → ℝ} (h : b ∈ BS k) : iB b = 1 := Set.indicator_of_mem h _

lemma iB_zero {b : Fin (k + 1) → ℝ} (h : b ∉ BS k) : iB b = 0 := Set.indicator_of_notMem h _

lemma wB_one {p : (Fin (k + 1 + 1) → ℝ) × OGrp (k + 1 + 1)} (h : tl p.1 ∈ BS k) : wB p = 1 :=
  Set.indicator_of_mem h _

/-- The indicator of a set of pairs `(b, O)`, in curried form. -/
noncomputable def iS (S : Set ((Fin (k + 1) → ℝ) × OGrp (k + 1 + 1))) (b : Fin (k + 1) → ℝ)
    (O : OGrp (k + 1 + 1)) : ℝ≥0∞ := S.indicator 1 (b, O)

lemma iS_one {S : Set ((Fin (k + 1) → ℝ) × OGrp (k + 1 + 1))} {b : Fin (k + 1) → ℝ}
    {O : OGrp (k + 1 + 1)} (h : (b, O) ∈ S) : iS S b O = 1 := Set.indicator_of_mem h _

lemma iS_zero {S : Set ((Fin (k + 1) → ℝ) × OGrp (k + 1 + 1))} {b : Fin (k + 1) → ℝ}
    {O : OGrp (k + 1 + 1)} (h : (b, O) ∉ S) : iS S b O = 0 := Set.indicator_of_notMem h _

lemma measurable_iS {S : Set ((Fin (k + 1) → ℝ) × OGrp (k + 1 + 1))} (hS : MeasurableSet S) :
    Measurable fun q : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) => iS S q.1 q.2 := by
  have h : Measurable (S.indicator (1 : (Fin (k + 1) → ℝ) × OGrp (k + 1 + 1) → ℝ≥0∞)) :=
    measurable_one.indicator hS
  exact h

/-! ### The lower bound -/

lemma lower_ineq (a : ℝ) : 4 * a ^ 2 ≤ min (2 * a) 1 ^ 2 + 16 * a ^ 4 := by
  rcases le_total (2 * a) 1 with h | h
  · rw [min_eq_left h]
    have h1 : 0 ≤ a ^ 4 := by positivity
    have h2 : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
    linarith
  · rw [min_eq_right h]
    nlinarith [sq_nonneg (4 * a ^ 2 - 1), sq_nonneg a]

/-- `E[κ 16 Ã⁴ ; B]` is of order `1 / d²`. -/
lemma kO_four (hm : 1 ≤ m) :
    (kO fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
      ENNReal.ofReal (16 * Ab b O ^ 4) * iB b) ≤
      ENNReal.ofReal (16 * 10 ^ 16 / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2) := by
  have hF : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      ENNReal.ofReal (16 * Ab q.1 q.2 ^ 4) * iB q.1 :=
    ((measurable_Ab.pow_const 4).const_mul 16).ennreal_ofReal.mul measurable_iBq
  have hf : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4) :=
    measurable_wB.mul (measurable_Xp.pow_const 4).ennreal_ofReal
  have h1 : ∀ᵐ p ∂eigO (m + 1 + 1 + 1), ENNReal.ofReal (16 * Ab (tl p.1) p.2 ^ 4) * iB (tl p.1) ≤
      ENNReal.ofReal 16 * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4)) := by
    filter_upwards [ae_ordPos_fst] with p hp
    by_cases hB : tl p.1 ∈ BS (m + 1)
    · rw [iB_one hB, wB_one hB, mul_one, one_mul,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact pow_le_pow_left₀ (Ab_nonneg _ _) (Ab_le_Xb (tl_ordPos hp) p.2) 4
    · rw [iB_zero hB, mul_zero]
      exact zero_le
  have h2 : ∫⁻ p, ENNReal.ofReal 16 * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4))
        ∂eigO (m + 1 + 1 + 1) =
      ENNReal.ofReal 16 * ∫⁻ p, wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4)
        ∂eigO (m + 1 + 1 + 1) := lintegral_const_mul _ hf
  refine (kO_le (F := fun b O => ENNReal.ofReal (16 * Ab b O ^ 4) * iB b) hF).trans
    ((lintegral_mono_ae h1).trans (h2.le.trans ?_))
  refine (mul_le_mul' le_rfl (X_moment_four hm)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16), mul_div_assoc]

/-- `P(M) ≥ 4 E[κ Ã² ; B] - 16 · 10¹⁶ / d²`. -/
theorem M_lower {m : ℕ} (hm : 1 ≤ m) :
    4 * mainI (m + 1) ≤ eigO (m + 1 + 1 + 1) (Mset (m + 1)) +
      ENNReal.ofReal (16 * 10 ^ 16 / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2) := by
  have hX : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      min (2 * Ab q.1 q.2) 1 := (measurable_Ab.const_mul 2).min measurable_const
  have hH : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) => iB q.1 :=
    measurable_iBq
  have hF4 : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      ENNReal.ofReal (16 * Ab q.1 q.2 ^ 4) * iB q.1 :=
    ((measurable_Ab.pow_const 4).const_mul 16).ennreal_ofReal.mul hH
  -- the clipped gap event lies in `M`
  have h1 : ∫⁻ p, (gapP fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
        min (2 * Ab b O) 1).indicator (fun p => iB (tl p.1)) p ∂eigO (m + 1 + 1 + 1) ≤
      eigO (m + 1 + 1 + 1) (Mset (m + 1)) := by
    rw [← lintegral_indicator_one (measurableSet_Mset (m + 1))]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_ordPos_fst] with p hp
    by_cases hg : p ∈ gapP fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
        min (2 * Ab b O) 1
    · rw [Set.indicator_of_mem hg]
      by_cases hB : tl p.1 ∈ BS (m + 1)
      · have hc : 0 < tl p.1 0 := (tl_ordPos hp).2 0
        have h2 : (1 - min (2 * Ab (tl p.1) p.2) 1) * tl p.1 0 ≤ p.1 0 := hg
        have h3 : (1 - 2 * Ab (tl p.1) p.2) * tl p.1 0 ≤
            (1 - min (2 * Ab (tl p.1) p.2) 1) * tl p.1 0 :=
          mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) 1) hc.le
        have hM : p ∈ Mset (m + 1) := ⟨hB, h3.trans h2⟩
        have e1 : (Mset (m + 1)).indicator
            (1 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞) p = 1 :=
          Set.indicator_of_mem hM _
        exact (iB_one hB).le.trans e1.symm.le
      · rw [iB_zero hB]
        exact zero_le
    · rw [Set.indicator_of_notMem hg]
      exact zero_le
  have h2 : (kO fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
        ENNReal.ofReal (min (2 * Ab b O) 1 ^ 2) * iB b) ≤
      eigO (m + 1 + 1 + 1) (Mset (m + 1)) :=
    (gap_lower (X := fun b O => min (2 * Ab b O) 1) hX
      (fun b O => le_min (mul_nonneg (by norm_num) (Ab_nonneg b O)) zero_le_one)
      (fun b O => min_le_right _ _) (H := fun b _ => iB b) hH).trans h1
  have h3 : ∀ b ∈ ordPos (m + 1 + 1), ∀ O : OGrp (m + 1 + 1 + 1),
      ENNReal.ofReal 4 * (ENNReal.ofReal (Ab b O ^ 2) * iB b) ≤
        ENNReal.ofReal (min (2 * Ab b O) 1 ^ 2) * iB b +
          ENNReal.ofReal (16 * Ab b O ^ 4) * iB b := by
    intro b _ O
    rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (lower_ineq _)) le_rfl
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := (ENNReal.ofReal_ofNat 4).symm
  have h5 : (kO fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
        ENNReal.ofReal 4 * (ENNReal.ofReal (Ab b O ^ 2) * iB b)) =
      ENNReal.ofReal 4 * mainI (m + 1) := by
    rw [mainI_eq_kO]
    exact kO_mul ENNReal.ofReal_ne_top fun b O => ENNReal.ofReal (Ab b O ^ 2) * iB b
  have h6 : (kO fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
        ENNReal.ofReal (min (2 * Ab b O) 1 ^ 2) * iB b +
          ENNReal.ofReal (16 * Ab b O ^ 4) * iB b) =
      (kO fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
        ENNReal.ofReal (min (2 * Ab b O) 1 ^ 2) * iB b) +
      kO fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
        ENNReal.ofReal (16 * Ab b O ^ 4) * iB b :=
    kO_add (fun b O => ENNReal.ofReal (min (2 * Ab b O) 1 ^ 2) * iB b)
      (G := fun b O => ENNReal.ofReal (16 * Ab b O ^ 4) * iB b) hF4
  rw [h4, ← h5]
  exact (kO_mono h3).trans (h6.le.trans (add_le_add h2 (kO_four hm)))

/-! ### The error exponent on the good set -/

/-- `L ≤ 1 + 36 K + K / ε` where `1 - μ₂/μ₃ > ε`, `S ≤ K` and the norm is at most 36. -/
lemma gapL_le (hm : 1 ≤ m) {b : Fin (m + 1 + 1) → ℝ} (hb : b ∈ ordPos (m + 1 + 1))
    (hB : b ∈ BS (m + 1)) {ε K : ℝ} (hε : 0 < ε) (hs : b ∉ SG ε) (hK : sumR b ≤ K) :
    gapL (-1 / 2) b ≤ 1 + 36 * K + K / ε := by
  have h0 : 0 < b 0 := hb.2 0
  have h1 : b 0 < (1 - ε) * b (Fin.succ 0) := not_le.1 hs
  have h2 : 0 < b (Fin.succ 0) := hb.2 _
  have h3 : 0 ≤ 1 - ε := by
    by_contra h
    have h4 : (1 - ε) * b (Fin.succ 0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le h2.le
    linarith
  have h5 : ∀ j : Fin (m + 1), b 0 / (b j.succ - b 0) ≤ b 0 / b j.succ / ε := by
    intro j
    have c1 : b (Fin.succ 0) ≤ b j.succ :=
      hb.1.monotone (Fin.succ_le_succ_iff.2 (Fin.zero_le j))
    have c2 : 0 < b j.succ := hb.2 _
    have c3 : (1 - ε) * b (Fin.succ 0) ≤ (1 - ε) * b j.succ := mul_le_mul_of_nonneg_left c1 h3
    have c4 : (1 - ε) * b j.succ = b j.succ - b j.succ * ε := by ring
    have c5 : b j.succ * ε ≤ b j.succ - b 0 := by linarith
    rw [div_div]
    exact div_le_div_of_nonneg_left h0.le (mul_pos c2 hε) c5
  have h6 : ∑ j : Fin (m + 1), b 0 / (b j.succ - b 0) ≤ sumR b / ε := by
    unfold sumR
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => h5 j
  have h7 : sumR b / ε ≤ K / ε := div_le_div_of_nonneg_right hK hε.le
  have h8 := second_BS hm hb hB
  unfold gapL
  linarith

/-! ### The bad set -/

/-- Pairs `(b, O)` in `B` where the sharp law is not used. -/
def Zset (m : ℕ) (ε K a : ℝ) : Set ((Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1)) :=
  {q | q.1 ∈ BS (m + 1) ∧ (q.1 ∈ SG ε ∨ K ≤ sumR q.1 ∨ a < Xb q.1 q.2)}

/-- The rest of `B`. -/
def Gset (m : ℕ) (ε K a : ℝ) : Set ((Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1)) :=
  Prod.fst ⁻¹' BS (m + 1) \ Zset m ε K a

lemma measurableSet_Zset (m : ℕ) (ε K a : ℝ) : MeasurableSet (Zset m ε K a) := by
  have h1 : MeasurableSet {q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) |
      q.1 ∈ BS (m + 1)} := measurable_fst (measurableSet_BS (m + 1))
  have h2 : MeasurableSet {q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) |
      q.1 ∈ SG ε} := measurable_fst (measurableSet_SG ε)
  have hS : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) => sumR q.1 :=
    measurable_sumR.comp measurable_fst
  have h3 : MeasurableSet {q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) |
      K ≤ sumR q.1} := measurableSet_le measurable_const hS
  have h4 : MeasurableSet {q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) |
      a < Xb q.1 q.2} := measurableSet_lt measurable_const measurable_Xb
  exact h1.inter (h2.union (h3.union h4))

lemma measurableSet_Gset (m : ℕ) (ε K a : ℝ) : MeasurableSet (Gset m ε K a) :=
  (measurable_fst (measurableSet_BS (m + 1))).diff (measurableSet_Zset m ε K a)

lemma eigO_fst {d : ℕ} {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) :
    eigO d {p | p.1 ∈ S} = eigD d S := by
  have h1 : MeasurePreserving Prod.fst (eigO d) (eigD d) := measurePreserving_fst
  exact h1.measure_preimage hS.nullMeasurableSet

lemma prob_SG (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    eigO (m + 1 + 1 + 1) {p | tl p.1 ∈ SG ε} ≤ ENNReal.ofReal (16 * ε ^ 2) := by
  have hS : MeasurableSet {μ : Fin (m + 1 + 1 + 1) → ℝ | tl μ ∈ SG ε} :=
    measurable_tl (measurableSet_SG ε)
  have h1 : eigD (m + 1 + 1 + 1) {μ | tl μ ∈ SG ε} =
      (Measure.pi fun _ : Fin (m + 1 + 1 + 1) => gaussN (m + 1 + 1 + 1))
        (eigG (le_refl (m + 1 + 1 + 1)) ⁻¹' {μ | tl μ ∈ SG ε}) :=
    Measure.map_apply (measurable_eigG (le_refl (m + 1 + 1 + 1))) hS
  exact (eigO_fst hS).le.trans (h1.le.trans
    (prob_second_gap (le_refl (m + 1 + 1 + 1)) (by omega) hε))

/-- `E S ≤ 16`. -/
lemma sumR_mean (m : ℕ) :
    ∫⁻ μ, ENNReal.ofReal (sumR (tl μ)) ∂eigD (m + 1 + 1 + 1) ≤ ENNReal.ofReal 16 := by
  have hf : Measurable fun μ : Fin (m + 1 + 1 + 1) → ℝ => ENNReal.ofReal (sumR (tl μ)) :=
    (measurable_sumR.comp measurable_tl).ennreal_ofReal
  have h1 := law_pow_sumR (n := m + 1 + 1 + 1) (le_refl _) (by omega) 1
    (H := fun _ : Fin (m + 1) → ℝ => (1 : ℝ≥0∞)) measurable_const
  simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one, lintegral_const,
    measure_univ] at h1
  rw [lint_eigD hf]
  refine h1.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma prob_S (m : ℕ) {K : ℝ} (hK : 0 < K) :
    eigO (m + 1 + 1 + 1) {p | K ≤ sumR (tl p.1)} ≤ ENNReal.ofReal (16 / K) := by
  have hf : Measurable fun μ : Fin (m + 1 + 1 + 1) → ℝ => ENNReal.ofReal (sumR (tl μ)) :=
    (measurable_sumR.comp measurable_tl).ennreal_ofReal
  have hS : MeasurableSet {μ : Fin (m + 1 + 1 + 1) → ℝ | K ≤ sumR (tl μ)} :=
    measurableSet_le measurable_const (measurable_sumR.comp measurable_tl)
  have h1 := meas_ge_le_lintegral_div (μ := eigD (m + 1 + 1 + 1)) hf.aemeasurable
    (ε := ENNReal.ofReal K) (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top
  have h2 : eigD (m + 1 + 1 + 1) {μ | K ≤ sumR (tl μ)} ≤
      eigD (m + 1 + 1 + 1) {μ | ENNReal.ofReal K ≤ ENNReal.ofReal (sumR (tl μ))} :=
    measure_mono fun μ (hμ : K ≤ sumR (tl μ)) => ENNReal.ofReal_le_ofReal hμ
  rw [ENNReal.ofReal_div_of_pos hK]
  exact (eigO_fst hS).le.trans (h2.trans (h1.trans
    (ENNReal.div_le_div_right (sumR_mean m) _)))

lemma prob_Z (hm : 1 ≤ m) {ε K a : ℝ} (hε : 0 ≤ ε) (hK : 0 < K) (ha : 0 < a) :
    eigO (m + 1 + 1 + 1) {p | (tl p.1, p.2) ∈ Zset m ε K a} ≤
      ENNReal.ofReal (16 * ε ^ 2 +
        (16 / K + 10 ^ 16 / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2 / a ^ 4)) := by
  have h1 : {p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) |
        (tl p.1, p.2) ∈ Zset m ε K a} ⊆
      {p | tl p.1 ∈ SG ε} ∪ ({p | K ≤ sumR (tl p.1)} ∪
        {p | tl p.1 ∈ BS (m + 1) ∧ a < Xb (tl p.1) p.2}) := by
    rintro p ⟨hB, h | h | h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hB, h⟩)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (measure_mono h1).trans ((measure_union_le _ _).trans (add_le_add (prob_SG m hε) ?_))
  exact (measure_union_le _ _).trans (add_le_add (prob_S m hK) (prob_X_large hm ha))

/-! ### The two parts of `M` -/

/-- On the good set the sharp law applies, with a factor `e^τ`. -/
lemma good_part (hm : 1 ≤ m) {ε K a τ : ℝ} (hε : 0 < ε) (hK : 0 < K)
    (haτ : 2 * a * (1 + 36 * K + K / ε) ≤ τ) :
    ∫⁻ p, (gapP fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
        min (2 * Ab b O) (1 / 2)).indicator (fun p => iS (Gset m ε K a) (tl p.1) p.2) p
          ∂eigO (m + 1 + 1 + 1) ≤
      ENNReal.ofReal (Real.exp τ) * (ENNReal.ofReal 4 * mainI (m + 1)) := by
  have hX : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      min (2 * Ab q.1 q.2) (1 / 2) := (measurable_Ab.const_mul 2).min measurable_const
  have hΛ : 0 ≤ 1 + 36 * K + K / ε := by positivity
  have h1 := gap_upper (X := fun b O => min (2 * Ab b O) (1 / 2)) hX
    (fun b O => le_min (mul_nonneg (by norm_num) (Ab_nonneg b O)) (by norm_num))
    (fun b O => min_le_right _ _) (H := iS (Gset m ε K a))
    (measurable_iS (measurableSet_Gset m ε K a))
  have h2 : ∀ b ∈ ordPos (m + 1 + 1), ∀ O : OGrp (m + 1 + 1 + 1),
      ENNReal.ofReal (min (2 * Ab b O) (1 / 2) ^ 2) *
        (ENNReal.ofReal (Real.exp (min (2 * Ab b O) (1 / 2) * gapL (-1 / 2) b)) *
          iS (Gset m ε K a) b O) ≤
      ENNReal.ofReal (Real.exp τ) *
        (ENNReal.ofReal 4 * (ENNReal.ofReal (Ab b O ^ 2) * iB b)) := by
    intro b hb O
    by_cases hG : (b, O) ∈ Gset m ε K a
    · have hB : b ∈ BS (m + 1) := hG.1
      have hs : b ∉ SG ε := fun h => hG.2 ⟨hB, Or.inl h⟩
      have hS : sumR b ≤ K := (not_le.1 fun h => hG.2 ⟨hB, Or.inr (Or.inl h)⟩).le
      have hXa : Xb b O ≤ a := not_lt.1 fun h => hG.2 ⟨hB, Or.inr (Or.inr h)⟩
      have hA0 : 0 ≤ Ab b O := Ab_nonneg b O
      have hAX : Ab b O ≤ Xb b O := Ab_le_Xb hb O
      have hL := gapL_le hm hb hB hε hs hS
      rw [iS_one hG, iB_one hB, mul_one, mul_one]
      set x : ℝ := min (2 * Ab b O) (1 / 2) with hx
      have hx0 : 0 ≤ x := le_min (by linarith) (by norm_num)
      have hx1 : x ≤ 2 * Ab b O := min_le_left _ _
      have h3 : x * gapL (-1 / 2) b ≤ τ :=
        calc x * gapL (-1 / 2) b ≤ x * (1 + 36 * K + K / ε) := mul_le_mul_of_nonneg_left hL hx0
          _ ≤ 2 * a * (1 + 36 * K + K / ε) := mul_le_mul_of_nonneg_right (by linarith) hΛ
          _ ≤ τ := haτ
      have h4 : x ^ 2 ≤ 4 * Ab b O ^ 2 := by
        have h5 := pow_le_pow_left₀ hx0 hx1 2
        have h6 : (2 * Ab b O) ^ 2 = 4 * Ab b O ^ 2 := by ring
        linarith
      calc ENNReal.ofReal (x ^ 2) * ENNReal.ofReal (Real.exp (x * gapL (-1 / 2) b))
          ≤ ENNReal.ofReal (4 * Ab b O ^ 2) * ENNReal.ofReal (Real.exp τ) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal h4)
              (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h3))
        _ = ENNReal.ofReal (Real.exp τ) *
              (ENNReal.ofReal 4 * ENNReal.ofReal (Ab b O ^ 2)) := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
            exact mul_comm _ _
    · rw [iS_zero hG, mul_zero, mul_zero]
      exact zero_le
  have h3 : (kO fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
        ENNReal.ofReal (Real.exp τ) *
          (ENNReal.ofReal 4 * (ENNReal.ofReal (Ab b O ^ 2) * iB b))) =
      ENNReal.ofReal (Real.exp τ) *
        kO fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
          ENNReal.ofReal 4 * (ENNReal.ofReal (Ab b O ^ 2) * iB b) :=
    kO_mul ENNReal.ofReal_ne_top
      fun b O => ENNReal.ofReal 4 * (ENNReal.ofReal (Ab b O ^ 2) * iB b)
  have h4 : (kO fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
        ENNReal.ofReal 4 * (ENNReal.ofReal (Ab b O ^ 2) * iB b)) =
      ENNReal.ofReal 4 * mainI (m + 1) := by
    rw [mainI_eq_kO]
    exact kO_mul ENNReal.ofReal_ne_top fun b O => ENNReal.ofReal (Ab b O ^ 2) * iB b
  rw [h4] at h3
  exact h1.trans ((kO_mono h2).trans h3.le)

lemma am_ineq {s : ℝ} (hs : 0 < s) (x : ℝ) : 4 * x ^ 2 ≤ 4 * s * x ^ 4 + 1 / s := by
  refine le_of_mul_le_mul_right ?_ hs
  have h1 : (4 * s * x ^ 4 + 1 / s) * s = 4 * s ^ 2 * x ^ 4 + 1 := by
    rw [add_mul, one_div, inv_mul_cancel₀ hs.ne']
    ring
  have h2 : 0 ≤ (2 * s * x ^ 2 - 1) ^ 2 := sq_nonneg _
  have h3 : (2 * s * x ^ 2 - 1) ^ 2 = 4 * s ^ 2 * x ^ 4 + 1 - 4 * x ^ 2 * s := by ring
  rw [h1]
  linarith

/-- On the bad set the crude law `P(gap ≤ X | b) ≤ X²` is enough. -/
lemma bad_part (hm : 1 ≤ m) {ε K a s : ℝ} (hs : 0 < s) :
    ∫⁻ p, (gapP fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
        2 * Ab b O).indicator (fun p => iS (Zset m ε K a) (tl p.1) p.2) p
          ∂eigO (m + 1 + 1 + 1) ≤
      ENNReal.ofReal (4 * s) * ENNReal.ofReal (10 ^ 16 / ((m + 1 + 1 + 1 : ℕ) : ℝ) ^ 2) +
        ENNReal.ofReal (1 / s) *
          eigO (m + 1 + 1 + 1) {p | (tl p.1, p.2) ∈ Zset m ε K a} := by
  have hX : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      2 * Ab q.1 q.2 := measurable_Ab.const_mul 2
  have hZ : MeasurableSet {p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) |
      (tl p.1, p.2) ∈ Zset m ε K a} := measurable_pairTl (measurableSet_Zset m ε K a)
  have hiZ : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      iS (Zset m ε K a) (tl p.1) p.2 :=
    meas_tl (F := iS (Zset m ε K a)) (measurable_iS (measurableSet_Zset m ε K a))
  have hf : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4) :=
    measurable_wB.mul (measurable_Xp.pow_const 4).ennreal_ofReal
  have hg : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      ENNReal.ofReal (1 / s) * iS (Zset m ε K a) (tl p.1) p.2 := hiZ.const_mul _
  have h1 := gapP_le (X := fun b O => 2 * Ab b O) hX
    (fun b O => mul_nonneg (by norm_num) (Ab_nonneg b O)) (H := iS (Zset m ε K a))
    (measurable_iS (measurableSet_Zset m ε K a))
  have h2 : ∀ᵐ p ∂eigO (m + 1 + 1 + 1),
      ENNReal.ofReal ((2 * Ab (tl p.1) p.2) ^ 2) * iS (Zset m ε K a) (tl p.1) p.2 ≤
        ENNReal.ofReal (4 * s) * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4)) +
          ENNReal.ofReal (1 / s) * iS (Zset m ε K a) (tl p.1) p.2 := by
    filter_upwards [ae_ordPos_fst] with p hp
    by_cases hp' : (tl p.1, p.2) ∈ Zset m ε K a
    · have hB : tl p.1 ∈ BS (m + 1) := hp'.1
      rw [iS_one hp', wB_one hB, one_mul, mul_one, mul_one,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * s),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := pow_le_pow_left₀ (Ab_nonneg (tl p.1) p.2) (Ab_le_Xb (tl_ordPos hp) p.2) 2
      have h4 := am_ineq hs (Xb (tl p.1) p.2)
      have h5 : (2 * Ab (tl p.1) p.2) ^ 2 = 4 * Ab (tl p.1) p.2 ^ 2 := by ring
      linarith
    · rw [iS_zero hp', mul_zero]
      exact zero_le
  have h3 : ∫⁻ p, (ENNReal.ofReal (4 * s) * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4)) +
        ENNReal.ofReal (1 / s) * iS (Zset m ε K a) (tl p.1) p.2) ∂eigO (m + 1 + 1 + 1) =
      ∫⁻ p, ENNReal.ofReal (4 * s) * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4))
          ∂eigO (m + 1 + 1 + 1) +
        ∫⁻ p, ENNReal.ofReal (1 / s) * iS (Zset m ε K a) (tl p.1) p.2
          ∂eigO (m + 1 + 1 + 1) :=
    lintegral_add_right (fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      ENNReal.ofReal (4 * s) * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4))) hg
  have h4 : ∫⁻ p, ENNReal.ofReal (4 * s) * (wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4))
        ∂eigO (m + 1 + 1 + 1) =
      ENNReal.ofReal (4 * s) * ∫⁻ p, wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 4)
        ∂eigO (m + 1 + 1 + 1) := lintegral_const_mul _ hf
  have h5 : ∫⁻ p, ENNReal.ofReal (1 / s) * iS (Zset m ε K a) (tl p.1) p.2
        ∂eigO (m + 1 + 1 + 1) =
      ENNReal.ofReal (1 / s) * ∫⁻ p, iS (Zset m ε K a) (tl p.1) p.2
        ∂eigO (m + 1 + 1 + 1) := lintegral_const_mul _ hiZ
  have h6 : ∫⁻ p, iS (Zset m ε K a) (tl p.1) p.2 ∂eigO (m + 1 + 1 + 1) =
      eigO (m + 1 + 1 + 1) {p | (tl p.1, p.2) ∈ Zset m ε K a} := by
    refine Eq.trans (lintegral_congr fun p => ?_) (lintegral_indicator_one hZ)
    by_cases hp' : (tl p.1, p.2) ∈ Zset m ε K a
    · have hp2 : p ∈ {p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) |
          (tl p.1, p.2) ∈ Zset m ε K a} := hp'
      exact (iS_one hp').trans (Set.indicator_of_mem hp2
        (1 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞)).symm
    · have hp2 : p ∉ {p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) |
          (tl p.1, p.2) ∈ Zset m ε K a} := hp'
      exact (iS_zero hp').trans (Set.indicator_of_notMem hp2
        (1 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞)).symm
  refine h1.trans ((lintegral_mono_ae h2).trans (h3.le.trans ?_))
  rw [h4, h5, h6]
  exact add_le_add (mul_le_mul' le_rfl (X_moment_four hm)) le_rfl

/-- `M` is covered by the two parts. Here `a ≤ 1/4` makes the clipping harmless. -/
lemma M_cover {ε K a : ℝ} (ha : a ≤ 1 / 4) :
    eigO (m + 1 + 1 + 1) (Mset (m + 1)) ≤
      ∫⁻ p, (gapP fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
        min (2 * Ab b O) (1 / 2)).indicator (fun p => iS (Gset m ε K a) (tl p.1) p.2) p
          ∂eigO (m + 1 + 1 + 1) +
      ∫⁻ p, (gapP fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
        2 * Ab b O).indicator (fun p => iS (Zset m ε K a) (tl p.1) p.2) p
          ∂eigO (m + 1 + 1 + 1) := by
  have hX : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      2 * Ab q.1 q.2 := measurable_Ab.const_mul 2
  have hiZ : Measurable fun p : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      iS (Zset m ε K a) (tl p.1) p.2 :=
    meas_tl (F := iS (Zset m ε K a)) (measurable_iS (measurableSet_Zset m ε K a))
  have h2m : Measurable ((gapP fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
      2 * Ab b O).indicator fun p => iS (Zset m ε K a) (tl p.1) p.2) :=
    hiZ.indicator (measurableSet_gapP (X := fun b O => 2 * Ab b O) hX)
  have h1 : ∀ᵐ p ∂eigO (m + 1 + 1 + 1),
      (Mset (m + 1)).indicator
        (1 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞) p ≤
      (gapP fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
        min (2 * Ab b O) (1 / 2)).indicator (fun p => iS (Gset m ε K a) (tl p.1) p.2) p +
      (gapP fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
        2 * Ab b O).indicator (fun p => iS (Zset m ε K a) (tl p.1) p.2) p := by
    filter_upwards [ae_ordPos_fst] with p hp
    by_cases hM : p ∈ Mset (m + 1)
    · have hB : tl p.1 ∈ BS (m + 1) := hM.1
      have hg : p ∈ gapP fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
          2 * Ab b O := hM.2
      have e1 : (Mset (m + 1)).indicator
          (1 : (Fin (m + 1 + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) → ℝ≥0∞) p = 1 :=
        Set.indicator_of_mem hM _
      rw [e1]
      by_cases hZ : (tl p.1, p.2) ∈ Zset m ε K a
      · rw [Set.indicator_of_mem hg, iS_one hZ]
        exact le_add_of_nonneg_left zero_le
      · have hG : (tl p.1, p.2) ∈ Gset m ε K a := ⟨hB, hZ⟩
        have hXa : Xb (tl p.1) p.2 ≤ a := not_lt.1 fun h => hZ ⟨hB, Or.inr (Or.inr h)⟩
        have hAX : Ab (tl p.1) p.2 ≤ Xb (tl p.1) p.2 := Ab_le_Xb (tl_ordPos hp) p.2
        have hmin : min (2 * Ab (tl p.1) p.2) (1 / 2) = 2 * Ab (tl p.1) p.2 :=
          min_eq_left (by linarith)
        have hg' : p ∈ gapP fun (b : Fin (m + 1 + 1) → ℝ) (O : OGrp (m + 1 + 1 + 1)) =>
            min (2 * Ab b O) (1 / 2) := by
          change (1 - min (2 * Ab (tl p.1) p.2) (1 / 2)) * tl p.1 0 ≤ p.1 0
          rw [hmin]
          exact hg
        rw [Set.indicator_of_mem hg', iS_one hG]
        exact le_add_of_nonneg_right zero_le
    · rw [Set.indicator_of_notMem hM]
      exact zero_le
  rw [← lintegral_indicator_one (measurableSet_Mset (m + 1)), ← lintegral_add_right _ h2m]
  exact lintegral_mono_ae h1

/-! ### The upper bound -/

/-- `4 E[κ Ã² ; B] ≤ 4 · 10⁸ / d`. -/
lemma mainI_le (hm : 1 ≤ m) :
    mainI (m + 1) ≤ ENNReal.ofReal (10 ^ 8 / ((m + 1 + 1 + 1 : ℕ) : ℝ)) := by
  have hF : Measurable fun q : (Fin (m + 1 + 1) → ℝ) × OGrp (m + 1 + 1 + 1) =>
      ENNReal.ofReal (Ab q.1 q.2 ^ 2) * iB q.1 :=
    (measurable_Ab.pow_const 2).ennreal_ofReal.mul measurable_iBq
  have h1 : ∀ᵐ p ∂eigO (m + 1 + 1 + 1), ENNReal.ofReal (Ab (tl p.1) p.2 ^ 2) * iB (tl p.1) ≤
      wB p * ENNReal.ofReal (Xb (tl p.1) p.2 ^ 2) := by
    filter_upwards [ae_ordPos_fst] with p hp
    by_cases hB : tl p.1 ∈ BS (m + 1)
    · rw [iB_one hB, wB_one hB, mul_one, one_mul]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (Ab_nonneg _ _) (Ab_le_Xb (tl_ordPos hp) p.2) 2)
    · rw [iB_zero hB, mul_zero]
      exact zero_le
  rw [mainI_eq_kO]
  exact (kO_le (F := fun b O => ENNReal.ofReal (Ab b O ^ 2) * iB b) hF).trans
    ((lintegral_mono_ae h1).trans (X_moment_two hm))

/-- The bound with all parameters free. -/
lemma M_param (hm : 1 ≤ m) {ε K a τ θ ζ : ℝ} (hε : 0 < ε) (hK : 0 < K) (ha4 : a ≤ 1 / 4)
    (haτ : 2 * a * (1 + 36 * K + K / ε) ≤ τ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hθ : 0 < θ)
    (hζ : 0 ≤ ζ) (hZ : eigO (m + 1 + 1 + 1) {p | (tl p.1, p.2) ∈ Zset m ε K a} ≤
      ENNReal.ofReal ζ) :
    eigO (m + 1 + 1 + 1) (Mset (m + 1)) ≤ 4 * mainI (m + 1) +
      ENNReal.ofReal ((8 * 10 ^ 8 * τ + (4 * 10 ^ 16 * θ + ζ / θ)) /
        ((m + 1 + 1 + 1 : ℕ) : ℝ)) := by
  have hD0 : 0 < ((m + 1 + 1 + 1 : ℕ) : ℝ) := dpos (m + 1)
  have h1 := good_part hm hε hK haτ
  have h2 := bad_part (ε := ε) (K := K) (a := a) hm
    (s := θ * ((m + 1 + 1 + 1 : ℕ) : ℝ)) (mul_pos hθ hD0)
  have h3 := M_cover (m := m) (ε := ε) (K := K) ha4
  have hI := mainI_le hm
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := (ENNReal.ofReal_ofNat 4).symm
  set D : ℝ := ((m + 1 + 1 + 1 : ℕ) : ℝ) with hD
  -- the factor `e^τ`
  have h5 : Real.exp τ ≤ 1 + 2 * τ := by
    have h6 := Real.abs_exp_sub_one_le (x := τ) (by rw [abs_of_nonneg hτ0]; exact hτ1)
    rw [abs_of_nonneg hτ0] at h6
    have h7 := (abs_le.1 h6).2
    linarith
  have h6 : ENNReal.ofReal (Real.exp τ) * (ENNReal.ofReal 4 * mainI (m + 1)) ≤
      ENNReal.ofReal 4 * mainI (m + 1) + ENNReal.ofReal (8 * 10 ^ 8 * τ / D) := by
    have h7 : ENNReal.ofReal (Real.exp τ) ≤ 1 + ENNReal.ofReal (2 * τ) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      exact ENNReal.ofReal_le_ofReal h5
    have h8 : ENNReal.ofReal (2 * τ) * (ENNReal.ofReal 4 * ENNReal.ofReal (10 ^ 8 / D)) =
        ENNReal.ofReal (8 * 10 ^ 8 * τ / D) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * τ)]
      refine congrArg ENNReal.ofReal ?_
      ring
    calc ENNReal.ofReal (Real.exp τ) * (ENNReal.ofReal 4 * mainI (m + 1))
        ≤ (1 + ENNReal.ofReal (2 * τ)) * (ENNReal.ofReal 4 * mainI (m + 1)) :=
          mul_le_mul' h7 le_rfl
      _ = ENNReal.ofReal 4 * mainI (m + 1) +
            ENNReal.ofReal (2 * τ) * (ENNReal.ofReal 4 * mainI (m + 1)) := by
          rw [add_mul, one_mul]
      _ ≤ ENNReal.ofReal 4 * mainI (m + 1) +
            ENNReal.ofReal (2 * τ) * (ENNReal.ofReal 4 * ENNReal.ofReal (10 ^ 8 / D)) :=
          add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hI))
      _ = ENNReal.ofReal 4 * mainI (m + 1) + ENNReal.ofReal (8 * 10 ^ 8 * τ / D) := by rw [h8]
  -- the bad part
  have hs : 0 < θ * D := mul_pos hθ hD0
  have h7 : ENNReal.ofReal (4 * (θ * D)) * ENNReal.ofReal (10 ^ 16 / D ^ 2) +
      ENNReal.ofReal (1 / (θ * D)) *
        eigO (m + 1 + 1 + 1) {p | (tl p.1, p.2) ∈ Zset m ε K a} ≤
      ENNReal.ofReal ((4 * 10 ^ 16 * θ + ζ / θ) / D) := by
    refine (add_le_add le_rfl (mul_le_mul' le_rfl hZ)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * (θ * D)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (θ * D)),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine congrArg ENNReal.ofReal ?_
    have e1 : 4 * (θ * D) * (10 ^ 16 / D ^ 2) = 4 * 10 ^ 16 * θ / D := by
      rw [← mul_div_assoc, div_eq_div_iff (pow_pos hD0 2).ne' hD0.ne']
      ring
    have e2 : 1 / (θ * D) * ζ = ζ / θ / D := by
      rw [div_mul_eq_mul_div, one_mul, div_div]
    rw [e1, e2, add_div]
  rw [h4]
  refine h3.trans ((add_le_add (h1.trans h6) (h2.trans h7)).trans (le_of_eq ?_))
  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]

/-- `P(M) ≤ 4 E[κ Ã² ; B] + o(1/d)`. -/
theorem M_upper {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ m : ℕ in Filter.atTop,
    eigO (m + 1 + 1 + 1) (Mset (m + 1)) ≤
      4 * mainI (m + 1) + ENNReal.ofReal (δ / ((m + 1 + 1 + 1 : ℕ) : ℝ)) := by
  -- the parameters, from `δ` alone
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = δ / (16 * 10 ^ 16) := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = θ * (δ / 4) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min 1 (δ / (32 * 10 ^ 8)) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Real.sqrt (ζ / 48) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 48 / ζ := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 1 + 36 * K + K / ε := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min (1 / 4) (τ / (2 * Λ)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hζ0 : 0 < ζ := by rw [hζ]; positivity
  have hτ0 : 0 < τ := by rw [hτ]; exact lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := by rw [hτ]; exact min_le_left _ _
  have hτ2 : τ ≤ δ / (32 * 10 ^ 8) := by rw [hτ]; exact min_le_right _ _
  have hε0 : 0 < ε := by rw [hε]; exact Real.sqrt_pos.2 (by positivity)
  have hε2 : ε ^ 2 = ζ / 48 := by rw [hε]; exact Real.sq_sqrt (by positivity)
  have hK0 : 0 < K := by rw [hK]; positivity
  have hK2 : 16 / K = ζ / 3 := by
    rw [hK, div_div_eq_mul_div]
    ring
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  have ha0 : 0 < a := by rw [ha]; exact lt_min (by norm_num) (by positivity)
  have ha4 : a ≤ 1 / 4 := by rw [ha]; exact min_le_left _ _
  have haτ : 2 * a * (1 + 36 * K + K / ε) ≤ τ := by
    have h1 : a ≤ τ / (2 * Λ) := by rw [ha]; exact min_le_right _ _
    have h2 : a * (2 * Λ) ≤ τ := (le_div_iff₀ (by positivity)).1 h1
    rw [← hΛ]
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (10 ^ 16 / (ζ / 3 * a ^ 4))
  filter_upwards [Filter.eventually_ge_atTop (max 1 N)] with m hmN
  have hm : 1 ≤ m := (le_max_left 1 N).trans hmN
  have hNm : N ≤ m := (le_max_right 1 N).trans hmN
  have hD0 : 0 < ((m + 1 + 1 + 1 : ℕ) : ℝ) := dpos (m + 1)
  have hD1 : (1 : ℝ) ≤ ((m + 1 + 1 + 1 : ℕ) : ℝ) := by
    have h : 1 ≤ m + 1 + 1 + 1 := by omega
    exact_mod_cast h
  have hDN : (N : ℝ) ≤ ((m + 1 + 1 + 1 : ℕ) : ℝ) := by
    have h : N ≤ m + 1 + 1 + 1 := by omega
    exact_mod_cast h
  have hZ := prob_Z hm hε0.le hK0 ha0
  have hP := M_param (ζ := ζ) hm hε0 hK0 ha4 haτ hτ0.le hτ1 hθ0 hζ0.le
  set D : ℝ := ((m + 1 + 1 + 1 : ℕ) : ℝ) with hD
  have h3 : 10 ^ 16 / D ^ 2 / a ^ 4 ≤ ζ / 3 := by
    have hq : 0 < ζ / 3 * a ^ 4 := by positivity
    have c1 : 10 ^ 16 ≤ (N : ℝ) * (ζ / 3 * a ^ 4) := (div_le_iff₀ hq).1 hN
    have c2 : (N : ℝ) ≤ D ^ 2 := by
      nlinarith [mul_nonneg hD0.le (sub_nonneg.2 hD1)]
    have c3 : (N : ℝ) * (ζ / 3 * a ^ 4) ≤ D ^ 2 * (ζ / 3 * a ^ 4) :=
      mul_le_mul_of_nonneg_right c2 hq.le
    have c4 : D ^ 2 * (ζ / 3 * a ^ 4) = ζ / 3 * (D ^ 2 * a ^ 4) := by ring
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith
  have h4 : 16 * ε ^ 2 + (16 / K + 10 ^ 16 / D ^ 2 / a ^ 4) ≤ ζ := by
    rw [hε2, hK2]
    linarith
  refine (hP (hZ.trans (ENNReal.ofReal_le_ofReal h4))).trans (add_le_add le_rfl ?_)
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hD0.le)
  have h5 : ζ / θ = δ / 4 := by
    rw [hζ]
    exact mul_div_cancel_left₀ _ hθ0.ne'
  have h6 : 4 * 10 ^ 16 * θ = δ / 4 := by
    rw [hθ]
    ring
  rw [h5, h6]
  linarith

end B301Sharp

#check @B301Sharp.M_lower
#check @B301Sharp.M_upper
#print axioms B301Sharp.M_lower
#print axioms B301Sharp.M_upper
