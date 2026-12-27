/- PORT to Lean 4.34.1 of `B301Sharp/Gap2.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Bridge B2 (paper Lemma 3 (b)): the second and third eigenvalues are rarely close.
`P(1 - μ₂/μ₃ ≤ ε | μ₃, μ₄, …) ≤ 16 ε²` for every `ε ≥ 0`; the paper has `320 ε²` for `ε ≤ 1/4`.
Proof: substitute `μ₂ = c - 2ε (c - r)` with `c = μ₃`, `r ∈ (c/2, c)`, and `μ₁ = (μ₂ / r) z`. -/
import B301Sharp.Gap

open MeasureTheory Set Matrix
open scoped ENNReal BigOperators

namespace B301Sharp

variable {k m : ℕ}

/-- Stretching the interval `(0, r)` to `(0, y)` with `r ≤ y ≤ 2 r`. -/
lemma tri_scale {r y : ℝ} (hr : 0 < r) (hry : r ≤ y) (hy2 : y ≤ 2 * r) {g : ℝ → ℝ≥0∞}
    (hg : ∀ x z, 0 < x → x ≤ z → z ≤ y → g z ≤ g x) :
    ∫⁻ t in Ioo 0 y, ENNReal.ofReal (y - t) * g t ≤
      ENNReal.ofReal 4 * ∫⁻ t in Ioo 0 r, ENNReal.ofReal (r - t) * g t := by
  have hy0 : 0 < y := hr.trans_le hry
  have hq : 0 < y / r := div_pos hy0 hr
  have hq1 : 1 ≤ y / r := (one_le_div hr).2 hry
  have hq2 : y / r ≤ 2 := (div_le_iff₀ hr).2 hy2
  have hqr : y / r * r = y := div_mul_cancel₀ y hr.ne'
  have h1 := lint_aff (A := 0) (u := 0) (v := r) hq (fun t : ℝ => ENNReal.ofReal (y - t) * g t)
  have e1 : 0 + y / r * 0 = 0 := by ring
  have e2 : 0 + y / r * r = y := by rw [zero_add, hqr]
  rw [e1, e2] at h1
  refine h1.le.trans ?_
  have h2 : ∫⁻ z in Ioo 0 r, ENNReal.ofReal (y - (0 + y / r * z)) * g (0 + y / r * z) ≤
      ENNReal.ofReal (y / r) * ∫⁻ t in Ioo 0 r, ENNReal.ofReal (r - t) * g t := by
    rw [← lintegral_const_mul' (ENNReal.ofReal (y / r))
      (fun t : ℝ => ENNReal.ofReal (r - t) * g t) ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun z hz => ?_
    have e3 : y - (0 + y / r * z) = y / r * (r - z) := by
      rw [mul_sub, hqr, zero_add]
    have h3 : z ≤ 0 + y / r * z := by
      rw [zero_add]
      exact le_mul_of_one_le_left hz.1.le hq1
    have h4 : 0 + y / r * z ≤ y := by
      rw [zero_add]
      exact (mul_le_mul_of_nonneg_left hz.2.le hq.le).trans hqr.le
    rw [e3, ENNReal.ofReal_mul hq.le, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hg _ _ hz.1 h3 h4))
  have h5 : ENNReal.ofReal (y / r) * ENNReal.ofReal (y / r) ≤ ENNReal.ofReal 4 := by
    rw [← ENNReal.ofReal_mul hq.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc y / r * (y / r) ≤ 2 * 2 := mul_le_mul hq2 hq2 hq.le (by norm_num)
      _ = 4 := by norm_num
  have h6 : ENNReal.ofReal (y / r) *
      ∫⁻ z in Ioo 0 r, ENNReal.ofReal (y - (0 + y / r * z)) * g (0 + y / r * z) ≤
      ENNReal.ofReal (y / r) * (ENNReal.ofReal (y / r) *
        ∫⁻ t in Ioo 0 r, ENNReal.ofReal (r - t) * g t) := mul_le_mul' le_rfl h2
  refine h6.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul' h5 le_rfl

/-- The event `y ≥ (1 - ε) c` for a density `(c - y) Φ y` whose factor `Φ` grows by at most `4`
on the upper half of `(0, c)`. -/
lemma slice_top {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) {Φ : ℝ → ℝ≥0∞}
    (hΦ : ∀ r y, c / 2 < r → r ≤ y → y < c → Φ y ≤ ENNReal.ofReal 4 * Φ r) :
    ∫⁻ t in Ioo 0 c ∩ {t : ℝ | (1 - ε) * c ≤ t}, ENNReal.ofReal (c - t) * Φ t ≤
      ENNReal.ofReal (16 * ε ^ 2) * ∫⁻ t in Ioo 0 c, ENNReal.ofReal (c - t) * Φ t := by
  rcases hε.eq_or_lt with h | hpos
  · have h2 : Ioo 0 c ∩ {t : ℝ | (1 - ε) * c ≤ t} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun t ht => ?_
      have h3 : t < c := ht.1.2
      have h4 : (1 - ε) * c ≤ t := ht.2
      rw [← h] at h4
      linarith
    rw [h2, Measure.restrict_empty, lintegral_zero_measure]
    simp
  rcases lt_or_ge (1 / 2) ε with hbig | hsmall
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (16 * ε ^ 2) := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith
    refine (lintegral_mono_set Set.inter_subset_left).trans ?_
    exact (one_mul _).symm.le.trans (mul_le_mul' h1 le_rfl)
  · have hδ : 0 < 2 * ε := by linarith
    have hs0 : 0 ≤ c - ε * c := by
      have h1 : 0 ≤ (1 - ε) * c := mul_nonneg (by linarith) hc.le
      linarith [sub_mul 1 ε c, one_mul c]
    have hs : (1 - ε) * c = c - ε * c := by ring
    have h2 : Ioo (c - ε * c) c ⊆ Ioo 0 c ∩ {t : ℝ | (1 - ε) * c ≤ t} := by
      rintro t ⟨h3, h4⟩
      refine ⟨⟨by linarith, h4⟩, ?_⟩
      change (1 - ε) * c ≤ t
      linarith
    have h3 : Ioo 0 c ∩ {t : ℝ | (1 - ε) * c ≤ t} ⊆ Icc (c - ε * c) c := by
      rintro t ⟨⟨_, h4⟩, h5⟩
      have h6 : (1 - ε) * c ≤ t := h5
      exact ⟨by linarith, h4.le⟩
    have h4 := lint_aff (A := c - 2 * ε * c) (u := c / 2) (v := c) hδ
      (fun t : ℝ => ENNReal.ofReal (c - t) * Φ t)
    have e1 : c - 2 * ε * c + 2 * ε * (c / 2) = c - ε * c := by ring
    have e2 : c - 2 * ε * c + 2 * ε * c = c := by ring
    rw [e1, e2] at h4
    refine (lint_sandwich h2 h3 _).le.trans (h4.le.trans ?_)
    have h5 : ∫⁻ r in Ioo (c / 2) c, ENNReal.ofReal (c - (c - 2 * ε * c + 2 * ε * r)) *
        Φ (c - 2 * ε * c + 2 * ε * r) ≤
        (ENNReal.ofReal (2 * ε) * ENNReal.ofReal 4) *
          ∫⁻ r in Ioo (c / 2) c, ENNReal.ofReal (c - r) * Φ r := by
      rw [← lintegral_const_mul' (ENNReal.ofReal (2 * ε) * ENNReal.ofReal 4)
        (fun r : ℝ => ENNReal.ofReal (c - r) * Φ r)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
      have hr0 : 0 < c - r := by linarith [hr.2]
      have e3 : c - (c - 2 * ε * c + 2 * ε * r) = 2 * ε * (c - r) := by ring
      have h6 : r ≤ c - 2 * ε * c + 2 * ε * r := by
        have h7 : 0 ≤ (1 - 2 * ε) * (c - r) := mul_nonneg (by linarith) hr0.le
        have h8 : (1 - 2 * ε) * (c - r) = c - 2 * ε * c + 2 * ε * r - r := by ring
        linarith
      have h7 : c - 2 * ε * c + 2 * ε * r < c := by
        have h8 : 0 < 2 * ε * (c - r) := mul_pos hδ hr0
        linarith
      rw [e3, ENNReal.ofReal_mul hδ.le]
      calc ENNReal.ofReal (2 * ε) * ENNReal.ofReal (c - r) * Φ (c - 2 * ε * c + 2 * ε * r) ≤
          ENNReal.ofReal (2 * ε) * ENNReal.ofReal (c - r) * (ENNReal.ofReal 4 * Φ r) :=
            mul_le_mul' le_rfl (hΦ r _ hr.1 h6 h7)
        _ = ENNReal.ofReal (2 * ε) * ENNReal.ofReal 4 * (ENNReal.ofReal (c - r) * Φ r) := by ring
    have h9 : ENNReal.ofReal (2 * ε) * (ENNReal.ofReal (2 * ε) * ENNReal.ofReal 4) =
        ENNReal.ofReal (16 * ε ^ 2) := by
      rw [← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_mul hδ.le]
      refine congrArg ENNReal.ofReal ?_
      ring
    have h10 : ∫⁻ r in Ioo (c / 2) c, ENNReal.ofReal (c - r) * Φ r ≤
        ∫⁻ t in Ioo 0 c, ENNReal.ofReal (c - t) * Φ t :=
      lintegral_mono_set (Ioo_subset_Ioo_left (by linarith))
    have h11 := mul_le_mul' (le_refl (ENNReal.ofReal (2 * ε))) (h5.trans (mul_le_mul' le_rfl h10))
    refine h11.trans (le_of_eq ?_)
    rw [← h9]
    simp only [mul_assoc]

/-- The smallest eigenvalue integrated out: the weight left on the others is `wishJ * wishW`. -/
noncomputable def wishJ (p : ℝ) (b : Fin (m + 1) → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo 0 (b 0), ENNReal.ofReal (b 0 - t) * ENNReal.ofReal (wishG p b t)

lemma measurable_wishJ (p : ℝ) :
    Measurable (wishJ p : (Fin (m + 1) → ℝ) → ℝ≥0∞) := by
  let S : Set ((Fin (m + 1) → ℝ) × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1 0}
  let f : (Fin (m + 1) → ℝ) × ℝ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (q.1 0 - q.2) * ENNReal.ofReal (wishG p q.1 q.2)
  have h0 : Measurable fun q : (Fin (m + 1) → ℝ) × ℝ => q.1 0 :=
    measurable_hd.comp measurable_fst
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd h0)
  have hG : Measurable fun q : (Fin (m + 1) → ℝ) × ℝ => wishG p q.1 q.2 := by
    unfold wishG
    fun_prop
  have hf : Measurable f := (h0.sub measurable_snd).ennreal_ofReal.mul hG.ennreal_ofReal
  have h1 : Measurable fun b : Fin (m + 1) → ℝ => ∫⁻ t : ℝ, S.indicator f (b, t) :=
    (hf.indicator hS).lintegral_prod_right'
  have h2 : (wishJ p : (Fin (m + 1) → ℝ) → ℝ≥0∞) =
      fun b => ∫⁻ t : ℝ, S.indicator f (b, t) := by
    funext b
    unfold wishJ
    rw [← lintegral_indicator measurableSet_Ioo
      (fun t : ℝ => ENNReal.ofReal (b 0 - t) * ENNReal.ofReal (wishG p b t))]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo 0 (b 0)
    · have ht' : (b, t) ∈ S := ⟨ht.1, ht.2⟩
      rw [Set.indicator_of_mem ht
        (fun t : ℝ => ENNReal.ofReal (b 0 - t) * ENNReal.ofReal (wishG p b t)),
        Set.indicator_of_mem ht' f]
    · have ht' : (b, t) ∉ S := fun h => ht ⟨h.1, h.2⟩
      rw [Set.indicator_of_notMem ht
        (fun t : ℝ => ENNReal.ofReal (b 0 - t) * ENNReal.ofReal (wishG p b t)),
        Set.indicator_of_notMem ht' f]
  rw [h2]
  exact h1

/-- The marginal weight of all eigenvalues but the smallest. -/
theorem marginal_eq (p : ℝ) {H : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ a in ordPos (m + 1 + 1), ENNReal.ofReal (wishW p a) * H (tl a) =
      ∫⁻ b in ordPos (m + 1), ENNReal.ofReal (wishW p b) * (wishJ p b * H b) := by
  refine (total_eq p hH).trans (lintegral_congr fun b => ?_)
  have hG : Measurable fun t : ℝ => wishG p b t := by
    unfold wishG
    fun_prop
  have hm : Measurable fun t : ℝ =>
      ENNReal.ofReal (b 0 - t) * ENNReal.ofReal (wishG p b t) :=
    (measurable_const.sub measurable_id).ennreal_ofReal.mul hG.ennreal_ofReal
  have h1 : ∫⁻ t in Ioo 0 (b 0), ENNReal.ofReal (b 0 - t) * ENNReal.ofReal (wishG p b t) *
      (ENNReal.ofReal (wishW p b) * H b) =
      (∫⁻ t in Ioo 0 (b 0), ENNReal.ofReal (b 0 - t) * ENNReal.ofReal (wishG p b t)) *
        (ENNReal.ofReal (wishW p b) * H b) :=
    lintegral_mul_const (ENNReal.ofReal (wishW p b) * H b) hm
  simp only [← mul_assoc] at h1 ⊢
  rw [h1]
  unfold wishJ
  ring

lemma wishJ_cons {p : ℝ} (hp : p ≤ 0) {c : Fin (m + 1) → ℝ} (hc : c ∈ ordPos (m + 1)) {r y : ℝ}
    (hr : 0 < r) (hry : r ≤ y) (hy2 : y ≤ 2 * r) (hyc : y < c 0) :
    wishJ p (Fin.cons y c : Fin (m + 1 + 1) → ℝ) ≤
      ENNReal.ofReal 4 * wishJ p (Fin.cons r c : Fin (m + 1 + 1) → ℝ) := by
  have hb : (Fin.cons y c : Fin (m + 1 + 1) → ℝ) ∈ ordPos (m + 1 + 1) :=
    cons_mem_ordPos.2 ⟨hc, hr.trans_le hry, hyc⟩
  have h1 : ∀ t : ℝ, wishG p (Fin.cons r c : Fin (m + 1 + 1) → ℝ) t =
      wishG p (Fin.cons y c : Fin (m + 1 + 1) → ℝ) t := by
    intro t
    unfold wishG
    simp only [Fin.cons_succ]
  have hz' : ∀ z : ℝ, z ≤ y → z ≤ (Fin.cons y c : Fin (m + 1 + 1) → ℝ) 0 := by
    intro z hz
    rw [Fin.cons_zero]
    exact hz
  have h2 := tri_scale hr hry hy2
    (g := fun t : ℝ => ENNReal.ofReal (wishG p (Fin.cons y c : Fin (m + 1 + 1) → ℝ) t))
    (fun x z hx hxz hz => ENNReal.ofReal_le_ofReal
      (wishG_anti hp hb hx hxz (hz' z hz)))
  unfold wishJ
  simp only [Fin.cons_zero, h1]
  exact h2

/-- **Bridge B2 (paper Lemma 3(b)).** Given `μ₃, μ₄, …`, the event `μ₂ ≥ (1 - ε) μ₃` has
probability at most `16 ε²`. The event is written as an indicator in `tl a = (μ₂, μ₃, …)`. -/
theorem second_gap_le {p : ℝ} (hp : p ≤ 0) {ε : ℝ} (hε : 0 ≤ ε)
    {H : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ a in ordPos (m + 1 + 1 + 1), ENNReal.ofReal (wishW p a) *
        (gapSet fun _ : Fin (m + 1) → ℝ => ε).indicator (fun b => H (tl b)) (tl a) ≤
      ENNReal.ofReal (16 * ε ^ 2) *
        ∫⁻ a in ordPos (m + 1 + 1 + 1), ENNReal.ofReal (wishW p a) * H (tl (tl a)) := by
  let R : Set (Fin (m + 1 + 1) → ℝ) := gapSet fun _ : Fin (m + 1) → ℝ => ε
  let K : (Fin (m + 1 + 1) → ℝ) → ℝ≥0∞ := fun b => wishJ p b * H (tl b)
  have hR : MeasurableSet R := measurableSet_gapSet measurable_const
  have hHt : Measurable fun b : Fin (m + 1 + 1) → ℝ => H (tl b) := hH.comp measurable_tl
  have hK : Measurable K := (measurable_wishJ p).mul hHt
  have h1 : ∫⁻ a in ordPos (m + 1 + 1 + 1), ENNReal.ofReal (wishW p a) *
      R.indicator (fun b => H (tl b)) (tl a) =
      ∫⁻ b in ordPos (m + 1 + 1) ∩ R, ENNReal.ofReal (wishW p b) * K b := by
    refine (marginal_eq p (hHt.indicator hR)).trans ?_
    have h2 : ∀ b : Fin (m + 1 + 1) → ℝ, ENNReal.ofReal (wishW p b) *
        (wishJ p b * R.indicator (fun b => H (tl b)) b) =
        R.indicator (fun b => ENNReal.ofReal (wishW p b) * K b) b := by
      intro b
      by_cases hb : b ∈ R
      · rw [Set.indicator_of_mem hb (fun b => H (tl b)),
          Set.indicator_of_mem hb (fun b => ENNReal.ofReal (wishW p b) * K b)]
      · rw [Set.indicator_of_notMem hb (fun b => H (tl b)),
          Set.indicator_of_notMem hb (fun b => ENNReal.ofReal (wishW p b) * K b),
          mul_zero, mul_zero]
    refine (lintegral_congr h2).trans ?_
    rw [setLIntegral_indicator hR (fun b => ENNReal.ofReal (wishW p b) * K b), Set.inter_comm]
  have h3 : ∫⁻ a in ordPos (m + 1 + 1 + 1), ENNReal.ofReal (wishW p a) * H (tl (tl a)) =
      ∫⁻ b in ordPos (m + 1 + 1), ENNReal.ofReal (wishW p b) * K b := marginal_eq p hHt
  refine h1.le.trans (le_trans ?_ (congrArg (fun q : ℝ≥0∞ =>
    ENNReal.ofReal (16 * ε ^ 2) * q) h3).symm.le)
  change _ ≤ ENNReal.ofReal (16 * ε ^ 2) *
    ∫⁻ b in ordPos (m + 1 + 1), ENNReal.ofReal (wishW p b) * K b
  rw [lint_ordPos_cons p hR hK, lint_ordPos_cons_univ p hK,
    ← lintegral_const_mul' (ENNReal.ofReal (16 * ε ^ 2)) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_ordPos (m + 1)) fun c hc => ?_
  have h4 : {t : ℝ | (Fin.cons t c : Fin (m + 1 + 1) → ℝ) ∈ R} =
      {t : ℝ | (1 - ε) * c 0 ≤ t} := Set.ext fun t =>
        cons_mem_gapSet (X := fun _ : Fin (m + 1) → ℝ => ε) (t := t) (b := c)
  rw [h4]
  refine slice_top (hc.2 0) hε (Φ := fun t : ℝ => ENNReal.ofReal (wishG p c t) *
    (ENNReal.ofReal (wishW p c) * K (Fin.cons t c : Fin (m + 1 + 1) → ℝ))) fun r y h5 h6 h7 => ?_
  have hc0 : 0 < c 0 := hc.2 0
  have hr : 0 < r := by linarith
  have h8 : wishG p c y ≤ wishG p c r := wishG_anti hp hc hr h6 h7.le
  have h9 := wishJ_cons hp hc hr h6 (by linarith) h7
  change ENNReal.ofReal (wishG p c y) * (ENNReal.ofReal (wishW p c) *
      (wishJ p (Fin.cons y c : Fin (m + 1 + 1) → ℝ) *
        H (tl (Fin.cons y c : Fin (m + 1 + 1) → ℝ)))) ≤
    ENNReal.ofReal 4 * (ENNReal.ofReal (wishG p c r) * (ENNReal.ofReal (wishW p c) *
      (wishJ p (Fin.cons r c : Fin (m + 1 + 1) → ℝ) *
        H (tl (Fin.cons r c : Fin (m + 1 + 1) → ℝ)))))
  rw [tl_cons, tl_cons]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal h8)
    (mul_le_mul' le_rfl (mul_le_mul' h9 le_rfl))).trans (le_of_eq ?_)
  ring

end B301Sharp

#print axioms B301Sharp.marginal_eq
#print axioms B301Sharp.second_gap_le
