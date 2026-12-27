/- PORT to Lean 4.34.1 of `B301Sharp/Gap.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Bridges B1 and B3 (paper Lemma 3 (a), (c)): the gap between the two smallest eigenvalues.
Everything is stated for the unnormalised eigenvalue weight `wishW p` with `p ≤ 0`, integrated
against an arbitrary function `H` of the other eigenvalues. This is the conditional statement of the
paper, with no division by a normalising constant.
For fixed `b = (μ₂, μ₃, …)` the weight of `μ₁ = t` is `(b₁ - t) * wishG p b t`, with `wishG`
decreasing. The substitution `t = c - δ (c - r)` maps `(0, c)` onto the event `t > (1 - δ) c`. -/
import B301Sharp.RowStep

open MeasureTheory Set Matrix
open scoped ENNReal BigOperators

namespace B301Sharp

variable {k m : ℕ}

/-! ### One-dimensional integrals -/

lemma lint_aff {A δ u v : ℝ} (hδ : 0 < δ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo (A + δ * u) (A + δ * v), F t =
      ENNReal.ofReal δ * ∫⁻ r in Ioo u v, F (A + δ * r) := by
  have himg : (fun r : ℝ => A + δ * r) '' Ioo u v = Ioo (A + δ * u) (A + δ * v) := by
    apply Set.Subset.antisymm
    · rintro t ⟨r, ⟨h1, h2⟩, rfl⟩
      have h3 : δ * u < δ * r := mul_lt_mul_of_pos_left h1 hδ
      have h4 : δ * r < δ * v := mul_lt_mul_of_pos_left h2 hδ
      refine ⟨?_, ?_⟩
      · change A + δ * u < A + δ * r
        linarith
      · change A + δ * r < A + δ * v
        linarith
    · rintro t ⟨h1, h2⟩
      refine ⟨(t - A) / δ, ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ hδ]
        linarith [mul_comm u δ]
      · rw [div_lt_iff₀ hδ]
        linarith [mul_comm v δ]
      · change A + δ * ((t - A) / δ) = t
        have h3 : δ * ((t - A) / δ) = t - A := by
          rw [mul_comm]
          exact div_mul_cancel₀ (t - A) hδ.ne'
        rw [h3]
        ring
  have hd : ∀ x ∈ Ioo u v, HasDerivWithinAt (fun r : ℝ => A + δ * r) δ (Ioo u v) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => A + δ * r) δ x := by
      simpa using ((hasDerivAt_id x).const_mul δ).const_add A
    exact h1.hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ => A + δ * r) (Ioo u v) := by
    intro x _ y _ hxy
    have h1 : A + δ * x = A + δ * y := hxy
    exact mul_left_cancel₀ hδ.ne' (add_left_cancel h1)
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ : ℝ => δ)
    measurableSet_Ioo hd hinj F
  rw [himg] at h
  refine h.trans ?_
  have h2 : ∫⁻ r in Ioo u v, ENNReal.ofReal |δ| * F (A + δ * r) =
      ENNReal.ofReal |δ| * ∫⁻ r in Ioo u v, F (A + δ * r) :=
    lintegral_const_mul' (ENNReal.ofReal |δ|) (fun r : ℝ => F (A + δ * r)) ENNReal.ofReal_ne_top
  rw [abs_of_pos hδ] at h2
  rw [← h2]
  simp only [abs_of_pos hδ]

lemma lint_sandwich {S : Set ℝ} {s c : ℝ} (h1 : Ioo s c ⊆ S) (h2 : S ⊆ Icc s c) (F : ℝ → ℝ≥0∞) :
    ∫⁻ t in S, F t = ∫⁻ t in Ioo s c, F t := by
  have h3 : ∫⁻ t in Ioo s c, F t = ∫⁻ t in Icc s c, F t := setLIntegral_congr Ioo_ae_eq_Icc
  refine le_antisymm ?_ (lintegral_mono_set h1)
  rw [h3]
  exact lintegral_mono_set h2

lemma lint_lin {c u v : ℝ} (huv : u ≤ v) (hvc : v ≤ c) :
    ∫⁻ t in Ioo u v, ENNReal.ofReal (c - t) =
      ENNReal.ofReal (((c - u) ^ 2 - (c - v) ^ 2) / 2) := by
  have hcont : Continuous fun t : ℝ => c - t := by fun_prop
  have hint : IntegrableOn (fun t : ℝ => c - t) (Ioo u v) volume :=
    (hcont.integrableOn_Ioc (a := u) (b := v)).mono_set Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo u v)] fun t : ℝ => c - t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change 0 ≤ c - t
    linarith [ht.2]
  have h1 : ENNReal.ofReal (∫ t in Ioo u v, (c - t)) =
      ∫⁻ t in Ioo u v, ENNReal.ofReal (c - t) := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [← h1]
  refine congrArg ENNReal.ofReal ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv]
  have hd : ∀ x ∈ uIcc u v, HasDerivAt (fun t : ℝ => -((c - t) * (c - t)) / 2) (c - x) x := by
    intro x _
    have h2 : HasDerivAt (fun t : ℝ => c - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub c
    have h3 : HasDerivAt (fun t : ℝ => -((c - t) * (c - t)) / 2)
        (-((-1) * (c - x) + (c - x) * (-1)) / 2) x := ((h2.mul h2).neg).div_const 2
    have h4 : -((-1) * (c - x) + (c - x) * (-1)) / 2 = c - x := by ring
    rw [h4] at h3
    exact h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable u v)]
  ring

/-- The event `t ≥ (1 - δ) c` for the density `(c - t) G t` on `(0, c)`, by substitution. -/
lemma slice_eq {c δ : ℝ} (hc : 0 < c) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (G : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo 0 c ∩ {t : ℝ | (1 - δ) * c ≤ t}, ENNReal.ofReal (c - t) * G t =
      ENNReal.ofReal (δ ^ 2) *
        ∫⁻ r in Ioo 0 c, ENNReal.ofReal (c - r) * G (c - δ * (c - r)) := by
  rcases h0.eq_or_lt with h | hδ
  · have h2 : Ioo 0 c ∩ {t : ℝ | (1 - δ) * c ≤ t} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun t ht => ?_
      have h3 : t < c := ht.1.2
      have h4 : (1 - δ) * c ≤ t := ht.2
      rw [← h] at h4
      linarith
    rw [h2, ← h]
    simp
  · have hs : (1 - δ) * c = c - δ * c := by ring
    have hs0 : 0 ≤ c - δ * c := by
      rw [← hs]
      exact mul_nonneg (by linarith) hc.le
    have h2 : Ioo (c - δ * c) c ⊆ Ioo 0 c ∩ {t : ℝ | (1 - δ) * c ≤ t} := by
      rintro t ⟨h3, h4⟩
      refine ⟨⟨by linarith, h4⟩, ?_⟩
      change (1 - δ) * c ≤ t
      linarith
    have h3 : Ioo 0 c ∩ {t : ℝ | (1 - δ) * c ≤ t} ⊆ Icc (c - δ * c) c := by
      rintro t ⟨⟨_, h4⟩, h5⟩
      have h6 : (1 - δ) * c ≤ t := h5
      exact ⟨by linarith, h4.le⟩
    have h4 := lint_aff (A := c - δ * c) (u := 0) (v := c) hδ
      (fun t : ℝ => ENNReal.ofReal (c - t) * G t)
    have e1 : c - δ * c + δ * 0 = c - δ * c := by ring
    have e2 : c - δ * c + δ * c = c := by ring
    rw [e1, e2] at h4
    have h5 : ∫⁻ r in Ioo 0 c, ENNReal.ofReal (c - (c - δ * c + δ * r)) * G (c - δ * c + δ * r) =
        ENNReal.ofReal δ * ∫⁻ r in Ioo 0 c, ENNReal.ofReal (c - r) * G (c - δ * (c - r)) := by
      rw [← lintegral_const_mul' (ENNReal.ofReal δ)
        (fun r : ℝ => ENNReal.ofReal (c - r) * G (c - δ * (c - r))) ENNReal.ofReal_ne_top]
      refine lintegral_congr fun r => ?_
      have e3 : c - (c - δ * c + δ * r) = δ * (c - r) := by ring
      have e4 : c - δ * c + δ * r = c - δ * (c - r) := by ring
      rw [e3, e4, ENNReal.ofReal_mul hδ.le, mul_assoc]
    have h6 : ENNReal.ofReal (δ ^ 2) = ENNReal.ofReal δ * ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_mul hδ.le, pow_two]
    refine (lint_sandwich h2 h3 _).trans (h4.trans ?_)
    refine (congrArg (fun q : ℝ≥0∞ => ENNReal.ofReal δ * q) h5).trans ?_
    change ENNReal.ofReal δ * (ENNReal.ofReal δ * _) = _
    rw [h6, mul_assoc]

/-- The probability of a window for the gap, for a decreasing `G`. -/
lemma slice_window {c α β : ℝ} (hc : 0 < c) (h0 : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 / 2)
    {G : ℝ → ℝ≥0∞} (hG : ∀ x y, 0 < x → x ≤ y → y ≤ c → G y ≤ G x) :
    ∫⁻ t in Ioo 0 c ∩ {t : ℝ | (1 - β) * c ≤ t ∧ t ≤ (1 - α) * c}, ENNReal.ofReal (c - t) * G t ≤
      ENNReal.ofReal (4 / 3 * (β ^ 2 - α ^ 2)) * ∫⁻ t in Ioo 0 c, ENNReal.ofReal (c - t) * G t := by
  have hs0 : 0 < (1 - β) * c := mul_pos (by linarith) hc
  have hsv : (1 - β) * c ≤ (1 - α) * c := mul_le_mul_of_nonneg_right (by linarith) hc.le
  have hvc : (1 - α) * c ≤ c := by nlinarith [mul_nonneg h0 hc.le]
  have hm : Measurable fun t : ℝ => ENNReal.ofReal (c - t) := by fun_prop
  have h1 : Ioo 0 c ∩ {t : ℝ | (1 - β) * c ≤ t ∧ t ≤ (1 - α) * c} ⊆
      Icc ((1 - β) * c) ((1 - α) * c) := fun t ht => ⟨ht.2.1, ht.2.2⟩
  have h2 : ∫⁻ t in Icc ((1 - β) * c) ((1 - α) * c), ENNReal.ofReal (c - t) * G t =
      ∫⁻ t in Ioo ((1 - β) * c) ((1 - α) * c), ENNReal.ofReal (c - t) * G t :=
    (setLIntegral_congr Ioo_ae_eq_Icc).symm
  have h3 : ∫⁻ t in Ioo ((1 - β) * c) ((1 - α) * c), ENNReal.ofReal (c - t) * G t ≤
      ENNReal.ofReal (((c - (1 - β) * c) ^ 2 - (c - (1 - α) * c) ^ 2) / 2) * G ((1 - β) * c) := by
    rw [← lint_lin hsv hvc, ← lintegral_mul_const (G ((1 - β) * c)) hm]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    exact mul_le_mul_right (hG _ _ hs0 ht.1.le (ht.2.le.trans hvc)) _
  have h4 : ENNReal.ofReal (((c - 0) ^ 2 - (c - (1 - β) * c) ^ 2) / 2) * G ((1 - β) * c) ≤
      ∫⁻ t in Ioo 0 c, ENNReal.ofReal (c - t) * G t := by
    rw [← lint_lin hs0.le (hsv.trans hvc), ← lintegral_mul_const (G ((1 - β) * c)) hm]
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_)
      (lintegral_mono_set (Ioo_subset_Ioo_right (hsv.trans hvc)))
    exact mul_le_mul_right (hG _ _ ht.1 ht.2.le (hsv.trans hvc)) _
  have hdiff : 0 ≤ β ^ 2 - α ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hαβ) (add_nonneg (h0.trans hαβ) h0)]
  have hq : 0 ≤ 4 / 3 * (β ^ 2 - α ^ 2) := mul_nonneg (by norm_num) hdiff
  have hβ2 : β ^ 2 ≤ 1 / 4 := by nlinarith [h0.trans hαβ]
  have h5 : ENNReal.ofReal (((c - (1 - β) * c) ^ 2 - (c - (1 - α) * c) ^ 2) / 2) ≤
      ENNReal.ofReal (4 / 3 * (β ^ 2 - α ^ 2)) *
        ENNReal.ofReal (((c - 0) ^ 2 - (c - (1 - β) * c) ^ 2) / 2) := by
    rw [← ENNReal.ofReal_mul hq]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : ((c - (1 - β) * c) ^ 2 - (c - (1 - α) * c) ^ 2) / 2 =
        (β ^ 2 - α ^ 2) * (c ^ 2 / 2) := by ring
    have e2 : 4 / 3 * (β ^ 2 - α ^ 2) * (((c - 0) ^ 2 - (c - (1 - β) * c) ^ 2) / 2) =
        (β ^ 2 - α ^ 2) * (c ^ 2 / 2) * (4 / 3 * (1 - β ^ 2)) := by ring
    rw [e1, e2]
    refine le_mul_of_one_le_right (mul_nonneg hdiff (by positivity)) ?_
    linarith
  refine (lintegral_mono_set h1).trans (h2.le.trans (h3.trans ?_))
  refine (mul_le_mul_left h5 (G ((1 - β) * c))).trans ?_
  exact (mul_assoc _ _ _).le.trans (mul_le_mul_right h4 _)

/-! ### Splitting off the smallest eigenvalue -/

/-- All coordinates but the first. -/
def tl (a : Fin (k + 1) → ℝ) : Fin k → ℝ := fun j => a j.succ

lemma tl_cons (t : ℝ) (b : Fin k → ℝ) : tl (Fin.cons t b : Fin (k + 1) → ℝ) = b := by
  funext j
  change (Fin.cons t b : Fin (k + 1) → ℝ) j.succ = b j
  rw [Fin.cons_succ]

lemma measurable_tl : Measurable (tl : (Fin (k + 1) → ℝ) → Fin k → ℝ) :=
  Measurable.of_eval fun j => measurable_pi_apply j.succ

lemma measurable_hd : Measurable fun b : Fin (m + 1) → ℝ => b 0 := measurable_pi_apply 0

lemma measurable_consP :
    Measurable fun z : ℝ × (Fin k → ℝ) => (Fin.cons z.1 z.2 : Fin (k + 1) → ℝ) := by
  refine Measurable.of_eval fun i => ?_
  rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, h⟩
  · have h1 : (fun z : ℝ × (Fin k → ℝ) => (Fin.cons z.1 z.2 : Fin (k + 1) → ℝ) i) =
        fun z => z.1 := by
      funext z
      rw [h, Fin.cons_zero]
    rw [h1]
    exact measurable_fst
  · have h1 : (fun z : ℝ × (Fin k → ℝ) => (Fin.cons z.1 z.2 : Fin (k + 1) → ℝ) i) =
        fun z => z.2 j := by
      funext z
      rw [h, Fin.cons_succ]
    rw [h1]
    exact (measurable_pi_apply j).comp measurable_snd

lemma lintegral_cons_symm {F : (Fin (k + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a, F a = ∫⁻ b : Fin k → ℝ, ∫⁻ t : ℝ, F (Fin.cons t b : Fin (k + 1) → ℝ) := by
  let Ψ : ℝ × (Fin k → ℝ) → ℝ≥0∞ := fun z => F (Fin.cons z.1 z.2 : Fin (k + 1) → ℝ)
  have hΨ : Measurable Ψ := hF.comp measurable_consP
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure ℝ)) 0
  have h1 : ∀ a : Fin (k + 1) → ℝ,
      F a = Ψ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0 a) := by
    intro a
    have h2 : MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0 a =
        (a 0, fun j : Fin k => a j.succ) :=
      Prod.ext rfl (funext fun j => congrArg a (Fin.succAbove_zero_apply j))
    have h3 : a = (Fin.cons (a 0) (fun j : Fin k => a j.succ) : Fin (k + 1) → ℝ) := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, h⟩
      · rw [h, Fin.cons_zero]
      · rw [h, Fin.cons_succ]
    rw [h2]
    exact congrArg F h3
  have h4 := mp.lintegral_comp hΨ
  have h5 : ∫⁻ z, Ψ z ∂((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) =
      ∫⁻ b : Fin k → ℝ, ∫⁻ t : ℝ, Ψ (t, b) := lintegral_prod_symm' Ψ hΨ
  exact (lintegral_congr h1).trans (h4.trans h5)

lemma det_vand_cons (t : ℝ) (b : Fin k → ℝ) :
    (vandermonde (Fin.cons t b : Fin (k + 1) → ℝ)).det =
      (∏ j, (b j - t)) * (vandermonde b).det := by
  rw [det_vandermonde, det_vandermonde, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
  simp only [Fin.prod_Ioi_succ, Fin.cons_zero, Fin.cons_succ]

lemma cons_mem_ordPos {t : ℝ} {b : Fin (m + 1) → ℝ} :
    (Fin.cons t b : Fin (m + 1 + 1) → ℝ) ∈ ordPos (m + 1 + 1) ↔
      b ∈ ordPos (m + 1) ∧ t ∈ Ioo 0 (b 0) := by
  have h1 : StrictMono (Fin.cons t b : Fin (m + 1 + 1) → ℝ) ↔ t < b 0 ∧ StrictMono b :=
    strictMono_vecCons (a := t) (f := b)
  constructor
  · intro h
    have h2 := h1.1 h.1
    have h3 : 0 < (Fin.cons t b : Fin (m + 1 + 1) → ℝ) 0 := h.2 0
    rw [Fin.cons_zero] at h3
    refine ⟨⟨h2.2, fun j => ?_⟩, h3, h2.1⟩
    have h4 : 0 < (Fin.cons t b : Fin (m + 1 + 1) → ℝ) (Fin.succ j) := h.2 (Fin.succ j)
    rw [Fin.cons_succ] at h4
    exact h4
  · rintro ⟨hb, h0, h2⟩
    refine ⟨h1.2 ⟨h2, hb.1⟩, fun i => ?_⟩
    rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, h⟩
    · rw [h, Fin.cons_zero]
      exact h0
    · rw [h, Fin.cons_succ]
      exact hb.2 j

/-- The decreasing factor of the conditional density of the smallest eigenvalue. -/
noncomputable def wishG (p : ℝ) (b : Fin (m + 1) → ℝ) (t : ℝ) : ℝ :=
  t ^ p * Real.exp (-t / 2) * ∏ j : Fin m, (b j.succ - t)

lemma head_lt {b : Fin (m + 1) → ℝ} (hb : b ∈ ordPos (m + 1)) (j : Fin m) : b 0 < b j.succ :=
  hb.1 (Fin.succ_pos j)

lemma wishG_nonneg (p : ℝ) {b : Fin (m + 1) → ℝ} (hb : b ∈ ordPos (m + 1)) {t : ℝ} (h0 : 0 < t)
    (h1 : t ≤ b 0) : 0 ≤ wishG p b t := by
  have h2 : ∀ j : Fin m, 0 ≤ b j.succ - t := fun j => by linarith [head_lt hb j]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h0.le p) (Real.exp_pos _).le)
    (Finset.prod_nonneg fun j _ => h2 j)

lemma wishG_anti {p : ℝ} (hp : p ≤ 0) {b : Fin (m + 1) → ℝ} (hb : b ∈ ordPos (m + 1)) {x y : ℝ}
    (h0 : 0 < x) (hxy : x ≤ y) (h1 : y ≤ b 0) : wishG p b y ≤ wishG p b x := by
  have h2 : ∀ j : Fin m, 0 ≤ b j.succ - y := fun j => by linarith [head_lt hb j]
  have h3 : y ^ p ≤ x ^ p := Real.rpow_le_rpow_of_nonpos h0 hxy hp
  have h4 : Real.exp (-y / 2) ≤ Real.exp (-x / 2) := Real.exp_le_exp.2 (by linarith)
  have h5 : ∏ j : Fin m, (b j.succ - y) ≤ ∏ j : Fin m, (b j.succ - x) :=
    Finset.prod_le_prod₀ (fun j _ => h2 j) fun j _ => by linarith
  have h6 : 0 ≤ x ^ p := Real.rpow_nonneg h0.le p
  exact mul_le_mul (mul_le_mul h3 h4 (Real.exp_pos _).le h6) h5
    (Finset.prod_nonneg fun j _ => h2 j) (mul_nonneg h6 (Real.exp_pos _).le)

lemma wishW_cons (p : ℝ) {b : Fin (m + 1) → ℝ} (hb : b ∈ ordPos (m + 1)) {t : ℝ}
    (ht : t ∈ Ioo 0 (b 0)) :
    wishW p (Fin.cons t b : Fin (m + 1 + 1) → ℝ) = (b 0 - t) * (wishG p b t * wishW p b) := by
  have hP : 0 ≤ ∏ i, b i := Finset.prod_nonneg fun i _ => (hb.2 i).le
  have hn : 0 ≤ (b 0 - t) * ∏ j : Fin m, (b j.succ - t) :=
    mul_nonneg (by linarith [ht.2])
      (Finset.prod_nonneg fun j _ => by linarith [head_lt hb j, ht.2])
  have h1 : ∏ i, (Fin.cons t b : Fin (m + 1 + 1) → ℝ) i = t * ∏ i, b i := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have h2 : ∑ i, (Fin.cons t b : Fin (m + 1 + 1) → ℝ) i = t + ∑ i, b i := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have h0 : ∏ j : Fin (m + 1), (b j - t) = (b 0 - t) * ∏ j : Fin m, (b j.succ - t) :=
    Fin.prod_univ_succ _
  have h3 : |(vandermonde (Fin.cons t b : Fin (m + 1 + 1) → ℝ)).det| =
      ((b 0 - t) * ∏ j : Fin m, (b j.succ - t)) * |(vandermonde b).det| := by
    rw [det_vand_cons, abs_mul, h0, abs_of_nonneg hn]
  have h4 : Real.exp (-(t + ∑ i, b i) / 2) =
      Real.exp (-t / 2) * Real.exp (-(∑ i, b i) / 2) := by
    rw [← Real.exp_add]
    refine congrArg Real.exp ?_
    ring
  unfold wishW wishG
  rw [h1, h2, h3, h4, Real.mul_rpow ht.1.le hP]
  ring

lemma measurable_wishW (p : ℝ) : Measurable fun a : Fin k → ℝ => wishW p a := by
  unfold wishW
  exact Measurable.mul (by fun_prop) (measurable_absdet _)

/-- **Slicing.** The eigenvalue integral over an event, with the smallest eigenvalue inside. -/
theorem lint_ordPos_cons (p : ℝ) {T : Set (Fin (m + 1 + 1) → ℝ)} (hT : MeasurableSet T)
    {K : (Fin (m + 1 + 1) → ℝ) → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ a in ordPos (m + 1 + 1) ∩ T, ENNReal.ofReal (wishW p a) * K a =
      ∫⁻ b in ordPos (m + 1),
        ∫⁻ t in Ioo 0 (b 0) ∩ {t : ℝ | (Fin.cons t b : Fin (m + 1 + 1) → ℝ) ∈ T},
          ENNReal.ofReal (b 0 - t) * (ENNReal.ofReal (wishG p b t) *
            (ENNReal.ofReal (wishW p b) * K (Fin.cons t b : Fin (m + 1 + 1) → ℝ))) := by
  let S : Set (Fin (m + 1 + 1) → ℝ) := ordPos (m + 1 + 1) ∩ T
  let F : (Fin (m + 1 + 1) → ℝ) → ℝ≥0∞ := fun a => ENNReal.ofReal (wishW p a) * K a
  let φ : (Fin (m + 1) → ℝ) → ℝ → ℝ≥0∞ := fun b t =>
    ENNReal.ofReal (b 0 - t) * (ENNReal.ofReal (wishG p b t) *
      (ENNReal.ofReal (wishW p b) * K (Fin.cons t b : Fin (m + 1 + 1) → ℝ)))
  let R : (Fin (m + 1) → ℝ) → Set ℝ := fun b =>
    Ioo 0 (b 0) ∩ {t : ℝ | (Fin.cons t b : Fin (m + 1 + 1) → ℝ) ∈ T}
  let Φ : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun b => ∫⁻ t in R b, φ b t
  have hS : MeasurableSet S := (measurableSet_ordPos (m + 1 + 1)).inter hT
  have hF : Measurable F := (measurable_wishW p).ennreal_ofReal.mul hK
  have hR : ∀ b, MeasurableSet (R b) := by
    intro b
    have h1 : Measurable fun t : ℝ => (Fin.cons t b : Fin (m + 1 + 1) → ℝ) :=
      measurable_consP.comp (measurable_id.prodMk measurable_const)
    exact measurableSet_Ioo.inter (h1 hT)
  change ∫⁻ a in S, F a = ∫⁻ b in ordPos (m + 1), Φ b
  rw [← lintegral_indicator hS F, ← lintegral_indicator (measurableSet_ordPos (m + 1)) Φ,
    lintegral_cons_symm (hF.indicator hS)]
  refine lintegral_congr fun b => ?_
  by_cases hb : b ∈ ordPos (m + 1)
  · rw [Set.indicator_of_mem hb Φ]
    change _ = ∫⁻ t in R b, φ b t
    rw [← lintegral_indicator (hR b) (φ b)]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ R b
    · have hS' : (Fin.cons t b : Fin (m + 1 + 1) → ℝ) ∈ S := ⟨cons_mem_ordPos.2 ⟨hb, ht.1⟩, ht.2⟩
      have h1 : 0 ≤ b 0 - t := by linarith [ht.1.2]
      rw [Set.indicator_of_mem hS' F, Set.indicator_of_mem ht (φ b)]
      change ENNReal.ofReal (wishW p (Fin.cons t b : Fin (m + 1 + 1) → ℝ)) *
          K (Fin.cons t b : Fin (m + 1 + 1) → ℝ) =
        ENNReal.ofReal (b 0 - t) * (ENNReal.ofReal (wishG p b t) *
          (ENNReal.ofReal (wishW p b) * K (Fin.cons t b : Fin (m + 1 + 1) → ℝ)))
      rw [wishW_cons p hb ht.1, ENNReal.ofReal_mul h1,
        ENNReal.ofReal_mul (wishG_nonneg p hb ht.1.1 ht.1.2.le)]
      simp only [mul_assoc]
    · have hS' : (Fin.cons t b : Fin (m + 1 + 1) → ℝ) ∉ S := fun h =>
        ht ⟨(cons_mem_ordPos.1 h.1).2, h.2⟩
      rw [Set.indicator_of_notMem hS' F, Set.indicator_of_notMem ht (φ b)]
  · have h1 : ∀ t : ℝ, S.indicator F (Fin.cons t b : Fin (m + 1 + 1) → ℝ) = 0 := fun t =>
      Set.indicator_of_notMem (fun h => hb (cons_mem_ordPos.1 h.1).1) F
    rw [Set.indicator_of_notMem hb Φ, lintegral_congr h1]
    exact lintegral_zero

/-- Slicing without an event. -/
theorem lint_ordPos_cons_univ (p : ℝ) {K : (Fin (m + 1 + 1) → ℝ) → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ a in ordPos (m + 1 + 1), ENNReal.ofReal (wishW p a) * K a =
      ∫⁻ b in ordPos (m + 1), ∫⁻ t in Ioo 0 (b 0),
        ENNReal.ofReal (b 0 - t) * (ENNReal.ofReal (wishG p b t) *
          (ENNReal.ofReal (wishW p b) * K (Fin.cons t b : Fin (m + 1 + 1) → ℝ))) := by
  have h := lint_ordPos_cons p (T := Set.univ) MeasurableSet.univ hK
  simp only [Set.mem_univ, Set.setOf_true, Set.inter_univ] at h
  exact h

/-! ### The gap events -/

/-- The event `gap ≤ X`, where `gap = 1 - μ₁ / μ₂` and `X` depends on `(μ₂, μ₃, …)`. -/
def gapSet (X : (Fin (m + 1) → ℝ) → ℝ) : Set (Fin (m + 1 + 1) → ℝ) :=
  {a | (1 - X (tl a)) * tl a 0 ≤ a 0}

/-- The event `X ≤ gap ≤ Y`. -/
def winSet (X Y : (Fin (m + 1) → ℝ) → ℝ) : Set (Fin (m + 1 + 1) → ℝ) :=
  {a | (1 - Y (tl a)) * tl a 0 ≤ a 0 ∧ a 0 ≤ (1 - X (tl a)) * tl a 0}

lemma measurable_gapside {X : (Fin (m + 1) → ℝ) → ℝ} (hX : Measurable X) :
    Measurable fun a : Fin (m + 1 + 1) → ℝ => (1 - X (tl a)) * tl a 0 := by
  have h1 : Measurable fun a : Fin (m + 1 + 1) → ℝ => X (tl a) := hX.comp measurable_tl
  have h2 : Measurable fun a : Fin (m + 1 + 1) → ℝ => tl a 0 := measurable_hd.comp measurable_tl
  exact (measurable_const.sub h1).mul h2

lemma measurableSet_gapSet {X : (Fin (m + 1) → ℝ) → ℝ} (hX : Measurable X) :
    MeasurableSet (gapSet X) :=
  measurableSet_le (measurable_gapside hX) measurable_hd

lemma measurableSet_winSet {X Y : (Fin (m + 1) → ℝ) → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    MeasurableSet (winSet X Y) :=
  (measurableSet_le (measurable_gapside hY) measurable_hd).inter
    (measurableSet_le measurable_hd (measurable_gapside hX))

lemma cons_mem_gapSet {X : (Fin (m + 1) → ℝ) → ℝ} {t : ℝ} {b : Fin (m + 1) → ℝ} :
    (Fin.cons t b : Fin (m + 1 + 1) → ℝ) ∈ gapSet X ↔ (1 - X b) * b 0 ≤ t := by
  simp only [gapSet, Set.mem_setOf_eq, tl_cons, Fin.cons_zero]

lemma cons_mem_winSet {X Y : (Fin (m + 1) → ℝ) → ℝ} {t : ℝ} {b : Fin (m + 1) → ℝ} :
    (Fin.cons t b : Fin (m + 1 + 1) → ℝ) ∈ winSet X Y ↔
      (1 - Y b) * b 0 ≤ t ∧ t ≤ (1 - X b) * b 0 := by
  simp only [winSet, Set.mem_setOf_eq, tl_cons, Fin.cons_zero]

/-- The exact formula for the event `gap ≤ X`, with `0 ≤ X ≤ 1`. -/
theorem gap_eq (p : ℝ) {X : (Fin (m + 1) → ℝ) → ℝ} (hX : Measurable X) (h0 : ∀ b, 0 ≤ X b)
    (h1 : ∀ b, X b ≤ 1) {H : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ a in ordPos (m + 1 + 1) ∩ gapSet X, ENNReal.ofReal (wishW p a) * H (tl a) =
      ∫⁻ b in ordPos (m + 1), ENNReal.ofReal (X b ^ 2) * ∫⁻ r in Ioo 0 (b 0),
        ENNReal.ofReal (b 0 - r) * (ENNReal.ofReal (wishG p b (b 0 - X b * (b 0 - r))) *
          (ENNReal.ofReal (wishW p b) * H b)) := by
  refine (lint_ordPos_cons p (measurableSet_gapSet hX) (hH.comp measurable_tl)).trans ?_
  refine setLIntegral_congr_fun (measurableSet_ordPos (m + 1)) fun b hb => ?_
  have h2 := slice_eq (hb.2 0) (h0 b) (h1 b)
    (fun t : ℝ => ENNReal.ofReal (wishG p b t) * (ENNReal.ofReal (wishW p b) * H b))
  refine Eq.trans ?_ h2
  have h3 : {t : ℝ | (Fin.cons t b : Fin (m + 1 + 1) → ℝ) ∈ gapSet X} =
      {t : ℝ | (1 - X b) * b 0 ≤ t} := Set.ext fun t => cons_mem_gapSet
  change ∫⁻ t in Ioo 0 (b 0) ∩ {t : ℝ | (Fin.cons t b : Fin (m + 1 + 1) → ℝ) ∈ gapSet X},
      ENNReal.ofReal (b 0 - t) * (ENNReal.ofReal (wishG p b t) *
        (ENNReal.ofReal (wishW p b) * H (tl (Fin.cons t b : Fin (m + 1 + 1) → ℝ)))) = _
  rw [h3]
  simp only [tl_cons]

/-- The total weight of a slice. -/
lemma total_eq (p : ℝ) {H : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ a in ordPos (m + 1 + 1), ENNReal.ofReal (wishW p a) * H (tl a) =
      ∫⁻ b in ordPos (m + 1), ∫⁻ t in Ioo 0 (b 0),
        ENNReal.ofReal (b 0 - t) * (ENNReal.ofReal (wishG p b t) *
          (ENNReal.ofReal (wishW p b) * H b)) := by
  refine (lint_ordPos_cons_univ p (hH.comp measurable_tl)).trans ?_
  refine lintegral_congr fun b => ?_
  change ∫⁻ t in Ioo 0 (b 0), ENNReal.ofReal (b 0 - t) * (ENNReal.ofReal (wishG p b t) *
      (ENNReal.ofReal (wishW p b) * H (tl (Fin.cons t b : Fin (m + 1 + 1) → ℝ)))) = _
  simp only [tl_cons]

/-- The point `c - δ (c - r)` lies between `r` and `c`. -/
lemma mid_mem {c δ r : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hr : r ∈ Ioo 0 c) :
    r ≤ c - δ * (c - r) ∧ c - δ * (c - r) ≤ c := by
  have h2 : 0 ≤ c - r := by linarith [hr.2]
  have h3 : 0 ≤ (1 - δ) * (c - r) := mul_nonneg (by linarith) h2
  have h4 : 0 ≤ δ * (c - r) := mul_nonneg h0 h2
  constructor
  · have h5 : (1 - δ) * (c - r) = c - δ * (c - r) - r := by ring
    linarith
  · linarith

lemma ofReal_total_mul (p : ℝ) {X H : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hX : ∀ b, X b ≠ ∞)
    (hXm : Measurable X) (hH : Measurable H) :
    ∫⁻ a in ordPos (m + 1 + 1), ENNReal.ofReal (wishW p a) * (X (tl a) * H (tl a)) =
      ∫⁻ b in ordPos (m + 1), X b * ∫⁻ t in Ioo 0 (b 0),
        ENNReal.ofReal (b 0 - t) * (ENNReal.ofReal (wishG p b t) *
          (ENNReal.ofReal (wishW p b) * H b)) := by
  refine (total_eq p (H := fun b => X b * H b) (hXm.mul hH)).trans ?_
  refine lintegral_congr fun b => ?_
  rw [← lintegral_const_mul' (X b) (fun t : ℝ => ENNReal.ofReal (b 0 - t) *
    (ENNReal.ofReal (wishG p b t) * (ENNReal.ofReal (wishW p b) * H b))) (hX b)]
  refine lintegral_congr fun t => ?_
  change ENNReal.ofReal (b 0 - t) * (ENNReal.ofReal (wishG p b t) *
      (ENNReal.ofReal (wishW p b) * (X b * H b))) = _
  ring

/-- **Bridge B1 (paper Lemma 3(a)).** Given the other eigenvalues, `P(gap ≤ X) ≤ X²`. -/
theorem gap_le_sq {p : ℝ} (hp : p ≤ 0) {X : (Fin (m + 1) → ℝ) → ℝ} (hX : Measurable X)
    (h0 : ∀ b, 0 ≤ X b) {H : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ a in ordPos (m + 1 + 1) ∩ gapSet X, ENNReal.ofReal (wishW p a) * H (tl a) ≤
      ∫⁻ a in ordPos (m + 1 + 1), ENNReal.ofReal (wishW p a) *
        (ENNReal.ofReal (X (tl a) ^ 2) * H (tl a)) := by
  let Y : (Fin (m + 1) → ℝ) → ℝ := fun b => min (X b) 1
  have hY : Measurable Y := hX.min measurable_const
  have hY0 : ∀ b, 0 ≤ Y b := fun b => le_min (h0 b) zero_le_one
  have hY1 : ∀ b, Y b ≤ 1 := fun b => min_le_right _ _
  have hYX : ∀ b, Y b ≤ X b := fun b => min_le_left _ _
  have h2 : ordPos (m + 1 + 1) ∩ gapSet X ⊆ ordPos (m + 1 + 1) ∩ gapSet Y := by
    rintro a ⟨ha, hg⟩
    refine ⟨ha, ?_⟩
    have h3 : (1 - X (tl a)) * tl a 0 ≤ a 0 := hg
    change (1 - Y (tl a)) * tl a 0 ≤ a 0
    rcases le_total (X (tl a)) 1 with h4 | h4
    · have h5 : Y (tl a) = X (tl a) := min_eq_left h4
      rw [h5]
      exact h3
    · have h5 : Y (tl a) = 1 := min_eq_right h4
      rw [h5, sub_self, zero_mul]
      exact (ha.2 0).le
  have hXm : Measurable fun b : Fin (m + 1) → ℝ => ENNReal.ofReal (X b ^ 2) :=
    (hX.pow_const 2).ennreal_ofReal
  refine (lintegral_mono_set h2).trans ?_
  refine (gap_eq p hY hY0 hY1 hH).le.trans (le_trans ?_ (ofReal_total_mul p
    (X := fun b => ENNReal.ofReal (X b ^ 2)) (fun b => ENNReal.ofReal_ne_top) hXm hH).symm.le)
  refine setLIntegral_mono' (measurableSet_ordPos (m + 1)) fun b hb => ?_
  have h6 : ENNReal.ofReal (Y b ^ 2) ≤ ENNReal.ofReal (X b ^ 2) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hY0 b) (hYX b) 2)
  refine mul_le_mul' h6 (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_)
  have h7 := mid_mem (hY0 b) (hY1 b) hr
  exact mul_le_mul' le_rfl (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (wishG_anti hp hb hr.1 h7.1 h7.2)) le_rfl)

/-- **Bridge B1, density form (paper Lemma 3(a)).** Given the other eigenvalues,
`P(X ≤ gap ≤ Y) ≤ (4/3) (Y² - X²)` when `0 ≤ X ≤ Y ≤ 1/2`. -/
theorem gap_window {p : ℝ} (hp : p ≤ 0) {X Y : (Fin (m + 1) → ℝ) → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (h0 : ∀ b, 0 ≤ X b) (hXY : ∀ b, X b ≤ Y b) (h1 : ∀ b, Y b ≤ 1 / 2)
    {H : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ a in ordPos (m + 1 + 1) ∩ winSet X Y, ENNReal.ofReal (wishW p a) * H (tl a) ≤
      ∫⁻ a in ordPos (m + 1 + 1), ENNReal.ofReal (wishW p a) *
        (ENNReal.ofReal (4 / 3 * (Y (tl a) ^ 2 - X (tl a) ^ 2)) * H (tl a)) := by
  have hXm : Measurable fun b : Fin (m + 1) → ℝ =>
      ENNReal.ofReal (4 / 3 * (Y b ^ 2 - X b ^ 2)) :=
    (((hY.pow_const 2).sub (hX.pow_const 2)).const_mul (4 / 3)).ennreal_ofReal
  refine (lint_ordPos_cons p (measurableSet_winSet hX hY) (hH.comp measurable_tl)).le.trans ?_
  refine le_trans ?_ (ofReal_total_mul p
    (X := fun b => ENNReal.ofReal (4 / 3 * (Y b ^ 2 - X b ^ 2)))
    (fun b => ENNReal.ofReal_ne_top) hXm hH).symm.le
  refine setLIntegral_mono' (measurableSet_ordPos (m + 1)) fun b hb => ?_
  have h2 := slice_window (hb.2 0) (h0 b) (hXY b) (h1 b)
    (G := fun t : ℝ => ENNReal.ofReal (wishG p b t) * (ENNReal.ofReal (wishW p b) * H b))
    (fun x y hx hxy hy => mul_le_mul'
      (ENNReal.ofReal_le_ofReal (wishG_anti hp hb hx hxy hy)) le_rfl)
  refine le_trans (le_of_eq ?_) h2
  have h3 : {t : ℝ | (Fin.cons t b : Fin (m + 1 + 1) → ℝ) ∈ winSet X Y} =
      {t : ℝ | (1 - Y b) * b 0 ≤ t ∧ t ≤ (1 - X b) * b 0} := Set.ext fun t => cons_mem_winSet
  change ∫⁻ t in Ioo 0 (b 0) ∩ {t : ℝ | (Fin.cons t b : Fin (m + 1 + 1) → ℝ) ∈ winSet X Y},
      ENNReal.ofReal (b 0 - t) * (ENNReal.ofReal (wishG p b t) *
        (ENNReal.ofReal (wishW p b) * H (tl (Fin.cons t b : Fin (m + 1 + 1) → ℝ)))) = _
  rw [h3]
  simp only [tl_cons]

/-! ### The sharp constant of the gap law -/

/-- `κ(b)` times the marginal weight of `b`: here `κ = lim P(gap ≤ δ | b) / δ²`. -/
noncomputable def kapW (p : ℝ) (b : Fin (m + 1) → ℝ) : ℝ :=
  b 0 ^ 2 / 2 * (wishG p b (b 0) * wishW p b)

/-- The error exponent of paper Lemma 3(c). -/
noncomputable def gapL (p : ℝ) (b : Fin (m + 1) → ℝ) : ℝ :=
  -2 * p + b 0 / 2 + ∑ j : Fin m, b 0 / (b j.succ - b 0)

lemma lint_full {c : ℝ} (hc : 0 < c) (C : ℝ≥0∞) :
    ∫⁻ r in Ioo 0 c, ENNReal.ofReal (c - r) * C = ENNReal.ofReal (c ^ 2 / 2) * C := by
  have hm : Measurable fun t : ℝ => ENNReal.ofReal (c - t) := by fun_prop
  have h1 : ((c - 0) ^ 2 - (c - c) ^ 2) / 2 = c ^ 2 / 2 := by ring
  rw [lintegral_mul_const C hm, lint_lin hc.le le_rfl, h1]

lemma kapW_mul (p : ℝ) {b : Fin (m + 1) → ℝ} (hb : b ∈ ordPos (m + 1)) (C : ℝ≥0∞) :
    ENNReal.ofReal (b 0 ^ 2 / 2) * (ENNReal.ofReal (wishG p b (b 0)) *
      (ENNReal.ofReal (wishW p b) * C)) = ENNReal.ofReal (kapW p b) * C := by
  have h1 : 0 ≤ b 0 ^ 2 / 2 := by positivity
  unfold kapW
  rw [ENNReal.ofReal_mul h1, ENNReal.ofReal_mul (wishG_nonneg p hb (hb.2 0) le_rfl)]
  simp only [mul_assoc]

/-- **Bridge B3, lower bound (paper Lemma 3(c)).** `P(gap ≤ X | b) ≥ κ(b) X²`. -/
theorem gap_ge_kap {p : ℝ} (hp : p ≤ 0) {X : (Fin (m + 1) → ℝ) → ℝ} (hX : Measurable X)
    (h0 : ∀ b, 0 ≤ X b) (h1 : ∀ b, X b ≤ 1) {H : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ b in ordPos (m + 1), ENNReal.ofReal (X b ^ 2) * (ENNReal.ofReal (kapW p b) * H b) ≤
      ∫⁻ a in ordPos (m + 1 + 1) ∩ gapSet X, ENNReal.ofReal (wishW p a) * H (tl a) := by
  rw [gap_eq p hX h0 h1 hH]
  refine setLIntegral_mono' (measurableSet_ordPos (m + 1)) fun b hb => ?_
  rw [← kapW_mul p hb (H b), ← lint_full (hb.2 0)]
  refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_)
  have h2 := mid_mem (h0 b) (h1 b) hr
  exact mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (wishG_anti hp hb (hr.1.trans_le h2.1) h2.2 le_rfl)) le_rfl)

/-- `κ ≤ 1` (paper Lemma 3(c)). -/
theorem kap_le_one {p : ℝ} (hp : p ≤ 0) {H : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ b in ordPos (m + 1), ENNReal.ofReal (kapW p b) * H b ≤
      ∫⁻ a in ordPos (m + 1 + 1), ENNReal.ofReal (wishW p a) * H (tl a) := by
  have h1 := gap_ge_kap hp (X := fun _ => (1 : ℝ)) measurable_const (fun _ => zero_le_one)
    (fun _ => le_rfl) hH
  have h2 : ENNReal.ofReal ((1 : ℝ) ^ 2) = 1 := by
    rw [one_pow]
    exact ENNReal.ofReal_one
  simp only [h2, one_mul] at h1
  exact h1.trans (lintegral_mono_set Set.inter_subset_left)

lemma exp_neg_two_mul_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) : Real.exp (-2 * δ) ≤ 1 - δ := by
  have h2 : 2 * δ + 1 ≤ Real.exp (2 * δ) := Real.add_one_le_exp (2 * δ)
  have h3 : Real.exp (-2 * δ) * Real.exp (2 * δ) = 1 := by
    rw [← Real.exp_add]
    have h4 : -2 * δ + 2 * δ = 0 := by ring
    rw [h4, Real.exp_zero]
  have h5 : 0 < Real.exp (-2 * δ) := Real.exp_pos _
  have h6 : Real.exp (-2 * δ) * (2 * δ + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 h5.le).trans_eq h3
  have h7 : 1 ≤ (1 - δ) * (2 * δ + 1) := by
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * δ)]
  exact le_of_mul_le_mul_right (h6.trans h7) (by linarith)

lemma wishG_upper {p : ℝ} (hp : p ≤ 0) {b : Fin (m + 1) → ℝ} (hb : b ∈ ordPos (m + 1)) {δ y : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (hy : b 0 - δ * b 0 ≤ y) (hyc : y ≤ b 0) :
    wishG p b y ≤ wishG p b (b 0) * Real.exp (δ * gapL p b) := by
  have hc : 0 < b 0 := hb.2 0
  have hD : ∀ j : Fin m, 0 < b j.succ - b 0 := fun j => by linarith [head_lt hb j]
  have he := exp_neg_two_mul_le h0 h1
  have hz : 0 < b 0 * Real.exp (-2 * δ) := mul_pos hc (Real.exp_pos _)
  have hzy : b 0 * Real.exp (-2 * δ) ≤ y := by
    have h2 : b 0 * Real.exp (-2 * δ) ≤ b 0 * (1 - δ) := mul_le_mul_of_nonneg_left he hc.le
    linarith [mul_comm (b 0) δ, mul_sub (b 0) 1 δ, mul_one (b 0)]
  have hy0 : 0 < y := hz.trans_le hzy
  have h2 : y ^ p ≤ b 0 ^ p * Real.exp (δ * (-2 * p)) := by
    have h3 : y ^ p ≤ (b 0 * Real.exp (-2 * δ)) ^ p := Real.rpow_le_rpow_of_nonpos hz hzy hp
    have h4 : -2 * δ * p = δ * (-2 * p) := by ring
    rw [Real.mul_rpow hc.le (Real.exp_pos _).le, ← Real.exp_mul, h4] at h3
    exact h3
  have h3 : Real.exp (-y / 2) ≤ Real.exp (-(b 0) / 2) * Real.exp (δ * (b 0 / 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith [mul_div_assoc δ (b 0) 2]
  have h4 : ∏ j : Fin m, (b j.succ - y) ≤ (∏ j : Fin m, (b j.succ - b 0)) *
      Real.exp (δ * ∑ j : Fin m, b 0 / (b j.succ - b 0)) := by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
    · linarith [head_lt hb j]
    · have h5 : δ * (b 0 / (b j.succ - b 0)) + 1 ≤ Real.exp (δ * (b 0 / (b j.succ - b 0))) :=
        Real.add_one_le_exp _
      have h6 : (b j.succ - b 0) * (δ * (b 0 / (b j.succ - b 0)) + 1) =
          δ * b 0 + (b j.succ - b 0) := by
        have h7 : b 0 / (b j.succ - b 0) * (b j.succ - b 0) = b 0 :=
          div_mul_cancel₀ (b 0) (hD j).ne'
        calc (b j.succ - b 0) * (δ * (b 0 / (b j.succ - b 0)) + 1) =
            δ * (b 0 / (b j.succ - b 0) * (b j.succ - b 0)) + (b j.succ - b 0) := by ring
          _ = δ * b 0 + (b j.succ - b 0) := by rw [h7]
      have h8 := mul_le_mul_of_nonneg_left h5 (hD j).le
      rw [h6] at h8
      linarith
  have h5 : 0 ≤ ∏ j : Fin m, (b j.succ - y) :=
    Finset.prod_nonneg fun j _ => by linarith [head_lt hb j]
  have h6 : 0 ≤ b 0 ^ p * Real.exp (δ * (-2 * p)) :=
    mul_nonneg (Real.rpow_nonneg hc.le p) (Real.exp_pos _).le
  have h7 : 0 ≤ Real.exp (-(b 0) / 2) * Real.exp (δ * (b 0 / 2)) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have h8 := mul_le_mul (mul_le_mul h2 h3 (Real.exp_pos _).le h6) h4 h5 (mul_nonneg h6 h7)
  have h9 : Real.exp (δ * gapL p b) = Real.exp (δ * (-2 * p)) * Real.exp (δ * (b 0 / 2)) *
      Real.exp (δ * ∑ j : Fin m, b 0 / (b j.succ - b 0)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine congrArg Real.exp ?_
    unfold gapL
    ring
  unfold wishG
  rw [h9]
  refine h8.trans (le_of_eq ?_)
  ring

/-- **Bridge B3, upper bound (paper Lemma 3(c)).** `P(gap ≤ X | b) ≤ κ(b) X² e^{X L(b)}` when
`X ≤ 1/2`. -/
theorem gap_le_kap {p : ℝ} (hp : p ≤ 0) {X : (Fin (m + 1) → ℝ) → ℝ} (hX : Measurable X)
    (h0 : ∀ b, 0 ≤ X b) (h1 : ∀ b, X b ≤ 1 / 2) {H : (Fin (m + 1) → ℝ) → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ a in ordPos (m + 1 + 1) ∩ gapSet X, ENNReal.ofReal (wishW p a) * H (tl a) ≤
      ∫⁻ b in ordPos (m + 1), ENNReal.ofReal (X b ^ 2) * (ENNReal.ofReal (kapW p b) *
        (ENNReal.ofReal (Real.exp (X b * gapL p b)) * H b)) := by
  have h1' : ∀ b, X b ≤ 1 := fun b => (h1 b).trans (by norm_num)
  rw [gap_eq p hX h0 h1' hH]
  refine setLIntegral_mono' (measurableSet_ordPos (m + 1)) fun b hb => ?_
  rw [← kapW_mul p hb, ← lint_full (hb.2 0)]
  refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_)
  have h2 := mid_mem (h0 b) (h1' b) hr
  have h3 : b 0 - X b * b 0 ≤ b 0 - X b * (b 0 - r) := by
    have h4 : 0 ≤ X b * r := mul_nonneg (h0 b) hr.1.le
    linarith [mul_sub (X b) (b 0) r]
  have h5 : ENNReal.ofReal (wishG p b (b 0 - X b * (b 0 - r))) ≤
      ENNReal.ofReal (wishG p b (b 0)) * ENNReal.ofReal (Real.exp (X b * gapL p b)) := by
    rw [← ENNReal.ofReal_mul (wishG_nonneg p hb (hb.2 0) le_rfl)]
    exact ENNReal.ofReal_le_ofReal (wishG_upper hp hb (h0 b) (h1 b) h3 h2.2)
  refine mul_le_mul' le_rfl ((mul_le_mul' h5 le_rfl).trans (le_of_eq ?_))
  ring

end B301Sharp

#print axioms B301Sharp.gap_le_sq
#print axioms B301Sharp.gap_window
#print axioms B301Sharp.gap_ge_kap
#print axioms B301Sharp.kap_le_one
#print axioms B301Sharp.gap_le_kap
