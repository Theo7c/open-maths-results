/-
An exponential moment of `‖S‖²`: on `‖X‖² ≤ 5d`, `E exp(d ‖σ∘W‖²/6144) ≤ e^{7d}`.
Only `‖S‖ ≤ C` outside probability `e^{-d}` was known (`lowerPart_tail`).
-/
import Mathlib
import Struct

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory Metric
open scoped Matrix.Norms.L2Operator ENNReal RealInnerProductSpace

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

lemma expo_ge' (x : Fin d → Fin d → ℝ) (l : ℝ) (u v : Fin d → ℝ) (hu : u ⬝ᵥ u ≤ 1)
    (hv : v ⬝ᵥ v ≤ 1) :
    l * (u ⬝ᵥ (lowerPart x *ᵥ v)) - l ^ 2 * ‖mat x‖ ^ 2 / 2 ≤ expo l u v x := by
  have h := expo_ge x u v hu hv
  simp only [expo, Finset.sum_sub_distrib, ← Finset.mul_sum, ← lowerPart_form] at h ⊢
  have h2 : ∑ a, u a ^ 2 * (partialSum v x a ⬝ᵥ partialSum v x a) ≤ ‖mat x‖ ^ 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg l)]

lemma exists_half_witness (M : Mat) :
    ∃ u v : Eu d, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ‖M‖ / 2 ≤ u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rcases (norm_nonneg M).eq_or_lt with h | h
  · exact ⟨0, 0, by simp, by simp, by rw [← h]; simp⟩
  · obtain ⟨u, v, hu, hv, h1⟩ := exists_bilinear_witness M (s := ‖M‖ / 2) (by positivity)
      (by linarith)
    exact ⟨u, v, hu.le, hv.le, h1.le⟩

lemma lowerPart_mgf (l : ℝ) (hl : 0 ≤ l) :
    ∫⁻ x in {x : Fin d → Fin d → ℝ | ‖mat x‖ ^ 2 ≤ 5 * d}, ex (l * ‖lowerPart x‖ / 8) ∂colLaw d
      ≤ ex (5 / 2 * d * l ^ 2) * 4 ^ d := by
  set B := closedBall (0 : Eu d) 1
  set V := volume B
  have hV0 : V ≠ 0 := (measure_closedBall_pos _ _ one_pos).ne'
  have hV : V ≠ ∞ := measure_closedBall_lt_top.ne
  have hc : Continuous fun p : ((Fin d → Fin d → ℝ) × Eu d) × Eu d =>
      expo l p.1.2.ofLp p.2.ofLp p.1.1 :=
    (continuous_expo l).comp (f := fun p : ((Fin d → Fin d → ℝ) × Eu d) × Eu d =>
      ((p.1.2.ofLp, p.2.ofLp), p.1.1)) (by fun_prop)
  have hm : Measurable fun p : ((Fin d → Fin d → ℝ) × Eu d) × Eu d =>
      ex (expo l p.1.2.ofLp p.2.ofLp p.1.1) := measurable_ex.comp hc.measurable
  have hm2 : Measurable fun p : (Fin d → Fin d → ℝ) × Eu d =>
      ∫⁻ v in B, ex (expo l p.2.ofLp v.ofLp p.1) := hm.lintegral_prod_right'
  have hup : ∫⁻ x, (∫⁻ u in B, ∫⁻ v in B, ex (expo l u.ofLp v.ofLp x)) ∂colLaw d = V * V := by
    rw [lintegral_lintegral_swap hm2.aemeasurable]
    have : ∀ u : Eu d, ∫⁻ x, (∫⁻ v in B, ex (expo l u.ofLp v.ofLp x)) ∂colLaw d = V := by
      intro u
      rw [lintegral_lintegral_swap]
      · simp only [lint_expo, setLIntegral_const, one_mul]; rfl
      · exact (hm.comp (f := fun p : (Fin d → Fin d → ℝ) × Eu d => ((p.1, u), p.2))
          (by fun_prop)).aemeasurable
    simp only [this, setLIntegral_const]
    rfl
  set k : ℝ := (1 / 2) ^ d with hkdef
  set κ := ENNReal.ofReal k with hκ
  have hlow : ∀ x ∈ {x : Fin d → Fin d → ℝ | ‖mat x‖ ^ 2 ≤ 5 * d},
      ex (l * ‖lowerPart x‖ / 8) * (ex (-(5 / 2 * d * l ^ 2)) * (κ * V) * (κ * V))
        ≤ ∫⁻ u in B, ∫⁻ v in B, ex (expo l u.ofLp v.ofLp x) := by
    intro x hx
    change ‖mat x‖ ^ 2 ≤ 5 * d at hx
    obtain ⟨u₀, v₀, hu₀, hv₀, h0⟩ := exists_half_witness (lowerPart x)
    set L := lowerPart x
    have hB : ∀ u ∈ B, u.ofLp ⬝ᵥ u.ofLp ≤ 1 := fun u hu => by
      rw [← inner_dot, real_inner_self_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hu)
    have e1 : ∀ u v : Eu d, l * (u.ofLp ⬝ᵥ (L *ᵥ v.ofLp))
        = ⟪WithLp.toLp 2 (l • Lᵀ *ᵥ u.ofLp), v⟫ := by
      intro u v
      rw [inner_dot, smul_dotProduct, dotProduct_mulVec, ← mulVec_transpose, smul_eq_mul]
    have e2 : ∀ u : Eu d, ⟪WithLp.toLp 2 (l • Lᵀ *ᵥ u.ofLp), v₀⟫ / 2
        = ⟪WithLp.toLp 2 ((l / 2 : ℝ) • (L *ᵥ v₀.ofLp)), u⟫ := by
      intro u
      rw [← e1, inner_dot, smul_dotProduct, dotProduct_comm, smul_eq_mul]; ring
    calc ex (l * ‖L‖ / 8) * (ex (-(5 / 2 * d * l ^ 2)) * (κ * V) * (κ * V))
        = ex (-(5 / 2 * d * l ^ 2)) * (ex (l * ‖L‖ / 8) * (κ * V) * (κ * V)) := by ring
      _ ≤ ex (-(5 / 2 * d * l ^ 2)) * (∫⁻ u in B,
            ex (⟪WithLp.toLp 2 (l • Lᵀ *ᵥ u.ofLp), v₀⟫ / 2) * (κ * V)) := by
          rw [lintegral_mul_const _ (by simp_rw [e2]; fun_prop)]
          simp_rw [e2]
          gcongr
          refine le_trans ?_ (avg_linear _ u₀ hu₀)
          gcongr
          refine ex_mono ?_
          rw [← e2, ← e1]
          nlinarith [mul_le_mul_of_nonneg_left h0 hl]
      _ ≤ ex (-(5 / 2 * d * l ^ 2))
            * (∫⁻ u in B, ∫⁻ v in B, ex (l * (u.ofLp ⬝ᵥ (L *ᵥ v.ofLp)))) := by
          gcongr with u
          simp_rw [e1]
          exact avg_linear _ v₀ hv₀
      _ = ∫⁻ u in B, ∫⁻ v in B, ex (-(5 / 2 * d * l ^ 2))
            * ex (l * (u.ofLp ⬝ᵥ (L *ᵥ v.ofLp))) := by
          rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
          refine lintegral_congr fun u => ?_
          rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
      _ ≤ _ := by
          refine setLIntegral_mono_ae' measurableSet_closedBall (ae_of_all _ fun u hu => ?_)
          refine setLIntegral_mono_ae' measurableSet_closedBall (ae_of_all _ fun v hv => ?_)
          rw [← ex_add]
          refine ex_mono (le_trans ?_ (expo_ge' x l _ _ (hB u hu) (hB v hv)))
          nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg l)]
  have hGm : MeasurableSet {x : Fin d → Fin d → ℝ | ‖mat x‖ ^ 2 ≤ 5 * d} := by
    refine (isClosed_le ?_ continuous_const).measurableSet
    exact (continuous_norm.comp (continuous_matrix fun i j => (continuous_apply i).comp
      (continuous_apply j))).pow 2
  set c := ex (-(5 / 2 * d * l ^ 2)) * (κ * V) * (κ * V) with hcdef
  have hctop : c ≠ ∞ := by
    rw [hcdef]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ex_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV)
  have h1 : (∫⁻ x in {x : Fin d → Fin d → ℝ | ‖mat x‖ ^ 2 ≤ 5 * d},
      ex (l * ‖lowerPart x‖ / 8) ∂colLaw d) * c ≤ V * V := by
    rw [← lintegral_mul_const' _ _ hctop, ← hup]
    exact (setLIntegral_mono_ae' hGm (ae_of_all _ hlow)).trans (setLIntegral_le_lintegral _ _)
  have h2 : c * (ex (5 / 2 * d * l ^ 2) * 4 ^ d) = V * V := by
    have a1 : ex (-(5 / 2 * d * l ^ 2)) * ex (5 / 2 * d * l ^ 2) = 1 := by
      rw [← ex_add, neg_add_cancel, ex_zero]
    have a2 : κ * κ * 4 ^ d = 1 := by
      rw [hκ, ← ENNReal.ofReal_mul (by positivity), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
        ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity), hkdef,
        ← mul_pow, ← mul_pow]
      norm_num
    calc _ = (ex (-(5 / 2 * d * l ^ 2)) * ex (5 / 2 * d * l ^ 2)) * (κ * κ * 4 ^ d) * (V * V) := by
          rw [hcdef]; ring
      _ = _ := by rw [a1, a2]; simp
  have hc0 : c ≠ 0 := by
    intro h; rw [h, zero_mul] at h2; exact mul_ne_zero hV0 hV0 h2.symm
  rw [← h2, mul_comm] at h1
  exact (ENNReal.mul_le_mul_iff_right hc0 hctop).1 h1

/-- Exponential moment of `‖ℓ‖²`. -/
lemma lowerPart_sq_mgf (hd : 2 ≤ d) :
    ∫⁻ x in {x : Fin d → Fin d → ℝ | ‖mat x‖ ^ 2 ≤ 5 * d},
      ex (d * (‖lowerPart x‖ / d) ^ 2 / 768) ∂colLaw d ≤ ex (6 * d) := by
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpt : ∀ x : Fin d → Fin d → ℝ, ex (d * (‖lowerPart x‖ / d) ^ 2 / 768)
      ≤ ex (3 * d) * ∑' l : ℕ, ex ((l : ℝ) * ‖lowerPart x‖ / 8) * ex (-(3 * d * (l : ℝ) ^ 2)) := by
    intro x
    set y := ‖lowerPart x‖ / d with hy
    have hy0 : 0 ≤ y := by positivity
    have hL : ‖lowerPart x‖ = y * d := by rw [hy]; field_simp
    set l := ⌊y / 48⌋₊
    have h1 : (l : ℝ) ≤ y / 48 := Nat.floor_le (by positivity)
    have h2 : y / 48 < l + 1 := Nat.lt_floor_add_one _
    refine le_trans ?_ (mul_le_mul_right (ENNReal.le_tsum l) _)
    rw [← ex_add, ← ex_add, hL]
    refine ex_mono ?_
    have h3 : (y / 48 - l) ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 3 * d)]
  have hmL : Measurable fun x : Fin d → Fin d → ℝ => ‖lowerPart x‖ := by
    refine (continuous_norm.comp (continuous_matrix fun i j => ?_)).measurable
    simp only [lowerPart, of_apply]
    split_ifs
    · unfold dotProduct; fun_prop
    · exact continuous_const
  refine (lintegral_mono fun x => hpt x).trans ?_
  have hml : ∀ l : ℕ, Measurable fun x : Fin d → Fin d → ℝ =>
      ex ((l : ℝ) * ‖lowerPart x‖ / 8) * ex (-(3 * d * (l : ℝ) ^ 2)) := fun l =>
    (measurable_ex.comp ((hmL.const_mul _).div_const _)).mul_const _
  rw [lintegral_const_mul' _ _ (ex_ne_top _), lintegral_tsum fun l => (hml l).aemeasurable]
  have hterm : ∀ l : ℕ, ∫⁻ x in {x : Fin d → Fin d → ℝ | ‖mat x‖ ^ 2 ≤ 5 * d},
      ex ((l : ℝ) * ‖lowerPart x‖ / 8) * ex (-(3 * d * (l : ℝ) ^ 2)) ∂colLaw d
        ≤ 4 ^ d * (2⁻¹) ^ l := by
    intro l
    rw [lintegral_mul_const' _ _ (ex_ne_top _)]
    refine (mul_le_mul_left (lowerPart_mgf (l : ℝ) (Nat.cast_nonneg l)) _).trans ?_
    have h1 : ex (5 / 2 * d * (l : ℝ) ^ 2) * ex (-(3 * d * (l : ℝ) ^ 2)) ≤ (2⁻¹) ^ l := by
      rw [← ex_add]
      have h2 : (l : ℝ) ≤ (l : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) l
      refine (ex_mono (b := l * (-1)) (by nlinarith [sq_nonneg (l : ℝ)])).trans ?_
      rw [ex, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
      gcongr
      rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹) by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.exp_neg]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    calc _ = 4 ^ d * (ex (5 / 2 * d * (l : ℝ) ^ 2) * ex (-(3 * d * (l : ℝ) ^ 2))) := by ring
      _ ≤ _ := by gcongr
  refine (mul_le_mul_right (ENNReal.tsum_le_tsum hterm) _).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have h4 : (4 : ℝ≥0∞) ≤ ex 2 := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h5 : (4 : ℝ≥0∞) ^ d ≤ ex (2 * d) := by
    refine (pow_le_pow_left₀ zero_le h4 d).trans (le_of_eq ?_)
    rw [ex, ex, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm]
  have h6 : (2 : ℝ≥0∞) ≤ ex d := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (d : ℝ)])
  calc _ ≤ ex (3 * d) * (ex (2 * d) * ex d) := by gcongr
    _ = _ := by rw [← ex_add, ← ex_add]; congr 1; ring

/-! ### From `ℓ` to `σ ∘ W` -/

lemma card_unmoved : (Finset.univ.filter fun a : Fin d => ¬ Moved a).card ≤ 3 := by
  have h : ((Finset.univ.filter fun a : Fin d => ¬ Moved a).map Fin.valEmbedding)
      ⊆ Finset.Ico (2 * (d / 4)) (d - 2 * (d / 4)) := by
    intro k hk
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨a, ha, rfl⟩ := hk
    have hr := Fin.val_rev a
    unfold Moved at ha
    simp only [Fin.valEmbedding_apply, Finset.mem_Ico]
    omega
  have := Finset.card_le_card h
  rw [Finset.card_map, Nat.card_Ico] at this
  omega

/-- A matrix supported on the middle block with small entries has small norm. -/
lemma middle_norm (M : Mat) {e : ℝ} (he : 0 ≤ e) (h0 : ∀ a b, Moved a ∨ Moved b → M a b = 0)
    (h : ∀ a b, |M a b| ≤ e) : ‖M‖ ≤ 3 * e := by
  set F := Finset.univ.filter fun a : Fin d => ¬ Moved a with hF
  have hsum : ∀ x : Fin d → ℝ, (∑ a ∈ F, |x a|) ^ 2 ≤ 3 * len x ^ 2 := by
    intro x
    refine (sq_sum_le_card_mul_sum_sq (s := F) (f := fun a => |x a|)).trans ?_
    have h1 : (F.card : ℝ) ≤ 3 := by exact_mod_cast card_unmoved
    have h2 : ∑ a ∈ F, |x a| ^ 2 ≤ len x ^ 2 := by
      rw [len_sq]
      simp only [sq_abs, dotProduct, ← sq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    gcongr
  refine norm_le_of_form (by positivity) fun y x => ?_
  have h1 : |y ⬝ᵥ M *ᵥ x| ≤ e * ((∑ a ∈ F, |y a|) * ∑ b ∈ F, |x b|) := by
    have e1 : y ⬝ᵥ M *ᵥ x = ∑ a ∈ F, ∑ b ∈ F, y a * M a b * x b := by
      simp only [dotProduct, mulVec, Finset.mul_sum, ← mul_assoc]
      symm
      rw [Finset.sum_subset (Finset.subset_univ F) fun a _ ha => Finset.sum_eq_zero fun b _ => by
        rw [h0 a b (.inl (by simpa [hF] using ha))]; ring]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact Finset.sum_subset (Finset.subset_univ F) fun b _ hb => by
        rw [h0 a b (.inr (by simpa [hF] using hb))]; ring
    rw [e1, Finset.sum_mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_mul]
    calc _ ≤ |y a| * e * |x b| := by gcongr; exact h a b
      _ = _ := by ring
  refine h1.trans ?_
  have h2 : (∑ a ∈ F, |y a|) * ∑ b ∈ F, |x b| ≤ 3 * (len y * len x) := by
    refine le_of_sq_le_sq ?_ (by have := len_nonneg y; have := len_nonneg x; positivity)
    rw [mul_pow]
    calc _ ≤ 3 * len y ^ 2 * (3 * len x ^ 2) := by gcongr <;> exact hsum _
      _ = _ := by ring
  calc _ ≤ e * (3 * (len y * len x)) := by gcongr
    _ = _ := by ring

/-- What `σ` leaves out of `S`. -/
def midS (W : Mat) : Mat := of fun a b =>
  if ¬ Moved a ∧ ¬ Moved b then (if b < a then W a b else if a < b then -W a b else 0) else 0

lemma skew_eq (B : Mat) : skew B = sig d ⊙ gram B + midS (gram B) := by
  ext a b
  simp only [skew, ell, Matrix.sub_apply, transpose_apply, of_apply, Matrix.add_apply,
    hadamard_apply, sig, midS, gram_symm B b a]
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [h.le, h.not_ge, h.not_gt, h, if_true, if_false]; split_ifs <;> ring
  · simp
  · simp only [h.le, h.not_ge, h.not_gt, h, if_true, if_false]; split_ifs <;> ring

lemma midS_norm (W : Mat) {e : ℝ} (he : 0 ≤ e) (h : ∀ a b, a ≠ b → |W a b| ≤ e) :
    ‖midS W‖ ≤ 3 * e := by
  refine middle_norm _ he (fun a b hab => ?_) fun a b => ?_
  · simp only [midS, of_apply]
    rw [if_neg]; tauto
  · simp only [midS, of_apply]
    split_ifs with h1 h2 h3
    · exact h a b h2.ne'
    · rw [abs_neg]; exact h a b h3.ne
    · simpa using he
    · simpa using he

lemma entry_le_norm (M : Mat) (a b : Fin d) : |M a b| ≤ ‖M‖ := by
  have h := abs_dot_le (Pi.single a 1) (M *ᵥ Pi.single b 1)
  have h2 := len_mulVec_le M (Pi.single b 1)
  have h3 : ∀ c : Fin d, len (Pi.single c (1 : ℝ)) = 1 := fun c => by simp [len]
  rw [h3, one_mul] at h
  rw [h3, mul_one] at h2
  simpa using h.trans h2

lemma gram_norm_le (hd : 0 < d) {x : Fin d → Fin d → ℝ} (h1 : ‖mat x‖ ^ 2 ≤ 5 * d) :
    ‖gram ((1 / √d : ℝ) • mat x)‖ ≤ 5 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [gram, ← norm_sq_eq, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), div_pow,
    Real.sq_sqrt hd0.le, one_pow, one_div, inv_mul_le_iff₀ hd0]
  linarith

lemma sig_norm_le (hd : 0 < d) {x : Fin d → Fin d → ℝ} (h1 : ‖mat x‖ ^ 2 ≤ 5 * d) :
    ‖sig d ⊙ gram ((1 / √d : ℝ) • mat x)‖ ≤ 2 * (‖lowerPart x‖ / d) + 15 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set B := (1 / √d : ℝ) • mat x with hB
  have e1 : skew B = (1 / d : ℝ) • lowerPart x - (1 / d : ℝ) • (lowerPart x)ᵀ := by
    ext i j
    simp only [skew, ell, Matrix.sub_apply, transpose_apply, of_apply, hB, gram_scaled,
      lowerPart, Matrix.smul_apply, smul_eq_mul]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.le, h, h.not_ge, h.not_gt, div_eq_inv_mul]
    · simp
    · simp [h.le, h, h.not_ge, h.not_gt, div_eq_inv_mul]
  have e2 : sig d ⊙ gram B = skew B - midS (gram B) := by rw [skew_eq]; abel
  have n1 : ‖midS (gram B)‖ ≤ 3 * 5 := midS_norm _ (by norm_num) fun a b _ =>
    (entry_le_norm _ a b).trans (gram_norm_le hd h1)
  have n2 : ‖(1 / d : ℝ) • lowerPart x‖ = ‖lowerPart x‖ / d := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
  have n3 : ‖(1 / d : ℝ) • (lowerPart x)ᵀ‖ = ‖lowerPart x‖ / d := by
    rw [← transpose_smul, norm_transpose', n2]
  rw [e2, e1]
  linarith [norm_sub_le ((1 / d : ℝ) • lowerPart x - (1 / d : ℝ) • (lowerPart x)ᵀ) (midS (gram B)),
    norm_sub_le ((1 / d : ℝ) • lowerPart x) ((1 / d : ℝ) • (lowerPart x)ᵀ)]

/-- `‖X‖² ≤ 5d`. -/
def goodX (d : ℕ) : Set (Fin d → Fin d → ℝ) := {x | ‖mat x‖ ^ 2 ≤ 5 * d}

lemma continuous_mat : Continuous (mat : (Fin d → Fin d → ℝ) → Mat) :=
  continuous_matrix fun i j => (continuous_apply i).comp (continuous_apply j)

lemma measurableSet_goodX : MeasurableSet (goodX d) :=
  (isClosed_le ((continuous_norm.comp continuous_mat).pow 2) continuous_const).measurableSet

/-- **Exponential moment of `‖σ∘W‖²`.** For `0 ≤ a ≤ d/6144`,
`E[exp(a‖σ∘W‖²); ‖X‖² ≤ 5d] ≤ 2 exp(43008 a)`. -/
theorem sig_sq_mgf (hd : 2 ≤ d) {a : ℝ} (ha : 0 ≤ a) (had : a ≤ d / 6144) :
    ∫⁻ x in goodX d, ex (a * ‖sig d ⊙ gram ((1 / √d : ℝ) • mat x)‖ ^ 2) ∂colLaw d
      ≤ 2 * ex (43008 * a) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpt : ∀ x ∈ goodX d, ex (a * ‖sig d ⊙ gram ((1 / √d : ℝ) • mat x)‖ ^ 2)
      ≤ ex (43008 * a) * (1 + ex (-(6 * d)) * ex (d * (‖lowerPart x‖ / d) ^ 2 / 768)) := by
    intro x hx
    set y := ‖lowerPart x‖ / d with hy
    have hy0 : 0 ≤ y := by positivity
    have h1 := sig_norm_le (by omega) hx
    set N := ‖sig d ⊙ gram ((1 / √d : ℝ) • mat x)‖
    have hN : N ^ 2 ≤ 8 * y ^ 2 + 450 := by
      have : N ^ 2 ≤ (2 * y + 15) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (2 * y - 15)]
    set p := a * 6144 / d with hp
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      rw [hp, div_le_one hd0]; linarith
    have hap : a = p * d / 6144 := by rw [hp]; field_simp
    set t := d * y ^ 2 / 768 - 6 * d with ht
    have h2 : a * N ^ 2 ≤ 43008 * a + p * t := by
      have h3 : a * N ^ 2 ≤ a * (8 * y ^ 2 + 450) := by gcongr
      have h4 : 0 ≤ p * d := by positivity
      have h5 : p * t = p * d * y ^ 2 / 768 - 6 * (p * d) := by rw [ht]; ring
      rw [h5]
      rw [hap] at h3 ⊢
      nlinarith
    have h6 : ex (p * t) ≤ 1 + ex t := by
      rcases le_total t 0 with h | h
      · exact (ex_mono (mul_nonpos_of_nonneg_of_nonpos hp0 h)).trans (by rw [ex_zero]; exact le_self_add)
      · exact (ex_mono (mul_le_of_le_one_left h hp1)).trans le_add_self
    calc _ ≤ ex (43008 * a) * ex (p * t) := by rw [← ex_add]; exact ex_mono h2
      _ ≤ ex (43008 * a) * (1 + ex t) := by gcongr
      _ = _ := by rw [← ex_add]; congr 4; rw [ht]; ring
  have hm : Measurable fun _ : Fin d → Fin d → ℝ => (1 : ℝ≥0∞) := measurable_const
  refine (setLIntegral_mono_ae' measurableSet_goodX (ae_of_all _ hpt)).trans ?_
  rw [lintegral_const_mul' _ _ (ex_ne_top _), lintegral_add_left hm,
    lintegral_const_mul' _ _ (ex_ne_top _), mul_comm]
  gcongr
  rw [setLIntegral_const, one_mul]
  refine (add_le_add (prob_le_one (μ := colLaw d) (s := goodX d)) ?_).trans
    (le_of_eq one_add_one_eq_two)
  refine (mul_le_mul_right (lowerPart_sq_mgf hd) _).trans ?_
  rw [← ex_add, neg_add_cancel, ex_zero]

end B301

#print axioms B301.sig_sq_mgf
