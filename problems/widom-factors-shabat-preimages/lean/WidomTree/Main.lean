import WidomTree.CapE
import WidomTree.Affine

/-! Widom factors of polynomial preimages of a segment tend to `2`. `widom n E` is
`‖T_n‖_E / Cap(E)^n`, with `Cap` the usual logarithmic capacity `WidomJulia.logCap`. -/

open Set Filter Topology Polynomial MeasureTheory

namespace WidomTree
open WidomJulia

/-- `E_P = P⁻¹([a, b])`, with `[a, b]` the segment from `a` to `b` in the plane. -/
def preim (P : ℂ[X]) (a b : ℂ) : Set ℂ := {z | P.eval z ∈ segment ℝ a b}

/-- `[-2, 2]` is the set of the numbers `t + t⁻¹` with `|t| = 1`. -/
lemma mem_seg {w : ℂ} : w ∈ segment ℝ (-2 : ℂ) 2 ↔ ∃ t : ℂ, ‖t‖ = 1 ∧ w = t + t⁻¹ := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    set r := b - a with hr
    have hr1 : 0 ≤ 1 - r ^ 2 := by nlinarith
    have hs := Real.sq_sqrt hr1
    set s := Real.sqrt (1 - r ^ 2)
    have hn : Complex.normSq ⟨r, s⟩ = 1 := by rw [Complex.normSq_mk]; nlinarith
    have hn' : ‖(⟨r, s⟩ : ℂ)‖ = 1 := by
      have := Complex.sq_norm (⟨r, s⟩ : ℂ)
      rw [hn] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    refine ⟨⟨r, s⟩, hn', ?_⟩
    rw [Complex.inv_eq_conj hn']
    apply Complex.ext
    · simp [hr]; ring
    · simp
  · rintro ⟨t, ht, rfl⟩
    have h1 := Complex.abs_re_le_norm t
    rw [ht, abs_le] at h1
    refine ⟨(1 - t.re) / 2, (1 + t.re) / 2, by linarith, by linarith, by ring, ?_⟩
    rw [Complex.inv_eq_conj ht]
    apply Complex.ext
    · simp; ring
    · simp

lemma preim_eq (P : ℂ[X]) : preim P (-2) 2 = tree P := Set.ext fun _ => mem_seg

section
variable {P : ℂ[X]} (hP : P.Monic) (hN : 1 ≤ P.natDegree)
  (hc : ∀ c : ℂ, P.derivative.eval c = 0 → P.eval c ∈ segment ℝ (-2 : ℂ) 2)
include hP hN hc

lemma dat : Nonempty (Dat P) := exists_dat hP hN fun c h => mem_seg.1 (hc c h)

/-- The capacity is one. -/
theorem logCap_preim : logCap (preim P (-2) 2) = 1 := by
  obtain ⟨D⟩ := dat hP hN hc
  obtain ⟨B, -, hB⟩ := tree_bound hP hN
  rw [preim_eq, ← cap_eq_logCap (isBounded_iff_forall_norm_le.2 ⟨B, hB⟩)]
  exact D.cap_eq_one

/-- The least sup norms tend to two. -/
theorem chebNorm_preim :
    Tendsto (fun n => RUBIN55.chebNorm n (preim P (-2) 2)) atTop (𝓝 2) := by
  obtain ⟨D⟩ := dat hP hN hc
  rw [preim_eq, ENNReal.tendsto_atTop ENNReal.ofNat_ne_top]
  intro ε hε
  obtain ⟨r, hr0, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    have h1 : min ε 1 ≠ ⊤ := (min_lt_of_right_lt ENNReal.one_lt_top).ne
    exact ⟨(min ε 1).toReal, ENNReal.toReal_pos (lt_min hε one_pos).ne' h1,
      (ENNReal.ofReal_toReal h1).le.trans (min_le_left _ _)⟩
  obtain ⟨n1, h1⟩ := D.lower hr0
  obtain ⟨n2, h2⟩ := D.upper (half_pos hr0)
  refine ⟨n1 + n2, fun n hn => ⟨?_, ?_⟩⟩
  · refine (tsub_le_tsub_left hrε _).trans ?_
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_sub _ hr0.le]
    refine le_iInf fun Q => le_iInf fun hQ => le_iInf fun hQn => ?_
    set S := ⨆ z ∈ tree P, ‖Q.eval z‖ₑ with hS
    by_cases hSt : S = ⊤
    · rw [hSt]; exact le_top
    refine ENNReal.ofReal_le_of_le_toReal (h1 Q S.toReal hQ (by omega) fun z t ht hz => ?_)
    have h3 : ‖Q.eval z‖ₑ ≤ S := le_iSup₂ (f := fun z (_ : z ∈ tree P) => ‖Q.eval z‖ₑ) z ⟨t, ht, hz⟩
    have h4 := ENNReal.toReal_mono hSt h3
    rwa [toReal_enorm] at h4
  · obtain ⟨Q, hQ, hQn, hQb⟩ := h2 n (by omega)
    refine iInf_le_of_le Q (iInf_le_of_le hQ (iInf_le_of_le hQn (iSup₂_le ?_)))
    rintro z ⟨t, ht, hz⟩
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (hQb z t ht hz)).trans ?_
    rw [show 2 * (1 + r / 2) = 2 + r by ring, ENNReal.ofReal_add zero_le_two hr0.le]
    refine add_le_add (by simp) hrε

/-- **Critical values anywhere in `[-2, 2]`.** -/
theorem widom_preim : Tendsto (fun n => widom n (preim P (-2) 2)) atTop (𝓝 2) := by
  have h : (fun n => widom n (preim P (-2) 2)) = fun n => RUBIN55.chebNorm n (preim P (-2) 2) :=
    funext fun n => by rw [widom, logCap_preim hP hN hc, one_pow, div_one]
  rw [h]; exact chebNorm_preim hP hN hc

end

/-- **Conjecture 1 of arXiv:2312.12992.** `P` is a monic Shabat polynomial with critical values in
`{-2, 2}` and `E_P = P⁻¹([-2, 2])`; then `W_n(E_P) → 2`. -/
theorem shabat {P : ℂ[X]} (hP : P.Monic) (hN : 1 ≤ P.natDegree)
    (hc : ∀ c : ℂ, P.derivative.eval c = 0 → P.eval c = -2 ∨ P.eval c = 2) :
    Tendsto (fun n => widom n (preim P (-2) 2)) atTop (𝓝 2) :=
  widom_preim hP hN fun c h => by
    rcases hc c h with h | h <;> rw [h]
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- **A general segment.** `P` is any nonconstant polynomial whose critical values lie in the
segment from `a` to `b`, `a ≠ b`. With critical values in `{a, b}` this is the statement of the
journal version. -/
theorem widom_segment {P : ℂ[X]} (hN : 1 ≤ P.natDegree) {a b : ℂ} (hab : a ≠ b)
    (hc : ∀ c : ℂ, P.derivative.eval c = 0 → P.eval c ∈ segment ℝ a b) :
    Tendsto (fun n => widom n (preim P a b)) atTop (𝓝 2) := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  set κ : ℂ := 4 / (b - a) with hκ
  set d : ℂ := -(2 * (a + b)) / (b - a) with hd
  have hκ0 : κ ≠ 0 := div_ne_zero (by norm_num) hba
  have hseg : ∀ w : ℂ, κ * w + d ∈ segment ℝ (-2 : ℂ) 2 ↔ w ∈ segment ℝ a b := fun w => by
    have key : ∀ s t : ℝ, s + t = 1 → κ * (s • a + t • b) + d = s • (-2 : ℂ) + t • (2 : ℂ) :=
      fun s t hst => by
        have hs : (s : ℂ) = 1 - t := by
          rw [eq_sub_iff_add_eq]; exact_mod_cast hst
        simp only [Complex.real_smul, hκ, hd, hs]
        field_simp
        ring
    constructor
    · rintro ⟨s, t, hs, ht, hst, h⟩
      refine ⟨s, t, hs, ht, hst, ?_⟩
      rw [← key s t hst] at h
      exact mul_left_cancel₀ hκ0 (add_right_cancel h)
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨s, t, hs, ht, hst, (key s t hst).symm⟩
  have hP0 : P ≠ 0 := by rintro rfl; simp at hN
  have hl0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (κ * P.leadingCoeff) (by omega : 0 < P.natDegree)
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hα
    exact mul_ne_zero hκ0 hl0 hα.symm
  set R : ℂ[X] := C κ * P.comp (C α⁻¹ * X) with hR
  set Q : ℂ[X] := R + C d with hQ
  have hRd : R.natDegree = P.natDegree := by
    rw [hR, natDegree_C_mul hκ0, natDegree_comp, natDegree_C_mul_X _ (inv_ne_zero hα0), mul_one]
  have hQd : Q.natDegree = P.natDegree := by rw [hQ, natDegree_add_C, hRd]
  have hQm : Q.Monic := by
    rw [Monic, leadingCoeff, hQd, hQ, coeff_add, coeff_C_of_ne_zero (by omega), add_zero, hR,
      coeff_C_mul, comp_C_mul_X_coeff, ← leadingCoeff, ← mul_assoc, ← hα, ← mul_pow,
      mul_inv_cancel₀ hα0, one_pow]
  have hQe : ∀ z, Q.eval z = κ * P.eval (α⁻¹ * z) + d := fun z => by simp [hQ, hR]
  have hQc : ∀ c : ℂ, Q.derivative.eval c = 0 → Q.eval c ∈ segment ℝ (-2 : ℂ) 2 := fun c h => by
    rw [hQe, hseg]
    refine hc _ ?_
    have h1 : Q.derivative.eval c = κ * (α⁻¹ * P.derivative.eval (α⁻¹ * c)) := by
      simp [hQ, hR, derivative_comp]
    rw [h1] at h
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hκ0)).resolve_left (inv_ne_zero hα0)
  have hmem : ∀ z, z ∈ preim Q (-2) 2 ↔ α⁻¹ * z ∈ preim P a b := fun z => by
    simp only [preim, mem_ofPred_eq, hQe, hseg]
  have e1 : aff α⁻¹ 0 '' preim Q (-2) 2 = preim P a b := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simp only [aff, add_zero]; exact (hmem w).1 hw
    · intro hz
      refine ⟨α * z, (hmem _).2 (by rwa [inv_mul_cancel_left₀ hα0]), ?_⟩
      simp only [aff, add_zero, inv_mul_cancel_left₀ hα0]
  have e2 : aff α 0 '' preim P a b = preim Q (-2) 2 := by
    rw [← e1, ← image_comp]
    have : aff α 0 ∘ aff α⁻¹ 0 = id := funext fun z => by
      simp only [aff, Function.comp, add_zero, mul_inv_cancel_left₀ hα0, id]
    rw [this, image_id]
  have hQ1 : 1 ≤ Q.natDegree := by omega
  have b1 : Bornology.IsBounded (preim Q (-2) 2) := by
    obtain ⟨B, -, hB⟩ := tree_bound hQm hQ1
    rw [preim_eq]; exact isBounded_iff_forall_norm_le.2 ⟨B, hB⟩
  have b2 : Bornology.IsBounded (preim P a b) := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 b1
    refine isBounded_iff_forall_norm_le.2 ⟨‖α⁻¹‖ * B, ?_⟩
    rw [← e1]
    rintro _ ⟨w, hw, rfl⟩
    simp only [aff, add_zero, norm_mul]
    exact mul_le_mul_of_nonneg_left (hB w hw) (norm_nonneg _)
  have heq : ∀ n, widom n (preim P a b) = widom n (preim Q (-2) 2) := fun n => by
    refine le_antisymm ?_ ?_
    · have := widom_aff_le (β := 0) (inv_ne_zero hα0) b1 n
      rwa [e1] at this
    · have := widom_aff_le (β := 0) hα0 b2 n
      rwa [e2] at this
  simp only [heq]
  exact widom_preim hQm hQ1 hQc

/-! The hypotheses are satisfied by real examples, and the capacity is the usual one. -/

/-- The star with three arms, `P = z³ - 2`: one critical value, `-2`. -/
example : Tendsto (fun n => widom n (preim (X ^ 3 - C 2) (-2) 2)) atTop (𝓝 2) := by
  refine shabat (monic_X_pow_sub_C 2 (by norm_num)) (by rw [natDegree_X_pow_sub_C]; norm_num) ?_
  intro c h
  have h0 : c = 0 := by
    have h1 : (3 : ℂ) * c ^ 2 = 0 := by
      have h2 : (2 + 1 : ℂ) * c ^ 2 = 0 := by simpa [-mul_eq_zero] using h
      linear_combination h2
    simpa using h1
  left; simp [h0]

/-- `P = z³ - 3z`, with both critical values `-2` and `2`. -/
example : Tendsto (fun n => widom n (preim (X ^ 3 - 3 * X) (-2) 2)) atTop (𝓝 2) := by
  have hd : (X ^ 3 - 3 * X : ℂ[X]).natDegree = 3 := by compute_degree!
  refine shabat (by monicity!) (by rw [hd]; norm_num) ?_
  intro c h
  have h0 : (c - 1) * (c + 1) = 0 := by
    have h1 : (2 + 1) * c ^ 2 - 3 = 0 := by simpa using h
    linear_combination h1 / 3
  rcases mul_eq_zero.1 h0 with h1 | h1
  · left; rw [sub_eq_zero.1 h1]; norm_num
  · right; rw [eq_neg_of_add_eq_zero_left h1]; norm_num

/-- The preimages are never empty. -/
example (P : ℂ[X]) (hN : 1 ≤ P.natDegree) (a b : ℂ) : (preim P a b).Nonempty := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eval₂_eq_zero (RingHom.id ℂ) (P - C a) (by
    rw [degree_sub_C (natDegree_pos_iff_degree_pos.1 hN)]
    exact (natDegree_pos_iff_degree_pos.1 hN).ne')
  refine ⟨z, ?_⟩
  have : P.eval z = a := by simpa [eval₂_id, sub_eq_zero] using hz
  rw [preim, mem_ofPred_eq, this]; exact left_mem_segment ℝ _ _

end WidomTree

#print axioms WidomTree.shabat
#print axioms WidomTree.widom_preim
#print axioms WidomTree.widom_segment
#print axioms WidomTree.logCap_preim
#print axioms WidomTree.chebNorm_preim
