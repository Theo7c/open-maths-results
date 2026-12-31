import SwitchQ.Path

/-! # The long-run cost of the schedule -/

open Finset Real MeasureTheory
open scoped Classical

namespace SwitchQ

variable {n : ℕ}

lemma sum_ports (G : Fin n ⊕ Fin n → E n → ℝ) :
    ∑ v, deg (G v) v = ∑ e, (G (lf e) e + G (rt e) e) := by
  rw [Fintype.sum_sum_type, sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [deg, Sum.elim_inl, Sum.elim_inr]
  congr 1
  exact sum_comm

lemma sum_range_max (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (a b : ℕ) :
    ∑ i ∈ range (max a b), g i ≤ ∑ i ∈ range a, g i + ∑ i ∈ range b, g i := by
  have h1 : 0 ≤ ∑ i ∈ range a, g i := sum_nonneg fun i _ => hg i
  have h2 : 0 ≤ ∑ i ∈ range b, g i := sum_nonneg fun i _ => hg i
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

lemma sum_div_blocks (g : ℕ → ℝ) (b : ℕ) (hb : 0 < b) (T : ℕ) :
    ∑ t ∈ range (T * b), g (t / b) = b * ∑ τ ∈ range T, g τ := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [sum_congr rfl fun r hr => by
      rw [show (T * b + r) / b = T by
        rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt (mem_range.1 hr), add_zero]]]
    simp

namespace Src
variable {q : Par n} {lam : E n → ℝ} (c : Src q lam)

lemma int_nat {k : ℕ} {f : c.Om → ℕ} (h : Loc k f) : Integrable (fun ω => (f ω : ℝ)) c.Q :=
  c.int_loc (h.comp fun a : ℕ => (a : ℝ))

/-- The leading cost. -/
noncomputable def Z (q : Par n) : ℝ := n * q.K * q.Hb / q.ε

lemma Hb0 : 0 ≤ q.Hb := by have := q.L2; unfold Par.Hb; positivity
lemma Z0 : 0 ≤ Z q := div_nonneg (mul_nonneg (by positivity) Hb0) q.ε0.le

lemma ell_total : ∑ v, (∑ i ∈ range (q.jv v + 1), q.ell i) * q.s v ≤ 2 ^ 29 * Z q := by
  have h1 := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin n ⊕ Fin n))) => q.sum_ell_s v
  refine h1.trans ?_
  have h2 : ∀ v, 2 ^ 27 * q.K * q.Hb * q.s v ^ 2 / q.ε = (2 ^ 27 * q.K * q.Hb / q.ε) * q.s v ^ 2 :=
    fun v => by ring
  simp_rw [h2]
  rw [← mul_sum]
  have h3 : 0 ≤ 2 ^ 27 * q.K * q.Hb / q.ε := div_nonneg (mul_nonneg (by positivity) Hb0) q.ε0.le
  refine (mul_le_mul_of_nonneg_left q.sum_s_sq h3).trans (le_of_eq ?_)
  unfold Z; ring

lemma Ar_mean (v) : ∫ ω, ((deg (c.Ar 0 ω) v : ℕ) : ℝ) ∂c.Q ≤ 3 * q.b0 := by
  let D : c.Om → ℝ := fun ω => ∑ e with At v e, ((cnt (sT q) (q.b 0) ω e : ℝ) - q.b 0 * (c.ν e).real (sT q e))
  have hDloc : Loc (q.b 0) D := (c.Ar_loc 0).comp fun a =>
    ∑ e with At v e, ((a e : ℝ) - q.b 0 * (c.ν e).real (sT q e))
  have hD : ∫ ω, D ω ^ 2 ∂c.Q ≤ 4 * q.b 0 :=
    second_moment (by have := q.b2 0; linarith) (c.mgf_tot (q.b 0)) q.P0 _
      (by rw [← deg_eq, q.P1]) (c.int_loc (hDloc.comp (· ^ 2)))
  have hDe : ∀ ω, ((deg (c.Ar 0 ω) v : ℕ) : ℝ) = D ω + q.ρ * q.b 0 := by
    intro ω
    simp only [D]
    rw [sum_sub_distrib, ← mul_sum]
    have : ∑ e with At v e, (c.ν e).real (sT q e) = q.ρ := by
      have h2 : ∀ e, (c.ν e).real (sT q e) = q.ρ * q.P e := c.hT
      simp_rw [h2]
      rw [← mul_sum, ← deg_eq, q.P1, mul_one]
    rw [this, deg_cast, deg_eq, mul_comm q.ρ]; unfold Ar; ring
  have hb := q.bpos 0
  have hpt : ∀ ω, ((deg (c.Ar 0 ω) v : ℕ) : ℝ) ≤ (1 / (4 * q.b 0)) * D ω ^ 2 + 2 * q.b 0 := by
    intro ω
    rw [hDe]
    have h1 : q.ρ * q.b 0 ≤ q.b 0 := mul_le_of_le_one_left hb.le q.ρ_lt.le
    have h2 : D ω ≤ (1 / (4 * q.b 0)) * D ω ^ 2 + q.b 0 := by
      have : (1 / (4 * q.b 0)) * D ω ^ 2 + q.b 0 - D ω = (D ω - 2 * q.b 0) ^ 2 / (4 * q.b 0) := by
        field_simp; ring
      have h3 : 0 ≤ (D ω - 2 * q.b 0) ^ 2 / (4 * q.b 0) := by positivity
      linarith
    linarith
  have i1 := (c.int_loc (hDloc.comp (· ^ 2))).const_mul (1 / (4 * (q.b 0 : ℝ)))
  have h1 := integral_mono (c.int_nat ((c.Ar_loc 0).comp fun a => deg a v)) (i1.add (integrable_const _)) hpt
  refine h1.trans ?_
  have e3 : ∫ ω, ((fun ω : c.Om => ((1 / (4 * (q.b 0:ℝ))) * D ω ^ 2 : ℝ)) ω + 2 * (q.b 0 : ℝ)) ∂c.Q = _ :=
    integral_add i1 (integrable_const _)
  refine e3.le.trans ?_
  rw [integral_const_mul]
  have h4 : 1 / (4 * (q.b 0 : ℝ)) * ∫ ω, D ω ^ 2 ∂c.Q ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; exact hD
  have h5 := q.b0_two
  rw [q.b_zero] at *
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith

lemma Rv_mean' {j : ℕ} (hj : j ≤ q.m) (v) : ∫ ω, (c.Rv j ω v : ℝ) ∂c.Q ≤
    (if j = 0 then 3 * (q.b0 : ℝ) else 0) + 2 ^ 15 * (q.ell j * q.s v) := by
  have h0 : 0 ≤ q.ell j * q.s v := mul_nonneg (q.ell0 _) (q.s0 v)
  split_ifs with h
  · subst h
    have : ∀ ω, c.Rv 0 ω v = deg (c.Ar 0 ω) v := fun ω => rfl
    simp_rw [this]
    have := c.Ar_mean v; linarith
  · rw [zero_add]; exact c.Rv_mean (by omega) hj v

lemma f_le' {j : ℕ} (hj : j ≤ q.m) (v) : (c.f j v : ℝ) ≤
    (if j = 1 then 2 * (q.b0 : ℝ) else 0) + 2 ^ 15 * (q.ell j * q.s v) := by
  have h0 : 0 ≤ q.ell j * q.s v := mul_nonneg (q.ell0 _) (q.s0 v)
  rcases j with _ | _ | j
  · simp only [f]; norm_num; linarith
  · simp only [zero_add, if_true]
    have h1 := c.F_le hj v
    have h2 : c.f 1 v ≤ c.F 1 v := Nat.sub_le _ _
    have h3 : (c.f 1 v : ℝ) ≤ c.F 1 v := by exact_mod_cast h2
    have h4 : (q.b 1 : ℝ) = 2 * q.b0 := by rw [← q.b_zero]; exact q.b_succ' 0
    have h5 : q.ρ * q.b 1 ≤ q.b 1 := mul_le_of_le_one_left (q.bpos _).le q.ρ_lt.le
    simp only [zero_add] at h1 h0 ⊢
    linarith
  · rw [if_neg (by omega), zero_add]; exact c.f_le (by omega) hj v

lemma port_sum (a : ℕ) (B : ℝ) (hB : 0 ≤ B) : ∑ v, ∑ j ∈ range (q.jv v + 1),
    ((if j = a then B else 0) + 2 ^ 15 * (q.ell j * q.s v)) ≤ 2 * n * B + 2 ^ 44 * Z q := by
  have h1 : ∀ v, ∑ j ∈ range (q.jv v + 1), ((if j = a then B else 0) + 2 ^ 15 * (q.ell j * q.s v)) ≤
      B + 2 ^ 15 * ((∑ i ∈ range (q.jv v + 1), q.ell i) * q.s v) := by
    intro v
    rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_ite_eq']
    split_ifs <;> linarith
  refine (sum_le_sum fun v _ => h1 v).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have h2 := ell_total (q := q)
  have h3 : ∑ _v : Fin n ⊕ Fin n, B = 2 * n * B := by
    simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [h3]; linarith

lemma hier_mean (τ : ℕ) : ∫ ω, (sz (c.hier τ ω) : ℝ) ∂c.Q ≤ 2 * n * (3 * q.b0) + 2 ^ 44 * Z q := by
  let g : c.Om → ℕ → E n → ℝ := fun ω i e =>
    if τ / 2 ^ i % 2 = 1 then (c.R i (sh ((τ / 2 ^ i - 1) * q.b i) ω) e : ℝ) else 0
  let h : ℕ → Fin n ⊕ Fin n → c.Om → ℝ := fun i v ω =>
    if τ / 2 ^ i % 2 = 1 then (c.Rv i (sh ((τ / 2 ^ i - 1) * q.b i) ω) v : ℝ) else 0
  have hg0 : ∀ ω i e, 0 ≤ g ω i e := fun ω i e => by simp only [g]; split_ifs <;> positivity
  have hdeg : ∀ ω i v, deg (g ω i) v = h i v ω := by
    intro ω i v
    simp only [g, h]; split_ifs
    · unfold Rv; rw [deg_cast]
    · simp [deg_eq]
  have hloc : ∀ i v, Loc ((τ / 2 ^ i - 1) * q.b i + q.b i) (h i v) := by
    intro i v
    have h1 := ((c.Rv_loc i v).shift ((τ / 2 ^ i - 1) * q.b i)).comp fun a : ℕ =>
      if τ / 2 ^ i % 2 = 1 then (a : ℝ) else 0
    exact h1
  have hpt : ∀ ω, (sz (c.hier τ ω) : ℝ) ≤ ∑ v, ∑ i ∈ range (q.jv v + 1), h i v ω := by
    intro ω
    have e1 : (sz (c.hier τ ω) : ℝ) = ∑ e, ∑ i ∈ range (je q e), g ω i e := by
      unfold sz hier Hr; push_cast; rfl
    have h2 : ∀ e, ∑ i ∈ range (je q e), g ω i e ≤
        ∑ i ∈ range (q.jv (lf e) + 1), g ω i e + ∑ i ∈ range (q.jv (rt e) + 1), g ω i e := fun e =>
      (sum_range_max _ (fun i => hg0 ω i e) _ _).trans (add_le_add
        (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ _)) fun i _ _ => hg0 ω i e)
        (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ _)) fun i _ _ => hg0 ω i e))
    rw [e1]
    refine (sum_le_sum fun e _ => h2 e).trans (le_of_eq ?_)
    rw [← sum_ports fun v e => ∑ i ∈ range (q.jv v + 1), g ω i e]
    refine sum_congr rfl fun v _ => ?_
    rw [deg_eq, sum_comm]
    exact sum_congr rfl fun i _ => by rw [← deg_eq, hdeg]
  have hint : ∀ v, ∀ i, Integrable (h i v) c.Q := fun v i => c.int_loc (hloc i v)
  refine (integral_mono (c.int_nat ((c.hier_loc τ).comp sz)) (integrable_finset_sum _ fun v _ =>
    integrable_finset_sum _ fun i _ => hint v i) hpt).trans ?_
  rw [integral_finset_sum _ fun v _ => integrable_finset_sum _ fun i _ => hint v i]
  refine (sum_le_sum fun v _ => ?_).trans (port_sum 0 (3 * q.b0) (by positivity))
  rw [integral_finset_sum _ fun i _ => hint v i]
  refine sum_le_sum fun i hi => ?_
  have hi' : i ≤ q.m := by have := mem_range.1 hi; have := q.jv_le v; omega
  have h3 := c.Rv_mean' hi' v
  have h4 : 0 ≤ ∫ ω, (c.Rv i ω v : ℝ) ∂c.Q := integral_nonneg fun _ => Nat.cast_nonneg _
  simp only [h]
  split_ifs with hh h0 h0
  · have e2 := integral_sh c.ν (j := (τ / 2 ^ i - 1) * q.b i) ((c.Rv_loc i v).comp fun a : ℕ => (a:ℝ))
    rw [if_pos h0] at h3; exact e2.le.trans h3
  · have e2 := integral_sh c.ν (j := (τ / 2 ^ i - 1) * q.b i) ((c.Rv_loc i v).comp fun a : ℕ => (a:ℝ))
    rw [if_neg h0] at h3; exact e2.le.trans h3
  · rw [if_pos h0] at h3; simpa using h4.trans h3
  · rw [if_neg h0] at h3; simpa using h4.trans h3

lemma pend_le (τ : ℕ) (ω : c.Om) :
    (∑ e, ((c.W0 τ ω e : ℝ) + c.U0 τ ω e)) ≤ 2 * n * (2 * q.b0) + 2 ^ 44 * Z q := by
  let g : ℕ → E n → ℕ := fun j e => prv (c.nw ω) j (τ / 2 ^ j) e
  have hg : ∀ j e, ¬ j ≤ je q e → g j e = 0 := by
    intro j e hj; simp only [g, prv]; split_ifs
    · rfl
    · unfold nw; rw [if_neg hj]
  have hdeg : ∀ j v, deg (g j) v ≤ c.f j v := by
    intro j v; simp only [g, prv]; split_ifs
    · rw [deg_eq]; simp
    · exact c.nw_deg ω j _ v
  have h1 : ∀ e, c.W0 τ ω e + c.U0 τ ω e ≤ ∑ j ∈ range (max (q.jv (lf e) + 1) (q.jv (rt e) + 1)), g j e := by
    intro e
    have h := WW_le q.m (c.nw ω) q.m le_rfl τ e
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at h
    refine h.trans ?_
    rw [← sum_filter_add_sum_filter_not (Icc 0 q.m) (· ≤ je q e), sum_eq_zero (s := filter (fun j => ¬ j ≤ je q e) _)
      fun j hj => hg j e (mem_filter.1 hj).2, add_zero]
    refine sum_le_sum_of_subset fun j hj => ?_
    have := (mem_filter.1 hj).2
    unfold je at this
    rw [mem_range]; omega
  have h2 : ∑ e, ((c.W0 τ ω e : ℝ) + c.U0 τ ω e) ≤ ∑ v, ∑ j ∈ range (q.jv v + 1), ((deg (g j) v : ℕ) : ℝ) := by
    have h3 : ∀ e, (c.W0 τ ω e : ℝ) + c.U0 τ ω e ≤
        ∑ j ∈ range (q.jv (lf e) + 1), (g j e : ℝ) + ∑ j ∈ range (q.jv (rt e) + 1), (g j e : ℝ) := fun e => by
      refine le_trans ?_ (sum_range_max (fun j => (g j e : ℝ)) (fun _ => Nat.cast_nonneg _) _ _)
      exact_mod_cast h1 e
    refine (sum_le_sum fun e _ => h3 e).trans (le_of_eq ?_)
    rw [← sum_ports fun v e => ∑ j ∈ range (q.jv v + 1), (g j e : ℝ)]
    refine sum_congr rfl fun v _ => ?_
    rw [deg_eq, sum_comm]
    exact sum_congr rfl fun i _ => by rw [← deg_eq, deg_cast]
  refine h2.trans (le_trans (sum_le_sum fun v _ => sum_le_sum fun j hj => ?_)
    (port_sum 1 (2 * q.b0) (by positivity)))
  have hj' : j ≤ q.m := by have := mem_range.1 hj; have := q.jv_le v; omega
  exact (Nat.cast_le.2 (hdeg j v)).trans (c.f_le' hj' v)

/-! ## Clean-up -/

lemma fin_mono (v) {j : ℕ} (h : q.jv v ≤ j) (hj : j ≤ q.m) :
    2 ^ 23 * q.K * (q.ell j * q.s v) ≤ q.ε * q.b j := by
  have h1 := (q.fin_iff v (q.jv_le v)).1 (q.jv_spec v)
  have hK := q.K1'
  have hH := q.H2 hj
  have h2 : q.H j ≤ q.H (q.jv v) := by
    have : (q.jv v : ℝ) ≤ j := by exact_mod_cast h
    unfold Par.H; linarith
  have h3 : (q.b (q.jv v) : ℝ) ≤ q.b j := by
    unfold Par.b; exact_mod_cast Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h)
  have h4 : q.Fin' v j := by
    rw [q.fin_iff v hj]
    calc _ ≤ 2 ^ 46 * (q.K:ℝ) ^ 2 * q.H (q.jv v) * q.s v ^ 2 := by gcongr
      _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  unfold Par.Fin' at h4
  have h5 := mul_le_mul_of_nonneg_right h4 (sqrt_nonneg (q.b j : ℝ))
  have h6 : √(q.b j : ℝ) * √(q.b j) = q.b j := mul_self_sqrt (q.bpos j).le
  have h7 : q.ell j = √(q.H j) * √(q.b j) := by
    unfold Par.ell; rw [mul_comm (q.b j : ℝ), sqrt_mul (by linarith)]
  rw [mul_assoc q.ε, h6] at h5
  rw [h7]; linarith

lemma batch_deg (i : ℕ) (ω : c.Om) (v) : deg (c.batch i ω) v ≤
    if q.jv v ≤ q.m - i ∧ i ≤ q.m then c.Rv (q.m - i) ω v else 0 := by
  split_ifs with h
  · exact deg_mono_nat (fun e => by unfold batch; split_ifs; exacts [le_rfl, Nat.zero_le _]) v
  · rw [deg_eq]
    refine (sum_eq_zero fun e he => ?_).le
    have he := (mem_filter.1 he).2
    unfold batch
    refine if_neg fun hh => h ?_
    have : q.jv v ≤ je q e := by
      rcases he with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    omega

lemma CQ_cost (i T : ℕ) : ∑ τ ∈ range T, ∫ ω, (sz (c.CQ i τ ω) : ℝ) ∂c.Q ≤
    T * (2 ^ 35 * Z q + n * S0 q / 64) := by
  set J := q.m - i with hJ
  have hJm : J ≤ q.m := Nat.sub_le _ _
  have hK := q.K1'
  have hSp : (0:ℝ) < S0 q := by exact_mod_cast S0_pos (q := q)
  have hS := S0_ge (q := q)
  have hb0 : (0:ℝ) < q.b0 := by have := q.b0_two; linarith
  have hbJ : (q.b J : ℝ) = 2 ^ J * q.b0 := by unfold Par.b; push_cast; rfl
  have hp : (0:ℝ) < 2 ^ J := by positivity
  have hS' : q.ε * q.b0 ≤ 4 * q.K * S0 q := by
    rw [div_le_iff₀ (by linarith)] at hS; linarith
  have i1 : ∀ v, Integrable (fun ω => ((deg (c.batch i ω) v : ℕ) : ℝ)) c.Q := fun v =>
    c.int_nat ((c.batch_loc i).comp fun a => deg a v)
  have h1 : ∀ v, ∫ ω, ((deg (c.batch i ω) v : ℕ) : ℝ) ∂c.Q ≤ 2 ^ J * S0 q / 64 := by
    intro v
    by_cases h : q.jv v ≤ q.m - i ∧ i ≤ q.m
    · have h2 : ∀ ω, ((deg (c.batch i ω) v : ℕ) : ℝ) ≤ c.Rv J ω v := fun ω => by
        have := c.batch_deg i ω v; rw [if_pos h] at this; exact_mod_cast this
      refine (integral_mono (i1 v) (c.int_nat (c.Rv_loc J v)) h2).trans ?_
      refine (c.Rv_mean ((q.jv_pos v).trans h.1) hJm v).trans ?_
      have h3 := fin_mono v h.1 hJm
      rw [← hJ, hbJ] at h3
      have h4 : 2 ^ 23 * q.K * (q.ell J * q.s v) ≤ 2 ^ J * (4 * q.K * S0 q) := by
        refine h3.trans ?_
        have := mul_le_mul_of_nonneg_left hS' hp.le; linarith
      have h5 : q.K * (2 ^ 23 * (q.ell J * q.s v)) ≤ q.K * (4 * (2 ^ J * S0 q)) := by linarith
      have h6 := le_of_mul_le_mul_left h5 (by linarith)
      linarith
    · have h2 : ∀ ω, ((deg (c.batch i ω) v : ℕ) : ℝ) = 0 := fun ω => by
        have := c.batch_deg i ω v; rw [if_neg h] at this
        exact_mod_cast Nat.le_zero.1 this
      simp_rw [h2]; simp; positivity
  have h2 : 2 * ∑ v, ∫ ω, ((deg (c.batch i ω) v : ℕ) : ℝ) ^ 2 ∂c.Q ≤ 2 ^ 33 * n * (q.b J * q.Hb) := by
    have h3 : ∀ v, ∫ ω, ((deg (c.batch i ω) v : ℕ) : ℝ) ^ 2 ∂c.Q ≤ 2 ^ 30 * (q.b J * q.Hb) * q.s v ^ 2 := by
      intro v
      have hH := Hb0 (q := q)
      by_cases h : q.jv v ≤ q.m - i ∧ i ≤ q.m
      · have h2 : ∀ ω, ((deg (c.batch i ω) v : ℕ) : ℝ) ^ 2 ≤ (c.Rv J ω v : ℝ) ^ 2 := fun ω => by
          have := c.batch_deg i ω v; rw [if_pos h] at this
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast this) 2
        refine (integral_mono (c.int_loc ((c.batch_loc i).comp fun a => ((deg a v : ℕ) : ℝ) ^ 2))
          (c.int_loc ((c.Rv_loc J v).comp fun a : ℕ => (a : ℝ) ^ 2)) h2).trans ?_
        refine (c.Rv_sq ((q.jv_pos v).trans h.1) hJm v).trans ?_
        rw [mul_pow, q.ell_sq hJm, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (q.Hb_ge v h.1) (q.bpos _).le) (by norm_num)
      · have h2 : ∀ ω, ((deg (c.batch i ω) v : ℕ) : ℝ) ^ 2 = 0 := fun ω => by
          have := c.batch_deg i ω v; rw [if_neg h] at this
          have : deg (c.batch i ω) v = 0 := Nat.le_zero.1 this
          rw [this]; simp
        simp_rw [h2]; simp only [integral_zero]
        have := (q.bpos J).le; positivity
    have h4 := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin n ⊕ Fin n))) => h3 v
    rw [← mul_sum] at h4
    have h5 := mul_le_mul_of_nonneg_left q.sum_s_sq (mul_nonneg (by norm_num : (0:ℝ) ≤ 2 ^ 30)
      (mul_nonneg (q.bpos J).le (Hb0 (q := q))))
    linarith
  have h3 := clean_cost (b0 := q.b0) (S0 := S0 q) (J := J) (c.batch_loc i) c.ν S0_pos h1 h2 T
  refine h3.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg _))
  rw [hbJ, div_le_iff₀ (by positivity)]
  have hZ : q.ε * Z q = n * q.K * q.Hb := by unfold Z; rw [mul_div_cancel₀ _ q.ε0.ne']
  have h4 : 2 ^ 33 * n * (2 ^ J * q.b0 * q.Hb) * q.ε ≤ 2 ^ 35 * Z q * (2 ^ J * S0 q) * q.ε := by
    have h5 : 0 ≤ n * q.Hb * 2 ^ J := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) Hb0) hp.le
    have h6 := mul_le_mul_of_nonneg_left hS' h5
    calc _ = 2 ^ 33 * (n * q.Hb * 2 ^ J * (q.ε * q.b0)) := by ring
      _ ≤ 2 ^ 33 * (n * q.Hb * 2 ^ J * (4 * q.K * S0 q)) := by linarith
      _ = 2 ^ 35 * (n * q.K * q.Hb) * (2 ^ J * S0 q) := by ring
      _ = _ := by rw [← hZ]; ring
  exact le_of_mul_le_mul_right h4 q.ε0

/-- The bound for the long-run mean content. -/
noncomputable def Dt (q : Par n) : ℝ := 2 ^ 46 * q.K * Z q

lemma b0_Z : n * q.b0 ≤ 3 / 2 * Z q := by
  have h1 := q.b0_le
  have h2 := q.K1'
  have h3 := q.L2
  have h4 : 2 ≤ q.Hb := by unfold Par.Hb; linarith
  have hZ : q.ε * Z q = n * q.K * q.Hb := by unfold Z; rw [mul_div_cancel₀ _ q.ε0.ne']
  have hn := q.n1
  have h5 : q.ε * (n * q.b0) ≤ q.ε * (3 / 2 * Z q) := by
    have h6 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ n)
    have h7 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (by linarith : (0:ℝ) ≤ n) (by linarith : (0:ℝ) ≤ q.K))
    nlinarith
  exact le_of_mul_le_mul_left h5 q.ε0

/-- Mean content over base blocks. -/
lemma X_cost (T : ℕ) : ∑ τ ∈ range T, ∫ ω, ((sz (c.X τ ω) : ℝ) + sz (c.Ar 0 (sh (τ * q.b0) ω))) ∂c.Q ≤
    T * Dt q := by
  have iA := c.int_nat ((c.Ar_loc 0).comp sz)
  have hA : ∫ ω, (sz (c.Ar 0 ω) : ℝ) ∂c.Q ≤ 3 * (n * q.b0) := by
    have e1 : 2 * ∫ ω, (sz (c.Ar 0 ω) : ℝ) ∂c.Q = ∑ v, ∫ ω, ((deg (c.Ar 0 ω) v : ℕ) : ℝ) ∂c.Q := by
      rw [← integral_finset_sum _ fun v _ => c.int_nat ((c.Ar_loc 0).comp fun a => deg a v), ← integral_const_mul]
      congr 1; funext ω
      exact_mod_cast (sum_deg_nat (c.Ar 0 ω)).symm
    have h := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin n ⊕ Fin n))) => c.Ar_mean v
    rw [← e1] at h
    simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul] at h
    push_cast at h; linarith
  have h1 : ∀ τ, ∫ ω, ((sz (c.X τ ω) : ℝ) + sz (c.Ar 0 (sh (τ * q.b0) ω))) ∂c.Q ≤
      (13 * (n * q.b0) + 2 ^ 45 * Z q) + ∑ i ∈ range q.K, ∫ ω, (sz (c.CQ i τ ω) : ℝ) ∂c.Q := by
    intro τ
    have i1 := c.int_nat ((c.hier_loc τ).comp sz)
    have i2 : ∀ i, Integrable (fun ω => (sz (c.CQ i τ ω) : ℝ)) c.Q := fun i => c.int_nat ((c.CQ_loc i τ).comp sz)
    have i3 := integrable_finset_sum (range q.K) fun i _ => i2 i
    have i4 := c.int_nat (((c.Ar_loc 0).shift (τ * q.b0)).comp sz)
    have i5 := c.int_nat ((c.X_loc τ).comp sz)
    have e4 : ∫ ω, (sz (c.Ar 0 (sh (τ * q.b0) ω)) : ℝ) ∂c.Q = ∫ ω, (sz (c.Ar 0 ω) : ℝ) ∂c.Q :=
      integral_sh c.ν (f := fun ω => (sz (c.Ar 0 ω) : ℝ)) ((c.Ar_loc 0).comp fun a => (sz a : ℝ))
    rw [integral_add i5 i4, e4]
    have hpt : ∀ ω, (sz (c.X τ ω) : ℝ) ≤ (sz (c.hier τ ω) + ∑ i ∈ range q.K, (sz (c.CQ i τ ω) : ℝ)) +
        (2 * n * (2 * q.b0) + 2 ^ 44 * Z q) := by
      intro ω
      have h2 := c.pend_le τ ω
      have e5 : (sz (c.X τ ω) : ℝ) = sz (c.hier τ ω) + ∑ e, ((c.W0 τ ω e : ℝ) + c.U0 τ ω e) +
          ∑ i ∈ range q.K, (sz (c.CQ i τ ω) : ℝ) := by
        unfold sz X; push_cast
        rw [sum_add_distrib, sum_add_distrib, sum_comm (s := univ) (t := range q.K)]
      rw [e5]; linarith
    have i6 := i1.add i3
    have h3 := integral_mono i5 (i6.add (integrable_const _)) hpt
    have e6 : ∫ ω, (((fun ω => (sz (c.hier τ ω) : ℝ)) + fun ω => ∑ i ∈ range q.K, (sz (c.CQ i τ ω) : ℝ)) ω +
        (2 * n * (2 * q.b0) + 2 ^ 44 * Z q)) ∂c.Q = _ := integral_add i6 (integrable_const _)
    have e7 := integral_add i1 i3
    have h4 := h3.trans e6.le
    simp only [Pi.add_apply] at h4 e7
    rw [e7, integral_finset_sum _ fun i _ => i2 i] at h4
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h4
    have h5 := c.hier_mean τ
    linarith
  refine (sum_le_sum fun τ _ => h1 τ).trans ?_
  rw [sum_add_distrib, sum_comm]
  have h2 := sum_le_sum fun i (_ : i ∈ range q.K) => c.CQ_cost i T
  simp only [sum_const, card_range, nsmul_eq_mul] at h2 ⊢
  have hT : (0:ℝ) ≤ T := Nat.cast_nonneg _
  have hK := q.K1'
  have hZ := Z0 (q := q)
  have h3 := b0_Z (q := q)
  have h4 : (q.K:ℝ) * S0 q ≤ q.b0 := by
    have : q.K * S0 q ≤ q.b0 := le_trans (Nat.le_add_left _ _) slots
    exact_mod_cast this
  have h5 : (n:ℝ) * (q.K * S0 q) ≤ n * q.b0 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
  have h6 : Z q ≤ q.K * Z q := le_mul_of_one_le_left hZ hK
  have h7 : (13 * (n * q.b0) + 2 ^ 45 * Z q) + q.K * (2 ^ 35 * Z q + n * S0 q / 64) ≤ Dt q := by
    unfold Dt; nlinarith
  have h8 := mul_le_mul_of_nonneg_left h7 hT
  linarith

/-- The long-run cost of the causal schedule. -/
theorem causal_cost (T : ℕ) : ∑ t ∈ range T, ∫ ω, (tot (c.Qr t ω) : ℝ) ∂c.Q ≤ Dt q * T + Dt q * q.b0 := by
  have hb := b0_pos (q := q)
  let g : ℕ → ℝ := fun τ => ∫ ω, ((sz (c.X τ ω) : ℝ) + sz (c.Ar 0 (sh (τ * q.b0) ω))) ∂c.Q
  have i0 : ∀ τ, Integrable (fun ω => ((sz (c.X τ ω) : ℝ) + sz (c.Ar 0 (sh (τ * q.b0) ω)))) c.Q := fun τ =>
    (c.int_nat ((c.X_loc τ).comp sz)).add (c.int_nat (((c.Ar_loc 0).shift (τ * q.b0)).comp sz))
  have hg0 : ∀ τ, 0 ≤ g τ := fun τ => integral_nonneg fun ω => by positivity
  have h1 : ∀ t, ∫ ω, (tot (c.Qr t ω) : ℝ) ∂c.Q ≤ g (t / q.b0) := by
    intro t
    refine integral_mono (c.int_nat ((c.Qr_loc t).comp tot)) (i0 _) fun ω => ?_
    have : tot (c.Qr t ω) ≤ sz (c.X (t / q.b0) ω) + sz (c.Ar 0 (sh (t / q.b0 * q.b0) ω)) := by
      unfold tot sz
      rw [← sum_add_distrib]
      exact sum_le_sum fun e _ => (c.Qr_le t ω e).trans
        (c.Yb_le _ _ (Nat.mod_lt t hb).le ω e)
    have h := (Nat.cast_le (α := ℝ)).2 this
    rw [Nat.cast_add] at h; exact h
  set T' := T / q.b0 + 1 with hT'
  have h2 : T ≤ T' * q.b0 := by
    have := Nat.div_add_mod' T q.b0; have := Nat.mod_lt T hb; rw [hT', add_mul]; omega
  have h3 : T' * q.b0 ≤ T + q.b0 := by
    have := Nat.div_mul_le_self T q.b0; rw [hT', add_mul]; omega
  calc _ ≤ ∑ t ∈ range T, g (t / q.b0) := sum_le_sum fun t _ => h1 t
    _ ≤ ∑ t ∈ range (T' * q.b0), g (t / q.b0) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h2) fun t _ _ => hg0 _
    _ = q.b0 * ∑ τ ∈ range T', g τ := sum_div_blocks g _ hb _
    _ ≤ q.b0 * (T' * Dt q) := mul_le_mul_of_nonneg_left (c.X_cost T') (Nat.cast_nonneg _)
    _ = ((T' * q.b0 : ℕ) : ℝ) * Dt q := by push_cast; ring
    _ ≤ ((T + q.b0 : ℕ) : ℝ) * Dt q := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast h3) ?_
        exact mul_nonneg (by positivity) Z0
    _ = _ := by push_cast; ring

end Src
end SwitchQ
