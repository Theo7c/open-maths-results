import SwitchQ.Defs

/-! # From a causal policy to a stationary Markov policy (section 8 of the written proof)

The vanishing-discount argument. Limits are taken along an ultrafilter instead of subsequences. -/

open scoped BigOperators ENNReal
open Filter Topology Finset

namespace SwitchQ

variable {n : ℕ} {lam : E n → ℝ}

lemma arr_sum (h : IsRate lam) : ∑ A, arr lam A = 1 := by
  classical
  have h1 := Finset.prod_add (fun e => ENNReal.ofReal (lam e)) (fun e => ENNReal.ofReal (1 - lam e))
    (univ : Finset (E n))
  have h2 : ∏ e : E n, (ENNReal.ofReal (lam e) + ENNReal.ofReal (1 - lam e)) = 1 := by
    refine prod_eq_one fun e _ => ?_
    rw [← ENNReal.ofReal_add (h e).1 (by linarith [(h e).2])]; simp
  rw [h2] at h1
  rw [h1, powerset_univ]
  refine sum_congr rfl fun A _ => ?_
  unfold arr
  rw [prod_ite]
  congr 1
  · congr 1; ext; simp
  · congr 1; ext; simp

lemma arr_ne_top (A : Finset (E n)) : arr lam A ≠ ∞ := by
  refine ENNReal.prod_ne_top fun e _ => ?_
  split_ifs <;> exact ENNReal.ofReal_ne_top

lemma ex_mono {x : St n} {M : Finset (E n)} {g g' : St n → ℝ≥0∞} (h : ∀ y, g y ≤ g' y) :
    ex lam x M g ≤ ex lam x M g' := sum_le_sum fun _ _ => mul_le_mul_right (h _) _

lemma ex_const (h : IsRate lam) (x : St n) (M : Finset (E n)) (c : ℝ≥0∞) :
    ex lam x M (fun _ => c) = c := by
  unfold ex; rw [← sum_mul, arr_sum h, one_mul]

lemma ex_add (x : St n) (M : Finset (E n)) (g g' : St n → ℝ≥0∞) :
    ex lam x M (fun y => g y + g' y) = ex lam x M g + ex lam x M g' := by
  unfold ex; simp_rw [mul_add]; exact sum_add_distrib

lemma ex_mul (x : St n) (M : Finset (E n)) (c : ℝ≥0∞) (g : St n → ℝ≥0∞) :
    ex lam x M (fun y => c * g y) = c * ex lam x M g := by
  unfold ex; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma ex_tendsto {κ : Type} {l : Filter κ} {x : St n} {M : Finset (E n)} {g : κ → St n → ℝ≥0∞}
    {g' : St n → ℝ≥0∞} (h : ∀ y, Tendsto (fun k => g k y) l (𝓝 (g' y))) :
    Tendsto (fun k => ex lam x M (g k)) l (𝓝 (ex lam x M g')) :=
  tendsto_finset_sum _ fun A _ => ENNReal.Tendsto.const_mul (h _) (Or.inr (arr_ne_top A))

lemma tsum_trans (π : Policy n) (x : St n) (g : St n → ℝ≥0∞) :
    ∑' y, trans lam π x y * g y = ex lam x (π.1 x) g := by
  classical
  unfold trans ex
  simp_rw [sum_mul]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine sum_congr rfl fun A _ => ?_
  rw [tsum_eq_single (next x (π.1 x) A)]
  · simp
  · intro y hy; simp [hy.symm]

/-- Matchings. -/
abbrev Act (n : ℕ) := {M : Finset (E n) // IsMatching M}

instance : Nonempty (Act n) := ⟨⟨∅, fun e he => by simp at he⟩⟩
noncomputable instance : Fintype (Act n) := by classical exact Fintype.ofFinite _

open Classical in
/-- Replace a matching that serves nothing by one that serves a waiting packet, if there is one. -/
noncomputable def fixM (x : St n) (M : Finset (E n)) : Finset (E n) :=
  if ∃ e ∈ M, x e ≠ 0 then M else if h : ∃ e, x e ≠ 0 then {h.choose} else M

lemma fixM_match (x : St n) {M : Finset (E n)} (h : IsMatching M) : IsMatching (fixM x M) := by
  unfold fixM
  split_ifs
  · exact h
  · intro e he e' he' _
    rw [mem_singleton] at he he'; rw [he, he']
  · exact h

lemma fixM_serves (x : St n) (M : Finset (E n)) (hx : x ≠ 0) : ∃ e ∈ fixM x M, x e ≠ 0 := by
  have : ∃ e, x e ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  unfold fixM
  split_ifs with h
  · exact h
  · exact ⟨_, mem_singleton_self _, this.choose_spec⟩

lemma fixM_le (x : St n) (M : Finset (E n)) (e : E n) :
    (x e - if e ∈ fixM x M then 1 else 0) ≤ x e - if e ∈ M then 1 else 0 := by
  by_cases h : ∃ e ∈ M, x e ≠ 0
  · unfold fixM; rw [if_pos h]
  · push Not at h
    by_cases he : e ∈ M
    · rw [h e he]; simp
    · simp [he]

/-- Discounted value iteration. -/
noncomputable def vi (lam : E n → ℝ) (α : ℝ≥0∞) : ℕ → St n → ℝ≥0∞
  | 0, _ => 0
  | k + 1, x => tot x + α * ⨅ a : Act n, ex lam x (fixM x a.1) (vi lam α k)

lemma vi_mono (α : ℝ≥0∞) (x : St n) : Monotone fun k => vi lam α k x := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k generalizing x with
  | zero => exact bot_le
  | succ k ih =>
    simp only [vi]
    gcongr with a
    exact ex_mono fun y => ih y

lemma exists_opt {α : ℝ≥0∞} (hα : α ≠ ∞) (x : St n) :
    ∃ a : Act n, tot x + α * ex lam x (fixM x a.1) (fun y => ⨆ k, vi lam α k y) ≤ ⨆ k, vi lam α k x := by
  by_contra h
  push Not at h
  have h1 : ∀ a : Act n, ∀ᶠ k in atTop, ⨆ k, vi lam α k x <
      tot x + α * ex lam x (fixM x a.1) (vi lam α k) := by
    intro a
    have : Tendsto (fun k => tot x + α * ex lam x (fixM x a.1) (vi lam α k)) atTop
        (𝓝 (tot x + α * ex lam x (fixM x a.1) (fun y => ⨆ k, vi lam α k y))) :=
      Tendsto.const_add _ (ENNReal.Tendsto.const_mul
        (ex_tendsto fun y => tendsto_atTop_iSup (vi_mono α y)) (Or.inr hα))
    exact this.eventually (lt_mem_nhds (h a))
  obtain ⟨k, hk⟩ := (eventually_all.2 h1).exists
  obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite
    (f := fun a : Act n => ex lam x (fixM x a.1) (vi lam α k))
  have h2 := hk a
  rw [show ex lam x (fixM x a.1) (vi lam α k) = _ from ha] at h2
  exact absurd (le_iSup (fun k => vi lam α k x) (k + 1)) (not_le.2 h2)

/-- The law of the chain at time `t`, started empty. -/
noncomputable def law (lam : E n → ℝ) (π : Policy n) : ℕ → St n → ℝ≥0∞
  | 0, y => if y = 0 then 1 else 0
  | t + 1, y => ∑' x, law lam π t x * trans lam π x y

lemma law_succ (π : Policy n) (t : ℕ) (g : St n → ℝ≥0∞) :
    ∑' x, law lam π (t+1) x * g x = ∑' x, law lam π t x * ex lam x (π.1 x) g := by
  simp only [law]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [← tsum_trans, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => by ring

lemma law_sum (h : IsRate lam) (π : Policy n) (t : ℕ) : ∑' x, law lam π t x = 1 := by
  induction t with
  | zero => simp [law]
  | succ t ih =>
    have := law_succ (lam := lam) π t (fun _ => 1)
    simp_rw [ex_const h, mul_one] at this
    rw [this, ih]

/-- Discounted cost over a finite horizon. -/
noncomputable def cst (lam : E n → ℝ) (α : ℝ≥0∞) (π : Policy n) : ℕ → St n → ℝ≥0∞
  | 0, _ => 0
  | k + 1, x => tot x + α * ex lam x (π.1 x) (cst lam α π k)

lemma cst_eq (α : ℝ≥0∞) (π : Policy n) (k t : ℕ) :
    ∑' x, law lam π t x * cst lam α π k x =
      ∑ i ∈ range k, α ^ i * ∑' x, law lam π (t + i) x * tot x := by
  induction k generalizing t with
  | zero => simp [cst]
  | succ k ih =>
    rw [sum_range_succ']
    simp only [cst, mul_add]
    rw [ENNReal.tsum_add, add_comm]
    congr 1
    · have : ∀ x, law lam π t x * (α * ex lam x (π.1 x) (cst lam α π k)) =
          α * (law lam π t x * ex lam x (π.1 x) (cst lam α π k)) := fun x => by ring
      simp_rw [this]
      rw [ENNReal.tsum_mul_left, ← law_succ, ih, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show t + 1 + i = t + (i + 1) by ring]; ring
    · simp

/-- One discounted step of the argument: a policy whose normalised discounted occupation measure has
small cost, given a causal policy described by the joint laws `q t` of state and action. -/
lemma discounted (h : IsRate lam) {α : ℝ≥0∞} (hα : α < 1) (q : ℕ → St n × Act n → ℝ≥0∞)
    (h0 : ∀ g : St n → ℝ≥0∞, ∑' p, q 0 p * g p.1 = g 0)
    (hs : ∀ t, ∀ g : St n → ℝ≥0∞, ∑' p, q (t+1) p * g p.1 =
      ∑' p, q t p * ex lam p.1 (fixM p.1 p.2.1) g) :
    ∃ (π : Policy n) (ν : St n → ℝ≥0∞), (∀ x ≠ 0, ∃ e ∈ π.1 x, x e ≠ 0) ∧ ∑' x, ν x = 1 ∧
      (∀ y, ν y = (1 - α) * (if y = 0 then 1 else 0) + α * ∑' x, ν x * trans lam π x y) ∧
      meanQ ν ≤ (1 - α) * ∑' t, α ^ t * ∑' p, q t p * tot p.1 := by
  have hα' : α ≠ ∞ := (hα.trans ENNReal.one_lt_top).ne
  choose a ha using exists_opt (lam := lam) (n := n) hα'
  let π : Policy n := ⟨fun x => fixM x (a x).1, fun x => fixM_match x (a x).2⟩
  have h1α : (1 - α) * (1 - α)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (tsub_pos_of_lt hα).ne' (ENNReal.sub_ne_top ENNReal.one_ne_top)
  refine ⟨π, fun x => (1 - α) * ∑' t, α ^ t * law lam π t x, fun x hx => fixM_serves x _ hx,
    ?_, ?_, ?_⟩
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, law_sum h, mul_one]
    rw [ENNReal.tsum_geometric, h1α]
  · intro y
    change (1 - α) * ∑' t, α ^ t * law lam π t y = _ + α * ∑' x, (1 - α) *
      (∑' t, α ^ t * law lam π t x) * trans lam π x y
    rw [tsum_eq_zero_add' ENNReal.summable]
    have : ∀ x, (1 - α) * (∑' t, α ^ t * law lam π t x) * trans lam π x y =
        (1 - α) * ∑' t, α ^ t * (law lam π t x * trans lam π x y) := by
      intro x
      rw [mul_assoc, ← ENNReal.tsum_mul_right]
      simp_rw [mul_assoc]
    simp_rw [this]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    simp only [law, pow_zero, one_mul, mul_add]
    congr 1
    rw [← mul_assoc, mul_comm α, mul_assoc, ← ENNReal.tsum_mul_left (a := α)]
    congr 1
    exact tsum_congr fun t => by rw [pow_succ]; ring
  · -- cost of `π` is at most the value, which is at most the cost of the causal policy
    have hc : ∀ k x, cst lam α π k x ≤ ⨆ k, vi lam α k x := by
      intro k
      induction k with
      | zero => intro x; exact bot_le
      | succ k ih =>
        intro x
        refine le_trans ?_ (ha x)
        simp only [cst]
        gcongr
        exact ex_mono ih
    have hv : ∀ k t, ∑' p, q t p * vi lam α k p.1 ≤
        ∑ i ∈ range k, α ^ i * ∑' p, q (t + i) p * tot p.1 := by
      intro k
      induction k with
      | zero => intro t; simp [vi]
      | succ k ih =>
        intro t
        calc _ ≤ ∑' p, (q t p * tot p.1 + α * (q t p * ex lam p.1 (fixM p.1 p.2.1) (vi lam α k))) := by
              refine ENNReal.tsum_le_tsum fun p => ?_
              simp only [vi, mul_add]
              rw [mul_left_comm]
              gcongr
              exact iInf_le _ p.2
          _ = ∑' p, q t p * tot p.1 + α * ∑' p, q (t+1) p * vi lam α k p.1 := by
              rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, hs]
          _ ≤ ∑' p, q t p * tot p.1 +
                α * ∑ i ∈ range k, α ^ i * ∑' p, q (t + 1 + i) p * tot p.1 := by
              gcongr; exact ih (t+1)
          _ = _ := by
              rw [sum_range_succ', mul_sum, add_comm]
              congr 1
              · refine sum_congr rfl fun i _ => ?_
                rw [show t + 1 + i = t + (i + 1) by ring]; ring
              · simp
    unfold meanQ
    have : ∀ x, (1 - α) * (∑' t, α ^ t * law lam π t x) * (tot x : ℝ≥0∞) =
        (1 - α) * ∑' t, α ^ t * (law lam π t x * tot x) := by
      intro x
      rw [mul_assoc, ← ENNReal.tsum_mul_right]
      simp_rw [mul_assoc]
    simp_rw [this]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    gcongr (1 - α) * ?_
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun k => ?_
    have e1 := cst_eq (lam := lam) α π k 0
    simp only [zero_add] at e1
    rw [← e1]
    have e2 : ∑' x, law lam π 0 x * cst lam α π k x = cst lam α π k 0 := by
      rw [tsum_eq_single 0]
      · simp [law]
      · intro y hy; simp [law, hy]
    rw [e2]
    refine (hc k 0).trans (iSup_le fun j => ?_)
    have e3 := hv j 0
    rw [h0] at e3
    simp only [zero_add] at e3
    exact e3.trans (ENNReal.sum_le_tsum _)

/-- Abel summation. -/
lemma abel (c : ℕ → ℝ) (B K : ℝ) (hB : 0 ≤ B) (hc : ∀ T : ℕ, ∑ t ∈ range T, c t ≤ B * T + K)
    (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (T : ℕ) :
    ∑ t ∈ range T, r ^ t * c t ≤ B * ∑ t ∈ range T, r ^ t + K := by
  have : ∑ t ∈ range T, r ^ t * c t + r ^ T * (B * T + K - ∑ t ∈ range T, c t) ≤
      B * ∑ t ∈ range T, r ^ t + K := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, sum_range_succ (fun t => r ^ t)]
      have h2 := hc (T+1)
      have h3 : r ^ (T+1) ≤ r ^ T := pow_le_pow_of_le_one h0 h1 (Nat.le_succ T)
      have h4 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 h2)
      have h5 : ∑ t ∈ range (T+1), c t = ∑ t ∈ range T, c t + c T := sum_range_succ _ _
      rw [h5] at h4 ⊢
      push_cast at h4 ⊢
      nlinarith
  have h2 := mul_nonneg (pow_nonneg h0 T) (sub_nonneg.2 (hc T))
  linarith

lemma discounted_cost (c : ℕ → ℝ≥0∞) (B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hc : ∀ T : ℕ, ∑ t ∈ range T, c t ≤ ENNReal.ofReal (B * T + K)) {α : ℝ≥0∞} (hα : α < 1) :
    (1 - α) * ∑' t, α ^ t * c t ≤ ENNReal.ofReal B + (1 - α) * ENNReal.ofReal K := by
  have hα' : α ≠ ∞ := (hα.trans ENNReal.one_lt_top).ne
  have hfin : ∀ t, c t ≠ ∞ := fun t => ((single_le_sum (f := c) (fun _ _ => bot_le)
    (self_mem_range_succ t)).trans (hc (t+1))).trans_lt ENNReal.ofReal_lt_top |>.ne
  have h1α : (1 - α) * (1 - α)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (tsub_pos_of_lt hα).ne' (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have key : ∑' t, α ^ t * c t ≤ ENNReal.ofReal B * (1 - α)⁻¹ + ENNReal.ofReal K := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun T => ?_
    have h1 := abel (fun t => (c t).toReal) B K hB (fun T => by
      rw [← ENNReal.toReal_sum fun t _ => hfin t]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hc T)) α.toReal ENNReal.toReal_nonneg
      (by have := ENNReal.toReal_mono ENNReal.one_ne_top hα.le; simpa using this) T
    have h2 : ∑ t ∈ range T, α ^ t * c t =
        ENNReal.ofReal (∑ t ∈ range T, α.toReal ^ t * (c t).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun t _ => by positivity]
      refine sum_congr rfl fun t _ => ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hfin t),
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hα']
    rw [h2]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_add (by positivity) hK, ENNReal.ofReal_mul hB,
      ENNReal.ofReal_sum_of_nonneg fun t _ => by positivity]
    gcongr
    rw [← ENNReal.tsum_geometric]
    refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (range T))
    refine sum_congr rfl fun t _ => ?_
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hα']
  calc _ ≤ (1 - α) * (ENNReal.ofReal B * (1 - α)⁻¹ + ENNReal.ofReal K) := by gcongr
    _ = ENNReal.ofReal B * ((1 - α) * (1 - α)⁻¹) + (1 - α) * ENNReal.ofReal K := by ring
    _ = _ := by rw [h1α, mul_one]

lemma trans_eq_zero (π : Policy n) {x y : St n} (h : ¬ ∀ e, x e ≤ y e + 1) : trans lam π x y = 0 := by
  classical
  unfold trans ex
  refine sum_eq_zero fun A _ => ?_
  have h1 : next x (π.1 x) A ≠ y := by
    rintro rfl
    refine h fun e => ?_
    unfold next; split_ifs <;> omega
  exact (congrArg _ (if_neg h1)).trans (mul_zero _)

/-- From a causal policy with average cost `B` to a stationary Markov policy with a stationary
distribution of mean cost at most `B`. The policy serves a packet whenever there is one. -/
theorem exists_stationary (h : IsRate lam) (q : ℕ → St n × Act n → ℝ≥0∞)
    (h0 : ∀ g : St n → ℝ≥0∞, ∑' p, q 0 p * g p.1 = g 0)
    (hs : ∀ t, ∀ g : St n → ℝ≥0∞, ∑' p, q (t+1) p * g p.1 =
      ∑' p, q t p * ex lam p.1 (fixM p.1 p.2.1) g) (B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hc : ∀ T : ℕ, ∑ t ∈ range T, ∑' p, q t p * tot p.1 ≤ ENNReal.ofReal (B * T + K)) :
    ∃ (π : Policy n) (ν : St n → ℝ≥0∞), (∀ x ≠ 0, ∃ e ∈ π.1 x, x e ≠ 0) ∧ Stationary lam π ν ∧
      meanQ ν ≤ ENNReal.ofReal B := by
  classical
  let δ : ℕ → ℝ≥0∞ := fun m => ((m : ℝ≥0∞) + 2)⁻¹
  have hδ0 : ∀ m, 0 < δ m := fun m => ENNReal.inv_pos.2 (by finiteness)
  have hδ1 : ∀ m, δ m ≤ 1 := fun m => ENNReal.inv_le_one.2 (by
    calc (1 : ℝ≥0∞) ≤ 2 := by norm_num
      _ ≤ _ := le_add_self)
  have hsub : ∀ m, 1 - (1 - δ m) = δ m := fun m =>
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (hδ1 m)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 2)
    refine h1.congr fun m => ?_
    simp [δ]
  have hlt : ∀ m, 1 - δ m < 1 := fun m => ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hδ0 m).ne'
  choose π ν hserve hsum hinv hcost using fun m => discounted h (hlt m) q h0 hs
  have hcost' : ∀ m, meanQ (ν m) ≤ ENNReal.ofReal B + δ m * ENNReal.ofReal K := by
    intro m
    refine (hcost m).trans ?_
    have := discounted_cost _ B K hB hK hc (hlt m)
    rw [hsub] at this ⊢
    exact this
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  let ν' : St n → ℝ≥0∞ := fun x => (U.map fun m => ν m x).lim
  have hν : ∀ x, Tendsto (fun m => ν m x) U (𝓝 (ν' x)) := fun x => (U.map fun m => ν m x).le_nhds_lim
  have hπ : ∀ x, ∃ a : Act n, ∀ᶠ m in (U : Filter ℕ), (π m).1 x = a.1 := by
    intro x
    obtain ⟨a, ha⟩ := Ultrafilter.eq_pure_of_finite (U.map fun m => (⟨(π m).1 x, (π m).2 x⟩ : Act n))
    refine ⟨a, ?_⟩
    have : {a} ∈ U.map fun m => (⟨(π m).1 x, (π m).2 x⟩ : Act n) := by rw [ha]; exact rfl
    filter_upwards [this] with m hm
    exact congrArg Subtype.val hm
  choose a ha using hπ
  let π' : Policy n := ⟨fun x => (a x).1, fun x => (a x).2⟩
  have hcostlim : Tendsto (fun m => ENNReal.ofReal B + δ m * ENNReal.ofReal K) U (𝓝 (ENNReal.ofReal B)) := by
    have := (ENNReal.Tendsto.mul_const (b := ENNReal.ofReal K) hδ (Or.inr ENNReal.ofReal_ne_top)).const_add
      (ENNReal.ofReal B)
    rw [zero_mul, add_zero] at this
    exact this.mono_left hU
  have hfs : ∀ (F : Finset (St n)) (g : St n → ℝ≥0∞), (∀ x, g x ≠ ∞) →
      Tendsto (fun m => ∑ x ∈ F, ν m x * g x) U (𝓝 (∑ x ∈ F, ν' x * g x)) := fun F g hg =>
    tendsto_finset_sum _ fun x _ => ENNReal.Tendsto.mul_const (hν x) (Or.inr (hg x))
  have hmean : meanQ ν' ≤ ENNReal.ofReal B := by
    unfold meanQ
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    refine le_of_tendsto_of_tendsto (hfs F _ fun x => ENNReal.natCast_ne_top _) hcostlim
      (Eventually.of_forall fun m => ?_)
    exact (ENNReal.sum_le_tsum F).trans (hcost' m)
  refine ⟨π', ν', fun x hx => ?_, ⟨le_antisymm ?_ ?_, fun y => ?_⟩, hmean⟩
  · obtain ⟨m, hm⟩ := (ha x).exists
    obtain ⟨e, he, hx'⟩ := hserve m x hx
    exact ⟨e, by change e ∈ (a x).1; rw [← hm]; exact he, hx'⟩
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    have := hfs F (fun _ => 1) fun _ => ENNReal.one_ne_top
    simp only [mul_one] at this
    exact le_of_tendsto this (Eventually.of_forall fun m => (ENNReal.sum_le_tsum F).trans (hsum m).le)
  · -- tightness
    have hc1 : ∀ c : ℕ, 1 ≤ ∑' x, ν' x + ENNReal.ofReal B * ((c : ℝ≥0∞) + 1)⁻¹ := by
      intro c
      let F : Finset (St n) := Finset.Iic fun _ => c
      have h1 : ∀ m, 1 ≤ ∑ x ∈ F, ν m x * 1 +
          (ENNReal.ofReal B + δ m * ENNReal.ofReal K) * ((c : ℝ≥0∞) + 1)⁻¹ := by
        intro m
        have h2 : ∀ x, ν m x ≤ (if x ∈ F then ν m x else 0) + ν m x * tot x * ((c : ℝ≥0∞) + 1)⁻¹ := by
          intro x
          split_ifs with hx
          · exact le_self_add
          · have : c + 1 ≤ tot x := by
              simp only [F, Finset.mem_Iic, Pi.le_def, not_forall, not_le] at hx
              obtain ⟨e, he⟩ := hx
              exact (Nat.succ_le_of_lt he).trans (single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ e))
            rw [zero_add, mul_assoc]
            have h5 : (1 : ℝ≥0∞) ≤ tot x * ((c : ℝ≥0∞) + 1)⁻¹ := by
              calc (1 : ℝ≥0∞) = ((c : ℝ≥0∞) + 1) * ((c : ℝ≥0∞) + 1)⁻¹ :=
                    (ENNReal.mul_inv_cancel (by positivity) (by finiteness)).symm
                _ ≤ _ := by gcongr; exact_mod_cast this
            calc ν m x = ν m x * 1 := (mul_one _).symm
              _ ≤ _ := by gcongr
        calc 1 = ∑' x, ν m x := (hsum m).symm
          _ ≤ _ := ENNReal.tsum_le_tsum h2
          _ = ∑ x ∈ F, ν m x * 1 + meanQ (ν m) * ((c : ℝ≥0∞) + 1)⁻¹ := by
              rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
              congr 1
              rw [tsum_eq_sum (s := F) fun x hx => if_neg hx]
              exact sum_congr rfl fun x hx => by rw [if_pos hx, mul_one]
          _ ≤ _ := by gcongr; exact hcost' m
      have h3 : Tendsto (fun m => ∑ x ∈ F, ν m x * 1 +
          (ENNReal.ofReal B + δ m * ENNReal.ofReal K) * ((c : ℝ≥0∞) + 1)⁻¹) U
          (𝓝 (∑ x ∈ F, ν' x * 1 + ENNReal.ofReal B * ((c : ℝ≥0∞) + 1)⁻¹)) :=
        (hfs F _ fun _ => ENNReal.one_ne_top).add
          (ENNReal.Tendsto.mul_const hcostlim (Or.inr (by simp)))
      refine (ge_of_tendsto h3 (Eventually.of_forall h1)).trans ?_
      gcongr
      simp only [mul_one]
      exact ENNReal.sum_le_tsum F
    have h4 : Tendsto (fun c : ℕ => ∑' x, ν' x + ENNReal.ofReal B * ((c : ℝ≥0∞) + 1)⁻¹) atTop
        (𝓝 (∑' x, ν' x)) := by
      have h5 := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
      have h6 := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) h5
        (Or.inr ENNReal.ofReal_ne_top)).const_add (∑' x, ν' x)
      rw [mul_zero, add_zero] at h6
      refine h6.congr fun c => ?_
      simp
    exact ge_of_tendsto h4 (Eventually.of_forall hc1)
  · -- invariance
    let F : Finset (St n) := Finset.Iic fun e => y e + 1
    have hF : ∀ (π : Policy n) (μ : St n → ℝ≥0∞),
        ∑' x, μ x * trans lam π x y = ∑ x ∈ F, μ x * trans lam π x y := fun π μ =>
      tsum_eq_sum fun x hx => by
        rw [trans_eq_zero, mul_zero]
        intro hh; exact hx (Finset.mem_Iic.2 hh)
    rw [hF]
    have h1 : Tendsto (fun m => (1 - (1 - δ m)) * (if y = 0 then 1 else 0) +
        (1 - δ m) * ∑ x ∈ F, ν m x * trans lam (π m) x y) U
        (𝓝 (0 * (if y = 0 then 1 else 0) + (1 - 0) * ∑ x ∈ F, ν' x * trans lam π' x y)) := by
      have hd := hδ.mono_left hU
      have hne : ∀ x, trans lam π' x y ≠ ∞ := fun x => by
        unfold trans ex
        refine ENNReal.sum_ne_top.2 fun A _ => ENNReal.mul_ne_top (arr_ne_top A) ?_
        dsimp only
        split_ifs <;> simp
      refine Tendsto.add ?_ (ENNReal.Tendsto.mul ?_ (Or.inl (by simp)) ?_ (Or.inr (by simp)))
      · simp_rw [hsub]
        refine ENNReal.Tendsto.mul_const hd (Or.inr ?_)
        split_ifs <;> simp
      · exact ENNReal.Tendsto.sub tendsto_const_nhds hd (Or.inl ENNReal.one_ne_top)
      · refine (hfs F (fun x => trans lam π' x y) hne).congr' ?_
        have : ∀ᶠ m in (U : Filter ℕ), ∀ x ∈ F, (π m).1 x = (a x).1 :=
          (Filter.eventually_all_finset F).2 fun x _ => ha x
        filter_upwards [this] with m hm
        refine sum_congr rfl fun x hx => ?_
        unfold trans
        rw [hm x hx]
    have h2 : ∀ m, (1 - (1 - δ m)) * (if y = 0 then 1 else 0) +
        (1 - δ m) * ∑ x ∈ F, ν m x * trans lam (π m) x y = ν m y := by
      intro m; rw [← hF]; exact (hinv m y).symm
    simp_rw [h2] at h1
    have := tendsto_nhds_unique (hν y) h1
    rw [this]; simp

end SwitchQ
