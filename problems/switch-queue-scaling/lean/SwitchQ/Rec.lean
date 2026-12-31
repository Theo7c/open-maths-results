import SwitchQ.MDP

/-! # Positive recurrence (section 8, step 4, of the written proof)

A policy with a stationary distribution that always serves a waiting packet is kept on the closed set
`R` of states that the chain reaches from the empty state, and replaced by a maximum-weight policy
outside `R`. -/

open scoped BigOperators ENNReal
open Filter Topology Finset

namespace SwitchQ

variable {n : ℕ} {lam : E n → ℝ}

lemma arr_empty_pos (h1 : ∀ e, lam e < 1) : 0 < arr lam ∅ := by
  unfold arr
  simp only [notMem_empty, if_false]
  exact ENNReal.prod_pos fun e _ => ENNReal.ofReal_pos.2 (by linarith [h1 e])
where
  ENNReal.prod_pos {ι : Type} {s : Finset ι} {f : ι → ℝ≥0∞} (h : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i := by
    rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i hi => (h i hi).ne'

lemma ex_eq_zero {x : St n} {M : Finset (E n)} {g : St n → ℝ≥0∞} (h1 : ∀ e, lam e < 1)
    (h : ex lam x M g = 0) : g (next x M ∅) = 0 := by
  have := (sum_eq_zero_iff.1 h) ∅ (mem_univ _)
  exact (mul_eq_zero.1 this).resolve_left (arr_empty_pos h1).ne'

lemma surv_le_one (h : IsRate lam) (π : Policy n) (z : St n) (k : ℕ) (x : St n) :
    surv lam π z k x ≤ 1 := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [surv]
    split_ifs
    · exact zero_le_one
    · exact (ex_mono fun y => ih y).trans (ex_const h _ _ 1).le

lemma surv_anti (h : IsRate lam) (π : Policy n) (z : St n) (x : St n) :
    Antitone fun k => surv lam π z k x := by
  refine antitone_nat_of_succ_le fun k => ?_
  induction k generalizing x with
  | zero => exact surv_le_one h π z 1 x
  | succ k ih =>
    change surv lam π z (k+2) x ≤ surv lam π z (k+1) x
    rw [surv, surv]
    split_ifs
    · exact le_rfl
    · exact ex_mono fun y => ih y

/-- Kac's inequality: a stationary distribution charging `z` bounds the mean return time. -/
lemma returnTime_le (h : IsRate lam) (π : Policy n) {ν : St n → ℝ≥0∞} (hν : Stationary lam π ν)
    (z : St n) : ν z * returnTime lam π z ≤ 1 := by
  have hst : ∀ g : St n → ℝ≥0∞, ∑' x, ν x * ex lam x (π.1 x) g = ∑' x, ν x * g x := by
    intro g
    simp_rw [← tsum_trans, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun y => ?_
    rw [← hν.2 y, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun x => by ring
  have step : ∀ k, ∑' x, ν x * surv lam π z k x =
      ∑' x, ν x * surv lam π z (k+1) x + ν z * ex lam z (π.1 z) (surv lam π z k) := by
    intro k
    rw [← hst]
    have : ∀ x, ν x * ex lam x (π.1 x) (surv lam π z k) = ν x * surv lam π z (k+1) x +
        if x = z then ν z * ex lam z (π.1 z) (surv lam π z k) else 0 := by
      intro x
      by_cases hx : x = z
      · subst hx; simp [surv]
      · simp [surv, hx]
    rw [tsum_congr this, ENNReal.tsum_add]
    congr 1
    rw [tsum_eq_single z]
    · simp
    · intro x hx; simp [hx]
  have hsum : ∀ K, ∑' x, ν x * surv lam π z K x +
      ∑ k ∈ range K, ν z * ex lam z (π.1 z) (surv lam π z k) = 1 := by
    intro K
    induction K with
    | zero => simp [surv, hν.1]
    | succ K ih => rw [sum_range_succ, ← ih, step K]; ring
  unfold returnTime
  rw [← ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun K => (le_add_self).trans (hsum K).le

lemma tot_eq_zero {x : St n} : tot x = 0 ↔ x = 0 := by
  unfold tot; rw [sum_eq_zero_iff]
  exact ⟨fun h => funext fun e => h e (mem_univ _), fun h => by simp [h]⟩

/-- Serving a waiting packet when nothing arrives shrinks the state. -/
lemma tot_next_lt {x : St n} {M : Finset (E n)} (h : ∃ e ∈ M, x e ≠ 0) : tot (next x M ∅) < tot x := by
  obtain ⟨e, he, hx⟩ := h
  refine sum_lt_sum (fun e _ => ?_) ⟨e, mem_univ _, ?_⟩
  · simp [next]
  · simp only [next, he, if_true, notMem_empty, if_false]; omega

/-- A closed set of states: every state that can follow a state of `R` is in `R`. -/
def Closed (lam : E n → ℝ) (π : Policy n) (R : Set (St n)) : Prop :=
  ∀ x ∈ R, ∀ A, arr lam A ≠ 0 → next x (π.1 x) A ∈ R

lemma supp_closed (π : Policy n) {ν : St n → ℝ≥0∞} (hν : Stationary lam π ν) :
    Closed lam π {x | ν x ≠ 0} := by
  classical
  intro x hx A hA hz
  rw [← hν.2, ENNReal.tsum_eq_zero] at hz
  have h1 := (mul_eq_zero.1 (hz x)).resolve_left hx
  have h2 := (sum_eq_zero_iff.1 h1) A (mem_univ _)
  simp only [if_true, mul_one] at h2
  exact hA h2

lemma zero_mem_of_closed (h1 : ∀ e, lam e < 1) (π : Policy n)
    (hs : ∀ x ≠ 0, ∃ e ∈ π.1 x, x e ≠ 0) {R : Set (St n)} (hR : Closed lam π R) :
    ∀ (m : ℕ) (x : St n), tot x = m → x ∈ R → (0 : St n) ∈ R := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx hxR
    by_cases h0 : x = 0
    · rwa [← h0]
    · exact ih _ (hx ▸ tot_next_lt (hs x h0)) _ rfl (hR x hxR ∅ (arr_empty_pos h1).ne')

/-- The states from which the empty state is reached almost surely form a closed set carrying all the
stationary mass. -/
lemma surv_tendsto_of_stationary (h : IsRate lam) (π : Policy n) {ν : St n → ℝ≥0∞}
    (hν : Stationary lam π ν) (hs : ∀ x ≠ 0, ∃ e ∈ π.1 x, x e ≠ 0) (h1 : ∀ e, lam e < 1)
    : ∃ C : Set (St n), Closed lam π C ∧ (0 : St n) ∈ C ∧ (∀ x, ν x ≠ 0 → x ∈ C) ∧
      ∀ x ∈ C, Tendsto (fun k => surv lam π 0 k x) atTop (𝓝 0) := by
  classical
  -- the limit `u` is harmonic off the empty state; its stationary mean shows `ν z * (P u) z = 0`
  let u : St n → ℝ≥0∞ := fun x => ⨅ k, surv lam π 0 k x
  have hu : ∀ x, Tendsto (fun k => surv lam π 0 k x) atTop (𝓝 (u x)) := fun x =>
    tendsto_atTop_iInf (surv_anti h π 0 x)
  have hu0 : u 0 = 0 := le_antisymm ((iInf_le _ 1).trans (by simp [surv])) bot_le
  have hharm : ∀ x ≠ 0, u x = ex lam x (π.1 x) u := by
    intro x hx
    have a1 := (hu x).comp (tendsto_add_atTop_nat 1)
    have a2 : Tendsto (fun k => ex lam x (π.1 x) (surv lam π 0 k)) atTop (𝓝 (ex lam x (π.1 x) u)) :=
      ex_tendsto hu
    refine tendsto_nhds_unique (a1.congr fun k => ?_) a2
    simp [surv, hx]
  have hν0 : ν 0 ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x, ν x ≠ 0 := by
      by_contra hh; push Not at hh
      have := hν.1; simp [hh] at this
    exact zero_mem_of_closed h1 π hs (supp_closed π hν) _ x rfl hx
  have hr0 : ex lam 0 (π.1 0) u = 0 := by
    have hr : returnTime lam π 0 ≠ ∞ := by
      intro ht
      have := returnTime_le h π hν 0
      rw [ht, ENNReal.mul_top hν0] at this
      simp at this
    have a1 : Tendsto (fun k => ex lam 0 (π.1 0) (surv lam π 0 k)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hr
      rwa [Nat.cofinite_eq_atTop] at this
    exact tendsto_nhds_unique (ex_tendsto hu) a1
  have hC : Closed lam π {x | u x = 0} := by
    intro x hx A hA
    have h2 : ex lam x (π.1 x) u = 0 := by
      by_cases h0 : x = 0
      · subst h0; exact hr0
      · rw [← hharm x h0]; exact hx
    exact (mul_eq_zero.1 ((sum_eq_zero_iff.1 h2) A (mem_univ _))).resolve_left hA
  refine ⟨{x | u x = 0}, hC, hu0, ?_, fun x hx => by
    have := hu x; rwa [show u x = 0 from hx] at this⟩
  -- no stationary mass outside
  have hst : ∀ g : St n → ℝ≥0∞, ∑' x, ν x * ex lam x (π.1 x) g = ∑' x, ν x * g x := by
    intro g
    simp_rw [← tsum_trans, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun y => ?_
    rw [← hν.2 y, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun x => by ring
  let g : St n → ℝ≥0∞ := fun x => if u x = 0 then 1 else 0
  have hg : ∀ x, u x = 0 → ex lam x (π.1 x) g = 1 := by
    intro x hx
    unfold ex
    rw [← arr_sum h]
    refine sum_congr rfl fun A _ => ?_
    by_cases hA : arr lam A = 0
    · rw [hA, zero_mul]
    · rw [show g (next x (π.1 x) A) = 1 from if_pos (hC x hx A hA), mul_one]
  have h3 : ∑' x, ν x * g x + ∑' x, (if u x = 0 then 0 else ν x * ex lam x (π.1 x) g) =
      ∑' x, ν x * g x := by
    rw [← ENNReal.tsum_add, ← hst g]
    refine tsum_congr fun x => ?_
    by_cases hx : u x = 0
    · simp [hx, hg x hx, g]
    · simp [hx, g]
  have h4 : ∑' x, ν x * g x ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (hν.1 ▸ ENNReal.tsum_le_tsum fun x => ?_)
    by_cases hx : u x = 0 <;> simp [g, hx]
  have h5 : ∑' x, (if u x = 0 then 0 else ν x * ex lam x (π.1 x) g) = 0 := by
    have : ∑' x, ν x * g x + ∑' x, (if u x = 0 then 0 else ν x * ex lam x (π.1 x) g) =
        ∑' x, ν x * g x + 0 := by rw [h3, add_zero]
    exact (ENNReal.add_right_inj h4).1 this
  have h6 : ∀ (m : ℕ) (x : St n), tot x = m → ν x ≠ 0 → u x = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hxm hx
      by_contra hu'
      have hx0 : x ≠ 0 := by rintro rfl; exact hu' hu0
      have h7 := ENNReal.tsum_eq_zero.1 h5 x
      rw [if_neg hu'] at h7
      have h8 := ex_eq_zero h1 ((mul_eq_zero.1 h7).resolve_left hx)
      have h9 : u (next x (π.1 x) ∅) = 0 := ih _ (hxm ▸ tot_next_lt (hs x hx0)) _ rfl
        (supp_closed π hν x hx ∅ (arr_empty_pos h1).ne')
      simp [g, h9] at h8
  exact fun x hx => h6 _ x rfl hx

/-! ## Maximum weight outside the class -/

lemma exists_dominating {n : ℕ} (hn : 0 < n) (lam : E n → ℝ) (h0 : ∀ e, 0 ≤ lam e) (r : ℝ) (hr : 0 < r)
    (h1 : ∀ i, ∑ j, lam (i, j) ≤ r) (h2 : ∀ j, ∑ i, lam (i, j) ≤ r) :
    ∃ P : E n → ℝ, (∀ e, lam e ≤ r * P e) ∧ (∀ e, 0 ≤ P e) ∧ (∀ i, ∑ j, P (i, j) = 1) ∧
      ∀ j, ∑ i, P (i, j) = 1 := by
  let a : Fin n → ℝ := fun i => 1 - (∑ j, lam (i, j)) / r
  let c : Fin n → ℝ := fun j => 1 - (∑ i, lam (i, j)) / r
  have ha : ∀ i, 0 ≤ a i := fun i => sub_nonneg.2 ((div_le_one hr).2 (h1 i))
  have hc : ∀ j, 0 ≤ c j := fun j => sub_nonneg.2 ((div_le_one hr).2 (h2 j))
  have hac : ∑ i, a i = ∑ j, c j := by
    simp only [a, c, sum_sub_distrib, ← sum_div]
    rw [sum_comm]
  set D := ∑ i, a i with hD
  have hD0 : 0 ≤ D := sum_nonneg fun i _ => ha i
  have hPa : ∀ i, a i * D / D = a i := by
    intro i
    rcases hD0.eq_or_lt with h | h
    · have := (sum_eq_zero_iff_of_nonneg fun i _ => ha i).1 (hD.symm.trans h.symm) i (mem_univ _)
      rw [this]; simp
    · field_simp
  have hPc : ∀ j, D * c j / D = c j := by
    intro j
    rcases hD0.eq_or_lt with h | h
    · have := (sum_eq_zero_iff_of_nonneg fun i _ => hc i).1 (hac.symm.trans h.symm) j (mem_univ _)
      rw [this]; simp
    · field_simp
  refine ⟨fun e => lam e / r + a e.1 * c e.2 / D, fun e => ?_, fun e => ?_, fun i => ?_, fun j => ?_⟩
  · have h3 : 0 ≤ a e.1 * c e.2 / D := div_nonneg (mul_nonneg (ha _) (hc _)) hD0
    have h4 : r * (lam e / r) = lam e := by field_simp
    nlinarith [mul_nonneg hr.le h3]
  · exact add_nonneg (div_nonneg (h0 e) hr.le) (div_nonneg (mul_nonneg (ha _) (hc _)) hD0)
  · simp only
    rw [sum_add_distrib, ← sum_div, ← sum_div, ← mul_sum, ← hac, hPa]; simp only [a]; ring
  · simp only
    rw [sum_add_distrib, ← sum_div, ← sum_div, ← sum_mul, ← hD, hPc]; simp only [c]; ring

lemma perm_matching {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsMatching (univ.image fun i => (i, σ i) : Finset (E n)) := by
  intro e he e' he' h
  obtain ⟨i, _, rfl⟩ := mem_image.1 he
  obtain ⟨j, _, rfl⟩ := mem_image.1 he'
  rcases h with h | h
  · simp only at h; rw [h]
  · simp only at h; rw [σ.injective h]

/-- The weight of `x` under rates of load at most `r < 1` is at most `r` times the largest weight of a
matching (Birkhoff). -/
lemma weight_le {n : ℕ} (hn : 0 < n) (lam : E n → ℝ) (h0 : ∀ e, 0 ≤ lam e) (r : ℝ) (hr : 0 < r)
    (h1 : ∀ i, ∑ j, lam (i, j) ≤ r) (h2 : ∀ j, ∑ i, lam (i, j) ≤ r) (x : St n) (w : ℝ)
    (hw : ∀ M : Finset (E n), IsMatching M → ∑ e ∈ M, (x e : ℝ) ≤ w) : ∑ e, lam e * x e ≤ r * w := by
  obtain ⟨P, hP1, hP0, hP2, hP3⟩ := exists_dominating hn lam h0 r hr h1 h2
  have hP : (Matrix.of fun i j => P (i, j)) ∈ doublyStochastic ℝ (Fin n) :=
    mem_doublyStochastic_iff_sum.2 ⟨fun i j => hP0 _, hP2, hP3⟩
  obtain ⟨c, hc0, hc1, hc⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP
  have hPe : ∀ i j, P (i, j) = ∑ σ : Equiv.Perm (Fin n), c σ * if σ i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hc i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at this
    rw [← this]
    refine sum_congr rfl fun σ _ => ?_
    congr 1
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
  calc ∑ e, lam e * x e ≤ ∑ e, r * P e * x e :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hP1 e) (Nat.cast_nonneg _)
    _ = r * ∑ e, P e * x e := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = r * ∑ σ, c σ * ∑ i, (x (i, σ i) : ℝ) := by
        congr 1
        rw [Fintype.sum_prod_type]
        simp_rw [hPe, sum_mul, mul_sum]
        rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
        refine sum_congr rfl fun σ _ => sum_congr rfl fun i _ => ?_
        rw [sum_eq_single (σ i)]
        · simp
        · intro b _ hb; simp [hb.symm]
        · simp
    _ ≤ r * ∑ σ, c σ * w := by
        gcongr with σ
        · exact hc0 σ
        · have := hw _ (perm_matching σ)
          rwa [sum_image fun i _ j _ h => congrArg Prod.fst h] at this
    _ = r * w := by rw [← sum_mul, hc1, one_mul]

/-- A matching of largest weight. -/
lemma exists_mw {n : ℕ} (x : St n) : ∃ M : Finset (E n), IsMatching M ∧
    ∀ M' : Finset (E n), IsMatching M' → ∑ e ∈ M', x e ≤ ∑ e ∈ M, x e := by
  classical
  obtain ⟨M, hM, h⟩ := exists_max_image ({M | IsMatching M} : Finset (Finset (E n)))
    (fun M => ∑ e ∈ M, x e) ⟨∅, by simp [IsMatching]⟩
  exact ⟨M, by simpa using hM, fun M' h' => h M' (by simpa using h')⟩

lemma single_matching {n : ℕ} (e : E n) : IsMatching ({e} : Finset (E n)) := by
  intro a ha b hb _; rw [mem_singleton] at ha hb; rw [ha, hb]

/-- The mean of a function of the arrivals to one pair. -/
lemma arr_marginal (h : IsRate lam) (e : E n) (f : Bool → ℝ≥0∞) :
    ∑ A, arr lam A * f (decide (e ∈ A)) =
      ENNReal.ofReal (lam e) * f true + ENNReal.ofReal (1 - lam e) * f false := by
  classical
  have h1 := Finset.prod_add
    (fun e' => ENNReal.ofReal (lam e') * if e' = e then f true else 1)
    (fun e' => ENNReal.ofReal (1 - lam e') * if e' = e then f false else 1) (univ : Finset (E n))
  have h2 : ∀ A : Finset (E n), arr lam A * f (decide (e ∈ A)) =
      (∏ e' ∈ A, ENNReal.ofReal (lam e') * if e' = e then f true else 1) *
      ∏ e' ∈ univ \ A, ENNReal.ofReal (1 - lam e') * if e' = e then f false else 1 := by
    intro A
    rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq', prod_ite_eq']
    unfold arr
    rw [prod_ite]
    have e1 : ({x | x ∈ A} : Finset (E n)) = A := by ext; simp
    have e2 : ({x | x ∉ A} : Finset (E n)) = univ \ A := by ext; simp
    rw [e1, e2]
    by_cases hA : e ∈ A <;> simp [hA] <;> ring
  simp_rw [h2]
  rw [← powerset_univ, ← h1, ← mul_prod_erase univ _ (mem_univ e)]
  rw [prod_eq_one]
  · simp
  · intro e' he'
    have hne := (mem_erase.1 he').1
    simp only [hne, if_false, mul_one]
    rw [← ENNReal.ofReal_add (h e').1 (by linarith [(h e').2])]; simp

/-- Quadratic drift of the maximum-weight policy. -/
lemma mw_drift (hn : 0 < n) (h : IsRate lam) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h1 : ∀ i, ∑ j, lam (i, j) ≤ r) (h2 : ∀ j, ∑ i, lam (i, j) ≤ r) :
    ∃ c : ℕ, ∀ x : St n, c < tot x → ∀ M : Finset (E n), IsMatching M →
      (∀ M' : Finset (E n), IsMatching M' → ∑ e ∈ M', x e ≤ ∑ e ∈ M, x e) →
      1 + ex lam x M (fun y => ((∑ e, y e ^ 2 : ℕ) : ℝ≥0∞)) ≤ ((∑ e, x e ^ 2 : ℕ) : ℝ≥0∞) := by
  classical
  obtain ⟨c, hc⟩ := exists_nat_gt ((2 * (n:ℝ) ^ 2 + 1) * (n:ℝ) ^ 2 / (2 * (1 - r)))
  refine ⟨c, fun x hx M _ hM => ?_⟩
  set w : ℕ := ∑ e ∈ M, x e with hw
  have hmean : ex lam x M (fun y => ((∑ e, y e ^ 2 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (∑ e, (lam e * ((x e - (if e ∈ M then 1 else 0) : ℕ) + 1 : ℝ) ^ 2 +
        (1 - lam e) * ((x e - (if e ∈ M then 1 else 0) : ℕ) : ℝ) ^ 2)) := by
    unfold ex
    push_cast
    simp_rw [mul_sum]
    rw [sum_comm, ENNReal.ofReal_sum_of_nonneg fun e _ => by
      have := h e; have := this.1; have := (h e).2
      exact add_nonneg (mul_nonneg (by assumption) (sq_nonneg _)) (mul_nonneg (by linarith) (sq_nonneg _))]
    refine sum_congr rfl fun e _ => ?_
    have := arr_marginal h e (fun b => (((x e - (if e ∈ M then 1 else 0) : ℕ) + if b then 1 else 0 : ℕ) : ℝ≥0∞) ^ 2)
    simp only [decide_eq_true_eq] at this
    refine (sum_congr rfl fun A _ => ?_).trans (this.trans ?_)
    · simp only [next]
    · rw [ENNReal.ofReal_add (mul_nonneg (h e).1 (sq_nonneg _))
        (mul_nonneg (by linarith [(h e).2]) (sq_nonneg _)), ENNReal.ofReal_mul (h e).1,
        ENNReal.ofReal_mul (by linarith [(h e).2])]
      congr 2
      · rw [ENNReal.ofReal_pow (by positivity)]; congr 1
        rw [← Nat.cast_add_one, ENNReal.ofReal_natCast]; simp
      · rw [ENNReal.ofReal_pow (by positivity)]; congr 1
        rw [ENNReal.ofReal_natCast]; simp
  rw [hmean, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sum_nonneg fun e _ => by
      exact add_nonneg (mul_nonneg (h e).1 (sq_nonneg _)) (mul_nonneg (by linarith [(h e).2]) (sq_nonneg _))),
    ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have hterm : ∀ e, lam e * ((x e - (if e ∈ M then 1 else 0) : ℕ) + 1 : ℝ) ^ 2 +
        (1 - lam e) * ((x e - (if e ∈ M then 1 else 0) : ℕ) : ℝ) ^ 2 ≤
      (x e : ℝ) ^ 2 + 2 * (lam e * x e) - 2 * (if e ∈ M then (x e : ℝ) else 0) + 2 := by
    intro e
    have hl := (h e).1
    have hl1 := (h e).2
    by_cases he : e ∈ M
    · rcases Nat.eq_zero_or_pos (x e) with h0 | h0
      · simp only [he, if_true, h0]; norm_num; linarith
      · simp only [he, if_true]
        rw [Nat.cast_sub h0]
        push_cast
        nlinarith
    · simp only [he, if_false, Nat.sub_zero]; nlinarith
  have hlw : ∑ e, lam e * x e ≤ r * w := weight_le hn lam (fun e => (h e).1) r hr h1 h2 x w
    fun M' hM' => by rw [hw]; exact_mod_cast hM M' hM'
  have hwt : (tot x : ℝ) ≤ n ^ 2 * w := by
    have : ∀ e ∈ (univ : Finset (E n)), x e ≤ w := fun e _ => by
      have := hM _ (single_matching e); simpa using this
    have h3 := sum_le_card_nsmul _ _ _ this
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at h3
    have : tot x ≤ n * n * w := h3
    have h4 : (tot x : ℝ) ≤ n * n * w := by exact_mod_cast this
    nlinarith
  have hcx : (2 * (n:ℝ) ^ 2 + 1) * (n:ℝ) ^ 2 / (2 * (1 - r)) < tot x :=
    hc.trans (by exact_mod_cast hx)
  have hn' : (0:ℝ) < (n:ℝ) ^ 2 := by positivity
  have hw2 : 2 * (n:ℝ) ^ 2 + 1 ≤ 2 * (1 - r) * w := by
    rw [div_lt_iff₀ (by linarith)] at hcx
    have h5 : (2 * (n:ℝ) ^ 2 + 1) * (n:ℝ) ^ 2 ≤ (2 * (1 - r) * w) * (n:ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hwt (by linarith : 0 ≤ 2 * (1 - r))]
    exact le_of_mul_le_mul_right h5 hn'
  have hsum := sum_le_sum fun e (_ : e ∈ (univ : Finset (E n))) => hterm e
  have hwr : ((w : ℕ) : ℝ) = ∑ e ∈ M, (x e : ℝ) := by rw [hw]; push_cast; rfl
  have hR : ∑ e, ((x e : ℝ) ^ 2 + 2 * (lam e * x e) - 2 * (if e ∈ M then (x e : ℝ) else 0) + 2) =
      ∑ e, (x e : ℝ) ^ 2 + 2 * ∑ e, lam e * x e - 2 * w + n * n * 2 := by
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_mem,
      univ_inter, hwr]
    simp
  rw [hR] at hsum
  have hc2 : ((∑ e, x e ^ 2 : ℕ) : ℝ) = ∑ e, (x e : ℝ) ^ 2 := by push_cast; rfl
  rw [hc2]
  nlinarith

/-! ## Assembly -/

/-- If a policy that serves a packet whenever it can has a stationary distribution, then `Q*` is at
most its mean. -/
theorem Qstar_le_of_stationary (hn : 0 < n) (h : IsRate lam) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h1 : ∀ i, ∑ j, lam (i, j) ≤ r) (h2 : ∀ j, ∑ i, lam (i, j) ≤ r) (π : Policy n)
    (ν : St n → ℝ≥0∞) (hs : ∀ x ≠ 0, ∃ e ∈ π.1 x, x e ≠ 0) (hν : Stationary lam π ν) :
    Qstar lam ≤ meanQ ν := by
  classical
  have hl1 : ∀ e, lam e < 1 := fun e =>
    ((single_le_sum (f := fun j => lam (e.1, j)) (fun j _ => (h _).1) (mem_univ e.2)).trans
      (h1 e.1)).trans_lt hr1
  obtain ⟨C, hC, h0C, hνC, hCs⟩ := surv_tendsto_of_stationary h π hν hs hl1
  choose mw hmw1 hmw2 using fun x : St n => exists_mw x
  let π' : Policy n := ⟨fun x => if x ∈ C then π.1 x else mw x, fun x => by
    dsimp only
    split_ifs
    · exact π.2 x
    · exact hmw1 x⟩
  have hπC : ∀ x ∈ C, π'.1 x = π.1 x := fun x hx => if_pos hx
  have hπC' : ∀ x ∉ C, π'.1 x = mw x := fun x hx => if_neg hx
  have hexC : ∀ x ∈ C, ∀ g g' : St n → ℝ≥0∞, (∀ y ∈ C, g y = g' y) →
      ex lam x (π.1 x) g = ex lam x (π.1 x) g' := by
    intro x hx g g' hg
    refine sum_congr rfl fun A _ => ?_
    by_cases hA : arr lam A = 0
    · rw [hA, zero_mul, zero_mul]
    · rw [hg _ (hC x hx A hA)]
  have hsurv : ∀ k, ∀ x ∈ C, surv lam π' 0 k x = surv lam π 0 k x := by
    intro k
    induction k with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hx
      simp only [surv]
      split_ifs
      · rfl
      · rw [hπC x hx]; exact hexC x hx _ _ ih
  have hν' : Stationary lam π' ν := by
    refine ⟨hν.1, fun y => ?_⟩
    rw [← hν.2 y]
    refine tsum_congr fun x => ?_
    by_cases hx : ν x = 0
    · rw [hx, zero_mul, zero_mul]
    · unfold trans; rw [hπC x (hνC x hx)]
  have hν0 : ν 0 ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x, ν x ≠ 0 := by
      by_contra hh; push Not at hh
      have := hν.1; simp [hh] at this
    exact zero_mem_of_closed hl1 π hs (supp_closed π hν) _ x rfl hx
  refine iInf₂_le_of_le π' ⟨0, ?_, ?_⟩ (iInf₂_le ν hν')
  · rw [lt_top_iff_ne_top]
    intro ht
    have := returnTime_le h π' hν' 0
    rw [ht, ENNReal.mul_top hν0] at this
    simp at this
  · -- almost sure absorption
    have hs' : ∀ x ≠ 0, ∃ e ∈ π'.1 x, x e ≠ 0 := by
      intro x hx
      by_cases hxC : x ∈ C
      · rw [hπC x hxC]; exact hs x hx
      · rw [hπC' x hxC]
        by_contra hcon
        push Not at hcon
        obtain ⟨e, he⟩ : ∃ e, x e ≠ 0 := by
          by_contra hh; push Not at hh; exact hx (funext hh)
        have := hmw2 x _ (single_matching e)
        rw [sum_eq_zero hcon, sum_singleton] at this
        omega
    obtain ⟨c, hc⟩ := mw_drift hn h hr hr1 h1 h2
    let F : Finset (St n) := Finset.Iic fun _ => c
    let Z : Set (St n) := {x | x ∈ C ∨ x ∈ F}
    let V : St n → ℝ≥0∞ := fun x => ((∑ e, x e ^ 2 : ℕ) : ℝ≥0∞)
    have hV : ∀ x ∉ Z, 1 + ex lam x (π'.1 x) V ≤ V x := by
      intro x hx
      have hxC : x ∉ C := fun hh => hx (Or.inl hh)
      have hxF : x ∉ F := fun hh => hx (Or.inr hh)
      rw [hπC' x hxC]
      refine hc x ?_ _ (hmw1 x) (hmw2 x)
      simp only [F, Finset.mem_Iic, Pi.le_def, not_forall, not_le] at hxF
      obtain ⟨e, he⟩ := hxF
      exact he.trans_le (single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ e))
    -- probability of avoiding `Z`
    let rr : ℕ → St n → ℝ≥0∞ := fun k => Nat.rec (fun _ => 1)
      (fun _ f x => if x ∈ Z then 0 else ex lam x (π'.1 x) f) k
    have rr0 : ∀ x, rr 0 x = 1 := fun _ => rfl
    have rrs : ∀ k x, rr (k+1) x = if x ∈ Z then 0 else ex lam x (π'.1 x) (rr k) := fun _ _ => rfl
    have hrsum : ∀ K x, ∑ k ∈ range K, rr (k+1) x ≤ V x := by
      intro K
      induction K with
      | zero => intro x; simp
      | succ K ih =>
        intro x
        by_cases hx : x ∈ Z
        · simp [rrs, hx]
        · refine le_trans ?_ (hV x hx)
          rw [sum_range_succ']
          have e1 : ∀ k, rr (k+1) x = ex lam x (π'.1 x) (rr k) := fun k => by rw [rrs, if_neg hx]
          simp_rw [e1]
          rw [add_comm]
          refine add_le_add ?_ ?_
          · rw [show rr 0 = fun _ => 1 from rfl, ex_const h]
          · rw [← ex_finset_sum]
            exact ex_mono fun y => ih y
    have hr0 : ∀ x, Tendsto (fun k => rr (k+1) x) atTop (𝓝 0) := by
      intro x
      have : ∑' k, rr (k+1) x ≠ ∞ := by
        rw [ENNReal.tsum_eq_iSup_nat]
        exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (iSup_le fun K => hrsum K x)
      have := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top this
      rwa [Nat.cofinite_eq_atTop] at this
    -- the limit `u`
    let u : St n → ℝ≥0∞ := fun x => ⨅ k, surv lam π' 0 k x
    have hu : ∀ x, Tendsto (fun k => surv lam π' 0 k x) atTop (𝓝 (u x)) := fun x =>
      tendsto_atTop_iInf (surv_anti h π' 0 x)
    have hu0 : u 0 = 0 := le_antisymm ((iInf_le _ 1).trans (by simp [surv])) bot_le
    have huC : ∀ x ∈ C, u x = 0 := fun x hx =>
      tendsto_nhds_unique (hu x) ((hCs x hx).congr fun k => (hsurv k x hx).symm)
    have hu1 : ∀ x, u x ≤ 1 := fun x => iInf_le _ 0
    have hharm : ∀ x ≠ 0, u x = ex lam x (π'.1 x) u := by
      intro x hx
      have a1 := (hu x).comp (tendsto_add_atTop_nat 1)
      have a2 : Tendsto (fun k => ex lam x (π'.1 x) (surv lam π' 0 k)) atTop
        (𝓝 (ex lam x (π'.1 x) u)) := ex_tendsto hu
      refine tendsto_nhds_unique (a1.congr fun k => ?_) a2
      simp [surv, hx]
    obtain ⟨x0, hx0, hmax⟩ := exists_max_image F u ⟨0, Finset.mem_Iic.2 fun _ => Nat.zero_le _⟩
    have hle : ∀ k x, u x ≤ u x0 + rr k x := by
      intro k
      induction k with
      | zero => intro x; rw [rr0]; exact (hu1 x).trans le_add_self
      | succ k ih =>
        intro x
        by_cases hx : x ∈ Z
        · rcases hx with hx | hx
          · rw [huC x hx]; exact bot_le
          · exact (hmax x hx).trans le_self_add
        · have hx0' : x ≠ 0 := by rintro rfl; exact hx (Or.inl h0C)
          rw [rrs, if_neg hx, hharm x hx0']
          calc _ ≤ ex lam x (π'.1 x) (fun y => u x0 + rr k y) := ex_mono ih
            _ = _ := by rw [ex_add, ex_const h]
    have hle' : ∀ x, u x ≤ u x0 := by
      intro x
      have := (hr0 x).const_add (u x0)
      rw [add_zero] at this
      exact ge_of_tendsto this (Eventually.of_forall fun k => hle (k+1) x)
    have hzero : ∀ (m : ℕ) (x : St n), tot x = m → u x = u x0 → u x0 = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro x hxm hx
        by_cases hx0' : x = 0
        · rw [← hx, hx0', hu0]
        · refine ih _ (hxm ▸ tot_next_lt (hs' x hx0')) _ rfl ?_
          by_contra hne
          have hlt : u (next x (π'.1 x) ∅) < u x0 := lt_of_le_of_ne (hle' _) hne
          have h3 : ex lam x (π'.1 x) u < ex lam x (π'.1 x) (fun _ => u x0) := by
            unfold ex
            refine ENNReal_sum_lt (i := ∅) (fun A _ => mul_le_mul_right (hle' _) _) (mem_univ _) ?_ ?_
            · exact (ENNReal.mul_lt_mul_iff_right (arr_empty_pos hl1).ne' (arr_ne_top _)).2 hlt
            · intro A _
              exact ENNReal.mul_ne_top (arr_ne_top A) (ne_top_of_le_ne_top ENNReal.one_ne_top (hu1 _))
          rw [ex_const h, ← hharm x hx0', hx] at h3
          exact lt_irrefl _ h3
    have hM : u x0 = 0 := hzero _ x0 rfl rfl
    intro x
    have := hu x
    rwa [le_antisymm ((hle' x).trans hM.le) bot_le] at this
where
  ex_finset_sum {x : St n} {M : Finset (E n)} {g : ℕ → St n → ℝ≥0∞} {K : ℕ} :
      ex lam x M (fun y => ∑ k ∈ range K, g k y) = ∑ k ∈ range K, ex lam x M (g k) := by
    unfold ex; simp_rw [mul_sum]; exact sum_comm
  ENNReal_sum_lt {ι : Type} {s : Finset ι} {f g : ι → ℝ≥0∞} {i : ι} (hfg : ∀ j ∈ s, f j ≤ g j)
      (hi : i ∈ s) (hlt : f i < g i) (hf : ∀ j ∈ s, f j ≠ ∞) : ∑ j ∈ s, f j < ∑ j ∈ s, g j := by
    classical
    rw [← add_sum_erase s f hi, ← add_sum_erase s g hi]
    refine ENNReal.add_lt_add_of_lt_of_le ?_ hlt (sum_le_sum fun j hj => hfg j (mem_of_mem_erase hj))
    exact ENNReal.sum_ne_top.2 fun j hj => hf j (mem_of_mem_erase hj)

end SwitchQ
