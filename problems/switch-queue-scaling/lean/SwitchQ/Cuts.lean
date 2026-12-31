import SwitchQ.Strength

/-! # Karger's bound on the number of light cuts, by contraction -/

open Finset

namespace SwitchQ

lemma card_cuts_aux (q : ℕ) (hq : 1 ≤ q) (a : ℝ) (ha : 2 * a ≤ q) (m : ℕ) :
    ∀ (ι V : Type) [Fintype ι] [Fintype V] [DecidableEq V] (l r : ι → V) (w : ι → ℝ),
      (∀ i, 0 ≤ w i) → Fintype.card V = m →
      (∀ S : Finset V, S.Nonempty → S ≠ univ → 1 ≤ ∑ i with Cr l r S i, w i) →
      #{S : Finset V | ∑ i with Cr l r S i, w i ≤ a} ≤ 2 ^ q * (max m q).choose q := by
  induction m with
  | zero =>
    intro ι V _ _ _ l r w _ hV _
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_finset, hV, max_eq_right (Nat.zero_le q), Nat.choose_self]
    simpa using Nat.one_le_two_pow
  | succ m ih =>
    intro ι V _ _ _ l r w hw hV hcut
    by_cases hmq : m + 1 ≤ q
    · refine (card_le_univ _).trans ?_
      rw [Fintype.card_finset, hV, max_eq_right hmq, Nat.choose_self, mul_one]
      exact Nat.pow_le_pow_right (by norm_num) hmq
    push Not at hmq
    classical
    set F : Finset (Finset V) := {S : Finset V | ∑ i with Cr l r S i, w i ≤ a} with hF
    -- total weight of non-loops
    have hsing : ∀ v : V, 1 ≤ ∑ i with Cr l r {v} i, w i := by
      intro v
      refine hcut _ (singleton_nonempty v) fun h => ?_
      have := congrArg card h
      rw [card_singleton, card_univ, hV] at this; omega
    have hW : ((m + 1 : ℕ) : ℝ) ≤ 2 * ∑ i with l i ≠ r i, w i := by
      calc ((m + 1 : ℕ) : ℝ) = ∑ v : V, (1 : ℝ) := by simp [hV]
        _ ≤ ∑ v : V, ∑ i with Cr l r {v} i, w i := sum_le_sum fun v _ => hsing v
        _ = ∑ i, ∑ v : V, if Cr l r {v} i then w i else 0 := by
            simp_rw [sum_filter]; exact sum_comm
        _ ≤ ∑ i, if l i ≠ r i then 2 * w i else 0 := by
            refine sum_le_sum fun i _ => ?_
            split_ifs with h
            · calc _ ≤ ∑ v : V, ((if l i = v then w i else 0) + if r i = v then w i else 0) := by
                    refine sum_le_sum fun v _ => ?_
                    simp only [Cr, mem_singleton]
                    have := hw i
                    by_cases h1 : l i = v <;> by_cases h2 : r i = v <;> simp [h1, h2, this]
                _ = _ := by rw [sum_add_distrib]; simp; ring
            · push Not at h
              simp [Cr, h]
        _ = _ := by rw [← sum_filter, mul_sum]
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    -- a good edge to contract
    obtain ⟨i, hi, hgood⟩ : ∃ i, l i ≠ r i ∧
        (#F : ℝ) * (((m + 1 : ℕ) : ℝ) - q) ≤ ((m + 1 : ℕ) : ℝ) * #{S ∈ F | ¬ Cr l r S i} := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ i with l i ≠ r i, w i * (((m + 1 : ℕ) : ℝ) * #{S ∈ F | Cr l r S i}) ≤
          ((m + 1 : ℕ) : ℝ) * (#F * a) := by
        calc _ ≤ ∑ i, w i * (((m + 1 : ℕ) : ℝ) * #{S ∈ F | Cr l r S i}) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by
                have := hw i; positivity
          _ = ((m + 1 : ℕ) : ℝ) * ∑ S ∈ F, ∑ i with Cr l r S i, w i := by
              simp_rw [sum_filter]
              rw [sum_comm, mul_sum]
              refine sum_congr rfl fun i _ => ?_
              rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ hm1.le
              rw [← nsmul_eq_mul, ← sum_const]
              exact sum_le_sum fun S hS => (mem_filter.1 hS).2
      have h2 : ∀ i, l i ≠ r i → (#F : ℝ) * q < ((m + 1 : ℕ) : ℝ) * #{S ∈ F | Cr l r S i} := by
        intro i hi
        have h3 := hcon i hi
        have h4 : (#{S ∈ F | Cr l r S i} : ℝ) + #{S ∈ F | ¬ Cr l r S i} = #F := by
          exact_mod_cast card_filter_add_card_filter_not (s := F) (Cr l r · i)
        have : ((m + 1 : ℕ) : ℝ) * #{S ∈ F | ¬ Cr l r S i} =
          ((m + 1 : ℕ) : ℝ) * #F - ((m + 1 : ℕ) : ℝ) * #{S ∈ F | Cr l r S i} := by rw [← h4]; ring
        rw [this] at h3
        linarith
      have h5 : ∃ i, l i ≠ r i ∧ 0 < w i := by
        by_contra h
        push Not at h
        have : ∑ i with l i ≠ r i, w i ≤ 0 :=
          sum_nonpos fun i hi => h i (mem_filter.1 hi).2
        linarith
      have h6 : ∑ i with l i ≠ r i, w i * (#F * q : ℝ) <
          ∑ i with l i ≠ r i, w i * (((m + 1 : ℕ) : ℝ) * #{S ∈ F | Cr l r S i}) := by
        obtain ⟨i, h7, h8⟩ := h5
        refine sum_lt_sum (fun j hj => ?_) ⟨i, by simp [h7], ?_⟩
        · exact mul_le_mul_of_nonneg_left (h2 j (mem_filter.1 hj).2).le (hw j)
        · exact mul_lt_mul_of_pos_left (h2 i h7) h8
      rw [← sum_mul] at h6
      have hFq : (0 : ℝ) ≤ #F * q := by positivity
      have h9 : ((m + 1 : ℕ) : ℝ) * (#F * a) ≤ (∑ i with l i ≠ r i, w i) * (#F * q) := by
        have : (#F : ℝ) * (2 * a) ≤ #F * q := mul_le_mul_of_nonneg_left ha (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left this hm1.le, mul_le_mul_of_nonneg_right hW hFq]
      linarith
    -- contract it
    let V' := {x : V // x ≠ r i}
    let c : V → V' := fun x => if h : x = r i then ⟨l i, hi⟩ else ⟨x, h⟩
    have hpre : ∀ (S' : Finset V') (j : ι),
        Cr (fun j => c (l j)) (fun j => c (r j)) S' j ↔ Cr l r ({x | c x ∈ S'} : Finset V) j := by
      intro S' j; simp [Cr]
    have h1 := ih ι V' (fun j => c (l j)) (fun j => c (r j)) w hw
      (by rw [Fintype.card_subtype_compl, hV]; simp) (by
        intro S' hne hn
        simp_rw [hpre]
        have hc : ∀ y : V', c y.1 = y := fun y => by simp [c, y.2]
        refine hcut _ ?_ ?_
        · obtain ⟨y, hy⟩ := hne; exact ⟨y.1, by simp [hc, hy]⟩
        · intro h; refine hn (eq_univ_iff_forall.2 fun y => ?_)
          have := eq_univ_iff_forall.1 h y.1
          simpa [hc] using this)
    have h2 : #{S ∈ F | ¬ Cr l r S i} ≤
        #{S' : Finset V' | ∑ j with Cr (fun j => c (l j)) (fun j => c (r j)) S' j, w j ≤ a} := by
      have hinv : ∀ S : Finset V, ¬ Cr l r S i →
          ({x | c x ∈ ({y : V' | y.1 ∈ S} : Finset V')} : Finset V) = S := by
        intro S hS
        ext x
        simp only [mem_filter, mem_univ, true_and, c]
        split_ifs with h
        · subst h; unfold Cr at hS; tauto
        · rfl
      refine card_le_card_of_injOn (fun S => ({y : V' | y.1 ∈ S} : Finset V')) ?_ ?_
      · intro S hS
        simp only [coe_filter, Set.mem_ofPred_eq, hF, mem_filter, mem_univ, true_and] at hS ⊢
        simp_rw [hpre]
        rw [hinv S hS.2]; exact hS.1
      · intro S hS S' hS' h
        simp only [coe_filter, Set.mem_ofPred_eq] at hS hS'
        rw [← hinv S hS.2, ← hinv S' hS'.2]
        simp only at h
        rw [h]
    have h3 : (#{S ∈ F | ¬ Cr l r S i} : ℝ) ≤ 2 ^ q * m.choose q := by
      have := h2.trans h1
      rw [max_eq_left (by omega)] at this
      exact_mod_cast this
    rw [max_eq_left (by omega)]
    have h4 : (m.choose q : ℝ) * ((m + 1 : ℕ) : ℝ) = (m+1).choose q * (((m + 1 : ℕ) : ℝ) - q) := by
      have := Nat.choose_mul_succ_eq m q
      rw [← Nat.cast_sub (by omega : q ≤ m + 1)]
      exact_mod_cast this
    have h5 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) - q := by
      have : (q : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hmq
      linarith
    have h6 : (#F : ℝ) * (((m + 1 : ℕ) : ℝ) - q) ≤
        (2 ^ q * (m+1).choose q) * (((m + 1 : ℕ) : ℝ) - q) := by
      calc _ ≤ _ := hgood
        _ ≤ ((m + 1 : ℕ) : ℝ) * (2 ^ q * m.choose q) := mul_le_mul_of_nonneg_left h3 hm1.le
        _ = _ := by linear_combination (2:ℝ) ^ q * h4
    have := le_of_mul_le_mul_right h6 h5
    exact_mod_cast this

/-- In a graph on at most `N` vertices all of whose cuts weigh at least one, at most `(2N)^q` cuts
weigh at most `a`, when `q ≥ 2a`. -/
theorem card_cuts {ι V : Type} [Fintype ι] [Fintype V] [DecidableEq V] (l r : ι → V) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hcut : ∀ S : Finset V, S.Nonempty → S ≠ univ → 1 ≤ ∑ i with Cr l r S i, w i)
    (N : ℕ) (hN : Fintype.card V ≤ N) (hN1 : 1 ≤ N) (q : ℕ) (hq : 1 ≤ q) (a : ℝ) (ha : 2 * a ≤ q) :
    #{S : Finset V | ∑ i with Cr l r S i, w i ≤ a} ≤ (2 * N) ^ q := by
  refine (card_cuts_aux q hq a ha _ ι V l r w hw rfl hcut).trans ?_
  rw [mul_pow]
  refine Nat.mul_le_mul_left _ ?_
  rcases le_total (Fintype.card V) q with h | h
  · rw [max_eq_right h, Nat.choose_self]; exact Nat.one_le_pow _ _ hN1
  · rw [max_eq_left h]; exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hN _)

open MeasureTheory in
/-- Exponential moment bound for a family of pairs. -/
def MGF {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω) (P : ι → ℝ) (b : ℝ) (x x' : ι → Ω → ℝ) : Prop :=
  ∀ s s' : ι → ℝ, (∀ e, |s e| ≤ 1) → (∀ e, |s' e| ≤ 1) → (∀ e, s e = 0 ∨ s' e = 0) →
    Integrable (fun ω => Real.exp (∑ e, (s e * x e ω + s' e * x' e ω))) μ ∧
    ∫ ω, Real.exp (∑ e, (s e * x e ω + s' e * x' e ω)) ∂μ ≤ Real.exp (b * ∑ e, (s e ^ 2 + s' e ^ 2) * P e)

end SwitchQ
