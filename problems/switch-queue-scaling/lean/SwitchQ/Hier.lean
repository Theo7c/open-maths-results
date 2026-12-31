import SwitchQ.Prob
import SwitchQ.Scales

/-! # The hierarchy of selections -/

open Finset

namespace SwitchQ

variable {n : ℕ}

/-- The largest cut deficit. -/
def defc (f : Fin n ⊕ Fin n → ℕ) (G : E n → ℕ) : ℕ :=
  univ.sup fun p : Finset (Fin n) × Finset (Fin n) =>
    ∑ i ∈ p.1, f (.inl i) - (∑ j ∈ p.2, f (.inr j) + ∑ e with e.1 ∈ p.1 ∧ e.2 ∉ p.2, G e)

lemma sel_ex (f : Fin n ⊕ Fin n → ℕ) (G : E n → ℕ) : ∃ σ : E n → ℕ, (∀ e, σ e ≤ G e) ∧
    (∀ v, deg σ v ≤ f v) ∧ ∑ i, f (.inl i) ≤ ∑ e, σ e + defc f G :=
  select_exists G f (defc f G) fun X W => by
    have := le_sup (f := fun p : Finset (Fin n) × Finset (Fin n) =>
      ∑ i ∈ p.1, f (.inl i) - (∑ j ∈ p.2, f (.inr j) + ∑ e with e.1 ∈ p.1 ∧ e.2 ∉ p.2, G e))
      (mem_univ (X, W))
    simp only at this
    unfold defc
    omega

/-- The selection rule. -/
noncomputable def sel (f : Fin n ⊕ Fin n → ℕ) (G : E n → ℕ) : E n → ℕ := (sel_ex f G).choose
lemma sel_le (f : Fin n ⊕ Fin n → ℕ) (G : E n → ℕ) (e) : sel f G e ≤ G e := (sel_ex f G).choose_spec.1 e
lemma sel_deg (f : Fin n ⊕ Fin n → ℕ) (G : E n → ℕ) (v) : deg (sel f G) v ≤ f v :=
  (sel_ex f G).choose_spec.2.1 v
lemma sel_sum (f : Fin n ⊕ Fin n → ℕ) (G : E n → ℕ) :
    ∑ i, f (.inl i) ≤ ∑ e, sel f G e + defc f G := (sel_ex f G).choose_spec.2.2

lemma sum_inl {M : Type} [AddCommMonoid M] (x : E n → M) (X : Finset (Fin n)) :
    ∑ i ∈ X, deg x (.inl i) = ∑ e, if e.1 ∈ X then x e else 0 := by
  classical
  rw [Fintype.sum_prod_type, ← sum_filter_add_sum_filter_not univ (· ∈ X)]
  rw [sum_eq_zero (s := filter (fun x => ¬ x ∈ X) univ), add_zero]
  · refine sum_congr (by ext; simp) fun i hi => ?_
    have hi := (mem_filter.1 hi).2
    simp only [deg, Sum.elim_inl, Sum.elim_inr, hi, if_true]
  · intro i hi; simp [(mem_filter.1 hi).2]

lemma sum_inr {M : Type} [AddCommMonoid M] (x : E n → M) (X : Finset (Fin n)) :
    ∑ i ∈ X, deg x (.inr i) = ∑ e, if e.2 ∈ X then x e else 0 := by
  classical
  rw [Fintype.sum_prod_type, sum_comm, ← sum_filter_add_sum_filter_not univ (· ∈ X)]
  rw [sum_eq_zero (s := filter (fun x => ¬ x ∈ X) univ), add_zero]
  · refine sum_congr (by ext; simp) fun i hi => ?_
    have hi := (mem_filter.1 hi).2
    simp only [deg, Sum.elim_inl, Sum.elim_inr, hi, if_true]
  · intro i hi; simp [(mem_filter.1 hi).2]

/-- One step of the deficit recursion. `Mh, Mh'` are the integer targets at two consecutive levels,
`p` what was selected in the two halves, `C` the packets with an allowed mark. -/
lemma defc_le (Mh Mh' p U C : E n → ℕ) (f : Fin n ⊕ Fin n → ℕ)
    (hf : ∀ v, deg Mh' v = 2 * deg Mh v + f v) (hp : ∀ v, deg p v ≤ 2 * deg Mh v)
    (hpU : ∀ e, p e ≤ U e) (hUC : ∀ e, U e ≤ C e) (ξ : ℝ)
    (hcut : ∀ X W : Finset (Fin n), ∑ e : E n, (if e.1 ∈ X ∧ e.2 ∉ W then (Mh' e : ℝ) - C e else
      if e.1 ∉ X ∧ e.2 ∈ W then (U e : ℝ) - Mh' e else 0) ≤ ξ) :
    (defc f (fun e => C e - p e) : ℝ) ≤ (2 * ∑ e, (Mh e : ℝ) - ∑ e, (p e : ℝ)) + ξ := by
  have main : ∀ X W : Finset (Fin n), (∑ i ∈ X, (f (.inl i) : ℝ)) -
      (∑ j ∈ W, (f (.inr j) : ℝ) + ∑ e with e.1 ∈ X ∧ e.2 ∉ W, ((C e : ℝ) - p e)) ≤
      (2 * ∑ e, (Mh e : ℝ) - ∑ e, (p e : ℝ)) + ξ := by
    intro X W
    have hf' : ∀ v, (f v : ℝ) = deg (fun e => (Mh' e : ℝ)) v - 2 * deg (fun e => (Mh e : ℝ)) v := by
      intro v; rw [← deg_cast, ← deg_cast, hf v]; push_cast; ring
    have hp' : ∀ v, deg (fun e => (p e : ℝ)) v ≤ 2 * deg (fun e => (Mh e : ℝ)) v := by
      intro v; rw [← deg_cast, ← deg_cast]; exact_mod_cast hp v
    have h1 : ∑ i ∈ X, deg (fun e => (p e : ℝ)) (.inl i) ≤ ∑ i ∈ X, 2 * deg (fun e => (Mh e : ℝ)) (.inl i) :=
      sum_le_sum fun i _ => hp' _
    have h2 : ∑ i ∈ W, (2 * deg (fun e => (Mh e : ℝ)) (.inr i) - deg (fun e => (p e : ℝ)) (.inr i)) ≤
        ∑ i, (2 * deg (fun e => (Mh e : ℝ)) (.inr i) - deg (fun e => (p e : ℝ)) (.inr i)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sub_nonneg.2 (hp' _)
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_deg_inr, sum_deg_inr] at h2
    rw [← mul_sum] at h1
    simp_rw [hf']
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    have h3 := hcut X W
    have h4 : ∑ i ∈ X, deg (fun e => (Mh' e : ℝ)) (.inl i) - ∑ i ∈ W, deg (fun e => (Mh' e : ℝ)) (.inr i) -
        ∑ e with e.1 ∈ X ∧ e.2 ∉ W, ((C e : ℝ) - p e) -
        (∑ i ∈ X, deg (fun e => (p e : ℝ)) (.inl i) - ∑ i ∈ W, deg (fun e => (p e : ℝ)) (.inr i)) ≤
        ∑ e : E n, (if e.1 ∈ X ∧ e.2 ∉ W then (Mh' e : ℝ) - C e else
          if e.1 ∉ X ∧ e.2 ∈ W then (U e : ℝ) - Mh' e else 0) := by
      rw [sum_inl, sum_inr, sum_inl, sum_inr, sum_filter, ← sum_sub_distrib, ← sum_sub_distrib,
        ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun e _ => ?_
      have : (p e : ℝ) ≤ U e := by exact_mod_cast hpU e
      by_cases a : e.1 ∈ X <;> by_cases b : e.2 ∈ W <;> simp [a, b] <;> first | linarith | exact hpU e
    linarith
  have h0 : 0 ≤ (2 * ∑ e, (Mh e : ℝ) - ∑ e, (p e : ℝ)) + ξ := by simpa using main ∅ ∅
  unfold defc
  obtain ⟨⟨X, W⟩, _, h⟩ := exists_mem_eq_sup (univ : Finset (Finset (Fin n) × Finset (Fin n)))
    univ_nonempty fun p' => ∑ i ∈ p'.1, f (.inl i) -
      (∑ j ∈ p'.2, f (.inr j) + ∑ e with e.1 ∈ p'.1 ∧ e.2 ∉ p'.2, (C e - p e))
  rw [h]
  have h5 := main X W
  have h6 : ((∑ i ∈ X, f (.inl i) - (∑ j ∈ W, f (.inr j) +
      ∑ e with e.1 ∈ X ∧ e.2 ∉ W, (C e - p e)) : ℕ) : ℝ) ≤ max 0 ((∑ i ∈ X, (f (.inl i) : ℝ)) -
      (∑ j ∈ W, (f (.inr j) : ℝ) + ∑ e with e.1 ∈ X ∧ e.2 ∉ W, ((C e : ℝ) - p e))) := by
    have e1 : ∑ e with e.1 ∈ X ∧ e.2 ∉ W, ((C e : ℝ) - p e) =
        ((∑ e with e.1 ∈ X ∧ e.2 ∉ W, (C e - p e) : ℕ) : ℝ) := by
      push_cast
      exact sum_congr rfl fun e _ => by rw [Nat.cast_sub ((hpU e).trans (hUC e))]
    rw [e1]
    rcases le_total (∑ i ∈ X, f (.inl i)) (∑ j ∈ W, f (.inr j) +
      ∑ e with e.1 ∈ X ∧ e.2 ∉ W, (C e - p e)) with h | h
    · rw [Nat.sub_eq_zero_of_le h]; simp
    · rw [Nat.cast_sub h]; push_cast; exact le_max_right _ _
  exact h6.trans (max_le h0 h5)

section
variable {Y : Type} (f : ℕ → Fin n ⊕ Fin n → ℕ) (C : ℕ → (ℕ → E n → Y) → E n → ℕ) (b : ℕ → ℕ)

/-- `TT j ω`: the packets of the first `j`-block selected at levels at most `j`. -/
noncomputable def TT : ℕ → (ℕ → E n → Y) → E n → ℕ
  | 0, _ => 0
  | j + 1, ω => fun e => (TT j ω e + TT j (sh (b j) ω) e) +
      sel (f (j + 1)) (fun e => C (j + 1) ω e - (TT j ω e + TT j (sh (b j) ω) e)) e

/-- The packets of the first `j`-block selected at its end. -/
noncomputable def sg : ℕ → (ℕ → E n → Y) → E n → ℕ
  | 0, _ => 0
  | j + 1, ω => sel (f (j + 1)) (fun e => C (j + 1) ω e - (TT f C b j ω e + TT f C b j (sh (b j) ω) e))

lemma TT_succ (j : ℕ) (ω) (e) : TT f C b (j + 1) ω e =
    (TT f C b j ω e + TT f C b j (sh (b j) ω) e) + sg f C b (j + 1) ω e := rfl

variable {f C b} {m : ℕ}
  (hC : ∀ j < m, ∀ ω e, C j ω e + C j (sh (b j) ω) e ≤ C (j + 1) ω e)
include hC

lemma TT_le (j : ℕ) (hj : j ≤ m) (ω) (e) : TT f C b j ω e ≤ C j ω e := by
  induction j generalizing ω with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [TT_succ]
    have h1 := ih (by omega) ω
    have h2 := ih (by omega) (sh (b j) ω)
    have h3 := hC j (by omega) ω e
    have h4 : sg f C b (j + 1) ω e ≤ _ := sel_le _ _ e
    omega

omit hC in
lemma TT_deg {F : ℕ → Fin n ⊕ Fin n → ℕ} (hF : ∀ j < m, ∀ v, F (j + 1) v = 2 * F j v + f (j + 1) v)
    (j : ℕ) (hj : j ≤ m) (ω) (v) : deg (TT f C b j ω) v ≤ F j v := by
  induction j generalizing ω with
  | zero =>
    have : deg (TT f C b 0 ω) v = 0 := by rw [deg_eq]; exact sum_eq_zero fun _ _ => rfl
    omega
  | succ j ih =>
    have h1 := ih (by omega) ω
    have h2 := ih (by omega) (sh (b j) ω)
    have h3 : deg (sg f C b (j + 1) ω) v ≤ f (j + 1) v := sel_deg _ _ v
    have h4 : deg (TT f C b (j + 1) ω) v = (deg (TT f C b j ω) v + deg (TT f C b j (sh (b j) ω)) v) +
        deg (sg f C b (j + 1) ω) v := by rw [← deg_add, ← deg_add]; rfl
    rw [h4, hF j (by omega)]; omega

/-- The total deficit. -/
noncomputable def Bd (f : ℕ → Fin n ⊕ Fin n → ℕ) (C : ℕ → (ℕ → E n → Y) → E n → ℕ) (b : ℕ → ℕ)
    (Mh : ℕ → E n → ℕ) (j : ℕ) (ω : ℕ → E n → Y) : ℝ :=
  ∑ e, (Mh j e : ℝ) - ∑ e, (TT f C b j ω e : ℝ)

omit hC in
lemma Bd_port {Mh : ℕ → E n → ℕ} (hF : ∀ j < m, ∀ v, deg (Mh (j + 1)) v = 2 * deg (Mh j) v + f (j + 1) v)
    (j : ℕ) (hj : j ≤ m) (ω) (v) :
    ((deg (Mh j) v : ℕ) : ℝ) ≤ (deg (TT f C b j ω) v : ℕ) + Bd f C b Mh j ω := by
  have h := fun v => (Nat.cast_le (α := ℝ)).2 (TT_deg (f := f) (C := C) (b := b) (F := fun j => deg (Mh j)) hF j hj ω v)
  have e1 : ∀ x : E n → ℕ, ∑ e, (x e : ℝ) = ((∑ e, x e : ℕ) : ℝ) := fun x => by push_cast; rfl
  unfold Bd
  rw [e1, e1]
  rcases v with i | i
  · rw [← sum_deg_inl, ← sum_deg_inl]
    push_cast
    rw [← sum_sub_distrib]
    have := single_le_sum (f := fun i => ((deg (Mh j) (.inl i) : ℕ) : ℝ) - (deg (TT f C b j ω) (.inl i) : ℕ))
      (fun i _ => sub_nonneg.2 (h (.inl i))) (mem_univ i)
    linarith
  · rw [← sum_deg_inr, ← sum_deg_inr]
    push_cast
    rw [← sum_sub_distrib]
    have := single_le_sum (f := fun i => ((deg (Mh j) (.inr i) : ℕ) : ℝ) - (deg (TT f C b j ω) (.inr i) : ℕ))
      (fun i _ => sub_nonneg.2 (h (.inr i))) (mem_univ i)
    linarith

omit hC in
lemma Bd_nonneg {Mh : ℕ → E n → ℕ} (hF : ∀ j < m, ∀ v, deg (Mh (j + 1)) v = 2 * deg (Mh j) v + f (j + 1) v)
    (j : ℕ) (hj : j ≤ m) (ω) : 0 ≤ Bd f C b Mh j ω := by
  have h := fun v => TT_deg (f := f) (C := C) (b := b) (F := fun j => deg (Mh j)) hF j hj ω v
  unfold Bd
  rw [sub_nonneg]
  have := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => h (.inl i)
  rw [sum_deg_inl, sum_deg_inl] at this
  exact_mod_cast this

lemma Bd_succ {Mh : ℕ → E n → ℕ} (hF : ∀ j < m, ∀ v, deg (Mh (j + 1)) v = 2 * deg (Mh j) v + f (j + 1) v)
    (j : ℕ) (hj : j < m) (ω) (ξ : ℝ)
    (hcut : ∀ X W : Finset (Fin n), ∑ e : E n, (if e.1 ∈ X ∧ e.2 ∉ W then (Mh (j + 1) e : ℝ) - C (j + 1) ω e
      else if e.1 ∉ X ∧ e.2 ∈ W then ((C j ω e + C j (sh (b j) ω) e : ℕ) : ℝ) - Mh (j + 1) e else 0) ≤ ξ) :
    Bd f C b Mh (j + 1) ω ≤ 2 * (Bd f C b Mh j ω + Bd f C b Mh j (sh (b j) ω)) + ξ := by
  set p : E n → ℕ := fun e => TT f C b j ω e + TT f C b j (sh (b j) ω) e with hp
  have h1 := defc_le (Mh j) (Mh (j + 1)) p (fun e => C j ω e + C j (sh (b j) ω) e) (C (j + 1) ω) (f (j + 1))
    (hF j hj) (fun v => by
      rw [hp, deg_add]
      have a := TT_deg (f := f) (C := C) (b := b) (F := fun j => deg (Mh j)) hF j hj.le ω v
      have b := TT_deg (f := f) (C := C) (b := b) (F := fun j => deg (Mh j)) hF j hj.le (sh (b j) ω) v
      omega)
    (fun e => add_le_add (TT_le hC j hj.le ω e) (TT_le hC j hj.le _ e)) (hC j hj ω) ξ hcut
  have h2 := sel_sum (f (j + 1)) (fun e => C (j + 1) ω e - p e)
  have h3 : (∑ i, f (j + 1) (.inl i) : ℕ) + 2 * ∑ e, Mh j e = ∑ e, Mh (j + 1) e := by
    rw [← sum_deg_inl (Mh j), ← sum_deg_inl (Mh (j + 1)), mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [hF j hj]; ring
  have h4 : ∑ e, (TT f C b (j + 1) ω e : ℝ) = ∑ e, (p e : ℝ) +
      ∑ e, (sel (f (j + 1)) (fun e => C (j + 1) ω e - p e) e : ℝ) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun e _ => by rw [← Nat.cast_add]; rfl
  have h5 : ∑ e, (p e : ℝ) = ∑ e, (TT f C b j ω e : ℝ) + ∑ e, (TT f C b j (sh (b j) ω) e : ℝ) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun e _ => by rw [← Nat.cast_add]
  have h2' : ((∑ i, f (j + 1) (.inl i) : ℕ) : ℝ) ≤
      ∑ e, (sel (f (j + 1)) (fun e => C (j + 1) ω e - p e) e : ℝ) + defc (f (j + 1)) (fun e => C (j + 1) ω e - p e) := by
    exact_mod_cast h2
  have h3' : ((∑ i, f (j + 1) (.inl i) : ℕ) : ℝ) + 2 * ∑ e, (Mh j e : ℝ) = ∑ e, (Mh (j + 1) e : ℝ) := by
    exact_mod_cast h3
  unfold Bd
  rw [h4]
  linarith

omit hC in
lemma TT_loc (hL : ∀ j, Loc (b j) (C j)) (hb : ∀ j, b (j + 1) = b j + b j) (j : ℕ) :
    Loc (b j) (TT f C b j) := by
  induction j with
  | zero => intro _ _ _; rfl
  | succ j ih =>
    intro ω ω' hh
    have h1 := ih ω ω' fun t ht => hh t (by rw [hb]; omega)
    have h2 : TT f C b j (sh (b j) ω) = TT f C b j (sh (b j) ω') :=
      ih.shift (b j) ω ω' fun t ht => hh t (by rw [hb]; omega)
    have h3 := hL (j + 1) ω ω' hh
    funext e
    change (TT f C b j ω e + TT f C b j (sh (b j) ω) e) + sel (f (j + 1)) (fun e => C (j + 1) ω e -
      (TT f C b j ω e + TT f C b j (sh (b j) ω) e)) e = _
    rw [h1, h2, h3]; rfl

omit hC in
lemma sg_loc (hL : ∀ j, Loc (b j) (C j)) (hb : ∀ j, b (j + 1) = b j + b j) (j : ℕ) :
    Loc (b j) (sg f C b j) := by
  cases j with
  | zero => intro _ _ _; rfl
  | succ j =>
    intro ω ω' hh
    have ih := TT_loc (f := f) hL hb j
    have h1 := ih ω ω' fun t ht => hh t (by rw [hb]; omega)
    have h2 : TT f C b j (sh (b j) ω) = TT f C b j (sh (b j) ω') :=
      ih.shift (b j) ω ω' fun t ht => hh t (by rw [hb]; omega)
    have h3 := hL (j + 1) ω ω' hh
    change sel (f (j + 1)) (fun e => C (j + 1) ω e -
      (TT f C b j ω e + TT f C b j (sh (b j) ω) e)) = _
    rw [h1, h2, h3]; rfl

end
end SwitchQ
