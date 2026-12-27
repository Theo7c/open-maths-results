/-
Layer 3: trees, the ordered table, and `core_of_checkAll`: an accepted certificate proves `Core`.
-/
import Lemmas

namespace D8

/-! ### The two kinds of relabelling are symmetries -/

theorem sgn_congr {c d i j : ℕ} (h : c.testBit i = d.testBit j) : sgn c i = sgn d j := by
  unfold sgn; rw [h]

theorem swapBits_testBit (c i j k : ℕ) (hij : c.testBit i ≠ c.testBit j) :
    (c ^^^ (1 <<< i) ^^^ (1 <<< j)).testBit k = c.testBit (Equiv.swap i j k) := by
  have hne : i ≠ j := by rintro rfl; exact hij rfl
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Nat.testBit_two_pow]
  by_cases h1 : k = i
  · subst h1
    rw [Equiv.swap_apply_left]
    have : ¬ j = k := fun h => hne h.symm
    simp only [this, decide_true, decide_false, Bool.xor_true, Bool.xor_false]
    cases h : c.testBit k <;> cases h' : c.testBit j <;> simp_all
  · by_cases h2 : k = j
    · subst h2
      rw [Equiv.swap_apply_right]
      simp only [hne, decide_true, decide_false, Bool.xor_true, Bool.xor_false]
      cases h : c.testBit k <;> cases h' : c.testBit i <;> simp_all
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [Ne.symm h1, Ne.symm h2]

theorem swap_sym {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    Sym (fun c => swapBits c i j) (Equiv.swap i j) 1 where
  sign := Or.inl rfl
  sgn c k _ := by
    rw [one_mul]
    apply sgn_congr
    unfold swapBits
    by_cases h : c.testBit i = c.testBit j
    · simp only [h, beq_self_eq_true, ite_true]
      by_cases h1 : k = i
      · subst h1; rw [Equiv.swap_apply_left, h]
      · by_cases h2 : k = j
        · subst h2; rw [Equiv.swap_apply_right, h]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · rw [ite_eq_right (by simpa using h)]
      exact swapBits_testBit c i j k h
  lt k hk := by
    by_cases h1 : k = i
    · subst h1; rwa [Equiv.swap_apply_left]
    · by_cases h2 : k = j
      · subst h2; rwa [Equiv.swap_apply_right]
      · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
  fix k hk := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  bound c hc := by
    unfold swapBits
    split
    · exact hc
    · have : ∀ i < 8, 1 <<< i < 2 ^ 8 := by decide
      exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hc (this i hi)) (this j hj)

theorem swap_invol {c i j : ℕ} (hc : c < 256) (hi : i < 8) (hj : j < 8) :
    swapBits (swapBits c i j) i j = c := by
  have h := swap_sym hi hj
  have hb := h.bound _ (h.bound _ hc)
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · have h1 := h.sgn (swapBits c i j) k hk
    have h2 := h.sgn c _ (h.lt k hk)
    simp only [one_mul] at h1 h2
    rw [h2, Equiv.swap_apply_self] at h1
    unfold sgn at h1
    cases hx : (swapBits (swapBits c i j) i j).testBit k <;> cases hy : c.testBit k <;>
      simp [hx, hy] at h1 ⊢
  · have hp : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hp), Nat.testBit_lt_two_pow (by omega)]

theorem pick_testBit (c p i k : ℕ) : (pick c p i).testBit k = (decide (k = i) && c.testBit (perm p i)) := by
  unfold pick
  rw [Nat.testBit_shiftLeft]
  by_cases h : k = i
  · subst h
    simp only [ge_iff_le, le_refl, decide_true, Bool.true_and, Nat.sub_self]
    rw [Nat.testBit_zero, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    simp
  · simp only [h, decide_false, Bool.false_and, Bool.and_eq_false_imp, decide_eq_true_eq]
    intro hk
    rw [Nat.testBit_lt_two_pow]
    calc _ < 2 := Nat.mod_lt _ (by norm_num)
      _ = 2 ^ 1 := rfl
      _ ≤ 2 ^ (k - i) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem relabel_testBit (p neg c k : ℕ) (hk : k < 8) :
    (relabel p neg c).testBit k = (if neg = 1 then !c.testBit (perm p k) else c.testBit (perm p k)) := by
  have h255 : (255 : ℕ).testBit k = true := by revert k; decide
  unfold relabel
  split <;> rename_i hn <;> simp only [beq_iff_eq] at hn <;>
    simp only [hn, ite_true, ite_false, Nat.testBit_xor, Nat.testBit_or, pick_testBit, h255] <;>
    interval_cases k <;> simp

theorem perm_surj {p : ℕ} (h : isPerm p = true) : ∀ k < 8, ∃ i < 8, perm p i = k := by
  intro k hk
  unfold isPerm at h
  have h1 := beq_iff_eq.1 h
  have h255 : (255 : ℕ).testBit k = true := by revert k; decide
  rw [← h1] at h255
  simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq] at h255
  rcases h255 with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact ⟨0, by norm_num, h⟩
  · exact ⟨1, by norm_num, h⟩
  · exact ⟨2, by norm_num, h⟩
  · exact ⟨3, by norm_num, h⟩
  · exact ⟨4, by norm_num, h⟩
  · exact ⟨5, by norm_num, h⟩
  · exact ⟨6, by norm_num, h⟩
  · exact ⟨7, by norm_num, h⟩

theorem perm_lt (p i : ℕ) : perm p i < 8 := Nat.mod_lt _ (by norm_num)

theorem perm_bij {p : ℕ} (h : isPerm p = true) :
    Function.Bijective (fun i => if i < 8 then perm p i else i) := by
  have hs : Function.Surjective (fun i : Fin 8 => (⟨perm p i, perm_lt p i⟩ : Fin 8)) := by
    intro k
    obtain ⟨i, hi, hk⟩ := perm_surj h k k.2
    exact ⟨⟨i, hi⟩, Fin.ext hk⟩
  have hinj := Finite.injective_iff_surjective.2 hs
  constructor
  · intro a b hab
    simp only at hab
    split at hab <;> split at hab
    · rename_i ha hb
      have := @hinj ⟨a, ha⟩ ⟨b, hb⟩ (Fin.ext hab)
      simpa using this
    · have := perm_lt p a; omega
    · have := perm_lt p b; omega
    · exact hab
  · intro k
    by_cases hk : k < 8
    · obtain ⟨i, hi, hk⟩ := perm_surj h k hk
      exact ⟨i, by simp [hi, hk]⟩
    · exact ⟨k, by simp [hk]⟩

theorem relabel_sym {p : ℕ} (neg : ℕ) (h : isPerm p = true) :
    ∃ σ s, Sym (relabel p neg) σ s := by
  refine ⟨Equiv.ofBijective _ (perm_bij h), if neg = 1 then -1 else 1, ?_, ?_, ?_, ?_, ?_⟩
  · split <;> simp
  · intro c i hi
    simp only [Equiv.ofBijective_apply, hi, ite_true]
    unfold sgn
    rw [relabel_testBit p neg c i hi]
    split <;> cases c.testBit (perm p i) <;> simp
  · intro i hi
    simp only [Equiv.ofBijective_apply, hi, ite_true]; exact perm_lt p i
  · intro i hi
    simp only [Equiv.ofBijective_apply]; rw [ite_eq_right (by omega)]
  · intro c _
    have hp : ∀ i < 8, pick c p i < 2 ^ 8 := by
      intro i hi
      apply Nat.lt_pow_two_of_testBit
      intro k hk
      rw [pick_testBit]; simp; omega
    have hm : ∀ {x y : ℕ}, x < 2 ^ 8 → y < 2 ^ 8 → x ||| y < 2 ^ 8 := Nat.or_lt_two_pow
    unfold relabel
    have := hm (hm (hm (hm (hm (hm (hm (hp 0 (by norm_num)) (hp 1 (by norm_num)))
      (hp 2 (by norm_num))) (hp 3 (by norm_num))) (hp 4 (by norm_num))) (hp 5 (by norm_num)))
      (hp 6 (by norm_num))) (hp 7 (by norm_num))
    split
    · exact Nat.xor_lt_two_pow (by norm_num) this
    · exact this

/-! ### Reasons -/

/-- every entry of the array is excluded -/
def AllRef (B : Array (List ℕ)) (n : ℕ) : Prop := ∀ i < n, ∀ r, B[i]? = some r → Ref r

theorem matches_sound {B : Array (List ℕ)} {n idx p neg : ℕ} {g : List ℕ} (hB : AllRef B n)
    (hi : idx < n) (h : matches? B idx p neg g = true) : Ref g := by
  unfold matches? at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hp, h⟩ := h
  split at h
  · rename_i r hr
    obtain ⟨σ, s, hsym⟩ := relabel_sym neg hp
    intro A hA hle
    refine hB idx hi r hr _ (hsym.min hA) ?_
    have : (r : Multiset ℕ) = (g : Multiset ℕ).map (relabel p neg) :=
      (Multiset.coe_eq_coe.2 (List.isPerm_iff.1 h)).symm
    rw [this]
    exact Multiset.map_le_map hle
  · simp at h

theorem lt_size {B : Array (List ℕ)} {n idx p neg : ℕ} {g : List ℕ} (hn : B.size ≤ n)
    (h : matches? B idx p neg g = true) : idx < n := by
  by_contra hcon
  unfold matches? at h
  rw [Array.getElem?_eq_none (by omega)] at h
  simp at h

theorem sub_sublist : ∀ (h : List ℕ) (m : ℕ), (sub h m).Sublist h := by
  intro h
  induction h with
  | nil => intro m; exact List.Sublist.refl _
  | cons c h ih =>
    intro m
    unfold sub
    split
    · exact (ih _).cons_cons c
    · exact (ih _).cons c

theorem reason_sound {T B : Array (List ℕ)} {own v w : ℕ} {h : List ℕ} {R : Multiset ℕ}
    (hT : AllRef T own) (hB : AllRef B B.size) (hA : Min (h + R)) (hv : v ∈ R)
    (hr : reason T B own h v w = true) : False := by
  have hle : ((sub h (w >>> 44) ++ [v] : List ℕ) : Multiset ℕ) ≤ (h : Multiset ℕ) + R := by
    rw [← Multiset.coe_add]
    exact add_le_add (Multiset.coe_le.2 (sub_sublist h _).subperm) (by simpa using hv)
  unfold reason at hr
  simp only at hr
  split at hr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    refine hA.no_zero hle (by simp) (sumZ_of_zeroSum hr.2) ?_
    have := Multiset.card_pos_iff_exists_mem.2 ⟨v, hv⟩
    rw [Multiset.card_add, Multiset.coe_card, Multiset.coe_card]; omega
  · split at hr
    · exact matches_sound hB (lt_size le_rfl hr) hr _ hA hle
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      exact matches_sound hT hr.1 hr.2 _ hA hle

theorem whys_sound {T B : Array (List ℕ)} {own e : ℕ} {h : List ℕ} : ∀ (vs ws : List ℕ),
    whys T B own h e vs ws = true → ∀ v ∈ vs, e.testBit v = false →
      ∃ w, reason T B own h v w = true := by
  intro vs
  induction vs with
  | nil => intro ws _ v hv; simp at hv
  | cons u vs ih =>
    intro ws hw v hv he
    unfold whys at hw
    split at hw
    · rename_i hu
      rcases List.mem_cons.1 hv with rfl | hv
      · rw [he] at hu; simp at hu
      · exact ih ws hw v hv he
    · cases ws with
      | nil => simp at hw
      | cons w ws =>
        simp only [Bool.and_eq_true] at hw
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨w, hw.1⟩
        · exact ih ws hw.2 v hv he

/-! ### The functional -/

theorem dot_sum (A : Multiset ℕ) : ∀ xs : List ℤ,
    (A.map (dot xs)).sum = ∑ k ∈ Finset.range xs.length, xs.getD k 0 * (A.map (sgn · k)).sum := by
  have h1 : ∀ (xs : List ℤ) (c : ℕ), dot xs c = ∑ k ∈ Finset.range xs.length, xs.getD k 0 * sgn c k := by
    intro xs
    induction xs with
    | nil => intro c; simp [dot]
    | cons x xs ih =>
      intro c
      rw [List.length_cons, Finset.sum_range_succ', dot, ih, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [List.getD_cons_succ]
        congr 1
        exact sgn_congr (by rw [Nat.testBit_succ])
      · unfold sgn
        rw [Nat.testBit_zero]
        by_cases h : c % 2 = 1 <;> simp [h]
  intro xs
  induction A using Multiset.induction with
  | empty => simp
  | cons c A ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [ih, h1]

theorem dot_zero {A : Multiset ℕ} (hA : SumZ A) {xs : List ℤ} (hx : xs.length = 8) :
    (A.map (dot xs)).sum = 0 := by
  rw [dot_sum, hx]
  exact Finset.sum_eq_zero fun k hk => by rw [hA k (Finset.mem_range.1 hk), mul_zero]

def popn : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, c => c % 2 + popn n (c / 2)

theorem negs_mem : ∀ (xs : List ℤ) (b c p : ℕ) (s : ℤ) (acc : List ℕ),
    (∀ x ∈ acc, x ∈ negs xs b c p s acc) ∧
    ∀ d < 2 ^ xs.length, s + dot xs d < 0 → 3 ≤ p + popn xs.length d → p + popn xs.length d ≤ 5 →
      c + b * d ∈ negs xs b c p s acc := by
  intro xs
  induction xs with
  | nil =>
    intro b c p s acc
    constructor
    · intro x hx; unfold negs; split
      · exact List.mem_cons_of_mem _ hx
      · exact hx
    · intro d hd hs h1 h2
      simp only [List.length_nil, pow_zero, Nat.lt_one_iff] at hd
      subst hd
      simp only [dot, popn, List.length_nil, add_zero] at hs h1 h2
      simp [negs, hs, h1, h2]
  | cons x xs ih =>
    intro b c p s acc
    unfold negs
    obtain ⟨i1, i2⟩ := ih (2 * b) c p (s - x) acc
    obtain ⟨j1, j2⟩ := ih (2 * b) (c + b) (p + 1) (s + x) (negs xs (2 * b) c p (s - x) acc)
    refine ⟨fun y hy => j1 y (i1 y hy), fun d hd hs h1 h2 => ?_⟩
    have hd' : d / 2 < 2 ^ xs.length := by rw [List.length_cons, pow_succ] at hd; omega
    simp only [dot, List.length_cons, popn] at hs h1 h2
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · simp only [h] at hs h1 h2
      have := j1 _ (i2 (d / 2) hd' (by simp at hs; linarith) (by omega) (by omega))
      have e : c + 2 * b * (d / 2) = c + b * d := by
        conv_rhs => rw [← Nat.div_add_mod d 2, h]
        ring
      rwa [e] at this
    · simp only [h] at hs h1 h2
      have := j2 (d / 2) hd' (by simp at hs; linarith) (by omega) (by omega)
      have e : c + b + 2 * b * (d / 2) = c + b * d := by
        conv_rhs => rw [← Nat.div_add_mod d 2, h]
        ring
      rwa [e] at this

theorem popn_valid : ∀ c < 256, isValid c = true → 3 ≤ popn 8 c ∧ popn 8 c ≤ 5 := by decide +kernel

theorem mem_negs {xs : List ℤ} (hx : xs.length = 8) {c : ℕ} (hc : Valid c) (h : dot xs c < 0) :
    c ∈ negs xs 1 0 0 0 [] := by
  have hp := popn_valid c hc.lt hc
  have := (negs_mem xs 1 0 0 0 []).2 c (by rw [hx]; exact hc.lt) (by linarith)
    (by rw [hx]; omega) (by rw [hx]; omega)
  simpa using this

/-! ### Children -/

/-- no smallest failing array is `h` plus columns outside `ex` -/
def RefS (s : List ℕ × ℕ) : Prop :=
  ∀ R : Multiset ℕ, Min (s.1 + R) → (∀ c ∈ R, s.2.testBit c = false) → False

def Step (sw : List (ℕ × ℕ)) (y z : ℕ) : Prop := ∃ ij ∈ sw, z = swapBits y ij.1 ij.2
abbrev Reach (sw : List (ℕ × ℕ)) := Relation.ReflTransGen (Step sw)

theorem testBit_insert {e z u : ℕ} (h : (e ||| 1 <<< z).testBit u = true) :
    e.testBit u = true ∨ u = z := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.imp id Eq.symm

theorem spread_sound (y : ℕ) : ∀ (sw : List (ℕ × ℕ)) (q : List ℕ) (e : ℕ),
    (∀ z ∈ (spread y sw q e).1, z ∈ q ∨ Step sw y z) ∧
    ∀ z, (spread y sw q e).2.testBit z = true → e.testBit z = true ∨ Step sw y z := by
  intro sw
  induction sw with
  | nil => intro q e; exact ⟨fun z h => Or.inl h, fun z h => Or.inl h⟩
  | cons ij sw ih =>
    intro q e
    have up : ∀ z, Step sw y z → Step (ij :: sw) y z :=
      fun z ⟨a, ha, hz⟩ => ⟨a, List.mem_cons_of_mem _ ha, hz⟩
    unfold spread
    simp only
    split
    · exact ⟨fun z h => ((ih q e).1 z h).imp id (up z), fun z h => ((ih q e).2 z h).imp id (up z)⟩
    · obtain ⟨h1, h2⟩ := ih (swapBits y ij.1 ij.2 :: q) (e ||| 1 <<< swapBits y ij.1 ij.2)
      constructor
      · intro z h
        rcases h1 z h with h | h
        · rcases List.mem_cons.1 h with h | h
          · exact Or.inr ⟨ij, by simp, h⟩
          · exact Or.inl h
        · exact Or.inr (up z h)
      · intro z h
        rcases h2 z h with h | h
        · rcases testBit_insert h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨ij, by simp, h⟩
        · exact Or.inr (up z h)

theorem orbit_sound (sw : List (ℕ × ℕ)) : ∀ (n : ℕ) (q : List ℕ) (e z : ℕ),
    (orbit sw n q e).testBit z = true → e.testBit z = true ∨ ∃ y ∈ q, Reach sw y z := by
  intro n
  induction n with
  | zero => intro q e z h; exact Or.inl h
  | succ n ih =>
    intro q e z h
    cases q with
    | nil => exact Or.inl h
    | cons y q =>
      unfold orbit at h
      obtain ⟨h1, h2⟩ := spread_sound y sw q e
      rcases ih _ _ z h with h | ⟨x, hx, hz⟩
      · rcases h2 z h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨y, by simp, Relation.ReflTransGen.single h⟩
      · rcases h1 x hx with h | h
        · exact Or.inr ⟨x, by simp [h], hz⟩
        · exact Or.inr ⟨y, by simp, Relation.ReflTransGen.head h hz⟩

def GoodSw (sw : List (ℕ × ℕ)) (h : List ℕ) : Prop :=
  ∀ ij ∈ sw, ij.1 < 8 ∧ ij.2 < 8 ∧ ∀ c ∈ h, c.testBit ij.1 = c.testBit ij.2

theorem swaps_good (h : List ℕ) (ex : ℕ) : GoodSw (swaps h ex) h := by
  intro ij hij
  unfold swaps at hij
  obtain ⟨i, hi, hij⟩ := List.mem_flatMap.1 hij
  obtain ⟨j, hj, hij⟩ := List.mem_filterMap.1 hij
  split at hij
  · rename_i hc
    simp only [Option.some.injEq] at hij; subst hij
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
    refine ⟨?_, ?_, hc.1.2⟩
    · simp [rows] at hi; simp only; omega
    · simp [rows] at hj; simp only; omega
  · simp at hij

theorem Valid.mem {c : ℕ} (h : Valid c) : c ∈ allCols :=
  List.mem_filter.2 ⟨List.mem_range.2 h.lt, h⟩

/-- an excluded child excludes its whole orbit -/
theorem reach_child {sw : List (ℕ × ℕ)} {h : List ℕ} {e c : ℕ} (hsw : GoodSw sw h)
    (hcl : closed sw e = true) (hc : RefS (h ++ [c], e)) {u : ℕ} (hu : Reach sw c u) :
    ∀ R : Multiset ℕ, Min (h + R) → (∀ x ∈ R, e.testBit x = false) → u ∈ R → False := by
  induction hu with
  | refl =>
    intro R hA hR hu
    obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem hu
    refine hc R' ?_ fun x hx => hR x (Multiset.mem_cons_of_mem hx)
    have : ((h ++ [c] : List ℕ) : Multiset ℕ) + R' = (h : Multiset ℕ) + c ::ₘ R' := by
      rw [← Multiset.coe_add, add_assoc]; rfl
    simp only
    rw [this]; exact hA
  | tail _ hstep ih =>
    rename_i y z _
    intro R hA hR hu
    obtain ⟨ij, hij, rfl⟩ := hstep
    obtain ⟨hi, hj, hh⟩ := hsw ij hij
    have hsym := swap_sym hi hj
    have hval : ∀ x ∈ R, Valid x := fun x hx => hA.1.1 x (Multiset.mem_add.2 (Or.inr hx))
    have hfix : (h : Multiset ℕ).map (fun c => swapBits c ij.1 ij.2) = h := by
      conv_rhs => rw [← Multiset.map_id (h : Multiset ℕ)]
      refine Multiset.map_congr rfl fun x hx => ?_
      unfold swapBits
      rw [hh x (Multiset.mem_coe.1 hx)]; simp
    have hback : ∀ x ∈ R.map (fun c => swapBits c ij.1 ij.2), e.testBit x = false := by
      intro x hx
      obtain ⟨x, hx', rfl⟩ := Multiset.mem_map.1 hx
      by_contra hcon
      have hv := hsym.valid (hval x hx')
      have h1 := List.all_eq_true.1 (List.all_eq_true.1 hcl ij hij) _ hv.mem
      simp only [Bool.not_eq_false] at hcon
      simp only [hcon, Bool.not_true, Bool.false_or] at h1
      rw [swap_invol (hval x hx').lt hi hj, hR x hx'] at h1
      simp at h1
    refine ih (R.map (fun c => swapBits c ij.1 ij.2)) ?_ hback ?_
    · have := hsym.min hA
      rwa [Multiset.map_add, hfix] at this
    · by_cases hy : y < 256
      · exact Multiset.mem_map.2 ⟨_, hu, swap_invol hy hi hj⟩
      · exfalso
        have h1 := (hval _ hu).lt
        apply hy
        have hbig : (swapBits y ij.1 ij.2) >>> 8 = y >>> 8 := by
          unfold swapBits
          split
          · rfl
          · have h8 : ∀ i < 8, (1 <<< i) >>> 8 = 0 := by decide
            rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_xor_distrib, h8 _ hi, h8 _ hj]; simp
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hbig
        omega

theorem kidsLoop_sound {sw : List (ℕ × ℕ)} {h : List ℕ} (hsw : GoodSw sw h) :
    ∀ (cs : List ℕ) (e : ℕ) (ch : List (List ℕ × ℕ)) (e' : ℕ),
      kidsLoop sw h cs e = some (ch, e') → (∀ s ∈ ch, RefS s) →
      ∀ R : Multiset ℕ, Min (h + R) → (∀ x ∈ R, e.testBit x = false) → ∀ x ∈ R, e'.testBit x = false := by
  intro cs
  induction cs with
  | nil =>
    intro e ch e' hk _ R _ hR
    simp only [kidsLoop, Option.some.injEq, Prod.mk.injEq] at hk
    rw [← hk.2]; exact hR
  | cons c cs ih =>
    intro e ch e' hk hch R hA hR
    unfold kidsLoop at hk
    split at hk
    · rename_i hcl
      split at hk
      · rename_i ch1 e1 hk1
        simp only [Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        refine ih _ _ _ hk1 (fun s hs => hch s (List.mem_cons_of_mem _ hs)) R hA fun x hx => ?_
        by_contra hcon
        simp only [Bool.not_eq_false] at hcon
        rcases orbit_sound _ _ _ _ _ hcon with h1 | ⟨y, hy, h1⟩
        · rcases testBit_insert h1 with h1 | rfl
          · rw [hR x hx] at h1; simp at h1
          · exact reach_child hsw hcl (hch _ List.mem_cons_self) Relation.ReflTransGen.refl R hA hR hx
        · obtain rfl := List.mem_singleton.1 hy
          exact reach_child hsw hcl (hch _ List.mem_cons_self) h1 R hA hR hx
      · simp at hk
    · simp at hk

/-! ### Nodes and trees -/

theorem node_sound {T B : Array (List ℕ)} {own ex : ℕ} {h : List ℕ} {x : Node}
    {ch : List (List ℕ × ℕ)} (hT : AllRef T own) (hB : AllRef B B.size)
    (hn : node T B own h ex x = some ch) (hch : ∀ s ∈ ch, RefS s) : RefS (h, ex) := by
  intro R hA hR
  simp only at hA hR
  unfold node at hn
  split at hn
  · rename_i hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    split at hn
    · rename_i ch1 e hk
      split at hn
      · rename_i hw
        simp only [Option.some.injEq] at hn; subst hn
        have hsw : GoodSw (if x.kids.isEmpty then [] else swaps h ex) h := by
          split
          · intro ij hij; simp at hij
          · exact swaps_good h ex
        have he := kidsLoop_sound hsw _ _ _ _ hk hch R hA hR
        obtain ⟨v, hv, hneg⟩ := exists_neg (Multiset.le_add_right (h : Multiset ℕ) R) (dot x.f)
          (dot_zero hA.1.2.1 hf.1) (by simpa using hf.2)
        rw [add_tsub_cancel_left] at hv
        have hvv : Valid v := hA.1.1 v (Multiset.mem_add.2 (Or.inr hv))
        obtain ⟨w, hr⟩ := whys_sound _ _ hw v (mem_negs hf.1 hvv hneg) (he v hv)
        exact reason_sound hT hB hA hv hr
      · simp at hn
    · simp at hn
  · simp at hn

theorem run_sound {T B : Array (List ℕ)} {own : ℕ} (hT : AllRef T own) (hB : AllRef B B.size) :
    ∀ (xs : List Node) (st st' : List (List ℕ × ℕ)), run T B own st xs = some st' →
      (∀ s ∈ st', RefS s) → ∀ s ∈ st, RefS s := by
  intro xs
  induction xs with
  | nil => intro st st' h h'; simp only [run, Option.some.injEq] at h; rw [h]; exact h'
  | cons x xs ih =>
    intro st st' h h'
    cases st with
    | nil => simp [run] at h
    | cons s st =>
      obtain ⟨g, ex⟩ := s
      unfold run at h
      split at h
      · simp at h
      · rename_i ch hn
        have := ih _ _ h h'
        intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact node_sound hT hB hn fun s hs => this s (List.mem_append.2 (Or.inl hs))
        · exact this s (List.mem_append.2 (Or.inr hs))

/-- **Soundness of one piece of one tree.** -/
theorem piece_sound {T B : Array (List ℕ)} {own : ℕ} {st st' : List (List ℕ × ℕ)} {nodes : List Node}
    (h : checkPiece T B own st st' nodes = true) (hT : AllRef T own) (hB : AllRef B B.size)
    (h' : ∀ s ∈ st', RefS s) : ∀ s ∈ st, RefS s :=
  run_sound hT hB _ _ _ (beq_iff_eq.1 h) h'

theorem lems_sound {L : List Lem} (h : L.all checkLem = true) : AllRef (lemParts L) (lemParts L).size := by
  intro i _ r hr
  have hm : r ∈ L.map (·.part) := by
    unfold lemParts at hr
    rw [List.getElem?_toArray] at hr
    exact List.mem_of_getElem? hr
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hm
  exact checkLem_sound (List.all_eq_true.1 h l hl)

theorem allRef_zero (T : Array (List ℕ)) : AllRef T 0 := fun i hi => absurd hi (by omega)

/-- the whole tree of entry `own` excludes that entry -/
theorem allRef_succ {T : Array (List ℕ)} {own : ℕ} {r : List ℕ} (hr : T[own]? = some r)
    (hT : AllRef T own) (h : ∀ s ∈ [(r, 0)], RefS s) : AllRef T (own + 1) := by
  intro i hi r' hr'
  by_cases h1 : i < own
  · exact hT i h1 r' hr'
  · obtain rfl : i = own := by omega
    rw [hr] at hr'
    obtain rfl := Option.some.inj hr'
    intro A hA hle
    obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.1 hle
    exact h (r, 0) (by simp) R hA (by simp)

/-- once the whole table is excluded and covers every single column, the core statement holds -/
theorem core_of_table {T : Array (List ℕ)} {W : List (ℕ × ℕ × ℕ)} (hW : checkSingles T W = true)
    (hT : AllRef T T.size) : Core := by
  refine core_of_no_min fun A hA => ?_
  have hne : A ≠ 0 := by rintro rfl; exact hA.1.2.2 Good_zero
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
  have h1 := List.all_eq_true.1 hW c (hA.1.1 c hc).mem
  obtain ⟨w, _, hw⟩ := List.any_eq_true.1 h1
  exact matches_sound hT (lt_size le_rfl hw) hw A hA (by simpa using hc)

/-! ### The checker for a complete certificate -/

structure Cert where
  table : Array (List ℕ)
  singles : List (ℕ × ℕ × ℕ)
  /-- for each entry of the table its lemmas and the records of its tree -/
  trees : List (List Lem × List Node)

def checkTree (T : Array (List ℕ)) (own : ℕ) (t : List Lem × List Node) : Bool :=
  match T[own]? with
  | some r => t.1.all checkLem && checkPiece T (lemParts t.1) own [(r, 0)] [] t.2
  | none => false
def checkTrees (T : Array (List ℕ)) : ℕ → List (List Lem × List Node) → Bool
  | own, [] => own == T.size
  | own, t :: ts => checkTree T own t && checkTrees T (own + 1) ts
def checkAll (C : Cert) : Bool := checkSingles C.table C.singles && checkTrees C.table 0 C.trees

theorem checkTree_sound {T : Array (List ℕ)} {own : ℕ} {t : List Lem × List Node}
    (h : checkTree T own t = true) (hT : AllRef T own) : AllRef T (own + 1) := by
  unfold checkTree at h
  split at h
  · rename_i r hr
    rw [Bool.and_eq_true] at h
    exact allRef_succ hr hT (piece_sound h.2 hT (lems_sound h.1) (by simp))
  · simp at h

theorem checkTrees_sound {T : Array (List ℕ)} : ∀ (ts : List (List Lem × List Node)) (own : ℕ),
    checkTrees T own ts = true → AllRef T own → AllRef T T.size := by
  intro ts
  induction ts with
  | nil => intro own h hT; simp only [checkTrees, beq_iff_eq] at h; rwa [h] at hT
  | cons t ts ih =>
    intro own h hT
    unfold checkTrees at h
    rw [Bool.and_eq_true] at h
    exact ih _ h.2 (checkTree_sound h.1 hT)

/-- **Layer 3.** An accepted certificate proves the core statement for every width. -/
theorem core_of_checkAll {C : Cert} (h : checkAll C = true) : Core := by
  unfold checkAll at h
  rw [Bool.and_eq_true] at h
  exact core_of_table h.1 (checkTrees_sound _ _ h.2 (allRef_zero _))

end D8
#print axioms D8.core_of_checkAll
