/-
Layer 2: an accepted lemma (`checkLem`) names a set contained in no smallest failing array.
-/
import Model

open scoped Pointwise
namespace D8

/-! ### Base-1024 encoding of nets -/

theorem digits_zero (X : ℤ) : ∀ (n : ℕ) (x : ℕ → ℤ), (∀ k < n, |x k| < X) →
    ∑ k ∈ Finset.range n, x k * X ^ k = 0 → ∀ k < n, x k = 0 := by
  intro n
  induction n with
  | zero => intro x _ _ k hk; omega
  | succ n ih =>
    intro x hx hs
    rw [Finset.sum_range_succ'] at hs
    have h1 : ∑ k ∈ Finset.range n, x (k + 1) * X ^ (k + 1)
        = X * ∑ k ∈ Finset.range n, x (k + 1) * X ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [h1, pow_zero, mul_one] at hs
    have hx0 : x 0 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd ?_ (hx 0 (by omega))
      exact ⟨-∑ k ∈ Finset.range n, x (k + 1) * X ^ k, by linarith⟩
    have hX : X ≠ 0 := by have := hx 0 (by omega); have := abs_nonneg (x 0); omega
    have h2 : ∑ k ∈ Finset.range n, x (k + 1) * X ^ k = 0 := by
      rw [hx0, add_zero] at hs; exact (mul_eq_zero.1 hs).resolve_left hX
    intro k hk
    cases k with
    | zero => exact hx0
    | succ k => exact ih (fun k => x (k + 1)) (fun k hk => hx _ (by omega)) h2 k (by omega)

def digit (N : Net) (k : ℕ) : ℤ := N (k / 9) (k % 9)
def value (N : Net) : ℤ := ∑ k ∈ Finset.range 81, digit N k * 1024 ^ k

theorem value_add (M N : Net) : value (M + N) = value M + value N := by
  simp [value, digit, add_mul, Finset.sum_add_distrib]

theorem net_add (E F : Multiset (ℕ × ℕ)) : net (E + F) = net E + net F := by
  funext a b; simp [net]; ring

theorem shift_eq (n : ℕ) : ((1 <<< (10 * n) : ℕ) : ℤ) = 1024 ^ n := by
  rw [Nat.one_shiftLeft, pow_mul, Nat.cast_pow]; rfl

theorem code_eq (e : ℕ × ℕ) (h1 : e.1 < 9) (h2 : e.2 < 9) : value (net {e}) = code e := by
  obtain ⟨a, b⟩ := e
  have hs : ∀ a < 9, ∀ b < 9, ∑ k ∈ Finset.range 81,
      (if (k / 9, k % 9) = (a, b) then (1 : ℤ) else 0) * 1024 ^ k = 1024 ^ (9 * a + b) := by
    intro a ha b hb
    rw [Finset.sum_eq_single (9 * a + b)]
    · rw [ite_eq_left (by ext <;> simp <;> omega), one_mul]
    · intro k _ hk
      rw [ite_eq_right, zero_mul]
      intro h; simp only [Prod.mk.injEq] at h; omega
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  simp only at h1 h2
  have e1 := hs a h1 b h2
  have e2 := hs b h2 a h1
  rw [code, shift_eq, shift_eq]
  unfold value digit net
  simp only [Multiset.count_singleton]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    ((Finset.sum_sub_distrib _ _).trans (congrArg₂ (· - ·) e1 e2))
  have : ((k % 9, k / 9) = (a, b)) ↔ ((k / 9, k % 9) = (b, a)) := by
    rw [Prod.mk.injEq, Prod.mk.injEq, and_comm]
  simp only [this]
  push_cast
  ring

theorem enc_eq (E : List (ℕ × ℕ)) (h : ∀ e ∈ E, e.1 < 9 ∧ e.2 < 9) :
    enc E = value (net (E : Multiset (ℕ × ℕ))) := by
  induction E with
  | nil => simp [enc, value, digit, net]
  | cons e E ih =>
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, net_add, value_add,
      code_eq e (h e (by simp)).1 (h e (by simp)).2, ← ih fun x hx => h x (by simp [hx])]
    simp [enc]

theorem net_abs (E : Multiset (ℕ × ℕ)) (a b : ℕ) : |net E a b| ≤ E.card := by
  have h1 := Multiset.count_le_card (a, b) E
  have h2 := Multiset.count_le_card (b, a) E
  unfold net; rw [abs_le]; omega

theorem net_out (E : List (ℕ × ℕ)) (h : ∀ e ∈ E, e.1 < 9 ∧ e.2 < 9) (a b : ℕ) (hab : ¬(a < 9 ∧ b < 9)) :
    net (E : Multiset (ℕ × ℕ)) a b = 0 := by
  unfold net
  rw [Multiset.count_eq_zero_of_notMem, Multiset.count_eq_zero_of_notMem]
  · simp
  · intro hm; have := h _ (Multiset.mem_coe.1 hm); simp only at this; omega
  · intro hm; have := h _ (Multiset.mem_coe.1 hm); simp only at this; omega

theorem enc_inj {E F : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < 9 ∧ e.2 < 9)
    (hF : ∀ e ∈ F, e.1 < 9 ∧ e.2 < 9) (hl : E.length + F.length < 1024) (h : enc E = enc F) :
    net (E : Multiset (ℕ × ℕ)) = net (F : Multiset (ℕ × ℕ)) := by
  rw [enc_eq E hE, enc_eq F hF] at h
  have key := digits_zero 1024 81 (fun k => digit (net (E : Multiset (ℕ × ℕ))) k
      - digit (net (F : Multiset (ℕ × ℕ))) k) ?_ ?_
  · funext a b
    by_cases hab : a < 9 ∧ b < 9
    · have := key (9 * a + b) (by omega)
      simp only [digit] at this
      rw [show (9 * a + b) / 9 = a by omega, show (9 * a + b) % 9 = b by omega] at this
      linarith
    · rw [net_out E hE a b hab, net_out F hF a b hab]
  · intro k _
    have h1 := net_abs (E : Multiset (ℕ × ℕ)) (k / 9) (k % 9)
    have h2 := net_abs (F : Multiset (ℕ × ℕ)) (k / 9) (k % 9)
    rw [Multiset.coe_card, abs_le] at h1 h2
    simp only [digit]
    rw [abs_lt]; omega
  · simp only [sub_mul, Finset.sum_sub_distrib]
    unfold value at h; rw [h]; ring

/-! ### Paths of one column -/

theorem updn_count : ∀ c < 256, isValid c = true → ∀ i < 9,
    (((up c).count i : ℕ) : ℤ) = (if i < 8 then sgn c i else -colSum c).toNat ∧
    (((dn c).count i : ℕ) : ℤ) = (-(if i < 8 then sgn c i else -colSum c)).toNat := by
  decide +kernel

theorem updn_small : ∀ c < 256, (∀ i ∈ up c, i < 9) ∧ (∀ i ∈ dn c, i < 9) := by decide +kernel
theorem updn_len : ∀ c < 256, isValid c = true → (up c).length ≤ 5 ∧ (dn c).length = (up c).length := by
  decide +kernel

theorem Valid.lt {c : ℕ} (h : Valid c) : c < 256 := by
  unfold Valid isValid at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

theorem count_up {c : ℕ} (h : Valid c) (i : ℕ) :
    (up c).count i = (need c i).toNat ∧ (dn c).count i = (-need c i).toNat := by
  by_cases hi : i < 9
  · have := updn_count c h.lt h i hi
    have hn : need c i = if i < 8 then sgn c i else -colSum c := by
      unfold need; rw [colSum_eq]
      by_cases h8 : i < 8
      · simp [h8]
      · have : i = 8 := by omega
        simp [this]
    rw [hn]; exact_mod_cast this
  · have hn : need c i = 0 := by unfold need; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hs := updn_small c h.lt
    rw [hn, List.count_eq_zero_of_not_mem fun hm => hi (hs.1 i hm),
      List.count_eq_zero_of_not_mem fun hm => hi (hs.2 i hm)]
    simp

theorem map_zip {l r : List ℕ} (h : l.length = r.length) :
    (l.zip r).map Prod.fst = l ∧ (l.zip r).map Prod.snd = r :=
  ⟨List.map_fst_zip (by omega), List.map_snd_zip (by omega)⟩

theorem til_zip {c : ℕ} (h : Valid c) {q : List ℕ} (hq : q.Perm (dn c)) :
    Til c ((up c).zip q : List (ℕ × ℕ)) := by
  intro i
  have hl : (up c).length = q.length := by rw [hq.length_eq, (updn_len c h.lt h).2]
  rw [Multiset.map_coe, Multiset.map_coe, (map_zip hl).1, (map_zip hl).2, Multiset.coe_count,
    Multiset.coe_count, hq.count_eq]
  exact count_up h i

/-- a multiset of pairs with prescribed first entries is a zip -/
theorem exists_zip : ∀ (l : List ℕ) (E : Multiset (ℕ × ℕ)), E.map Prod.fst = l →
    ∃ q : List ℕ, q.length = l.length ∧ E = (l.zip q : List (ℕ × ℕ)) := by
  intro l
  induction l with
  | nil => intro E h; exact ⟨[], rfl, by simpa using h⟩
  | cons a l ih =>
    intro E h
    have ha : a ∈ E.map Prod.fst := by rw [h]; simp
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨F, rfl⟩ := Multiset.exists_cons_of_mem he
    rw [Multiset.map_cons, ← Multiset.cons_coe, Multiset.cons_inj_right] at h
    obtain ⟨q, hq, rfl⟩ := ih F h
    exact ⟨e.2 :: q, by simp [hq], by simp⟩

theorem exists_zip_of_til {c : ℕ} (h : Valid c) {E : Multiset (ℕ × ℕ)} (hE : Til c E) :
    ∃ q, q.Perm (dn c) ∧ E = ((up c).zip q : List (ℕ × ℕ)) := by
  obtain ⟨q, hq, rfl⟩ := exists_zip (up c) E (by
    ext i; rw [(hE i).1, Multiset.coe_count, (count_up h i).1])
  refine ⟨q, List.perm_iff_count.2 fun i => ?_, rfl⟩
  have := (hE i).2
  rwa [Multiset.map_coe, (map_zip hq.symm).2, Multiset.coe_count, ← (count_up h i).2] at this

/-! ### Enumeration of all matchings -/

theorem mem_inserts (x : ℕ) : ∀ s t : List ℕ, s ++ x :: t ∈ inserts x (s ++ t) := by
  intro s
  induction s with
  | nil => intro t; cases t <;> simp [inserts]
  | cons y s ih => intro t; simp [inserts, ih t]

theorem mem_perms : ∀ l q : List ℕ, q.Perm l → q ∈ perms l := by
  intro l
  induction l with
  | nil => intro q h; simp [perms, h.eq_nil]
  | cons x l ih =>
    intro q h
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (h.symm.subset List.mem_cons_self)
    have h' : (s ++ t).Perm l := (List.perm_middle.symm.trans h).cons_inv
    exact List.mem_flatMap.2 ⟨s ++ t, ih _ h', mem_inserts x s t⟩

/-! ### Witnesses -/

theorem zip_small {c : ℕ} (h : Valid c) {q : List ℕ} (hq : q.Perm (dn c)) :
    ∀ e ∈ (up c).zip q, e.1 < 9 ∧ e.2 < 9 := by
  rintro ⟨a, b⟩ he
  have := List.of_mem_zip he
  exact ⟨(updn_small c h.lt).1 a this.1, (updn_small c h.lt).2 b (hq.subset this.2)⟩

theorem wpaths_sound : ∀ (h : List ℕ) (w : List (List ℕ)) (E : List (ℕ × ℕ)),
    (∀ c ∈ h, Valid c) → wpaths h w = some E →
    net (E : Multiset (ℕ × ℕ)) ∈ Nets (h : Multiset ℕ) ∧ (∀ e ∈ E, e.1 < 9 ∧ e.2 < 9) ∧
      E.length ≤ 5 * h.length := by
  intro h
  induction h with
  | nil =>
    intro w E _ hw
    cases w with
    | nil => simp only [wpaths, Option.some.injEq] at hw; subst hw; simp [Nets]; funext a b; simp [net]
    | cons _ _ => simp [wpaths] at hw
  | cons c h ih =>
    intro w E hv hw
    cases w with
    | nil => simp [wpaths] at hw
    | cons q w =>
      unfold wpaths at hw
      split at hw
      case isFalse => simp at hw
      case isTrue hq =>
      have hq : q.Perm (dn c) := List.isPerm_iff.1 hq
      obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.1 hw
      obtain ⟨h1, h2, h3⟩ := ih w F (fun x hx => hv x (by simp [hx])) hF
      have hc : Valid c := hv c (by simp)
      refine ⟨?_, ?_, ?_⟩
      · rw [← Multiset.cons_coe, Nets_cons, ← Multiset.coe_add, net_add]
        exact Set.add_mem_add ⟨_, til_zip hc hq, rfl⟩ h1
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact zip_small hc hq e he
        · exact h2 e he
      · have := (updn_len c hc.lt hc).1
        simp only [List.length_append, List.length_zip, List.length_cons]; omega

theorem sumZ_of_zeroSum {g : List ℕ} (h : zeroSum g = true) : SumZ (g : Multiset ℕ) := by
  intro i hi
  unfold zeroSum at h
  rw [List.all_eq_true] at h
  have := h i (by simp [rows]; omega)
  simpa using this

theorem mem_rows {i : ℕ} (hi : i < 8) : i ∈ rows := by simp [rows]; omega

/-- **Layer 2.** -/
theorem checkLem_sound {l : Lem} (h : checkLem l = true) : Ref l.part := by
  intro A hA hle
  unfold checkLem at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hval⟩, h⟩ := h
  have hval : ∀ c ∈ l.part, Valid c := List.all_eq_true.1 hval
  have hgot : ∀ x : ℤ, (l.wit.map fun w => (wpaths l.part w).map enc).contains (some x) = true →
      ∃ E : List (ℕ × ℕ), enc E = x ∧ net (E : Multiset (ℕ × ℕ)) ∈ Nets (l.part : Multiset ℕ) ∧
        (∀ e ∈ E, e.1 < 9 ∧ e.2 < 9) ∧ E.length ≤ 5 * l.part.length := by
    intro x hx
    rw [List.contains_iff_mem] at hx
    obtain ⟨w, _, hw⟩ := List.mem_map.1 hx
    obtain ⟨E, hE, hx⟩ := Option.map_eq_some_iff.1 hw
    exact ⟨E, hx, wpaths_sound _ _ _ hval hE⟩
  split at h
  · rename_i t _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ht, hc⟩, hs⟩, hn⟩ := h
    have ht : Valid t := ht
    refine hA.no_replace hle (by simpa using hc) ht ?_ ?_
    · intro i hi
      have := List.all_eq_true.1 hs i (mem_rows hi)
      simpa using this
    · rintro N ⟨E, hE, rfl⟩
      obtain ⟨q, hq, rfl⟩ := exists_zip_of_til ht hE
      have h1 := List.all_eq_true.1 hn q (mem_perms _ _ hq)
      obtain ⟨F, hF, hmem, hsm, hl⟩ := hgot _ h1
      have : net (F : Multiset (ℕ × ℕ)) = net ((up t).zip q : List (ℕ × ℕ)) := by
        refine enc_inj hsm (zip_small ht hq) ?_ hF
        have := (updn_len t ht.lt ht).1
        simp only [List.length_zip]; omega
      rw [← this]; exact hmem
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hne, hz⟩, hg⟩ := h
    refine hA.no_solved hle ?_ (sumZ_of_zeroSum hz) ?_
    · simpa using hne
    · obtain ⟨F, hF, hmem, hsm, hl⟩ := hgot _ hg
      have : net (F : Multiset (ℕ × ℕ)) = net (([] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) :=
        enc_inj hsm (by simp) (by simp; omega) (by rw [hF]; simp [enc])
      have h0 : net (([] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) = 0 := by funext a b; simp [net]
      rw [this, h0] at hmem
      exact hmem

end D8
