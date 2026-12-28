import Mathlib

/-! # The code words
Words over `{s, t}` (`false = s`, `true = t`), written with the last applied letter first. -/
namespace BERGQ16.W
universe u
variable {Λ : Type u} (code : Λ → List Bool) (l : ℕ)

/-- `t · code · t`. -/
def rest (x : Λ) : List Bool := true :: (code x ++ [true])
/-- The rest after a run of `a` letters `s`. -/
def leaf (x : Λ) (a : ℕ) : List Bool := rest code x ++ List.replicate a false
/-- Factors of the full words `leaf x (l + 2)`. -/
def InT (u : List Bool) : Prop := u = [] ∨ ∃ x, u <:+: leaf code x (l + 2)

variable {code l} (hl : ∀ x, (code x).length = l)
include hl

theorem rest_length (x : Λ) : (rest code x).length = l + 2 := by simp [rest, hl]
theorem leaf_length (x : Λ) (a : ℕ) : (leaf code x a).length = l + 2 + a := by
  simp [leaf, rest_length hl]

theorem leaf_getElem_last (x : Λ) (a : ℕ) (h : l + 1 < (leaf code x a).length) :
    (leaf code x a)[l + 1] = true := by
  have h1 : l + 1 < (rest code x).length := by rw [rest_length hl]; omega
  simp only [leaf]
  rw [List.getElem_append_left h1]
  simp only [rest]
  rw [List.getElem_cons_succ, List.getElem_append_right (by rw [hl])]
  simp

theorem leaf_getElem_run (x : Λ) (a i : ℕ) (h : i < (leaf code x a).length) (hi : l + 2 ≤ i) :
    (leaf code x a)[i] = false := by
  simp only [leaf]
  rw [List.getElem_append_right (by rw [rest_length hl]; exact hi)]
  simp

/-- A run of `l + 3` letters `s` never occurs. -/
theorem run_notMem (q : List Bool) : ¬ InT code l (List.replicate (l + 3) false ++ q) := by
  rintro (h | ⟨x, a, b, h⟩)
  · simp [List.replicate_succ] at h
  · have hlen := congrArg List.length h
    rw [leaf_length hl] at hlen
    simp only [List.length_append, List.length_replicate] at hlen
    have h1 := leaf_getElem_last hl x (l + 2) (by rw [leaf_length hl]; omega)
    simp only [← h] at h1
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
      List.getElem_append_left (by simp; omega)] at h1
    simp at h1

/-- Full words are never continued. -/
theorem cons_leaf_notMem (c : Bool) (x : Λ) (a : ℕ) : ¬ InT code l (c :: leaf code x a) := by
  rintro (h | ⟨y, p, b, h⟩)
  · simp at h
  · have hlen := congrArg List.length h
    rw [leaf_length hl] at hlen
    simp only [List.length_append, List.length_cons, leaf_length hl] at hlen
    have h1 := leaf_getElem_run hl y (l + 2) (p.length + (l + 2)) (by rw [leaf_length hl]; omega) (by omega)
    simp only [← h] at h1
    rw [List.getElem_append_left (by simp [leaf_length hl]), List.getElem_append_right (by omega)] at h1
    simp only [Nat.add_sub_cancel_left] at h1
    rw [List.getElem_cons_succ, leaf_getElem_last hl] at h1
    simp at h1

theorem leaf_inj (hc : Function.Injective code) {x y : Λ} {a b : ℕ} (h : leaf code x a = leaf code y b) :
    x = y ∧ a = b := by
  have hlen := congrArg List.length h
  rw [leaf_length hl, leaf_length hl] at hlen
  have h1 := (List.append_inj h (by rw [rest_length hl, rest_length hl])).1
  simp only [rest, List.cons.injEq, true_and] at h1
  exact ⟨hc (List.append_inj h1 (by rw [hl, hl])).1, by omega⟩

omit hl in
theorem false_cons_ne_leaf (q : List Bool) (x : Λ) (a : ℕ) : false :: q ≠ leaf code x a := by
  simp [leaf, rest]

omit hl in
theorem inT_tail {c : Bool} {q : List Bool} (h : InT code l (c :: q)) : InT code l q := by
  rcases h with h | ⟨x, p, b, h⟩
  · simp at h
  · exact .inr ⟨x, p ++ [c], b, by rw [← h]; simp⟩

omit hl in
theorem inT_take {x : Λ} {u : List Bool} (h : u <:+ leaf code x (l + 2)) (i : ℕ) : InT code l (u.take i) :=
  .inr ⟨x, (List.take_prefix i u).isInfix.trans h.isInfix⟩

/-- Prefixes of proper suffixes are not full words. -/
theorem take_ne_leaf {c : Bool} {x : Λ} {u : List Bool} (h : c :: u <:+ leaf code x (l + 2)) (i : ℕ)
    (y : Λ) (a : ℕ) : u.take i ≠ leaf code y a := by
  intro he
  have := inT_take h (i + 1)
  rw [List.take_succ_cons, he] at this
  exact cons_leaf_notMem hl c y a this

theorem take_leaf (x : Λ) (a : ℕ) (ha : a ≤ l + 2) :
    (leaf code x (l + 2)).take (l + 2 + a) = leaf code x a := by
  simp only [leaf]
  rw [List.take_append, rest_length hl, List.take_of_length_le (by rw [rest_length hl]; omega)]
  simp [ha]

theorem drop_leaf (x : Λ) (a : ℕ) :
    (leaf code x (l + 2)).drop (l + 2 + a) = List.replicate (l + 2 - a) false := by
  simp only [leaf]
  rw [List.drop_append, rest_length hl, List.drop_of_length_le (by rw [rest_length hl]; omega)]
  simp

theorem take_short_ne_leaf {u : List Bool} {i : ℕ} (hi : i < l + 2) (y : Λ) (a : ℕ) :
    u.take i ≠ leaf code y a := by
  intro he
  have := congrArg List.length he
  rw [leaf_length hl, List.length_take] at this
  omega

omit hl in
/-- Enough words of one length. -/
theorem exists_code (Λ : Type u) [Finite Λ] : ∃ (l : ℕ) (code : Λ → List Bool),
    (∀ x, (code x).length = l) ∧ Function.Injective code := by
  classical
  have := Fintype.ofFinite Λ
  refine ⟨Fintype.card Λ, fun x => List.ofFn fun i => decide ((Fintype.equivFin Λ) x = i), fun x => by simp,
    fun x y h => ?_⟩
  have := congrFun (List.ofFn_injective h) ((Fintype.equivFin Λ) x)
  simp at this
  exact this.symm

end BERGQ16.W
