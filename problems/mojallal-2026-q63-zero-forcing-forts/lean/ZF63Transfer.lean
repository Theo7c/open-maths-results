/- Soundness of the transfer computation used to show that H has no two disjoint forts. -/

namespace ZF63

/-! ## The transfer computation: soundness -/

/-- State of a chain end `v` relative to one fort: inside, or outside with
0, 1, ≥ 2 neighbours in the fort so far. -/
inductive Q | o0 | o1 | o2 | i
  deriving DecidableEq

def Q.bump : Q → Bool → Q
  | .o0, true => .o1
  | .o1, true => .o2
  | q, _ => q

def Q.isIn : Q → Bool
  | .i => true
  | _ => false

/-- May the end be closed (no further neighbours)? -/
def Q.ok : Q → Bool
  | .o1 => false
  | _ => true

def Q.fresh (b : Bool) (prev : Q) : Q := if b then .i else Q.o0.bump prev.isIn

def Q.num : Q → Nat
  | .o0 => 0 | .o1 => 1 | .o2 => 2 | .i => 3

/-- Three chain ends, for one fort. -/
structure T where
  a : Q
  b : Q
  c : Q

inductive Op (n : Nat)
  | xa (w : Fin n) | xb (w : Fin n) | xc (w : Fin n) | jab | jac | jbc

def T.jab (t : T) : T := ⟨t.a.bump t.b.isIn, t.b.bump t.a.isIn, t.c⟩
def T.jac (t : T) : T := ⟨t.a.bump t.c.isIn, t.b, t.c.bump t.a.isIn⟩
def T.jbc (t : T) : T := ⟨t.a, t.b.bump t.c.isIn, t.c.bump t.b.isIn⟩

/-- Extend a chain by a new vertex with membership bit `x`; `none` if the old end breaks
the fort condition. -/
def T.xa (t : T) (x : Bool) : Option T :=
  if (t.a.bump x).ok then some ⟨.fresh x t.a, t.b, t.c⟩ else none
def T.xb (t : T) (x : Bool) : Option T :=
  if (t.b.bump x).ok then some ⟨t.a, .fresh x t.b, t.c⟩ else none
def T.xc (t : T) (x : Bool) : Option T :=
  if (t.c.bump x).ok then some ⟨t.a, t.b, .fresh x t.c⟩ else none

def T.num (t : T) : Nat := t.a.num + 4 * t.b.num + 16 * t.c.num

abbrev St := T × T
def St.num (s : St) : Nat := s.1.num + 64 * s.2.num

theorem Q.num_inj {p q : Q} (h : p.num = q.num) : p = q := by
  cases p <;> cases q <;> first | rfl | (exact absurd h (by decide))

theorem Q.num_lt (p : Q) : p.num < 4 := by cases p <;> decide

theorem St.num_inj {s t : St} (h : s.num = t.num) : s = t := by
  obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩⟩ := s
  obtain ⟨⟨a', b', c'⟩, ⟨d', e', f'⟩⟩ := t
  have := a.num_lt; have := b.num_lt; have := c.num_lt
  have := d.num_lt; have := e.num_lt; have := f.num_lt
  have := a'.num_lt; have := b'.num_lt; have := c'.num_lt
  have := d'.num_lt; have := e'.num_lt; have := f'.num_lt
  simp only [St.num, T.num] at h
  have h1 : a = a' := Q.num_inj (by omega)
  have h2 : b = b' := Q.num_inj (by omega)
  have h3 : c = c' := Q.num_inj (by omega)
  have h4 : d = d' := Q.num_inj (by omega)
  have h5 : e = e' := Q.num_inj (by omega)
  have h6 : f = f' := Q.num_inj (by omega)
  subst h1 h2 h3 h4 h5 h6; rfl

/-- Remove repeated states; `m` is the bit mask of codes already seen. -/
def dedup : List St → Nat → List St
  | [], _ => []
  | s :: l, m => if m.testBit s.num then dedup l m else s :: dedup l (m ||| 1 <<< s.num)

theorem mem_dedup (s : St) (l : List St) : ∀ m, s ∈ l → s ∈ dedup l m ∨ m.testBit s.num = true := by
  induction l with
  | nil => intro m h; cases h
  | cons t l ih =>
    intro m h
    simp only [dedup]
    split
    · next ht =>
      cases h with
      | head => exact .inr ht
      | tail _ h => exact ih m h
    · cases h with
      | head => exact .inl List.mem_cons_self
      | tail _ h =>
        cases ih (m ||| 1 <<< t.num) h with
        | inl h => exact .inl (List.mem_cons_of_mem _ h)
        | inr h =>
          rw [Nat.testBit_or, Bool.or_eq_true] at h
          cases h with
          | inl h => exact .inr h
          | inr h =>
            rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
            exact .inl (St.num_inj h ▸ List.mem_cons_self)

/-- Successors of a state when a chain is extended: the new vertex is in neither fort,
in the first, or in the second. -/
def succs (x : T → Bool → Option T) (s : St) : List St :=
  let f := fun (p q : Bool) (l : List St) =>
    match x s.1 p, x s.2 q with
    | some t, some u => (t, u) :: l
    | _, _ => l
  f false false (f true false (f false true []))

def ext (x : T → Bool → Option T) (l : List St) : List St := dedup (l.flatMap (succs x)) 0

def joinAll (g : T → T) (l : List St) : List St := dedup (l.map fun s => (g s.1, g s.2)) 0

theorem mem_succs {x : T → Bool → Option T} {s : St} {p q : Bool} {t u : T}
    (hpq : ¬ (p = true ∧ q = true)) (h1 : x s.1 p = some t) (h2 : x s.2 q = some u) :
    (t, u) ∈ succs x s := by
  have cons : ∀ (p q : Bool) (l : List St), (t, u) ∈ l → (t, u) ∈
      (match x s.1 p, x s.2 q with
        | some t, some u => (t, u) :: l
        | _, _ => l) := by
    intro p q l h
    split
    · exact List.mem_cons_of_mem _ h
    · exact h
  unfold succs
  cases p <;> cases q
  · simp only [h1, h2]; exact List.mem_cons_self
  · apply cons; apply cons; simp only [h1, h2]; exact List.mem_cons_self
  · apply cons; simp only [h1, h2]; exact List.mem_cons_self
  · exact absurd ⟨rfl, rfl⟩ hpq

theorem mem_ext {x : T → Bool → Option T} {l : List St} {s : St} {p q : Bool} {t u : T}
    (hs : s ∈ l) (hpq : ¬ (p = true ∧ q = true)) (h1 : x s.1 p = some t) (h2 : x s.2 q = some u) :
    (t, u) ∈ ext x l := by
  cases mem_dedup (t, u) (l.flatMap (succs x)) 0
    (List.mem_flatMap.2 ⟨s, hs, mem_succs hpq h1 h2⟩) with
  | inl h => exact h
  | inr h => rw [Nat.zero_testBit] at h; cases h

theorem mem_joinAll {g : T → T} {l : List St} {s : St} (hs : s ∈ l) :
    (g s.1, g s.2) ∈ joinAll g l := by
  cases mem_dedup (g s.1, g s.2) (l.map fun s => (g s.1, g s.2)) 0
    (List.mem_map.2 ⟨s, hs, rfl⟩) with
  | inl h => exact h
  | inr h => rw [Nat.zero_testBit] at h; cases h

/-- A chain end together with the neighbours seen so far. -/
abbrev End (n : Nat) := Fin n × List (Fin n)

structure Ends (n : Nat) where
  a : End n
  b : End n
  c : End n

/-- Run the word. `chk v L` must certify that `L` is exactly the neighbour list of `v`.
Returns `true` if no state survives. -/
def run {n} (chk : Fin n → List (Fin n) → Bool) : List (Op n) → Ends n → List St → Bool
  | [], e, l => chk e.a.1 e.a.2 && (chk e.b.1 e.b.2 && (chk e.c.1 e.c.2 &&
      l.all fun s => !(s.1.a.ok && s.1.b.ok && s.1.c.ok && (s.2.a.ok && s.2.b.ok && s.2.c.ok))))
  | .xa w :: r, e, l => chk e.a.1 (w :: e.a.2) &&
      run chk r ⟨(w, [e.a.1]), e.b, e.c⟩ (ext T.xa l)
  | .xb w :: r, e, l => chk e.b.1 (w :: e.b.2) &&
      run chk r ⟨e.a, (w, [e.b.1]), e.c⟩ (ext T.xb l)
  | .xc w :: r, e, l => chk e.c.1 (w :: e.c.2) &&
      run chk r ⟨e.a, e.b, (w, [e.c.1])⟩ (ext T.xc l)
  | .jab :: r, e, l =>
      run chk r ⟨(e.a.1, e.b.1 :: e.a.2), (e.b.1, e.a.1 :: e.b.2), e.c⟩ (joinAll T.jab l)
  | .jac :: r, e, l =>
      run chk r ⟨(e.a.1, e.c.1 :: e.a.2), e.b, (e.c.1, e.a.1 :: e.c.2)⟩ (joinAll T.jac l)
  | .jbc :: r, e, l =>
      run chk r ⟨e.a, (e.b.1, e.c.1 :: e.b.2), (e.c.1, e.b.1 :: e.c.2)⟩ (joinAll T.jbc l)

/-- True state of an end for a given set `X`. -/
def absQ {n} (X : (Fin n → Bool)) (e : End n) : Q :=
  if X e.1 then .i else match e.2.countP X with
    | 0 => .o0
    | 1 => .o1
    | _ => .o2

def absT {n} (X : (Fin n → Bool)) (e : Ends n) : T := ⟨absQ X e.a, absQ X e.b, absQ X e.c⟩

theorem absQ_isIn {n} (X : (Fin n → Bool)) (e : End n) : (absQ X e).isIn = X e.1 := by
  unfold absQ
  cases X e.1
  · simp only [Bool.false_eq_true, ite_false]; split <;> rfl
  · rfl

theorem absQ_cons {n} (X : (Fin n → Bool)) (v u : Fin n) (L : List (Fin n)) :
    absQ X (v, u :: L) = (absQ X (v, L)).bump (X u) := by
  unfold absQ
  cases hv : X v
  · simp only [Bool.false_eq_true, ite_false, List.countP_cons]
    cases X u
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; split <;> rfl
    · simp only [ite_true]
      match L.countP X with
      | 0 => rfl
      | 1 => rfl
      | k + 2 => rfl
  · simp only [ite_true]; cases X u <;> rfl

theorem absQ_fresh {n} (X : (Fin n → Bool)) (w : Fin n) (e : End n) :
    absQ X (w, [e.1]) = Q.fresh (X w) (absQ X e) := by
  rw [absQ_cons, Q.fresh, absQ_isIn]
  unfold absQ
  cases X w
  · rfl
  · simp only [ite_true]; cases X e.1 <;> rfl

/-- The fort condition for one vertex, given the correct neighbour list. -/
theorem absQ_ok {n} (X : (Fin n → Bool)) (v : Fin n) (L : List (Fin n))
    (h : X v = false → L.countP X ≠ 1) : (absQ X (v, L)).ok = true := by
  unfold absQ
  cases hv : X v
  · have := h hv
    simp only [Bool.false_eq_true, ite_false]
    split
    · rfl
    · contradiction
    · rfl
  · rfl

theorem run_sound {n} (chk : Fin n → List (Fin n) → Bool) (A B : (Fin n → Bool))
    (hA : ∀ v L, chk v L = true → A v = false → L.countP A ≠ 1)
    (hB : ∀ v L, chk v L = true → B v = false → L.countP B ≠ 1)
    (hAB : ∀ v, ¬ (A v = true ∧ B v = true)) (r : List (Op n)) :
    ∀ (e : Ends n) (l : List St), (absT A e, absT B e) ∈ l → run chk r e l = true → False := by
  have okA := fun v L h => absQ_ok A v L (hA v L h)
  have okB := fun v L h => absQ_ok B v L (hB v L h)
  induction r with
  | nil =>
    intro e l hm h
    simp only [run, Bool.and_eq_true] at h
    obtain ⟨ha, hb, hc, h⟩ := h
    have := List.all_eq_true.1 h _ hm
    simp only [absT, okA _ _ ha, okA _ _ hb, okA _ _ hc, okB _ _ ha, okB _ _ hb, okB _ _ hc] at this
    exact absurd this (by decide)
  | cons o r ih =>
    intro e l hm h
    cases o with
    | xa w =>
      simp only [run, Bool.and_eq_true] at h
      refine ih _ _ (mem_ext hm (hAB w) ?_ ?_) h.2
      · have := okA _ _ h.1; rw [absQ_cons] at this
        simp only [T.xa, absT, this, ite_true, absQ_fresh]
      · have := okB _ _ h.1; rw [absQ_cons] at this
        simp only [T.xa, absT, this, ite_true, absQ_fresh]
    | xb w =>
      simp only [run, Bool.and_eq_true] at h
      refine ih _ _ (mem_ext hm (hAB w) ?_ ?_) h.2
      · have := okA _ _ h.1; rw [absQ_cons] at this
        simp only [T.xb, absT, this, ite_true, absQ_fresh]
      · have := okB _ _ h.1; rw [absQ_cons] at this
        simp only [T.xb, absT, this, ite_true, absQ_fresh]
    | xc w =>
      simp only [run, Bool.and_eq_true] at h
      refine ih _ _ (mem_ext hm (hAB w) ?_ ?_) h.2
      · have := okA _ _ h.1; rw [absQ_cons] at this
        simp only [T.xc, absT, this, ite_true, absQ_fresh]
      · have := okB _ _ h.1; rw [absQ_cons] at this
        simp only [T.xc, absT, this, ite_true, absQ_fresh]
    | jab =>
      refine ih _ _ ?_ h
      have := mem_joinAll (g := T.jab) hm
      simpa only [absT, T.jab, absQ_cons, absQ_isIn] using this
    | jac =>
      refine ih _ _ ?_ h
      have := mem_joinAll (g := T.jac) hm
      simpa only [absT, T.jac, absQ_cons, absQ_isIn] using this
    | jbc =>
      refine ih _ _ ?_ h
      have := mem_joinAll (g := T.jbc) hm
      simpa only [absT, T.jbc, absQ_cons, absQ_isIn] using this

end ZF63
