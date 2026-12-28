import UNION2F.Defs

/-! # Theorem 1: the explicit union that is not finitely presented -/

namespace UNION2F

/-- The word as a list. -/
def toL {α : Type*} (w : FreeSemigroup α) : List α := w.head :: w.tail

@[simp] lemma toL_mul {α : Type*} (x y : FreeSemigroup α) : toL (x * y) = toL x ++ toL y := rfl
@[simp] lemma toL_of {α : Type*} (x : α) : toL (FreeSemigroup.of x) = [x] := rfl
lemma toL_ne {α : Type*} (x : FreeSemigroup α) : toL x ≠ [] := List.cons_ne_nil _ _
lemma toL_inj {α : Type*} {x y : FreeSemigroup α} (h : toL x = toL y) : x = y := by
  cases x; cases y; simp only [toL, List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

/-- Finite presentability does not depend on the finite generating set. -/
theorem FinitelyPresented.change {S : Type*} [Semigroup S] (h : FinitelyPresented S)
    {X : Type*} [Finite X] (ρ : FreeSemigroup X →ₙ* S) (hρ : Function.Surjective ρ) :
    ∃ R : Set (FreeSemigroup X × FreeSemigroup X), R.Finite ∧ IsPresentation ρ R := by
  obtain ⟨n, π, R, hR, hπ, hk⟩ := h
  choose f hf using fun i => hρ (π (FreeSemigroup.of i))
  choose g hg using fun x => hπ (ρ (FreeSemigroup.of x))
  let σ : FreeSemigroup (Fin n) →ₙ* FreeSemigroup X := FreeSemigroup.lift f
  let τ : FreeSemigroup X →ₙ* FreeSemigroup (Fin n) := FreeSemigroup.lift g
  have hσ : ∀ u, ρ (σ u) = π u := by
    intro u
    have : ρ.comp σ = π := FreeSemigroup.hom_ext (by funext i; simp [σ, hf])
    exact DFunLike.congr_fun this u
  have hτ : ∀ u, π (τ u) = ρ u := by
    intro u
    have : π.comp τ = ρ := FreeSemigroup.hom_ext (by funext i; simp [τ, hg])
    exact DFunLike.congr_fun this u
  let R' : Set (FreeSemigroup X × FreeSemigroup X) :=
    (fun p => (σ p.1, σ p.2)) '' R ∪
      Set.range (fun x : X => (FreeSemigroup.of x, σ (τ (FreeSemigroup.of x))))
  refine ⟨R', (hR.image _).union (Set.finite_range _), hρ, fun u v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · let K : Con (FreeSemigroup X) :=
      { r := fun a b => ρ a = ρ b
        iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
        mul' := by intro a b c d h1 h2; simp only [map_mul, h1, h2] }
    have hle : conGen (fun a b => (a, b) ∈ R') ≤ K := by
      refine Con.conGen_le.2 fun a b hab => ?_
      change ρ a = ρ b
      rcases hab with ⟨p, hp, he⟩ | ⟨x, he⟩
      · simp only [Prod.mk.injEq] at he
        rw [← he.1, ← he.2, hσ, hσ]
        exact (hk _ _).1 (ConGen.Rel.of _ _ hp)
      · simp only [Prod.mk.injEq] at he
        rw [← he.1, ← he.2, hσ, hτ]
    exact hle h
  · have h1 : ∀ a b, conGen (fun a b => (a, b) ∈ R) a b →
        conGen (fun a b => (a, b) ∈ R') (σ a) (σ b) := by
      intro a b hab
      let K : Con (FreeSemigroup (Fin n)) :=
        { r := fun a b => conGen (fun a b => (a, b) ∈ R') (σ a) (σ b)
          iseqv := ⟨fun _ => Con.refl _ _, fun h => Con.symm _ h, fun h1 h2 => Con.trans _ h1 h2⟩
          mul' := by intro a b c d h1 h2; simp only [map_mul]; exact Con.mul _ h1 h2 }
      have hle : conGen (fun a b => (a, b) ∈ R) ≤ K :=
        Con.conGen_le.2 fun a b hab => ConGen.Rel.of _ _ (Or.inl ⟨(a, b), hab, rfl⟩)
      exact hle hab
    have h2 : ∀ w, conGen (fun a b => (a, b) ∈ R') w (σ (τ w)) := by
      intro w
      induction w using FreeSemigroup.recOnMul with
      | ih1 x => exact ConGen.Rel.of _ _ (Or.inr ⟨x, rfl⟩)
      | ih2 x y hx hy => simp only [map_mul]; exact Con.mul _ hx hy
    have h3 : π (τ u) = π (τ v) := by rw [hτ, hτ, h]
    exact Con.trans _ (h2 u) (Con.trans _ (h1 _ _ ((hk _ _).2 h3)) (Con.symm _ (h2 v)))

/-- The example: pairs (word, index). The letter `a` is `0`, the letter `b` is `1`. -/
@[ext] structure Ex where
  w : Free2
  i : Fin 2

namespace Ex

instance : Mul Ex where
  mul x y := ⟨x.w * y.w,
    if 0 ∈ toL x.w then x.i else if 0 ∈ toL y.w then y.i else max x.i y.i⟩

lemma mul_w (x y : Ex) : (x * y).w = x.w * y.w := rfl
lemma mul_i (x y : Ex) : (x * y).i =
    if 0 ∈ toL x.w then x.i else if 0 ∈ toL y.w then y.i else max x.i y.i := rfl

instance : Semigroup Ex where
  mul_assoc x y z := by
    ext1
    · simp only [mul_w, mul_assoc]
    · simp only [mul_i, mul_w, toL_mul, List.mem_append]
      by_cases h1 : 0 ∈ toL x.w <;> by_cases h2 : 0 ∈ toL y.w <;> by_cases h3 : 0 ∈ toL z.w <;>
        simp [h1, h2, h3, max_assoc]

/-- The piece with index `k`. -/
def piece (k : Fin 2) : Subsemigroup Ex where
  carrier := {x | x.i = k}
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [mul_i, hx, hy]; simp

def pieceEquiv (k : Fin 2) : Free2 ≃* piece k where
  toFun w := ⟨⟨w, k⟩, rfl⟩
  invFun x := x.1.w
  left_inv _ := rfl
  right_inv x := Subtype.ext (Ex.ext rfl x.2.symm)
  map_mul' u v := Subtype.ext (Ex.ext rfl (by change k = ite _ _ _; simp))

theorem isUnion : IsUnionOfTwoFree Ex := by
  refine ⟨piece 0, piece 1, ⟨pieceEquiv 0⟩, ⟨pieceEquiv 1⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x (h0 : x.i = 0) (h1 : x.i = 1)
    rw [h0] at h1; exact absurd h1 (by decide)
  · ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    have : x.i = 0 ∨ x.i = 1 := by generalize x.i = k; revert k; decide
    exact this

/-- The generators `a0, b0, a1, b1`, written (letter, index). -/
abbrev X := Fin 2 × Fin 2

def ρ : FreeSemigroup X →ₙ* Ex := FreeSemigroup.lift fun p => ⟨FreeSemigroup.of p.1, p.2⟩

lemma ρ_of (p : X) : ρ (FreeSemigroup.of p) = ⟨FreeSemigroup.of p.1, p.2⟩ := by simp [ρ]

lemma ρ_w (u : FreeSemigroup X) : toL (ρ u).w = (toL u).map Prod.fst := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 x => simp [ρ_of]
  | ih2 x y hx hy => rw [map_mul, mul_w, toL_mul, hx, hy]; simp

lemma ρ_surj : Function.Surjective ρ := by
  rintro ⟨w, i⟩
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => exact ⟨FreeSemigroup.of (x, i), by simp [ρ_of]⟩
  | ih2 x y hx hy =>
    obtain ⟨u, hu⟩ := hx; obtain ⟨v, hv⟩ := hy
    exact ⟨u * v, by rw [map_mul, hu, hv]; ext1; · rfl
                     rw [mul_i]; simp⟩

/-- The paper's `lam`: the index of the leftmost `a`-letter, or the largest index if there is no
`a`-letter. -/
def lam (l : List X) : Fin 2 :=
  match l.find? (fun p => p.1 = 0) with
  | some p => p.2
  | none => (l.map Prod.snd).foldr max 0

lemma ρ_i (u : FreeSemigroup X) : (ρ u).i = lam (toL u) := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 x =>
    obtain ⟨l, i⟩ := x
    rw [ρ_of]; revert l i; decide
  | ih2 x y hx hy =>
    obtain ⟨l, i⟩ := x
    rw [map_mul, mul_i, ρ_w y, hy, ρ_of, toL_mul]
    change (if 0 ∈ [l] then i else if 0 ∈ (toL y).map Prod.fst then lam (toL y) else
      max i (lam (toL y))) = lam ((l, i) :: toL y)
    by_cases hl : l = 0
    · subst hl; simp [lam]
    · have hl' : ¬ (0 = l) := fun h => hl h.symm
      by_cases h0 : (0 : Fin 2) ∈ (toL y).map Prod.fst
      · have hs : ∃ p, (toL y).find? (fun p => decide (p.1 = 0)) = some p := by
          obtain ⟨p, hp, hp0⟩ := List.mem_map.1 h0
          exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨p, hp, by simpa using hp0⟩)
        obtain ⟨p, hs⟩ := hs
        simp [lam, hl, hl', h0, hs]
      · have hn : (toL y).find? (fun p => decide (p.1 = 0)) = none := by
          rw [List.find?_eq_none]
          intro p hp h
          exact h0 (List.mem_map.2 ⟨p, hp, by simpa using h⟩)
        simp only [List.mem_singleton, hl', ite_false, h0, lam, List.find?_cons, hl,
          decide_false, hn, List.map_cons, List.foldr_cons]

/-- `Ex` is the paper's quotient: the kernel of `ρ` is the relation `~`. -/
theorem ρ_ker (u v : FreeSemigroup X) :
    ρ u = ρ v ↔ (toL u).map Prod.fst = (toL v).map Prod.fst ∧ lam (toL u) = lam (toL v) := by
  rw [← ρ_w, ← ρ_w, ← ρ_i, ← ρ_i]
  exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => Ex.ext (toL_inj h.1) h.2⟩

/-- The underlying word `a b^n a`. -/
def Z (n : ℕ) : List (Fin 2) := 0 :: (List.replicate n 1 ++ [0])

/-- Index of the last letter, for words over `a b^n a` only. -/
def mark (n : ℕ) (u : FreeSemigroup X) : Option (Fin 2) :=
  if (toL u).map Prod.fst = Z n then (toL u).getLast?.map Prod.snd else none

lemma last_i (u : FreeSemigroup X) : ∀ k, (toL u).map Prod.fst = List.replicate k 1 ++ [0] →
    (toL u).getLast?.map Prod.snd = some (ρ u).i := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 x => intro k _; simp [ρ_of]
  | ih2 x y hx hy =>
    intro k hk
    obtain ⟨l, i⟩ := x
    rw [toL_mul, toL_of, List.singleton_append, List.map_cons] at hk
    cases k with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons.injEq, List.map_eq_nil_iff] at hk
      exact absurd hk.2 (toL_ne y)
    | succ k =>
      rw [List.replicate_succ, List.cons_append, List.cons.injEq] at hk
      obtain ⟨h1, h2⟩ := hk
      simp only at h1
      subst h1
      have h0 : (0 : Fin 2) ∈ toL (ρ y).w := by rw [ρ_w, h2]; simp
      have e : (ρ (FreeSemigroup.of ((1 : Fin 2), i) * y)).i = (ρ y).i := by
        rw [map_mul, mul_i, ρ_of, ite_eq_right (by simp), ite_eq_left h0]
      rw [e, ← hy k h2, toL_mul, List.getLast?_append_of_ne_nil _ (toL_ne y)]

lemma suffix_shape (m : List (Fin 2)) (hm : m ≠ []) : ∀ (t : List (Fin 2)) (n : ℕ),
    t ++ m = List.replicate n 1 ++ [0] → ∃ k, m = List.replicate k 1 ++ [0]
  | [], n, h => ⟨n, h⟩
  | a :: t, 0, h => by simp at h; exact absurd h.2.2 hm
  | a :: t, n + 1, h => by
      rw [List.replicate_succ, List.cons_append, List.cons_append, List.cons.injEq] at h
      exact suffix_shape m hm t n h.2

/-- The invariant congruence: same element of `Ex` and same mark. -/
def markCon (n : ℕ) : Con (FreeSemigroup X) where
  r u v := ρ u = ρ v ∧ mark n u = mark n v
  iseqv := ⟨fun _ => ⟨rfl, rfl⟩, fun h => ⟨h.1.symm, h.2.symm⟩,
    fun h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩⟩
  mul' := by
    intro u v x y ⟨h1, _⟩ ⟨h2, _⟩
    refine ⟨by rw [map_mul, map_mul, h1, h2], ?_⟩
    have e1 : (toL u).map Prod.fst = (toL v).map Prod.fst := by rw [← ρ_w, ← ρ_w, h1]
    have e2 : (toL x).map Prod.fst = (toL y).map Prod.fst := by rw [← ρ_w, ← ρ_w, h2]
    unfold mark
    simp only [toL_mul, List.map_append, e1, e2]
    split_ifs with hz
    · rw [List.getLast?_append_of_ne_nil _ (toL_ne x), List.getLast?_append_of_ne_nil _ (toL_ne y)]
      have hs : ∃ k, (toL y).map Prod.fst = List.replicate k 1 ++ [0] := by
        have hv : (toL v).map Prod.fst = v.head.1 :: v.tail.map Prod.fst := rfl
        rw [hv, List.cons_append, Z, List.cons.injEq] at hz
        exact suffix_shape _ (by simpa using toL_ne y) _ n hz.2
      obtain ⟨k, hk⟩ := hs
      rw [last_i y k hk, last_i x k (e2.trans hk), h2]
    · rfl

/-- `a0 b0^n a_j`. -/
def W (n : ℕ) (j : Fin 2) : FreeSemigroup X := ⟨(0, 0), List.replicate n (1, 0) ++ [(0, j)]⟩

lemma toL_W (n : ℕ) (j : Fin 2) : toL (W n j) = (0, 0) :: (List.replicate n (1, 0) ++ [(0, j)]) :=
  rfl

lemma mark_W (n : ℕ) (j : Fin 2) : mark n (W n j) = some j := by
  have h : (toL (W n j)).map Prod.fst = Z n := by simp [toL_W, Z]
  rw [mark, ite_eq_left h, toL_W, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
  rfl

theorem not_fp : ¬ FinitelyPresented Ex := by
  intro h
  obtain ⟨R, hR, -, hk⟩ := h.change ρ ρ_surj
  obtain ⟨n, hn⟩ := (hR.image fun p => (toL p.1).length).bddAbove
  have hle : conGen (fun a b => (a, b) ∈ R) ≤ markCon n := by
    refine Con.conGen_le.2 fun a b hab => ?_
    have e : ρ a = ρ b := (hk a b).1 (ConGen.Rel.of _ _ hab)
    have hl : (toL a).length ≤ n := hn ⟨(a, b), hab, rfl⟩
    have e1 : (toL a).map Prod.fst = (toL b).map Prod.fst := by rw [← ρ_w, ← ρ_w, e]
    have hz : (toL a).map Prod.fst ≠ Z n := by
      intro hz
      have := congrArg List.length hz
      simp [Z] at this; omega
    exact ⟨e, by rw [mark, mark, ite_eq_right hz, ite_eq_right (e1 ▸ hz)]⟩
  have hW : ρ (W n 0) = ρ (W n 1) := by
    rw [ρ_ker]; constructor <;> simp [toL_W, lam]
  have := (hle ((hk _ _).2 hW)).2
  rw [mark_W, mark_W] at this
  exact absurd this (by decide)

end Ex

end UNION2F
