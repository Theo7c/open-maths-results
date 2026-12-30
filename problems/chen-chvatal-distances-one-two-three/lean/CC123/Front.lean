import CC123.Growth

/-! The exhaustive search cut into pieces, so that each kernel check stays small. -/

namespace CC123

/-- some line contains all points of the table -/
def hasUniv (T : List (List ℕ)) : Bool := (pc 0 (full T)).elem (allOnes T.length)

abbrev St := List (List ℕ) × List (List ℕ)

noncomputable def steps (K : ℕ) (T : List (List ℕ)) : List (List ℕ) → List St
  | [] => []
  | t :: C => (t :: T, cands K (t :: T) t (t :: C)) :: steps K T C

/-- the states reached after `j` more points -/
noncomputable def front (K : ℕ) : ℕ → List (List ℕ) → List (List ℕ) → List St
  | 0, T, C => [(T, C)]
  | j + 1, T, C => (steps K T C).flatMap fun s => front K j s.1 s.2

noncomputable def allSt (leaf : List (List ℕ) → Bool) (K f : ℕ) (l : List St) : Bool := l.all fun s => srch leaf K f s.1 s.2

theorem loop_eq (rec : List (List ℕ) → List (List ℕ) → Bool) (K : ℕ) (T : List (List ℕ)) :
    ∀ C, loop rec K T C = (steps K T C).all fun s => rec s.1 s.2
  | [] => rfl
  | t :: C => by rw [loop, steps, List.all_cons, loop_eq rec K T C]

theorem srch_front (leaf : List (List ℕ) → Bool) (K f : ℕ) : ∀ (j : ℕ) (T C : List (List ℕ)),
    allSt leaf K f (front K j T C) = srch leaf K (f + j) T C
  | 0, T, C => by simp [allSt, front]
  | j + 1, T, C => by
    rw [← Nat.add_assoc, srch, loop_eq, front, allSt, List.all_flatMap]
    congr 1
    funext s
    exact srch_front leaf K f j s.1 s.2

theorem srch_split (leaf : List (List ℕ) → Bool) (K f j : ℕ) (T C : List (List ℕ)) (l : List (List St))
    (h : (front K j T C == l.flatten) = true) (hl : (l.all fun x => allSt leaf K f x) = true) :
    srch leaf K (f + j) T C = true := by
  rw [← srch_front, eq_of_beq h, allSt, List.all_flatten]
  exact hl

/-- first candidate list of `srchCfg` -/
noncomputable def cand0 (T : List (List ℕ)) (gens : List (ℕ × ℕ)) (n : ℕ) : List (List ℕ) :=
  (allT T).filter fun t => cons (full T) gens t && Nat.ble (nl (t :: T)) (n - 1)

theorem srchCfg_split (T : List (List ℕ)) (gens : List (ℕ × ℕ)) (n f j : ℕ) (l : List (List St))
    (hn : T.length + (f + j) = n)
    (h : (front (n - 1) j T (cand0 T gens n) == l.flatten) = true)
    (hl : (l.all fun x => allSt (fun _ => false) (n - 1) f x) = true) : srchCfg T gens n = true := by
  have h1 := srch_split _ _ f j T _ l h hl
  rw [srchCfg, Bool.and_eq_true, Nat.ble_eq, show n - T.length = f + j by omega]
  exact ⟨by omega, h1⟩

end CC123
