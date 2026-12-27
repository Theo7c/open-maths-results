import TwoCapBlock

/-! `Tree.check` split in two: `cover` (the cuts and the empty cells, small enough for the kernel) and
`cells` (the accepted cells, the expensive part). So native evaluation can be confined to `cells`. -/

namespace TwoCap

/-- the empty cells of a tree; the cuts themselves never leave a gap (`Tree.sound`) -/
def Tree.cover : Tree → Box → Bool
  | acc _ _ _ _ _, _ => true
  | emp, b => Tree.emp.check b
  | cutL x s t, b => s.cover { b with l1 := x } && t.cover { b with l0 := x }
  | cutD x s t, b => s.cover { b with D1 := x } && t.cover { b with D0 := x }
  | cutA x s t, b => s.cover { b with i1 := x } && t.cover { b with i0 := x }

/-- the accepted cells of a tree -/
def Tree.cells : Tree → Box → Bool
  | acc N m A B C, b => (Tree.acc N m A B C).check b
  | emp, _ => true
  | cutL x s t, b => s.cells { b with l1 := x } && t.cells { b with l0 := x }
  | cutD x s t, b => s.cells { b with D1 := x } && t.cells { b with D0 := x }
  | cutA x s t, b => s.cells { b with i1 := x } && t.cells { b with i0 := x }

/-- number of accepted cells -/
def Tree.numAcc : Tree → ℕ
  | acc _ _ _ _ _ => 1
  | emp => 0
  | cutL _ s t | cutD _ s t | cutA _ s t => s.numAcc + t.numAcc

/-- number of empty cells -/
def Tree.numEmp : Tree → ℕ
  | acc _ _ _ _ _ => 0
  | emp => 1
  | cutL _ s t | cutD _ s t | cutA _ s t => s.numEmp + t.numEmp

theorem Tree.check_eq : ∀ (T : Tree) (b : Box), T.check b = (T.cover b && T.cells b) := by
  intro T
  induction T with
  | acc N m A B C => intro b; simp [cover, cells]
  | emp => intro b; simp [cover, cells]
  | cutL x s t hs ht => intro b; simp only [check, cover, cells, hs, ht]; ac_rfl
  | cutD x s t hs ht => intro b; simp only [check, cover, cells, hs, ht]; ac_rfl
  | cutA x s t hs ht => intro b; simp only [check, cover, cells, hs, ht]; ac_rfl

theorem Tree.check_of {T : Tree} {b : Box} (h1 : T.cover b = true) (h2 : T.cells b = true) :
    T.check b = true := by rw [check_eq, h1, h2]; rfl

end TwoCap

#print axioms TwoCap.Tree.check_of
