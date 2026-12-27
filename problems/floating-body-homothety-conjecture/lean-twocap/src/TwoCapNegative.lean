import TwoCapBlock436

/-! Tests, not theorems: the checker must refuse wrong input. A failing `#guard` stops the build. -/

open TwoCap

-- lam too large, D too small, lam too small for the stored tree
#guard !Block436.tree.check ⟨109/250, 46/100, 6/5, 913/500, 0, 1440⟩
#guard !Block436.tree.check ⟨109/250, 11/25, 105/100, 913/500, 0, 1440⟩
#guard !Block436.tree.check ⟨40/100, 11/25, 6/5, 913/500, 0, 1440⟩
-- a nonempty block is not "empty", and the cell of TwoCapCell135 fails with Q = 0 and passes with the saved Q
#guard !Tree.emp.check ⟨109/250, 11/25, 6/5, 913/500, 0, 1440⟩
#guard !(Tree.acc 32 10 0 0 0).check ⟨109/250, 11/25, 7221/4096, 913/500, 960, 1040⟩
#guard (Tree.acc 32 10 (-620583) (698667) (-625943)).check ⟨109/250, 11/25, 7221/4096, 913/500, 960, 1040⟩

-- the split and faster check must refuse the same things
#guard !Block436.tree.cellsQ [] ⟨109/250, 46/100, 6/5, 913/500, 0, 1440⟩
#guard !Block436.tree.cover ⟨109/250, 11/25, 105/100, 913/500, 0, 1440⟩
#guard !Tree.emp.cover ⟨109/250, 11/25, 6/5, 913/500, 0, 1440⟩
#guard !(Tree.acc 32 10 0 0 0).cellsQ [] ⟨109/250, 11/25, 7221/4096, 913/500, 960, 1040⟩
#guard (Tree.acc 32 10 (-620583) (698667) (-625943)).cellsQ [] ⟨109/250, 11/25, 7221/4096, 913/500, 960, 1040⟩
-- a mesh finer than N = 128 is refused (N must divide 5760), and so is an unlisted neighbour of a listed box
#guard !(Tree.acc 256 24 (-620583) (698667) (-625943)).cellsQ [] ⟨109/250, 11/25, 7221/4096, 913/500, 960, 1040⟩
#guard !(Tree.acc 32 10 0 0 0).cellsQ [⟨109/250, 11/25, 7221/4096, 913/500, 960, 1040⟩]
  ⟨109/250, 11/25, 7221/4096, 913/500, 960, 1041⟩
