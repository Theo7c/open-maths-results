import TwoCapFine

/-! Tests, not theorems, for the finer meshes: wrong input must be refused. A failing `#guard` stops the build. -/

open TwoCap

private def b : Box := ⟨109/250, 11/25, 7221/4096, 913/500, 960, 1040⟩

#guard fineB b 32 10 (-620583) (698667) (-625943)
#guard fineB b 256 10 (-620583) (698667) (-625943)
-- wrong form Q, no mesh, N not a divisor of 2^20, N not a divisor of 23040, trace of Q not divisible, angle 0
#guard !fineB b 32 10 0 0 0
#guard !fineB b 256 10 0 0 0
#guard !fineB b 0 10 (-620583) (698667) (-625943)
#guard !fineB b 45 10 (-620583) (698667) (-625943)
#guard !fineB b 1024 10 (-620583) (698667) (-625943)
#guard !fineB b 32 10 (-620583) (698668) (-625943)
#guard !fineB { b with i0 := 0 } 32 10 (-620583) (698667) (-625943)
-- both halves of a cut count
#guard !(Tree.cutA 1000 (.acc 32 10 (-620583) (698667) (-625943)) (.acc 32 10 0 0 0)).cellsF b
#guard !(Tree.cutA 1000 (.acc 32 10 0 0 0) (.acc 32 10 (-620583) (698667) (-625943))).cellsF b
-- on the old mesh sizes the new table is the old one
#guard (mkMesh 128).C == (mkCert b 128 10 0 0 0).C && (mkMesh 128).lo == (mkCert b 128 10 0 0 0).lo && (mkMesh 128).hi == (mkCert b 128 10 0 0 0).hi
