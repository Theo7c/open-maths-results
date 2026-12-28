import SSEBand.Basic

/-!
`jeandel`: the case k = 3 of Theorem 3 of E. Jeandel, *Combinatorial Search for Strong Shift
Equivalence*, arXiv:2609.03567. The 17-step chain is his, not ours: file `1341_optimized.json` of the companion
page https://members.loria.fr/EJeandel/sse.html (with the names of x and y exchanged). Lean multiplies it out.
Generated from that file.
-/

namespace SSEBand

set_option maxHeartbeats 4000000 in
theorem jeandel (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    SS ⟨x+z, x+4*z, y+3*z, y+z⟩ ⟨x+z, (x+4*z)*(y+3*z), 1, y+z⟩ := by
  refine SZ.cons !![1, 0, 0; 0, 1, 2] !![x+z, x+4*z; y+z, y+z; z, 0] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![0, x+4*z, x, z; 0, y+z, y+z, 0; z, 0, 0, 0] !![1, 0, 0; 0, 1, 1; 1, 0, 1; 1, 0, 4] (by nneg) (nnd (by decide)) (by meq) ?_
  refine SZ.cons !![0, x+4*z, x, z; z, y, y+z, 0; z, x+3*z, x, z; 4*z, x, x, z] !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] (by nneg) (nnd (by decide)) (by meq) ?_
  refine SZ.cons !![0, y+x+4*z, y+x+z, z; z, y, y+z, 0; 0, x+3*z, x, z; 3*z, x, x, z] !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 1] (by nneg) (nnd (by decide)) (by meq) ?_
  refine SZ.cons !![0, y+x+z, 0, z; 0, y, z, 0; 0, x, 0, z; 2*z, y+2*x, z, 0] !![1, 2, 0, 1; 0, 1, 1, 0; 1, 0, 1, 0; 0, 3, 0, 1] (by nneg) (nnd (by decide)) (by meq) ?_
  refine SZ.cons !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 2] !![z, 2*y+2*x+z, z, z; 0, y+x, z, z; 0, y+2*x+z, 0, 2*z; z, 2*y+x, 2*z, 0] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![z, 2*y+2*x+z, 0, 3*z; 0, y+x, z, z; 0, y+2*x+z, 0, 4*z; z, 2*y+x, z, 0] !![1, 0, 1, 0; 0, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, 1] (by nneg) (nnd (by decide)) (by meq) ?_
  refine SZ.cons !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1] !![z, 3*y+4*x+2*z, 0, 7*z; 0, y+x, z, z; z, 2*y+2*x+z, 0, 3*z; z, 2*y+x, z, 0] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![1, 0, 0, 0, 2; 0, 1, 0, 0, 1; 0, 0, 1, 0, 1; 0, 1, 0, 1, 0] !![z, 3*y+4*x, 0, 5*z; 0, y+x, z, 0; z, 2*y+2*x, 0, 2*z; z, y+z, 0, 0; 0, z, 0, z] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![1, 0, 0, 0, 2; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1] !![z, 3*y+4*x+z, 0, 3*z, 3*y+4*x; 0, y+x, z, 0, y+x+z; z, 2*y+2*x+2*z, 0, 2*z, 2*y+2*x+2*z; z, y+z, 0, 0, y+3*z; 0, 2*z, 0, z, z] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![z, 3*y+4*x, 0, 3*z, 3*y+4*x+2*z; 0, y+x, z, 0, y+x+z; z, 2*y+2*x+z, 0, 2*z, 2*y+2*x+4*z; z, y, 0, 0, y+5*z; 0, 2*z, 0, z, z] !![1, 1, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1] (by nneg) (nnd (by decide)) (by meq) ?_
  refine SZ.cons !![z, 4*y+5*x, z, 3*z, 4*y+5*x; 0, y+x, z, 0, y+x+z; z, 2*y+2*x+z, 0, 2*z, 2*y+2*x+2*z; z, y, 0, 0, y+5*z; 0, 2*z, 0, z, 0] !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 1; 0, 0, 0, 0, 1] (by nneg) (nnd (by decide)) (by meq) ?_
  refine SZ.cons !![z, 4*y+5*x, z, 2*z, 4*y+5*x; 0, y+x, z, 0, y+x+z; z, 2*y+2*x+z, 0, z, 2*y+2*x+2*z; z, y+2*z, 0, 0, y+5*z; 0, 2*z, 0, z, 0] !![1, 0, 0, 1, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1] (by nneg) (nnd (by decide)) (by meq) ?_
  refine SZ.cons !![1, 2, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] !![0, y+x, z, 0, y+x+z; z, 2*y+2*x+z, 0, z, 2*y+2*x+2*z; z, y+2*z, 0, 0, y+5*z; 0, 2*z, 0, z, 0] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![1, 0, 0; 2, 1, 0; 0, 0, 1; 0, 1, 0] !![y+x, z, 0, y+x+z; 2*z, 0, z, 0; y+3*z, 2*z, 0, y+5*z] (nnd (by decide)) (by nneg) (by meq) ?_
  refine SZ.cons !![0, y+x+2*z; z, 0; 0, y+7*z] !![2, 0, 1; 1, 1, 0] (by nneg) (nnd (by decide)) (by meq) ?_
  exact SZ.step !![0, 3*y+2*x+11*z; 1, y+z] !![z, x+z; 0, 1] (by nneg) (by nneg) (by meq) (by meq)

end SSEBand
