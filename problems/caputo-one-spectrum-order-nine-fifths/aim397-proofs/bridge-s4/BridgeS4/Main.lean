import BridgeS4.Bridge
import BridgeS4.Finite

/-!
# AIM 397: `Sec1Series`, `Sec1Kernels`, `Sec3` (in `Bridge.lean`) and `Sec4`

NOT CERTIFIED.
-/

namespace AIM397.BridgeS4

open AIM397.Assembly

/-- **Section 4**, exactly as stated in the assembly interface. -/
theorem sec4 : Sec4 := fun _ ⟨h0, h1, _⟩ =>
  ⟨exists_TB h1, fun _ hT =>
    haveI := ker_finite h1 hT
    ⟨this, two_le_finrank h0 h1 hT⟩, fun _ hP => powers_mem h1 hP, fun x _ hε => poly_dense h0 h1 x hε⟩

end AIM397.BridgeS4
