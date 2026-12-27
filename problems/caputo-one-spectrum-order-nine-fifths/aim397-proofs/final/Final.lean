import AIM397.Assembly
import BridgeS4.Main
import S56.Sec5
import S56.Sec6
import S78.Main
import S78.Dense
import S9.Main

/-! Joins the section modules.  Every section hypothesis of the assembly theorems is supplied
by a proved theorem.  `Challenge.lean` is not imported. -/

namespace AIM397.Final
open AIM397.Assembly
open MeasureTheory Set

theorem theorem_M :
    ∃ p : ℝ → ℝ, ContinuousOn p (Icc (0 : ℝ) 1) ∧ (∃ t₀ ∈ Icc (0 : ℝ) 1, p t₀ ≠ 0) ∧
      ∃ D : ℂ → ℂ, IsCharFun (9 / 5) p D ∧ IsCharFun (9 / 5) (fun _ => 0) D :=
  theorem_M_of_sections BridgeS4.sec3 BridgeS4.sec4
    (S56.sec6 BridgeS4.sec1Kernels BridgeS4.sec3)
    (S78.sec7 BridgeS4.sec1Kernels BridgeS4.sec3 BridgeS4.sec4)
    (S78.sec8 BridgeS4.sec1Kernels BridgeS4.sec4)
    (S9.sec9 BridgeS4.sec1Series (S56.sec5 BridgeS4.sec1Kernels))

theorem theorem_N : NegTarget397 := theorem_N_of_M theorem_M

theorem theorem_N_not_target : ¬ Target397 := theorem_N_not_target_of_M theorem_M

end AIM397.Final
