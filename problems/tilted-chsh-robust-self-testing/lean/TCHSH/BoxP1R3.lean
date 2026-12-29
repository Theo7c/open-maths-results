import TCHSH.ProgP1R
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
namespace TCHSH.Eval
/-- d in [0, 0.05], u in [0, 0.1], g in [1.2, 1.4] -/
theorem boxP1R3 : checkJ progP1R [(28823037615171176, 28823037615171176), (57646075230342352, 57646075230342352), (1498797955988900992, 115292150460684672)] [1113761958166386497, 0] [[(0, false, 864218141879628520), (1, false, 29793001917613305), (2, true, 5007553635326150), (3, true, 166790260562830), (4, false, 8890312483374), (5, false, 1151620833802), (6, false, 4601939616)]] = true := by decide +kernel
#print axioms boxP1R3
end TCHSH.Eval
