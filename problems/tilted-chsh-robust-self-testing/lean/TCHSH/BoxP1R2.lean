import TCHSH.ProgP1R
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
namespace TCHSH.Eval
/-- d in [0, 0.05], u in [0, 0.1], g in [0.8, 1.2] -/
theorem boxP1R2 : checkJ progP1R [(28823037615171176, 28823037615171176), (57646075230342352, 57646075230342352), (1152921504606846976, 230584300921369344)] [1014333625693502319, 0] [[(0, false, 734731385120964819), (1, false, 109609359376357924), (2, true, 13213325385649743), (3, true, 1495606149093390), (4, true, 54927733758977), (5, false, 12050966706490), (6, false, 2999717983692)]] = true := by decide +kernel
#print axioms boxP1R2
end TCHSH.Eval
