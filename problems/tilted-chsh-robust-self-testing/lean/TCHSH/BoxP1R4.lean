import TCHSH.ProgP1R
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
namespace TCHSH.Eval
/-- d in [0, 0.05], u in [0, 0.1], g in [1.4, 1.5707963267948968] -/
theorem boxP1R4 : checkJ progP1R [(28823037615171176, 28823037615171176), (57646075230342352, 57646075230342352), (1712547485484433280, 98457379034847616)] [1148750419963360985, 0] [[(0, false, 901308565465340313), (1, false, 8367481144231644), (2, true, 4143421216174843), (3, true, 39950448779929), (4, false, 9530766973512), (5, false, 268158695812), (6, true, 39819005116)]] = true := by decide +kernel
#print axioms boxP1R4
end TCHSH.Eval
