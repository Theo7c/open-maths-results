import TCHSH.ProgP1R
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
namespace TCHSH.Eval
/-- d in [0, 0.05], u in [0, 0.1], g in [0.0, 0.4] -/
theorem boxP1R0 : checkJ progP1R [(28823037615171176, 28823037615171176), (57646075230342352, 57646075230342352), (230584300921369408, 230584300921369408)] [823403936003395198, 0] [[(0, false, 162500413385615755), (1, false, 161398135547971246), (2, true, 1668784129499758), (3, true, 581971607686268), (4, true, 19452239241497), (5, true, 4056648168924), (6, true, 79055262051)]] = true := by decide +kernel
#print axioms boxP1R0
end TCHSH.Eval
