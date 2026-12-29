import TCHSH.ProgP1R
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
namespace TCHSH.Eval
/-- d in [0, 0.05], u in [0, 0.1], g in [0.4, 0.8] -/
theorem boxP1R1 : checkJ progP1R [(28823037615171176, 28823037615171176), (57646075230342352, 57646075230342352), (691752902764108224, 230584300921369408)] [889186330086755761, 0] [[(0, false, 473519080493073481), (1, false, 146775429302286537), (2, true, 5972860776766263), (3, true, 913166857316086), (4, true, 64313197190726), (5, true, 4405445482375), (6, false, 218582729791)]] = true := by decide +kernel
#print axioms boxP1R1
end TCHSH.Eval
