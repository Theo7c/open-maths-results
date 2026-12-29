import TCHSH.ProgC3h1
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
namespace TCHSH.Eval
/-- box [(0, 0.2998046875), (0, 1.57080078125), (1.203125, 1.57080078125)] -/
theorem bC3h1_0 : checkBox progC3h1 [(172825635700342784, 172825635700342784), (905505000078180352, 905505000078180352), (1599059342693236736, 211950657463123968)] [1134128337607678209] [] positive = true := by decide +kernel
#print axioms bC3h1_0
end TCHSH.Eval
