import TCHSH.ProgIIBt
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
namespace TCHSH.Eval
/-- box [(0, 0.785400390625), (0, 0.875), (0, 0.5)] -/
theorem bIIBt_0 : checkBox progIIBt [(452752500039090176, 452752500039090176), (504403158265495552, 504403158265495552), (288230376151711744, 288230376151711744)] [828007386108603040] [[(0, false, 202736474991480856), (1, false, 200566660417196849), (2, true, 3301868856845641), (3, true, 1179658223336026), (4, true, 60061764079975), (5, true, 12771084577526), (6, true, 346951150139)]] positive = true := by decide +kernel
#print axioms bIIBt_0
end TCHSH.Eval
