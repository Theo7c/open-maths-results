# PLATE outside read of a7658b73 (Codex gpt-6.2-sol, reasoning low, 29 December 2026): HOLDS WITH FIXES

Saved from the reviewer's reply (29 December 2026, 17:10-17:16 UTC); the findings were not rechecked by the person saving them. Scope: certificate audit of a7658b73.

1. AT and AV starting bound (at-cap.py, av-cap.py): the claimed 3u error for 1 - sqrt(1 - p) does not follow from 1e-4 < p < 1. Fix: q = 1 - 4*arb(Kp)*arb(m2), assert q > 0, take hi(2/(1 + q.sqrt())) for ka. In a temporary copy all 1,086 AT and 269 AV boxes passed; smallest ratios stayed 1.0139 and 1.1004.
2. R44 first-cell join and tail (box44.py, box44b.py): the first-cell integral was carried at the widened endpoint. Fix: evaluate at the actual join, and use K2 = 4 after asserting k > 0, keeping k < 1.99. Tested at the tightest stored sweep boxes; smaller margin still 0.002.

Earlier findings addressed. Checked: directed Dup bounds, AS signed arithmetic and node selection, W variance and derivative tail, corner and AQ repairs, root and AV join records. Replayed: six corner groups, end ranges to rho=.0301, tight W and P boxes, n=5,6 first-root checks, stored AG, AR, R44, AV, AS coverage checks, four AS leaves; all eight AQ terminal volumes exceed .92. No gap found in reviewed joins or between the proof map and the theorem (connected closed manifolds, arbitrary open sets, capacity-zero equality).

Not done: full R44, AS, AQ, AG, AR, P, W sweeps; lower-volume charts; n=4; cited theorems. The two fixes were tested only in a temporary copy.

After this read: Both fixes were then applied at c248076. A comparison of a7658b73 with c248076, limited to the folder of this problem (the full repository difference also contains unrelated work), found only the two fixes, one inventory paragraph and new logs; reruns match (this comparison was made by the AI that had requested the read). The reviewer did not see c248076.
