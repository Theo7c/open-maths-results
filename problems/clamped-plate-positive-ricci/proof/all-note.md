# The clamped-plate inequality for all n >= 4 and all volume fractions: one map, one proof for V > 1/2
Labels: PROVED = by hand (here, or in the note cited); CERT = interval or outward-rounded computer certificate; CITED = outside theorem; COMPUTED = floating check, not a proof.

## Credit and earlier work (preprints are not peer reviewed as far as we know; we have not refereed any proof)
- **The problem on curved spaces:** A. Kristaly, arXiv 2204.11455 (GAFA 2022). He proved the inequality and its equality case for n = 2, 3, and for n >= 4 above some fraction v_n; removing v_n is the question treated here.
- **The method of the pointwise part (half-, n4-, n5-note) is not ours:** it is adapted from Dai, Sun, Zhang, arXiv 2612.19965 (flat space, n >= 6), one nonlinear energy argument. Closely related and computer-assisted: Zenodo 25223605 (SRestia).
- **Flat space, claimed in all dimensions n >= 4 by preprints:** n = 4, 5: Suragan, arXiv 2611.11250, and Dai, Sun, Zhang, arXiv 2611.29957; n >= 6: 2612.19965. For n = 2, 3 the flat case is classical (Nadirashvili; Ashbaugh and Benguria).
- **Relation:** as V -> 0 (small sets, or the sphere scaled up) the theorem of section 1 contains the flat inequality in the same dimension. So nothing here may be presented as a first proof of the flat case. Our certificates include that limit and do not use the flat preprints as input, only their method.

## 1. Statement
**Candidate Theorem.** Let n >= 4 be an integer, M a compact connected smooth Riemannian n-manifold without boundary, Ric >= n-1, S the unit round n-sphere. Let Omega in M be open, V = vol(Omega)/vol(M) in (0,1), and B the cap of S with fraction V. Put Lam(Omega) = inf { int (Lap u)^2 / int u^2 : 0 != u in H^2_0(Omega) }, H^2_0 = closure of C_c^inf(Omega) in H^2(M). Then
 **Lam(Omega) >= Lam(B).**
*Equality.*
Equality holds iff M is isometric to S and, under the isometry, Omega = B' \ E, where B' is an open cap of fraction V and E is relatively closed in B' with **zero H^2-capacity**: for every compact F in E there are eta_j in C^inf(S), eta_j = 1 near F, eta_j -> 0 in H^2(S).
- Such an E is null, so removing it does not change the fraction. A k-dimensional C^1 piece qualifies iff k <= n-4: points for n >= 4, curves for n >= 5. So "Omega is a cap" would be **false** as the equality case for all open sets.
- If Omega has smooth boundary (Omega on one side of it), E is empty and Omega is a cap.
- Disconnected Omega: the inequality is always strict.

The smooth statement is what the notes prove or certify; the step to all open sets is section 6. Disconnected Omega is allowed. *Curvature k > 0.* If Ric >= (n-1)k, apply the theorem to the metric k g: Ric >= n-1 there, fractions do not change, and Lam is divided by k^2, for M and for the sphere of curvature k alike.
*Not covered:* n = 2, 3; k <= 0; M with boundary; non-smooth spaces; V = 1.

Real n occurs only in profiles I_n and in certificate boxes, never for M.

## 2. The map
The V-ranges are those of the certificate logs.

| n | V | Route | Text; code and commit |
| --- | --- | --- | --- |
| all n >= 4 | (0, 1/2] | convex function (R) | half-note.md; 126cbd0 |
| 4 | [1/2, 1) | two caps for all shares + H1 | n4-note 7; b-n4-cert.py, 467b615 |
| 5 | [.5, .8146] | T(R) + C1 + two caps | n5-note 7, 8; t-box, y-cstar, y-cap, 37baa73 |
| 5 | [.80595, 1-4.1e-9] (rounded; the boxes end at rho = .03, fraction 1 - 4.124e-9, and the end proof covers all rho <= .03, so there is no gap) | Q | n5-note 9; p-run, 78 boxes |
| 5 | rest to 1 | end | n5-note 10; p-end |
| 6 | [.5, .8837] | T(R) + C1 + two caps | roundAA; b29e9f5 |
| 6 | [.86899, 1-1.14e-10] | Q | roundW; w-run, 81 boxes, b402deb |
| 6 | rest to 1 | end | roundW 5; w-end |
| 7 to 12 | .5 to .8758, .8829, .8876, .8941, .9029, .9152 | T(R) + C1 + two caps | roundAG; 33964ea |
| >= 13 | [.5, .9177] | the same, n continuous | roundAR; 1c765cf (repair of 514c6fb) |
| >= 7 | [.86, .997] | optimal sets, two caps down to the share | optimal-note, roundAL, roundAN 1, roundAT, roundAS part 1 |
| >= 7 | [.997, 1-1e-6] | optimal sets, no two caps | the same, roundAS part 2 (9a416de) |
| >= 7 | [1-1e-6, 1) | optimal sets, corner | roundAN 4 ; corner-arb2.py |

**Where "every M" comes from.** roundAA, roundAG and roundW state their theorems for the round sphere S^n only. For them "every M" comes from this text: 4.3 for AA, AG (and AR, a certificate about caps), section 5 for W. Their certificates concern caps of S^n only and do not change. The other V > 1/2 texts treat every M themselves, except that (U) for M = S comes from Theorem I3 and for M != S from Theorem AL.

**What depends on what.** n >= 13 with V in (.5,.86) rests on AR. n = 7 to 12 closes with AG and AS.

**Joins.**
| Join | Overlap | Check |
|---|---|---|
| all n, V = 1/2 | the point 1/2 | half-note includes it; n = 4 starts at R = pi/2; n = 5 boxes start at R = 1.570 < pi/2; AA, AG, AR start at cos R = 0 exactly |
| n = 5, .80595 to .8146 | .0087 | - |
| n = 5, rho = pi-R = .03 | from the same decimal | p-end passes for rho <= .0301, so a rounding slip at .03 is harmless |
| n = 6, .86899 to .8837 | .0147 | - |
| n = 6, rho = .03 | exact: last box ends at a double with pi-R = .03 - 7.3e-17 | already inside; w-end also passes for rho <= .0301 (ratio 1.407) |
| n = 7 to 12, AG with AS (.86) | .0158 at n = 7, up to .0552 at n = 12 | - |
| n >= 13, AR with AS | .0577 | fraction at y = -1.39 is >= .917735 for every nu <= .077, and 1/13 < .077. This uses only volumes, not the wrong term |
| eps = 1-V = .003, AS part 1 with AT | exact: the double .003 is 6e-20 above 3/1000 | AT starts at 3/1000, so it covers all of part 1 |
| eps = 1e-6, AS with the corner | exact: the double 1e-6 is 4.5e-23 below 1/10^6 | AS starts inside the corner; the corner also passes at 1.1e-6 (corrected matrix: margins 354, 319, 157, 50, 8.0, 15.4) |
| nu = 1/7, .143 | AT nu <= 1/7, AS nu <= .143 | n = 7 is contained in both; between 1/7 and .143 AS part 1 lacks AT's input, but no integer n lies there |

## 3. Units and interfaces
### 3.1 Conversion table
A = area of the unit (n-1)-sphere, V_T = int_0^pi sin^(n-1). "n-1 = 1" means that Lap is divided by n-1.

| Quantity | True units, vol(M) = 1 (optimal-note, AL, I3) | n-1 = 1 (AF, AK, AN, AS, AT, AH from section 3) | Radial measure, vol(M) = V_T (half, n4, n5, W, AA, AH 1-2) |
|---|---|---|---|
| volume of the cap | fraction x | V = x | V(R) = int_0^R sin^(n-1) = x V_T |
| Ric | >= n-1 | >= 1 | >= n-1 |
| Lam, K = Lam^(1/2) | Lam, K | Lam/(n-1)^2, K/(n-1) | Lam, K |
| condition of Theorem D | K <= n-1 | K <= 1 | - |
| first eigenvalue of M | >= n | >= n/(n-1) | >= n |
| perimeter profile I | sin^(n-1)R / V_T | true I / (n-1)^(1/2) | sin^(n-1)R |
| equation of I | - | I I'' = -(1+mu I'^2), mu = 1/(n-1) | - |
| u with int u^2 = 1 | u | u | u / V_T^(1/2) |
| k = boundary value of -f | k | k/(n-1) | k / V_T^(1/2) |

Symbols that change meaning:
- **k.** Optimal sets: kappa^(1/2). n5, W and AH: k = Lam c, c = mean over Omega of z (n5, W: of z_+). half-note from section 7 on: k = n/K. AR: k = K/n.
- **delta.** f = Lam z - k + delta with that k. So optimal-note's delta = (n5's delta) + a constant, and only the first satisfies 0 <= delta <= 2k.
- **nu.** 1/n in AK, AN, AR, AS, AT; a bound of |{u<0}| in n5, W, AH.
- **N.** {z<0} in n5 9 and W; {u<0} in C1, AH, AN.
- **zR** = 1 - cos R (AA, AG); **y** = n^(1/2) cos R (AR); **rho** = pi - R (n5, W, AH); **eps** = 1 - V (AN, AS, AT).
- **a, b** of the two caps are exchanged between n5 1.5 and n5 8.

### 3.2 Each interface, checked
| From, to | Danger | Result |
|---|---|---|
| two caps (AT) to AS | relative or absolute share | relative on both sides: AT excludes shares a/V >= min(.003, eps/25); AS uses min(.003, e1/25)(1-e0), the largest absolute value on the box |
| two caps to C1 | p | relative, \|N\| = pV, in AA, AG, AR and n5 7.4. The smaller cap has at most V/2, by choice of the sign of u |
| two caps to Q (n5, W) | - | nu = share times V, absolute, as used in T(nu), g_nu |
| Theorem C to AN | r = 1 or r < 1; kappa or k | Lam = r Lam*, k^2 <= r k*^2; AN takes any r <= 1 |
| Theorem D to AN | K <= n-1 | AS checks Lam* <= 1 on every box; for eps <= 1e-6 Lam* <= .014. As Lam <= Lam*, it holds at every fraction that can occur |
| sign of u | Theorem D under u -> -u | delta -> 2k - delta, so items 1 to 3 stay true and the sign may be chosen |
| AL, I3 to Theorem C | which cap value | all three use the radial value lam*. By 6.4 it is Lam(B) anyway |
| AL, I3 | V or 1-V | (U) is about fractions x1 near 1, complement small. AL: n >= 4, M != S. I3: n >= 5, M = S. Together: every M once n >= 5 |
| I3 (smooth sets) to minimisers (not smooth) | regularity | optimal-note 8: cut-off from inside |
| AS, AT profiles | real n | I_n increases with nu = 1/n (AS Lemma 1, PROVED; R39 b) |
| scaling of vol(M) | quotients | Lam(Omega), all first eigenvalues and every inequality used are unchanged when the measure of M is multiplied by a constant; k and \|\|G 1\|\| are not, and are used only inside one note |
| curvature k != 1 | - | M is scaled to k = 1 first in half-note and n5-note |

## 4. Proof for V > 1/2
### 4.1 Common tools
Measure normalised so that vol(M) = vol(S), in radial units; I(V(r)) = sin^(n-1) r. u is a minimiser on Omega (it exists: H^2_0(Omega) embeds compactly in L^2), int u^2 = 1, Lam = Lam(Omega), f = -Lap u, F(v) = int_0^v f*. K = K(R) is the first radial clamped root of the cap of radius R, Lam* = K^2.

**CITED.**
- (LG) Levy-Gromov: Per(E) >= I(|E|) for E of finite perimeter in M, Ric >= n-1.
- (Rig) If equality holds for one E with 0 < |E| < |M|, then M = S and E is a cap up to a null set. Source: half-note 1.2 (Cavalletti-Maggi-Mondino, any dimension, with Cheng).
- Bochner, coarea, Kato, Sard, Rellich.

**T1 (Talenti).** n5-note 1.2. D open, |D| < |M|, v in H^1_0(D). No regularity of D.
**T2.** n5-note 1.3: (a) torsion, (b) Faber-Krahn, (c) Schur bound g_nu, (d) first eigenvalue of M >= n. In the text for n = 5 replace sin^4 by sin^(n-1), 4 by n-1, 5 by n; (d): (1-1/n) lam >= n-1.
**T3 (two caps).** n5-note 1.5. {u = 0} may have positive measure.
**T4 (Lemma H1).** n5-note 1.6: *if z = G_Omega u >= 0, then Lam >= K(R)^2; equality forces M = S and Omega = cap up to a null set.* With (Rig) in place of 1.1. The step "u > 0 a.e. in Omega, hence z > 0 a.e." needs no boundary.
**T5.** n5-note 2.6 and n4-note 7.0 (P): the radial mode is positive on every cap, R in (0,pi). By (2.1), f1(R)^2 < K(R) < mu(R), mu = first radial Neumann value; any n, any R.
*Conditions.* T1 to T4 use u only through int grad u.grad phi = int f phi for phi in H^1_0(Omega), int f = 0 and int z f = int u^2. All three hold for u in H^2_0(Omega), Omega any open set (approximate u by C_c^inf(Omega)). So **T1 to T4 hold for every open Omega.**

### 4.2 n = 4
For every share a > 0 the two-cap value exceeds K^2 (n4-note 7, steps 0 to end). So if Lam <= K^2, u has one sign, z >= 0, T4. Used: T1, T3, T4 only. Hence no connectedness and no boundary regularity.

### 4.3 The C1 range: n = 5 to .8146; n = 6 to .8837; n = 7 to 12 to AG's ends; n >= 13 to .9177
**Hypotheses, certified for each (n,R).** m = n-1, kap = 2|cot R|.
- T(R): on (0,R) the functions of half-note section 2 satisfy V, b, l, D, y' > 0, y > g^2 H, the two-point inequality (3.2), and its end behaviour.
- c* = inf over (0,R) of KK - (H+kap)^2.
- (J) or C1 for shares p <= p0; the two-cap condition for p0 <= p <= 1/2.

**Theorem C1 (PROVED, given T(R); n5-note 7.4, roundC, R5).** *Let a1 = (n-1)(1-cot^2 R) + c* > 0, |{u<0}| = pV. If a1 lam_1(cap of volume pV) > K^2, then Lam > K^2 or u >= 0.*
Proof for general n. For u in C_c^inf(Omega), P = |grad u|, e > 0 a regular value, take F = P f((u-e)/P) on {u>e}, F = P on {u<=e}. By half-note 3, step 3 (needs H >= 0, KK increasing, (LG); not R <= pi/2), int J(F, grad F) >= 0.
- On {u>e}, (3.4) holds and the field Z has flux +kap int_{u=e} P^2 through {u=e}.
- On {u<=e}, D^2u = (X, zeta; zeta, T) in a frame starting with grad u/P, T of size n-1. By (7.1), |D^2u|^2 + mP^2 - J >= |T|^2 + 2 kap P|X| + (m+c*)P^2.
- The flux is at most int_{u<=e}(2 kap P|X| + kap P|tr T|), and kap P|tr T| <= kap m^(1/2) P|T| <= |T|^2 + kap^2 m P^2/4 = |T|^2 + m cot^2 R P^2.

Add, use Bochner, let e -> 0: int (Lap u)^2 - K^2 int u^2 >= a1 int |grad u_-|^2 - K^2 int u_-^2. This passes to H^2_0(Omega). T2 (b) on {u<0} ends it. QED
**Two-cap step.** n5-note 8.1: for a > 0, if at K = K(R) either J(b) >= 0, or J(b) < 0 < J(a) and h(a)+h(b) < 0, then the two-cap value exceeds K^2. The case a = b needs J(a) > 0 at V(a) = V/2. Checked: n5-check.py cap (n = 5); AA and AG in their two-cap codes; **ar-cap.py** starts its cells at the half cap itself and demands J(a) > 0 on every cell (line `ok=((ja>0)&...)`), so AR contains the case. **Theorem W** (n = 6, used in 4.4) needs no code for it: K* < n on its whole range (4.939 at the first box, and K* falls with R), while a cap of volume V/2 lies inside a hemisphere, so its lam_1 > n > K*, that is J(a) > 0.
**End.** Choose the sign with p <= 1/2. Then u >= 0, so z >= 0, T4. QED for these (n,V), for every open Omega.

### 4.4 n = 5 above .80595 and n = 6 above .86899
n = 5: n5-note 9 and 10. n = 6: section 5. Both assume Lam <= Lam*, show z >= 0, and use T4. The boundary value Q = 0 is used, so this is written for smooth Omega; for others see 6.3.

### 4.5 n >= 7, V in [.86, 1)
Setting of optimal-note.md: A_x = {u in H^2(M): |{u != 0}| <= x}, lam(x) = inf over A_x, lam*(x) = K^2 for fraction x.
1. **Minimisers.** Theorem A, B (any closed connected M, no curvature): lam(x) has a minimiser, and every minimiser u is C^{1,1}, with an open connected set Omega_u of fraction x, multiplier kappa = k^2 > 0, and |Lap u| <= k + o(1) at M \ Omega_u.
2. **(U).** There is x1 < 1, as close to 1 as we like, with lam(x1) >= lam*(x1): Theorem AL if M != S; Theorem I3 and optimal-note 8 if M = S. x1 may depend on n and M; no uniformity is needed, since step 4 covers all of [.86,1).
3. **Theorem C.** If lam(V) < lam*(V) for some V in [.86,1), choose x1 > V in (U). Then there is y in [V,x1) with lam(y) = r lam*(y), r < 1, and k^2 <= r k*(y)^2 for every minimiser at y.
4. **Closing at y.** Theorem D applies, since K <= n-1 (3.2). AN section 1, with inputs from AT for eps >= .003 and AS for eps >= 1e-6, or AN section 4 for eps <= 1e-6, gives |{z<0}| = 0. z is continuous in Omega_u, so z >= 0.
5. T4 on the open set Omega_u: lam(y) >= lam*(y), against r < 1. **So lam >= lam* on [.86,1),** and Lam(Omega) >= lam(V) for every open Omega of fraction V. QED (inequality)
6. **Equality.** Let Lam(Omega) = lam*(V). Then u is a minimiser over A_V. For fractions just above V, lam >= lam*, so the proof of Theorem C gives k^2 <= k*^2 with r = 1. AN section 1 and section 4 assume only Lam <= Lam*, k <= k* (r <= 1). So z >= 0 on Omega_u and T4 gives M = S, Omega_u = cap up to a null set; |Omega_u| = V and Omega_u = {u != 0} = Omega up to null sets. QED

## 5. n = 6 on every M with Ric >= 5
**Claim (PROVED by hand here, R43 holds; same certificates as Theorem W).** Theorem W holds with S^6 replaced by M. Nothing is missing, and roundAL and optimal-note are **not** needed.
**The proof** is n5-note 9.1 to 9.5 with these constants (roundW section 1; I rederived them):

| n5-note (n = 5) | general n, used at n = 6 |
|---|---|
| \|D^2u\|^2 >= f^2/5; s^2 coefficient .4 | f^2/n; a = 2/n |
| .6 + .04/x | C_d = 1 - a + C^2/(4x), C = max(\|C0\|, t-C0, C0+r^), C0 = 1-2a |
| 8 (from 2 Ric) | 2(n-1) |
| G1 = 8 - tk(1-q0)/W | G = 2(n-1) - tk(1-q)/W |
| .1 Lam^2 z^2, 10 e0'^2 | sg Lam^2 z^2, Lam^2/(4 sg G^2) |
| p = .4 - x | p = 2/n - x |
| tau | tau_N = sup G*(1_ball(\|N\|)), roundW 2, item 3 |

**Each place where roundW, roundO or roundP uses the round sphere:**
| Place | Replaced by |
|---|---|
| Kristaly's two-cap theorem | T3 |
| Talenti on S (tau, U1, Z1, u_-) | T1 |
| Faber-Krahn (lam1, small sets) | T2 (b) |
| Schur bound of the Green operator | T2 (c): symmetric positive kernel, then T1 twice; no kernel of S |
| Poincare with 1/n and vol(S) in the bound of c | T2 (d), Lichnerowicz, with vol(M) scaled to vol(S) |
| Bochner in Lap Q | Ric >= 5: a larger Ric adds a term with the good sign |
| "Omega connected", enlargement argument | not needed, T3 and T4 do not use it |
| {u = 0} null by analyticity | not needed, T3 allows positive measure |
| Kristaly's equality argument | T4 with (Rig) |
| positivity of the cap's mode | T5 |
| kink of Q on {z = z1} | Kato's inequality, n5-note 9.3 |
| regularity of u, z, delta to the boundary | elliptic regularity, smooth metric and boundary |
| roundW 2, items 1 to 3 (\|N\| small, tau_N) | rearrangement of z_+ - c, a function on M, against a radial function on the cap: only T1 and measure |
| roundW 5 (end) | cap test functions, T1, T2 (d); no Green function of S |

So every number that the code uses is a quantity of the cap in S or a constant valid on M, and the 81 boxes and w-end.py apply unchanged. Below .8837 roundAA holds on M (R25). QED

## 6. All open sets (PROVED by hand here; R43 holds, 6.3 rewritten after it)
**6.1 Inequality.** Let the inequality hold for smooth sets of all fractions <= V. Let phi in C_c^inf(Omega). By Sard there is a smooth open Omega' with supp phi in Omega' in Omega. The quotient of phi is >= Lam(Omega') >= lam*(|Omega'|) >= lam*(V), since lam* decreases. (If Omega' may have fraction V, nothing changes.) QED

**6.2 Equality, ranges that need no boundary.** Let Lam(Omega) = lam*(V), u a minimiser.
- V <= 1/2: half-note 3, steps 3 to 6, use u in H^2_0(Omega), (LG), (Rig) and coarea. The smooth boundary is used only in the last line. Result: M = S, Omega = cap up to a null set.
- 4.2, 4.3 and 4.5 above: the same result.

**6.3 Equality, n = 5 above .8146 and n = 6 above .8837, up to 1.** The proofs meant are n5-note 9 with its end n5-note 10 (rho <= .03), and section 5 with its end roundW 5 (rho <= .03). The ends only supply constants, from T1, T2 and cap functions; both close by the same Q.
By 6.1, lam(V) = lam*(V): a minimiser over A_V is a limit of its cut-offs, which live in open sets of fraction <= V (optimal-note 8). So u is a minimiser over A_V, and |Omega_u| = |{u != 0}| = V by optimal-note (1.1) and 4 (ii). **Only Theorem A is used**, in the form "every minimiser" (optimal-note 1 to 5), not Theorem B. Work on Omega_u, which equals Omega up to a null set.
- *f and delta.* u is C^{1,1}, so f = -Lap u is bounded. u is bounded, so |z| <= C G1 and z is bounded. Hence delta = f - Lam z + k is bounded, with n5-note's constant k. Lap^2 u = Lam u in Omega_u, so delta is harmonic there.
- *Orthogonality.* C^{1,1} gives |u| <= C dist^2 and |grad u| <= C dist to M \ Omega_u, so u is an H^2 limit of functions in C_c^inf(Omega_u). Hence int f eta = 0 for every harmonic eta in L^2, in particular for delta and 1. So all bounds of 9.2 hold (the rest is T1 and T2).
- *Boundary.* u and grad u tend to 0 at M \ Omega_u and delta is bounded, so |grad u|^2 + u delta -> 0. h and j are Lipschitz on the range of z with h(0) = j(0) = 0, and J_(u) is bounded. So **|Q| <= C G1 + o(1)**.
- *Maximum principle.* Theta is bounded, as delta, e_+ and e_- are. (MP) of optimal-note 9, whose proof uses no Theorem B, gives Q <= G Theta, which is all that 9.5 uses.

So z >= 0, and T4 gives M = S, Omega = cap up to a null set. QED

**6.4 Lemma E. On every cap B, R in (0,pi), n >= 4, the first clamped eigenfunction is radial, simple and positive; Lam(B) = K(R)^2.**
Proof. Split H^2_0(B) into angular sectors l; L_l phi = phi'' + (n-1)cot phi' - l(l+n-2) phi/sin^2.
- *l = 0:* value K^2, simple (optimal-note 8), positive (T5).
- *l = 1:* put psi(r) = -int_r^R phi. Then psi is radial in H^2_0(B) and L_1 phi = (Lap psi)'. Lap psi has mean 0, so int (L_1 phi)^2 >= mu(R) int (Lap psi)^2. And int phi^2 = int psi'^2 <= |psi| |Lap psi| <= int (Lap psi)^2 / K. The quotient is >= mu(R) K > K^2 by T5.
- *l >= 2:* L_l = L_1 - a/sin^2 with a > 0. Then int (L_l phi)^2 >= int (L_1 phi)^2 - 2a int phi L_1 phi/sin^2, and with m = n-1
 -int phi L_1 phi / sin^2 = int phi'^2/sin^2 + int phi^2 sin^-4 [m + (m-3)cos^2 - sin^2] >= 0 for m >= 3.
 So the value is at least that of l = 1. (At the pole phi = O(r^2) for smooth functions; density.) QED

COMPUTED (au-check.py): n = 4, 5, 6, 7, 10, 13 and five radii from .3 to 2.5, no violation; K_1^2/(mu K) is between 1.44 and 6.13.

**6.5 The exceptional set.** Let M = S and Omega = B' up to a null set, Omega open. Then Omega lies in the interior of the closed cap, so Omega = B' \ E, E relatively closed and null.
- *Equality implies capacity 0.* The minimiser u of Omega lies in H^2_0(B') with quotient Lam(B'), so by 6.4 it is the cap's mode up to sign, smooth and positive in B'. Take phi_j in C_c^inf(Omega) -> u in H^2, E' in E compact, chi in C_c^inf(B'), chi = 1 near E'. Then chi(1 - phi_j/u) is 1 near E' and tends to 0 in H^2. So Cap(E') = 0.
- *Capacity 0 implies equality.* For phi in C_c^inf(B') take eta_j -> 0 in H^2, eta_j = 1 near E n supp phi. Then (1-eta_j)phi is in C_c^inf(Omega) and tends to phi. So H^2_0(Omega) = H^2_0(B').
- Capacity as defined in section 1 (author's wording after R45). A k-dimensional C^1 piece has capacity 0 iff k <= n-4 (standard). A smooth Omega has no such E except the empty set, since every boundary point then has a full piece of complement next to it. QED

## 7. Certificates used for V > 1/2
See ../PROOF-MAP.md for the commands.

| Statement | Code, log, commit |
|---|---|
| n = 4: K and the steps of n4-note 7 | b-n4-cert.py; 467b615; second code review-round3 |
| n = 5: T(R) for zR in [1,1.48]; c* >= -1; C1 and two caps, 48 boxes | t-box.py, y-cstar.py, y-cap.py; 37baa73 |
| n = 5: conditions (a) to (d), 78 boxes, least ratio 1.208; end | p-run.py, p-log-1 to 3; p-end.py |
| n = 6: T(R), c*, C1, two caps to .8837 | aa-*.py; b29e9f5 |
| n = 6: conditions of roundW 1, 81 boxes, least ratio 1.019; end, ratio 1.418 | w-run.py, w-end.py, w-log6-1, -2, -4, -5; b402deb |
| n = 7 to 12: the C1 hypotheses | ag-box.py with aa-*.py; 33964ea; second code review-round35 |
| n >= 13: the same, 66 boxes | ar-*.py, ar-log-1 to 3; 1c765cf; second code review-round44 (no two caps) |
| two caps above the share, nu <= 1/7, eps in [.003,.14], 1026 boxes | at-cap.py, at-log.txt; 1aa3845 |
| tests (E), (C) with margin 1.5, nu <= .143, eps in [1e-6,.14], 969 leaves | as-lib.py, as-run.py, as-leaves-1, -2; 8dd953a, 9a416de |
| corner, eps <= 1e-6 | corner-arb2.py |
