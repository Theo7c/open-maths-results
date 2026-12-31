# Total queue size in an input-queued switch under general Bernoulli traffic: exponent one up to log^3 n

*31 December 2026. AI-written and AI-reviewed. The theorem, the uniform-traffic lower bound and the three exponents are proved in Lean ([statements](lean/SwitchQ/Main.lean), [report](lean/REPORT.md), [replay log](lean/replay-log.txt)). No human has checked the proof or the Lean statements. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The question, in our words
Shah, Tsitsiklis and Zhong (Queueing Systems, 2011, DOI 10.1007/s11134-011-9234-1; author copy https://www.mit.edu/~jnt/Papers/J132-11-switch-open.pdf), called "the source" or "the 2011 source" below, consider an n by n switch in discrete time. Each input-output pair receives its own independent Bernoulli stream of unit packets. In each slot the queues are observed, a matching between inputs and outputs is served, and new packets arrive at the end. The load rho is the largest row or column sum of the rate matrix lambda, assumed below 1.

Q*(n,lambda) is the smallest steady-state mean of the total number of queued packets over all stationary Markov policies for the given n and lambda (by convention infinite if the chain is not positive recurrent); Q* is an infimum. The policy may therefore depend on the rates.

Their Section 3 asks for beta*_0, the infimum of exponents beta for which one constant c gives Q*(n,lambda) <= c n^beta / (1 - rho) for all n and all lambda with rho in (0,1); this is inequality (2) of the source. beta*_1 and beta*_2 are the versions for rho -> 1 (inequality (3), read with n fixed: a limsup over rate matrices whose load tends to 1) and for n -> infinity (inequality (4), read with the load rho fixed and any sequence of n by n rate matrices of that load). They conjecture beta*_0 = 1, and separately the stronger statement for the MaxWeight policy.

## Credit and method
- The nested batches, held-back "fresh" packets, deficit/cut formula, miss accounting and vanishing-discount step are adapted from two works on uniform and related traffic: the anonymous, AI-assisted, unrefereed preprint "Optimal queue-size scaling for input-queued switches under uniform traffic" (Zenodo, 14 December 2026, version 0.1.0-candidate, DOI 10.5281/zenodo.25212400, which itself credits Ameen and Wang), and T. Ameen and W. Wang, "Approaching Optimal Scaling of Queue Size for an Input-Queued Switch", arXiv:2610.37521v1. Everything used from them is proved again here.
- Edge strengths and the layered cut bound follow A. A. Benczur and D. R. Karger, "Approximating s-t minimum cuts in O~(n^2) time", STOC 1996, DOI 10.1145/237814.237827; the cut-counting step is Karger's random-contraction argument. Both are proved again here.
- Added here: (i) margins and held-back amounts proportional to P_e/sqrt(k_e), with k_e the edge strength; (ii) each port stops at its own time scale; (iii) finished packets move to a clean-up queue while a ghost copy stays in the hierarchy; (iv) integer targets chosen by randomised rounding.

Labels: PROVED = proof given here; CITED = textbook fact or the source. References below to "Zenodo" and "2610.37521" are the two works above.

## Theorem (PROVED below)
There is an absolute constant C such that for every n >= 1 and every rate matrix lambda with rho = rho(lambda) in (0,1), independent Bernoulli arrivals as in the 2011 source,

    Q*(n,lambda) <= C n (1 + ln n)^3 / (1 - rho).

No other restriction on n, rho or lambda. The policy may depend on lambda (as in the source's definition of Q*). The bound is first proved for a causal policy with memory, then moved to a stationary Markov policy (section 8; existence only).

Consequence: for each beta > 1, (1+ln n)^3 <= c_beta n^(beta-1), so (2) of the source holds. With the lower bound below, beta*_0 = beta*_1 = beta*_2 = 1, which is the source's main conjecture **for optimal policies**. NOT shown: the MaxWeight version, the sharp n/(1-rho) without logs, any explicit stationary policy, or a usable constant (the written estimate is about 2^45; the Lean proof uses 2^55 and does not certify 2^45).

**Lower bound used (PROVED, n >= 2, rho >= 1/2).** Take uniform traffic lambda_ij = rho/n. Under any policy with a stationary queue law (a stationary Markov policy that is not positive recurrent has cost infinity by convention) each input's total queue is at least that of a single-server queue fed by A ~ Bin(n, rho/n) per slot, W' = (W-1)^+ + A, since at most one packet leaves an input per slot. *Stationarity:* A is bounded and E(A-1) = rho-1 < 0, so some theta > 0 has E e^(theta(A-1)) < 1; hence E e^(theta W') is at most a fixed fraction of e^(theta W) when W >= 1 and is bounded at W = 0. So W has a stationary law with finite second moment and converges to it (in law and in moments) from empty. Start this queue empty and the policy in its steady state, with the same arrivals: the queue never exceeds the input's backlog, so the bound on E W carries over (an infinite stationary mean satisfies it trivially). In steady state P(W>0) = rho, and equating E W'^2 = E W^2 gives E W = rho + rho^2 (1-1/n) / (2(1-rho)). Summing over the n inputs, Q* >= n/(16(1-rho)), so no beta < 1 works. (The source states its order n/(1-rho) lower bound for all n; at n = 1 it is false, since serving every slot gives mean rho. Only large n matters for the exponents.)

## 0. Reductions and notation
Put rho' = max(rho,1/2). lambda/rho' has row and column sums <= 1, so some doubly stochastic P has lambda <= rho' P entrywise: if the row deficits r_i and column deficits c_j of lambda/rho' have common total D > 0, add r_i c_j / D (if D = 0 there is nothing to do). Add dummy packets by independent coins so that pair e gets a Bernoulli(rho' P_e) "virtual" packet each slot. We schedule the virtual packets; when a dummy is scheduled the pair is left out of the matching. Real backlog <= virtual backlog. As 1/(1-rho') <= 2/(1-rho), it is enough to treat rates rho P with 1/2 <= rho < 1. Write eps = 1-rho, N = 2n, L = 2 + ln N, K = ceil(log2(4N)), Hbar = L+K. P is a weighted bipartite graph on the N ports; every port has weighted degree 1. For a shore S = X u W (X inputs, W outputs), its cut C has edge parts C+ = (X, W^c) and C- = (X^c, W).

## 1. Edge strengths
For P_e > 0 let k_e be the maximum, over port sets U containing both ends of e, of the minimum cut of the induced graph P[U].

(S1) P_e <= k_e <= 1. (Take U = the two ends; a cut of P[U] isolating one port weighs at most 1.)

(S2) sum_e P_e/k_e <= N-1. *Proof.* Claim for any weighted graph G with c components: sum w_e/k_e <= |V|-c. Take a component with >= 2 vertices and a minimum cut C of it, weight c0. Its edges have strength >= c0, so they contribute <= 1. Removing C raises the number of components by at least 1 and does not increase any strength, so induction applies.

(S3) Let kappa > 0, E_kappa = {e : k_e >= kappa}, K0 a component of (ports, E_kappa) with >= 2 ports, S a nontrivial shore of K0. Then the sum of P_e/k_e over e in E_kappa inside K0 crossing S is >= 1. *Proof.* Some edge crosses. Let e* be a crossing edge of largest strength k*, and U* a set containing it with min cut of P[U*] equal to k*. P[U*] is connected and all its edges have strength >= k* >= kappa, so U* lies in K0. S cuts U* nontrivially, so edges of P[U*] of total weight >= k* cross S; each has strength >= k*, hence = k* by maximality. They contribute >= 1.

Define s_v = sum_{e at v} P_e/sqrt(k_e). Then s_v >= 1 by (S1). By Cauchy-Schwarz s_v^2 <= sum_{e at v} P_e/k_e, so
**(S4)** s_v^2 <= N and sum_v s_v^2 <= 2(N-1) < 4n. Also sum_e P_e/sqrt(k_e) = (1/2) sum_v s_v <= N.

(S5) Cut counting (Karger). In a connected weighted graph on r >= 2 vertices with minimum cut >= 1, at most r^(2a+1) cuts have weight <= a, for a >= 1. *Proof.* q = ceil(2a). If r <= q there are <= 2^(r-1) <= r^q cuts. Otherwise contract random edges (probability proportional to weight) until q vertices remain. With i > q vertices left total weight is >= i/2, so a given such cut is hit with probability <= 2a/i <= q/i, and survives overall with probability >= prod_{i=q+1..r}(1-q/i) = 1/binom(r,q). At most 2^(q-1) cuts survive, so there are <= 2^(q-1) binom(r,q) <= r^q of them.

## 2. Scales
b_0 = ceil(2K/eps), b_j = 2^j b_0. m = least integer with eps^2 b_m >= 2^40 K^2 L N. H_j = L+m-j for 0 <= j <= m. So H_(j-1) = H_j + 1 <= 2H_j; b_j H_j is nondecreasing and H_j/b_j decreasing in j.

*Finishing level* j_v = least j with
(1)  2^20 K sqrt(H_j) s_v <= eps sqrt(b_j).
It exists and is <= m by s_v^2 <= N; (1) then holds for all j >= j_v. Since s_v >= 1 and H_j >= L, eps^2 b_(j_v) >= 2^40 K^2 L, and eps^2 b_m < 2^41 K^2 L N, so 2^(m-j_v) < 2N and m-j_v <= K-1. Hence at most K levels lie in [min_v j_v, m], and H_j <= Hbar for j >= j_v - 1. Also j_v >= 1, as eps^2 b_0 < 2^40 K^2 L. For e = (u,v) let j_e = max(j_u, j_v).

*Eligibility.* e is eligible at level j if k_e >= 2^24 H_j/b_j. The set E_j of eligible edges grows with j. Let i_e be the first such level (infinity if none). For eligible e put
 Lam_j(e) = 128 sqrt(b_j H_j) P_e/sqrt(k_e)  ( <= b_j P_e/32 ),
0 otherwise; D_j(v) = sum_{e at v} Lam_j(e) <= 128 sqrt(b_j H_j) s_v; Lam_j(C) sums over a cut; Lam_j^tot over all edges, <= 128 N sqrt(b_j H_j). Lam_j(e), D_j(v), Lam_j^tot are nondecreasing in j.

*Marks.* Each packet of e gets an independent mark: i > i_e (i <= m) with probability q_i(e) = Lam_i(e)/(rho b_i P_e), otherwise i_e. As q_i(e) <= 256 sqrt(H_i/(b_i k_e)) <= (1/16) 2^(-(i-i_e)/2), the total for i > i_e is < 0.16. Packets of never-eligible edges have mark infinity. Let A_j(e) be the mean number of packets of e with mark <= j in a j-block, u_j(e) = A_j(e) - 2A_(j-1)(e) the mean number with mark exactly j. For j > i_e, u_j(e) = Lam_j(e); for j = i_e, u_j(e) >= 0.42 b_j P_e >= Lam_j(e). So
(2)  u_j(e) >= Lam_j(e) for every eligible e.
Write a_j(v), u_j(v) for port sums.

## 3. Uniform deviation lemma
**Lemma D.** Fix j; b = b_j, H = H_j. For e in E_j let x_e and x'_e be centred, each a sum of independent centred variables bounded by 1 with total variance <= b P_e, the pairs (x_e,x'_e) being independent over e. For x >= 1, with probability >= 1 - 2 exp(-14xH), simultaneously for all cuts C:
 | sum_{C+} x_e - sum_{C-} x'_e | <= (x/8) Lam_j(C).

*Proof.* Let kappa_1 < kappa_2 < ... be the distinct strengths in E_j, kappa_0 = 0. Then kappa_i >= 2^24 H/b and {k_e >= kappa_i} is contained in E_j. For i, a component K0 of {k_e >= kappa_i}, and an (ordered) shore S of K0 with at least one crossing edge, let Y be the signed sum of x_e/k_e (or x'_e/k_e) over edges of {k_e >= kappa_i} inside K0 crossing S, and al the sum of P_e/k_e over them; al >= 1 by (S3). Terms are bounded by 1/kappa_i, the variance is <= b al/kappa_i. With t = 8x sqrt(bH/kappa_i) al, Bernstein gives
 P(|Y| > t) <= 2 exp( - 32 x^2 H al / (1 + (8x/3) sqrt(H/(b kappa_i))) ) <= 2 exp(-24 x H al),
because sqrt(H/(b kappa_i)) <= 2^-12.
Number of (i, K0, S) with al in [k,k+1): at most (N^2/4) * N * 2 N^(2k+3) by (S5). With the factor 2, the failure probability is at most sum_{k>=1} N^(2k+6) e^(-24xHk) <= sum_k e^((8-24x)Hk) <= 2e^(-14xH), using ln N <= H.
If no failure occurs, write k_e = sum_{i: kappa_i <= k_e} (kappa_i - kappa_(i-1)). For any cut C the signed sum equals sum_i (kappa_i-kappa_(i-1)) sum_{K0} Y, in absolute value at most
 8x sqrt(bH) sum_{e in C} (P_e/k_e) sum_{kappa_i<=k_e} (kappa_i-kappa_(i-1))/sqrt(kappa_i) <= 16x sqrt(bH) sum_{e in C} P_e/sqrt(k_e) = (x/8) Lam_j(C),
since the inner sum is <= int_0^{k_e} dy/sqrt(y) = 2 sqrt(k_e). QED

## 4. Integer targets and the virtual hierarchy
M_j(e) = A_j(e) - Lam_j(e)/2 lies in [0, b_j P_e]. Round it independently to floor(M)+Bernoulli(frac(M)): variance <= M_j(e) <= b_j P_e, one centred term bounded by 1. Lemma D with x = 1 has positive success probability, so there is a *fixed* integer matrix Mhat_j, supported on E_j, with
(3)  | (Mhat_j-M_j)(C+) - (Mhat_j-M_j)(C-) | <= Lam_j(C)/8 for all cuts.
Let F_j(v) be its port sums; F_(-1) = 0; f_j = F_j - 2F_(j-1). Input and output totals of F_j, hence of f_j, agree. The cut around v gives |F_j(v) - a_j(v) + D_j(v)/2| <= D_j(v)/8. Hence f_j(v) >= u_j(v) - (5/8)D_j(v) + (3/4)D_(j-1)(v) >= 0, and f_j(v) <= u_j(v) + D_j(v). Also F_j(v) <= a_j(v) <= rho b_j.

*Selection.* At the end of each j-block, in increasing order of j = 0..m, let G be the multigraph of the block's virtual packets with mark <= j not selected before. By a fixed rule select a maximum-size subgraph with degree <= f_j(v) at each v. g_j(v) >= 0 is the shortage at v, J_j its one-side total (same on both sides). B_j(v), B_j are the shortages summed over the j-block and all its sub-blocks, B^- the same over the two child blocks only, so B_j = B^- + J_j.

**Lemma M.** ||B_j||_2 <= (1/4) Lam_j^tot e^(-21 H_j) <= 10^-6 sqrt(b_j).

*Proof.* Max-flow min-cut gives J_j = max over X,W of f_j(X) - f_j(W) - e_G(X,W^c). Let E = packets of the block with mark <= j, U those with mark < j, T (subset of U) those already selected, G = E - T. T has degree 2F_(j-1)(v) - B^-(v) at v, so
 e_T(X,W^c) = deg_T(X) - deg_T(W) + e_T(X^c,W) <= 2F_(j-1)(X) - 2F_(j-1)(W) + B^- + e_U(X^c,W).
Therefore J_j <= B^- + max_C (F_j(X) - F_j(W) - Z_C)^+ with Z_C = e_E(C+) - e_U(C-), which involves no selection. Now E Z_C = A_j(C+) - 2A_(j-1)(C-) = A_j(C+) - A_j(C-) + u_j(C-), and by (3)
 F_j(X)-F_j(W) = Mhat_j(C+) - Mhat_j(C-) <= A_j(C+) - A_j(C-) - Lam_j(C+)/2 + Lam_j(C-)/2 + Lam_j(C)/8.
With (2), E Z_C - (F_j(X)-F_j(W)) >= Lam_j(C+)/2 + Lam_j(C-)/2 - Lam_j(C)/8 = (3/8) Lam_j(C).
Lemma D applies to the centred counts of E and U (a packet count of e over b_j slots has variance <= b_j P_e). If Xi is the least x >= 1 for which its conclusion holds, J_j <= B^- + xi_j, xi_j <= (1/8)(Xi-3)^+ Lam_j^tot, and E((Xi-3)^+)^2 = int 2y P(Xi>3+y)dy <= e^(-42H_j). So B_j <= 2B^- + xi_j. The two child blocks have the law of a (j-1)-block, so by the triangle inequality ||B_j|| <= 4||B_(j-1)|| + (1/8)Lam_j^tot e^(-21H_j). Unroll, using H_(j-r) = H_j + r and monotonicity of Lam^tot. For the last bound: (1/4)*128 N sqrt(H_j) e^(-21H_j) <= 10^-6 as H_j >= 2 + ln N. QED

**Lemma R (unselected packets).** Let R'_j(v) be the number of virtual packets at v in a j-block not selected at levels <= j (any mark). Then ||R'_j(v)||_2 <= 4502 sqrt(b_j H_j) s_v.
*Proof.* R'_j(v) = (arrivals at v) - F_j(v) + B_j(v). Arrivals have mean rho b_j and variance <= b_j. Next rho b_j - a_j(v) has two parts. Eligible edges with marks > j: sum_{i>j} (b_j/b_i) Lam_i(e) <= Lam_j(e) sum_{r>=1} 2^(-r/2) <= 2.42 Lam_j(e). Ineligible edges: b_j P_e <= 2^12 sqrt(b_j H_j) P_e/sqrt(k_e). And a_j(v) - F_j(v) <= (5/8)D_j(v). In total rho b_j - F_j(v) <= (128*3.05 + 4096) sqrt(b_j H_j) s_v <= 4500 sqrt(b_j H_j)s_v. The other two terms are <= 1.1 sqrt(b_j). QED

## 5. The physical schedule
*Transmission.* Packets selected at the end of a j-block are transmitted during the next j-block. A bipartite multigraph splits into two halves with every degree halved up to rounding (Euler splitting, CITED; add one extra vertex per side to fix parity). At the start of a j-block set U_j = (the current half of U_(j+1)) union (the newly selected level-j graph), and split U_j into two halves for its two (j-1)-blocks. Then deg U_0(v) <= sum_j f_j(v)/2^j + 1/2 + 1/4 + ... <= F_m(v)/2^m + 1 <= rho b_0 + 1 (telescoping). By Konig's edge-colouring theorem for bipartite multigraphs (CITED) U_0 is sent within its base block using at most rho b_0 + 1 slots. At least eps b_0 - 1 >= eps b_0/2 slots remain (eps b_0 >= 2).

*Clean-up queues.* For each level j in [min j_v, m] (at most K levels) reserve S_0 = floor(eps b_0/(2K)) >= eps b_0/(4K) of these remaining slots in every base block. Put S_j = 2^j S_0 >= eps b_j/(4K).

*Dumping.* At the end of each j-block, all packets of that block on edges with j_e = j not selected at levels <= j (including marks > j) join clean-up queue j. **Ghosts stay in the virtual hierarchy**: if a ghost is later selected its transmission position is simply wasted. So the hierarchy of section 4 is unchanged. Clean-up queue j is served by a maximal matching of its own packets in each of its slots. Tie-breaks are local: the selection rule of section 4 uses only the current block's packets, and the matching rule only queue j's own contents, so a block's new batch is independent of the queue before it is added. Every packet is either selected at a level <= j_e or dumped at level j_e. All decisions use past observations and independent coins only.

## 6. Clean-up queues
Fix j. Let R_v be the number of packets at v joining queue j at the end of a j-block. If R_v is not identically 0 then j_v <= j, and by Lemma R and (1)
 ||R_v||_2 <= 4502 sqrt(b_j H_j) s_v <= 4502 eps b_j/(2^20 K) <= S_j/50.
Batches of different j-blocks are i.i.d. and independent of the queue's past. Let z_v be port degrees in the queue, V = sum z_v^2, and q_1,...,q_(S_j) the queue sizes before the S_j service steps of a j-block, q_end the size after them. In a maximal matching each packet touches a matched port, so a step serving M_i packets changes V by sum_{matched}(1-2z_v) <= 2M_i - 2q_i. The batch adds on average at most 2 (S_j/50)(2 q_end) + sum_v E R_v^2 <= 0.08 sum_i q_i + sum_v E R_v^2. Start empty, telescope over blocks, and use that the total served is at most the total that joined, (1/2) sum_v E R_v per block, and R_v <= R_v^2 for integers:
 (long-run mean of E sum_i q_i per j-block) <= 2 sum_v E R_v^2 <= 2*4502^2 b_j H_j * 4n   (by S4).
Service slots are spread evenly over base blocks. The queue during a base block is at most its size at the start. That is at most the average of q_i over the previous base block's service steps, plus the batch if a j-block has just ended. So the time-average size of queue j is at most
 (1/S_j) * 2*4502^2*4n b_j H_j + 2^(-j) E|batch| <= 2^30 n K Hbar/eps + n S_0,
using E|batch| <= (1/2)*2n*S_j/50. Over at most K levels: **<= 2^30 n K^2 Hbar/eps + n eps b_0**.

## 7. Packets still in the hierarchy (not ghosts)
*Geometric sum.* For i <= j_v - 1 condition (1) fails at i. With i* = j_v - 1, sum_{i<=i*} sqrt(b_i H_i) <= sqrt(b_i* H_i*) sum_{r>=0} 2^(-r/2) sqrt(1+r) <= 6 sqrt(b_i* H_i*), and sqrt(b_i* H_i*) s_v <= 2^20 K H_i* s_v^2/eps <= 2^20 K Hbar s_v^2/eps. Summing over v with (S4):
(4)  sum_v sum_{i<j_v} sqrt(b_i H_i) s_v <= 6*2^22 n K Hbar/eps; including i = j_v changes 6 to at most 8.

*(a) Selected, not yet sent.* At any time only one selection per level j is pending, and a non-ghost in it has j_e >= j, so one end v has j_v >= j. Their number is at most sum_j sum_{v: j_v>=j} f_j(v), with f_j(v) <= u_j(v) + D_j(v). For j >= 1, edges with i_e < j give u_j(e) = Lam_j(e); edges with i_e = j satisfy k_e < 2^24 H_(j-1)/b_(j-1) <= 2^26 H_j/b_j, so u_j(e) <= b_j P_e <= 2^13 sqrt(b_j H_j) P_e/sqrt(k_e). So f_j(v) <= 8448 sqrt(b_j H_j) s_v, and (4) gives <= 2^39 n K Hbar/eps. Level 0 adds at most 2n*2b_0.

*(b) Not selected, not dumped.* For edge e these lie in the current j_e-block. Its elapsed part splits into completed aligned i-blocks, i < j_e, at most one per level, and a partial base block. In the i-block count unselected packets at an end v with j_v > i: by Lemma R the expected total is <= sum_v sum_{i<j_v} 4502 sqrt(b_i H_i) s_v <= 2^37 n K Hbar/eps by (4). The partial base block has at most n b_0 expected packets.

Since b_0 <= 3K/eps, the long-run expected time-average backlog of the causal policy is at most C0 n K^2 Hbar/eps <= C1 n (1+ln n)^3/(1-rho). (An incomplete last m-block is handled by rounding the horizon up; the backlog is nonnegative.)

## 8. From the causal policy to a stationary Markov policy
Let Bbar be the bound just proved. Take the Markov decision process with state Q, matchings as actions, cost |Q|, true arrivals lambda. A causal policy is a randomised history-dependent policy (arrivals are visible in the history; marks and dummies are extra coins).
1. *Discounted problem.* For al in (0,1) let v_0 = 0, v_(k+1)(x) = |x| + al min_M E v_k((x-M)^+ + A). v_k increases to some V, at most the discounted cost of any policy, which is finite because E|Q(t)| <= |x| + n^2 t. The minimum is over finitely many M, so V satisfies the Bellman equation. A minimising selector pi_al gives V >= its k-step cost for every k, so it is optimal. By induction v_k, hence V, is nondecreasing in each coordinate. So at a nonempty x a minimiser serving nothing can be replaced by one serving a packet; choose pi_al so.
2. *Comparison.* nu_al = (1-al) sum_t al^t Law_0(Q(t)) under pi_al. (1-al) sum al^t c_t is an average of Cesaro means of c with weights (1-al)^2 (T+1) al^T that leave every finite set as al -> 1. So limsup nu_al(|Q|) <= Bbar.
3. *Limit.* {|Q| <= c} is finite, so nu_al is tight. Along a subsequence pi_al(x) is eventually constant = pi(x) for each x and nu_al -> nu in total variation. From nu_al = (1-al) delta_0 + al nu_al P_(pi_al), restricting to finite sets of states up to uniformly small mass, nu = nu P_pi. By Fatou nu(|Q|) <= Bbar.
4. *Recurrence.* pi serves a packet at each nonempty state, and all lambda_e < 1, so "no arrivals" has positive probability in each slot and the empty state is reachable from everywhere. Hence nu lives on the single closed class containing 0. It is positive recurrent, and aperiodic by the self-loop at 0. The source starts from Q(0) = 0, so nu is the steady state and Q* <= nu(|Q|) <= Bbar. The source assigns an infinite value to a chain that is not positive recurrent, so make this part of pi: outside that class pi uses MaxWeight (here "positive recurrent" means one positive recurrent class reached from every state; full irreducibility is impossible). Its quadratic drift brings the chain to a finite set or the class in finite mean time, and from the finite set a run without arrivals reaches 0 with probability bounded below.) QED

## 9. Consistency checks
- Lower bound: uniform traffic needs order n/(1-rho) for n >= 2; the upper bound is larger by log^3 n.
- P a permutation matrix: all strengths are 1, s_v = 1, and the trivial O(n/(1-rho)) is recovered up to logs.
- Many weak cuts (ports attached by edges of weight 1/n): a single s_v^2 may be of order n, but (S4) caps the sum of s_v^2 at 4n.
- log(1/(1-rho)) does not appear: base-level counts H_0 contain it, but only H_j with j >= j_v - 1 enters (4) and section 6.

## Limits
- Says nothing about the MaxWeight policy.
- Does not remove the logarithms.
- The final policy depends on the rates and is shown to exist, not constructed. The constant (about 2^45 by the written estimate; 2^55 in the Lean proof) is far too large for any practical use. No implementation is offered.

## Earlier work and searches
Bounds for general traffic known to us do not give an exponent below 2 uniformly in the load: the source records n^2/(1-rho) (MaxWeight) and order n log n/(1-rho)^2 (batching); arXiv:1110.4697 has a bound of order n/(1-rho) plus about n^3. Results with the better scaling concern uniform or restricted traffic, including arXiv:1405.4764 (Shah, Tsitsiklis, Zhong), arXiv:1903.00398, Weng and Srikant (DOI 10.1007/s11134-021-09726-7; abstract only read), arXiv:2610.37521 and the Zenodo preprint above.
Two searches on 29 December 2026 (arXiv, Zenodo, OpenAlex and Semantic Scholar citation lists, GitHub, web) found no claim for general traffic. Not searched: Google Scholar, conference programmes one by one, thesis repositories, lefttosolve.com. This does not establish that the result is new.
