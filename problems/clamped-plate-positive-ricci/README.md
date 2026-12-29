# Clamped plates on manifolds with positive Ricci curvature: a computer-assisted candidate proof

**Status: candidate theorem.** Written by AI (Claude models). No human mathematician has read it, and there is no formal (Lean) proof. No claim of novelty or priority is made.

## Theorem

**Candidate Theorem.** Let n >= 4 be an integer, M a compact connected smooth Riemannian n-manifold without boundary, Ric >= n-1, S the unit round n-sphere. Let Omega in M be open, V = vol(Omega)/vol(M) in (0,1), and B the cap of S with fraction V. Put Lam(Omega) = inf { int (Lap u)^2 / int u^2 : 0 != u in H^2_0(Omega) }, H^2_0 = closure of C_c^inf(Omega) in H^2(M). Then
 **Lam(Omega) >= Lam(B).**
*Equality.*
Equality holds iff M is isometric to S and, under the isometry, Omega = B' \ E, where B' is an open cap of fraction V and E is relatively closed in B' with **zero H^2-capacity**: for every compact F in E there are eta_j in C^inf(S), eta_j = 1 near F, eta_j -> 0 in H^2(S).
- Such an E is null, so removing it does not change the fraction. A k-dimensional C^1 piece qualifies iff k <= n-4: points for n >= 4, curves for n >= 5. So "Omega is a cap" would be **false** as the equality case for all open sets.
- If Omega has smooth boundary (Omega on one side of it), E is empty and Omega is a cap.
- Disconnected Omega: the inequality is always strict.

The smooth statement is what the notes prove or certify; the step to all open sets is section 6. Disconnected Omega is allowed. *Curvature k > 0.* If Ric >= (n-1)k, apply the theorem to the metric k g: Ric >= n-1 there, fractions do not change, and Lam is divided by k^2, for M and for the sphere of curvature k alike.
*Not covered:* n = 2, 3; k <= 0; M with boundary; non-smooth spaces; V = 1.

## The question

The question comes from A. Kristaly, arXiv 2204.11455 (accepted by GAFA, 2022). He proved the inequality and its equality case for n = 2 and 3, and for n >= 4 only for volume fractions above some v_n. The statement here removes that restriction for n >= 4. Only arXiv version 1 was read; the journal text was not, and its hypotheses may differ.

As the volume tends to 0 the statement contains the flat clamped-plate inequality in the same dimension. It must not be presented as a first proof of the flat case.

## Credit

- **The method of the pointwise part** is not ours. It is adapted from Dai, Sun and Zhang, arXiv 2612.19965 (flat space, n >= 6; version 1 is the one used; a version 2 dated 26 Dec 2026 exists and was not compared).
- Related computer-assisted work: Zenodo 25223605 (SRestia).
- Flat space, n >= 4, is claimed in preprints (Suragan, arXiv 2611.11250; Dai, Sun, Zhang, arXiv 2611.29957); n = 2, 3 are classical (Nadirashvili; Ashbaugh and Benguria).
- The two-cap comparison is Kristaly's. Talenti symmetrisation, the Levy-Gromov inequality and its rigidity (Cavalletti, Mondino, arXiv 1610.05044; Cavalletti, Maggi, Mondino, arXiv 1707.04326), Cheng, Berard-Besson-Gallot and Myers are cited.
- Optimal sets: the C^{1,1} idea is from De Philippis, Hirsch and Nahon (arXiv 2609.12180); the regularity input is Caffarelli, Karp and Shahgholian (Ann. of Math. 151, 2000; arXiv math/0010016); the computation used goes back to Alt, Caffarelli and Friedman (1984); the monotonicity formula for n = 2 is in Dipierro, Karakhanyan and Valdinoci (arXiv 1808.07696).

Details and the exact places of use: [proof/all-note.md](proof/all-note.md), [proof/sources-note.md](proof/sources-note.md), [proof/optimal-note.md](proof/optimal-note.md).

## What "computer-assisted" means here

Large parts of the inequality are checked by programs over boxes of parameters, with outward or directed rounding (mpmath intervals, python-flint Arb, hand-written interval code in numpy and Rust). The proof is the written text **and** these computations together. See [PROOF-MAP.md](PROOF-MAP.md) for which program supports which step, and [CHECKS.md](CHECKS.md) for what was run on this copy.

## Review history

All reviews were done by AI. **None of this is human peer review.**

**Same-family reviews.** Many reviews during the work were done by Claude models, the same family as the authors. They are not independent checks. References such as "R14" or "review-round39" in the notes point to these; their reports are not included.

**Outside reads** by a different model family (OpenAI GPT Sol). Several failed:

| Read | Version read (commit) | Reasoning effort | Result |
|---|---|---|---|
| 1 | f1c3b67 | medium | **Failed** (computer checks) |
| 2 | 763434e | medium | **Failed** (computer checks) |
| 3 | d46086f | medium | **Failed**: a false torsion bound in the near-full-volume corner |
| 4 | corner only | low | Holds with a fix |
| 5 | dd03358 | low | **Failed**: three rounding or allowance faults in the checks |
| 6 | f6d584a | low | **Failed**: five rounding or hand-over faults |
| 7 | a7658b73 | low | Holds with fixes (two) |

No read reported a counterexample. After read 6, the places where rounding or a hand-argued allowance matters were listed and replaced by directed arithmetic or given a written argument; a same-family check said "holds with fix"; those fixes and two further review fixes were then made and the affected certificates rerun.

**Last outside read (7, GPT 6.2 Sol, low effort): holds with fixes**, on commit a7658b73 (records/outside-read-7.md). It was a certificate audit with two findings, in the two-cap starting bound and in the first-cell join of a second-code sweep. Both fixes were then made at commit c248076, which this folder's mathematics and programs come from. **The reviewer did not see c248076**: that the change is only those two fixes, one inventory paragraph and new logs, with matching reruns, was checked by comparing the two commits within the folder of this problem (the full repository difference also contains unrelated work), not by a further outside read. Read 7 replayed the six corner groups, several end ranges and tight boxes, the n = 5, 6 first-root checks, the stored coverage checks and four AS leaves. It did **not** rerun the full R44, AS, AQ, AG, AR, P or W sweeps, the lower-volume charts or n = 4, and did not check the cited theorems.

**Review of the edited texts (GPT 6.2 Sol, low effort): holds with fixes** (records/release-text-read.md). It compared the texts of this folder with the working notes: two lemmas still used had been dropped, some setup lines and pointers were missing, and three statements about the programs needed correction. It found the theorem, the equality case and the table of failed reads to match the notes, and the code and log files identical to c248076. It did not run the certificate sweeps, audit the numerical enclosures, read the cited papers or check novelty. Its fixes were made afterwards ([proof/roundAB-notes.md](proof/roundAB-notes.md) restores the lemmas); the second read below covered them.

**Second read of the edited texts (GPT 6.2 Sol, low effort): holds with fixes** (records/release-text-read-2.md), on a later state of this folder. It checked the answers to the first read, the checksums and that no program or log had changed. It found faults in the restored lemmas (the closeness bound, the gradient bound, the smooth setting) and three wrong descriptions. It did not run the certificate sweeps, the first-root checks or the numerical enclosures, and did not check the cited theorems, the rest of the proof or novelty. Changes were made afterwards, and were then re-checked (next paragraph). For the first fault the repair differs from the one it proposed: the quantity A is now stated to be an integral over the union of {u<0} and {z<0}, as in the working notes, and the text says why the proposed extra term would not be enough ([proof/roundAB-notes.md](proof/roundAB-notes.md), section 0). The repair of the gradient bound follows the proposal.

**Scoped re-check of those changes (GPT 6.2 Sol, low effort): holds with fixes** (records/release-text-read-3.md). It verified the union repair, rederived the tail gain, the projection constants, the mean bound, the cancellation in the closing and the gradient bound, found the notes and the two programs it names to agree, and checked the checksums and that no program or log had changed. It did not run the certificate sweeps, the first-root checks or the numerical enclosures, and did not check the cited theorems, the rest of the proof or novelty. Its remaining small fixes were made afterwards; **it has not seen those**.

For comparison, read 6 (on the earlier commit f6d584a) reran: the corner, the n = 5 and 6 middle sweeps, the c* and two-cap runs, 66 boxes for n >= 13, the joins of the n = 7 to 12 logs, one n = 12 sweep chunk, the 1086 two-cap boxes, and chart C (part of the n = 4 to 20 certificates). It did not check: every special-function remainder, the original cited papers, all n = 7 to 12 boxes, the full range for n = 6, the end certificates, the lower-volume charts A and B, the Rust program u-cert.rs.

## What was not checked

- No human reader. No Lean or other formal proof.
- **Cited theorems were not re-proved or independently verified.** [proof/sources-note.md](proof/sources-note.md) records which statements were opened; proofs were not refereed. Myers 1941 was not opened. Standard analysis results are cited from general knowledge without opening sources. Journal versions were not read.
- **Hand-argued rounding allowances remain.** They are listed with their arguments in [proof/ROUNDING.md](proof/ROUNDING.md). The files show them read only by their author and by same-family review (and, for the fixes made last, by nobody on file). The list was made by hand and may miss a place. Some range factors (1.3, 1.05, 1.2) are argued by hand, as is a bound on p2 used in d-box2.py.
- The computations trust IEEE double arithmetic, Python integers and fractions, mpmath, Arb, numpy and the Rust compiler.
- Several identities and hand steps are stated as checked by symbolic or floating programs that are not included here (see PROOF-MAP.md).
- Real dimension n appears only in certificate boxes and profile functions.

## Thinnest margins

Smallest slack recorded in the logs. "Need" is the condition each must satisfy.

| Certificate | Margin | Need |
|---|---|---|
| n = 12, sweep for T(R) | .00231 (n = 7 to 12: .348, .255, .195, .174, .0834, .00231) | > 0 |
| n = 6 and n = 5 sweeps for T(R) | .00293; .033 | > 0 |
| two-cap ratio, n = 7 to 12 | worst .9992 (n = 10); n = 6 worst .9856 | < 1 |
| n = 6, 81 boxes | ratio 1.019; end range 1.418 | > 1 |
| n = 5, 78 boxes | ratio 1.208; end range 5.9e5 | > 1 |
| n = 5, cap part | ratio .92881 | < 1 |
| n = 5, two caps: ratio; largest share | 1.406; .000241 | share < .05 |
| n >= 13, 66 boxes | sweep .123, far .236, caps .059 | > 0 |
| two caps for optimal sets, n >= 7 | 1.2512 in the required range (eps up to .14); 1.0139 in an extra run (eps .14 to .16, nu <= 1/30) | > 1 |
| optimal sets, 969 leaves | run at required margin 1.5; exact eigenvalue ratios .969 to .986 | pass |
| near-full-volume corner | 9.453 at eps 1e-6, 8.047 at 1.1e-6 | > 1 |

c* for n = 10 and 12 has two chunks that print OPEN against their own target (-3.7239, -3.5344); the joins use these values only as >= -4.

## Prior work

See [PRIOR-SEARCH.md](PRIOR-SEARCH.md). In what was read and searched on 29 Dec 2026, nothing was found that states this or a stronger theorem. The search has real gaps, including no list of citing papers. **This is not a novelty claim.**

## Layout

- `proof/`: the written proof. Start at [proof/all-note.md](proof/all-note.md).
- `code/`: programs and the box logs that the join programs read.
- `records/`: outputs of earlier runs that no program reads.
- [PROOF-MAP.md](PROOF-MAP.md), [CHECKS.md](CHECKS.md), `SHA256SUMS`.
