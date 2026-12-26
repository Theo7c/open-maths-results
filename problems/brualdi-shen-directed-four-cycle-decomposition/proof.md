**Work in progress, 25 December 2026. AI-assisted. Not peer reviewed, not checked by a human mathematician, the size-8 theorem is now formally verified in Lean (26 December 2026; see [Lean package](lean/README.md)). Novelty is not established and no priority is claimed.** This note covers only the case where one part has exactly 8 vertices; the full Brualdi-Shen conjecture is not proved here. The proof depends on a finite computer check. See [PROVENANCE](PROVENANCE.md) and [PRIOR-ART](PRIOR-ART.md). Left to Solve catalogue ID: `brualdi-shen-directed-four-cycle-decomposition` (that entry asks for all m and n).

---

# Every Eulerian orientation of K_{8,n} decomposes into directed 4-cycles

**Theorem (computer-assisted).** For every even n, the arcs of every Eulerian orientation of K_{8,n} can be partitioned into directed 4-cycles.

The proof is self-contained: it does not use arXiv:2612.27174 or Del Valle Vega (2015).

## 1. Translation
Rows U = {0..7}. A column v is a vector in {+1,-1}^8, with v_i = +1 iff the arc goes i -> v. Eulerian means each column has four +1 and
four -1, and the columns sum to 0. Call a vector in {+1,-1}^8 with sum 0 *balanced*.
For a balanced v let M(v) be the 24 perfect matchings from its + rows to its - rows. A matching is encoded as the antisymmetric
integer matrix ("net") sum of E_ab - E_ba over its pairs a->b. A pair a->b in the matching of v is the path a->v->b.
The row-sum vector of a net in M(v) is v.

**Claim 1.** If matchings P_v in M(v) can be chosen with sum_v P_v = 0, the orientation decomposes.
Proof. For each pair {a,b}, as many paths a->v->b as paths b->w->a are chosen. Pair them arbitrarily. v != w, since one matching
cannot contain both a->b and b->a. Each pair gives the 4-cycle a->v->b->w->a. Every arc is in exactly one path, so in one cycle. QED

## 2. Ordering lemma
**Claim 2.** The columns can be ordered so that every partial sum s has |s|^2 <= 8. If a nonzero partial sum s occurs, the next
column v can be ANY remaining column with <v,s> < 0, and one exists.
Proof. For balanced v, w differing in 2d rows, <v,w> = 8-4d, a multiple of 4. So <v,s> is a multiple of 4 for every partial sum s.
If s != 0 the remaining columns sum to -s, so their inner products with s total -|s|^2 < 0 and one has <v,s> <= -4.
Then |s+v|^2 = |s|^2 + 8 + 2<v,s> <= |s|^2. From s = 0 any column gives norm^2 8. QED

After an odd number of columns all entries of s are odd, so s is a balanced vector S. After an even number, entries are even with
sum 0 and |s|^2 <= 8, so s = 0 or s = 2(e_i - e_j).
From S the next v has <v,S> = -8 (v = -S, and the sum becomes 0) or -4 (the sum becomes 2(e_i - e_j)).
From 2(e_i - e_j) the next w has w_i = -1, w_j = +1, and the sum is balanced again.

## 3. Finite invariant
Let S0 = (+,+,+,+,-,-,-,-). `certificate_m8.json` lists sets of nets C_0 = M(S0), C_1, C_2, of sizes 24, 648, 1596. They contain 24, 16, 23
members of M(S0). For columns v_1..v_k let R be the set of all sums P_1+...+P_k with P_i in M(v_i).
A set R at balanced sum S is *good* if R contains g(C_u) for some u and some row bijection g with g(S0)=S, or contains -g(C_u) with g(S0)=-S.

**Claim 3 (COMPUTED, exact, `verify.py`).** For each t in {0,1,2}, each of the 16 balanced v with <v,S0> = -4, and each of the 20 balanced w with
<w,S0+v> < 0, the set C_t + M(v) + M(w) is good at S0+v+w. (960 cases; a subset of the sum set, using only intermediate nets of
total weight <= 6, already suffices.)
Goodness is preserved by row permutations and by global reversal, so good sets at any S stay good after any two such steps.

**Proof of the theorem.** Order the columns by Claim 2. We show that 0 is in R whenever the partial sum is 0.
Start from sum 0 with 0 in R. After the next column v, R contains M(v), a copy of C_0, so R is good. By Claim 3 it is good at each later odd step until the sum returns to 0.
The sum can return to 0 only from a balanced S by adding -S: from 2(e_i - e_j) the sum is odd. R is good at S, and every C_u contains a
matching of S0, so R contains some P in M(S). Its reverse -P is in M(-S), so 0 is in the new R. The final sum is 0, so 0 is in R at the end, and Claim 1 applies. QED

## 4. Reproduce

Python 3 only, no packages. From this folder:

    python verify/verify.py
    python verify/independent_checker_v2.py --mode all

Use normal Python, without `-O` and with `PYTHONOPTIMIZE` unset. `verify.py` relies on `assert`, which `-O` switches off.

**Original checker, `verify/verify.py`.** This is the `verify.py` named in Claim 3, by the author of this note. It checks Claim 3 on `certificate_m8.json`: all 960 cases, exact integers. Run it from this folder, since it looks for the certificate in the current folder, and give it no arguments, since arguments select only some of the lists. Success prints a line starting `transitions verified 960`, with exit code 0. Allow about a minute.

**Separate checker, `verify/independent_checker_v2.py`.** This was written from the statement above by an AI model from a different family. `--mode all` runs its three parts, which can also be run one at a time with `--mode self-test`, `--mode verify-cert` or `--mode regenerate`:

- `self-test` runs quick checks of the program itself.
- `verify-cert` checks Claim 3 on `certificate_m8.json`: all 960 cases, exact integers.
- `regenerate` rebuilds the three lists from C_0 = M(S0) alone and checks all 960 cases on the rebuilt lists. It reads the certificate only at the end, to compare.
- A run that succeeds ends with a line containing `"status": "PASS"` and exit code 0. Allow a few minutes for `--mode all`.

See [PROVENANCE](PROVENANCE.md) for which runs were made and what the reviews covered.

Two reading notes, which change nothing above. "Total weight" of a net X means the sum of |X_ab| over a < b. For the reversal in Claim 3, use M(v) = -M(-v): negating every net turns a step by v, w from S into a step by -v, -w from -S, so a check at S0 covers both signs.
