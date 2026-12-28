#!/usr/bin/env python3
"""Light checks for BERGQ16 PROOF2.md (pure Python, no packages).

Part 1: every 3-dimensional unital associative algebra over F_2 and F_3
(basis 1, a, b; all structure constants for a^2, ab, ba, b^2) is tested for
 - degenerate (alpha, beta with uv - alpha(u)v - beta(v)u in k),
 - Lemma 1.1: degenerate => type (S) or (Tr)  (and the converse, as a remark),
 - Lemma 1.2 with E = A: the solution space of (**) has dimension exactly 3
   (the trivial solutions c(e) = ue, d(e') = e'u) iff A is not degenerate,
 - Lemma 1.3: not degenerate and not F_2^3 => some t outside k with
   {delta : delta A in k + kt} = 0; and F_2^3 really has no such t.
Part 2: the block-matrix identities of Theorem T, random matrices over F_2, F_3.
Exits non-zero on any failure.
"""
import itertools, random, sys, time

FAIL = []

def check(cond, msg):
    if not cond:
        FAIL.append(msg)

# ---------- Part 1 ----------
def run_field(q):
    t0 = time.time()
    els = list(itertools.product(range(q), repeat=3))
    nonscalar = [x for x in els if x[1] or x[2]]
    E = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    stats = dict(assoc=0, degen=0, S=0, Tr=0, nondeg=0, k3=0, l12_ok=0, l13_ok=0)
    vecs = list(itertools.product(range(q), repeat=3))
    for sc in itertools.product(vecs, repeat=4):
        M = [[E[0], E[1], E[2]], [E[1], sc[0], sc[1]], [E[2], sc[2], sc[3]]]

        def mul(x, y, M=M):
            r0 = r1 = r2 = 0
            for i in range(3):
                xi = x[i]
                if not xi:
                    continue
                Mi = M[i]
                for j in range(3):
                    c = xi * y[j]
                    if c:
                        m = Mi[j]
                        r0 += c * m[0]; r1 += c * m[1]; r2 += c * m[2]
            return (r0 % q, r1 % q, r2 % q)

        ok = True
        for i in (1, 2):
            for j in (1, 2):
                for l in (1, 2):
                    if mul(mul(E[i], E[j]), E[l]) != mul(E[i], mul(E[j], E[l])):
                        ok = False; break
                if not ok: break
            if not ok: break
        if not ok:
            continue
        stats['assoc'] += 1
        # degenerate: alpha(1)=beta(1)=1 forced; check basis pairs u, v in {a, b}
        degen = False
        for al in itertools.product(range(q), repeat=2):
            for be in itertools.product(range(q), repeat=2):
                good = True
                for u in (1, 2):
                    for v in (1, 2):
                        w = list(mul(E[u], E[v]))
                        w[v] -= al[u - 1]; w[u] -= be[v - 1]
                        if w[1] % q or w[2] % q:
                            good = False; break
                    if not good: break
                if good:
                    degen = True; break
            if degen: break
        # type (S): N = span(a + x, b + y), N^2 = 0
        isS = False
        for x in range(q):
            for y in range(q):
                n1, n2 = (x, 1, 0), (y, 0, 1)
                if all(mul(p, r) == (0, 0, 0) for p in (n1, n2) for r in (n1, n2)):
                    isS = True
        # type (Tr): basis 1, e, n with e^2=e, en=n, ne=0, n^2=0
        isTr = False
        for e in nonscalar:
            if mul(e, e) != e:
                continue
            for n in nonscalar:
                if (e[1] * n[2] - e[2] * n[1]) % q == 0:
                    continue
                if mul(e, n) == n and mul(n, e) == (0, 0, 0) and mul(n, n) == (0, 0, 0):
                    isTr = True; break
            if isTr: break
        if degen:
            stats['degen'] += 1
            check(isS or isTr, f"q={q} Lemma 1.1 fails: {sc}")
            stats['S'] += isS; stats['Tr'] += isTr
        else:
            stats['nondeg'] += 1
            check(not (isS or isTr), f"q={q} (S)/(Tr) but not degenerate: {sc}")
        # Lemma 1.2 with E = A: linear system in c, d (18 unknowns over F_q)
        # unknowns c[i][r] = coord r of c(E_i), d[i][r] likewise; index 3i+r, 9+3i+r
        rows = []
        for i in range(3):          # e = E_i
            for j in range(3):      # e' = E_j
                # e' c(e) - d(e') e  coords 1, 2 must vanish
                for out in (1, 2):
                    row = [0] * 18
                    for r in range(3):
                        row[3 * i + r] += mul(E[j], E[r])[out]
                        row[9 + 3 * j + r] -= mul(E[r], E[i])[out]
                    rows.append([v % q for v in row])
        rank = 0
        R = [r[:] for r in rows]
        col = 0
        for col in range(18):
            piv = None
            for k in range(rank, len(R)):
                if R[k][col]:
                    piv = k; break
            if piv is None:
                continue
            R[rank], R[piv] = R[piv], R[rank]
            inv = pow(R[rank][col], q - 2, q)
            R[rank] = [(v * inv) % q for v in R[rank]]
            for k in range(len(R)):
                if k != rank and R[k][col]:
                    f = R[k][col]
                    R[k] = [(a - f * b) % q for a, b in zip(R[k], R[rank])]
            rank += 1
        soldim = 18 - rank
        if degen:
            check(soldim > 3, f"q={q} degenerate but (**) has only trivial solutions: {sc}")
        else:
            check(soldim == 3, f"q={q} Lemma 1.2 fails (soldim {soldim}): {sc}")
            stats['l12_ok'] += (soldim == 3)
        # Lemma 1.3
        if not degen:
            k3 = False
            if q == 2:
                for f1 in nonscalar:
                    for f2 in nonscalar:
                        if (f1[1] * f2[2] - f1[2] * f2[1]) % q == 0:
                            continue
                        if mul(f1, f1) == f1 and mul(f2, f2) == f2 and mul(f1, f2) == (0, 0, 0) and mul(f2, f1) == (0, 0, 0):
                            k3 = True
            stats['k3'] += k3
            found = False
            for t in nonscalar:
                span = {((s0 + s1 * t[0]) % q, (s1 * t[1]) % q, (s1 * t[2]) % q)
                        for s0 in range(q) for s1 in range(q)}
                bad = False
                for d in span:
                    if d == (0, 0, 0):
                        continue
                    if mul(d, E[1]) in span and mul(d, E[2]) in span:
                        bad = True; break
                if not bad:
                    found = True; break
            if k3:
                check(not found, f"q={q} F_2^3 copy has a good t: {sc}")
            else:
                check(found, f"q={q} Lemma 1.3 fails: {sc}")
                stats['l13_ok'] += found
    stats['secs'] = round(time.time() - t0, 1)
    print(f"F_{q}: {stats}")

# ---------- Part 2: Theorem T ----------
def mm(X, Y, q):
    n = len(X)
    return [[sum(X[i][k] * Y[k][j] for k in range(n)) % q for j in range(n)] for i in range(n)]

def add(X, Y, q, s=1):
    return [[(a + s * b) % q for a, b in zip(r, t)] for r, t in zip(X, Y)]

def block(A, B, C, D):
    n = len(A)
    Z = []
    for i in range(n):
        Z.append(A[i] + B[i])
    for i in range(n):
        Z.append(C[i] + D[i])
    return Z

def thmT(q, trials=200, m=3):
    rnd = random.Random(20261228 + q)
    I = [[int(i == j) for j in range(m)] for i in range(m)]
    O = [[0] * m for _ in range(m)]
    rm = lambda: [[rnd.randrange(q) for _ in range(m)] for _ in range(m)]
    neg = lambda X: [[(-v) % q for v in r] for r in X]
    E00 = [[int(i == j == 0) for j in range(m)] for i in range(m)]
    for _ in range(trials):
        C, mu, mu2 = rm(), rm(), rm()
        e = block(I, O, O, O)
        n = block(O, mu, O, O)
        n2 = block(O, mu2, O, O)
        P = block(O, neg(C), I, O)
        # A1-module: e^2=e, en=n, ne=0, nn'=0
        check(mm(e, e, q) == e and mm(e, n, q) == n, "T: module e")
        check(mm(n, e, q) == block(O, O, O, O) and mm(n, n2, q) == block(O, O, O, O), "T: module n")
        pe = add(mm(P, e, q), mm(e, P, q), q, -1)
        check(pe == block(O, C, I, O), "T: p_e")
        check(mm(pe, pe, q) == block(C, O, O, C), "T: p_e^2")
        pn = add(mm(P, n, q), mm(n, P, q), q, -1)
        pn2 = add(mm(P, n2, q), mm(n2, P, q), q, -1)
        check(pn == block(neg(mu), O, O, mu), "T: p_n")
        check(mm(pn, pn2, q) == block(mm(mu, mu2, q), O, O, mm(mu, mu2, q)), "T: p_n p_n'")
        # countable case: mu_{n0} = E00 gives p_{n0}^2 = diag(E00, E00)
        n0 = block(O, E00, O, O)
        p0 = add(mm(P, n0, q), mm(n0, P, q), q, -1)
        check(mm(p0, p0, q) == block(E00, O, O, E00), "T: p_n0^2")
        # uncountable case: mu_{n1} = 1 gives p_{n1} p_n = diag(mu_n, mu_n)
        n1 = block(O, I, O, O)
        p1 = add(mm(P, n1, q), mm(n1, P, q), q, -1)
        check(mm(p1, pn, q) == block(mu, O, O, mu), "T: p_n1 p_n")
    print(f"Theorem T identities over F_{q}: {trials} random trials, m={m}")

if __name__ == "__main__":
    run_field(2)
    thmT(2)
    thmT(3)
    run_field(3)
    if FAIL:
        print("FAIL", len(FAIL))
        for f in FAIL[:20]:
            print(" ", f)
        sys.exit(1)
    print("PASS")
