#!/usr/bin/env python3
"""Check of Proposition 5 (TORCLEAN PROOF.md) on small cases. Pure Python, prime fields only.

For q in {2, 3, 5} and k up to a size bound, and every monic f of degree k over F_q,
build E and U exactly as in the proof of Proposition 5 and confirm:
  E^2 = E,  U^N = 1 (N = (q-1) p^t),  T = E + U cyclic (e1 a cyclic vector) with
  characteristic polynomial f, so T is similar to the companion matrix of f.
For k >= 3 all (eps, u, w) are enumerated and every f must be hit (for q = 2 exactly once,
as stated in the spec). Small cases only; the proposition is proved for all k on paper.
"""
import itertools, sys

FAIL = []
def check(c, msg):
    if not c: FAIL.append(msg)

def matmul(A, B, q):
    n = len(A)
    return [[sum(A[i][l] * B[l][j] for l in range(n)) % q for j in range(n)] for i in range(n)]

def matpow(A, e, q):
    n = len(A)
    R = [[int(i == j) for j in range(n)] for i in range(n)]
    while e:
        if e & 1: R = matmul(R, A, q)
        A = matmul(A, A, q); e >>= 1
    return R

def ident(n): return [[int(i == j) for j in range(n)] for i in range(n)]

def charpoly(A, q):
    # Faddeev-LeVerrier fails mod p; use determinant of (xI - A) via polynomial-entry Gaussian-free expansion
    n = len(A)
    # Berkowitz-free: Hessenberg not guaranteed, so do Laplace on polynomial matrix (n <= 6)
    M = [[([(-A[i][j]) % q, 1] if i == j else [(-A[i][j]) % q]) for j in range(n)] for i in range(n)]
    def padd(a, b):
        r = [0] * max(len(a), len(b))
        for i, c in enumerate(a): r[i] = (r[i] + c) % q
        for i, c in enumerate(b): r[i] = (r[i] + c) % q
        return r
    def pmul(a, b):
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b): r[i + j] = (r[i + j] + x * y) % q
        return r
    def det(rows, cols):
        if len(rows) == 1: return M[rows[0]][cols[0]]
        total = [0]
        for idx, c in enumerate(cols):
            sub = det(rows[1:], cols[:idx] + cols[idx + 1:])
            term = pmul(M[rows[0]][c], sub)
            if idx % 2: term = [(-x) % q for x in term]
            total = padd(total, term)
        return total
    p = det(list(range(n)), list(range(n)))
    while len(p) > n + 1 and p[-1] == 0: p.pop()
    return tuple(p)  # low degree first, monic

def rank(vecs, q):
    M = [v[:] for v in vecs]; r = 0
    for c in range(len(M[0])):
        piv = next((i for i in range(r, len(M)) if M[i][c] % q), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], q - 2, q)
        M[r] = [(x * inv) % q for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]; M[i] = [(a - f * b) % q for a, b in zip(M[i], M[r])]
        r += 1
    return r

def cyclic(T, q):
    n = len(T); v = [int(i == 0) for i in range(n)]; vs = []
    for _ in range(n):
        vs.append(v); v = [sum(T[i][j] * v[j] for j in range(n)) % q for i in range(n)]
    return rank(vs, q) == n

def build(k, eps, u, w, q):
    E = [[0] * k for _ in range(k)]
    if k % 2:
        eblocks = [[0]] + [[i, i + 1] for i in range(1, k, 2)]
        ublocks = [[i, i + 1] for i in range(0, k - 1, 2)] + [[k - 1]]
    else:
        eblocks = [[0], [1]] + [[i, i + 1] for i in range(2, k, 2)]
        ublocks = [[0, 1, 2]] + [[i, i + 1] for i in range(3, k - 1, 2)] + [[k - 1]]
    E[0][0] = eps
    for b in eblocks:
        if len(b) == 2:
            i, j = b; E[j][i] = 1; E[j][j] = 1
    U = [[0] * k for _ in range(k)]
    for b in ublocks[:-1]:
        for i in b: U[i][i] = 1
        for a, c in zip(b, b[1:]): U[c][a] = 1
    for i in range(k - 1): U[i][k - 1] = w[i]
    U[k - 1][k - 1] = u
    return E, U

def run(q, kmax):
    p = q
    t = 2 if p <= 3 else 1
    N = (q - 1) * p ** t
    for k in range(1, kmax + 1):
        allf = set(tuple(list(c) + [1]) for c in itertools.product(range(q), repeat=k))
        hit = {}
        cands = []
        if k == 1:
            for tau in range(q):
                E, U = ([[0]], [[tau]]) if tau else ([[1]], [[q - 1]])
                cands.append((E, U))
        elif k == 2:
            for v in range(1, q):
                for u in range(1, q):
                    for w in range(q):
                        cands.append(([[0, 0], [1, 1]], [[v, w], [0, u]]))
            if q == 2:
                for c in range(2):
                    A = [[0, c], [1, 0]]
                    cands.append(([[0, 0], [0, 0]], A) if c == 1 else (ident(2), [[1, 0], [1, 1]]))
        else:
            for eps in (0, 1):
                for u in range(1, q):
                    for w in itertools.product(range(q), repeat=k - 1):
                        cands.append(build(k, eps, u, list(w), q))
        for E, U in cands:
            check(matmul(E, E, q) == E, f"q={q} k={k}: E^2 != E")
            check(matpow(U, N, q) == ident(k), f"q={q} k={k}: U^N != 1")
            T = [[(E[i][j] + U[i][j]) % q for j in range(k)] for i in range(k)]
            if not cyclic(T, q):
                check(False, f"q={q} k={k}: T not cyclic")
                continue
            cp = charpoly(T, q)
            hit[cp] = hit.get(cp, 0) + 1
        missing = allf - set(hit)
        check(not missing, f"q={q} k={k}: {len(missing)} polynomials not realised")
        if q == 2 and k >= 3:
            check(all(v == 1 for v in hit.values()), f"q=2 k={k}: some f hit more than once")
        print(f"q={q} N={N} k={k}: {len(cands)} constructions, {len(hit)} of {len(allf)} monic f realised"
              f"{', each once' if q == 2 and k >= 3 and all(v == 1 for v in hit.values()) else ''}")

if __name__ == "__main__":
    run(2, 6); run(3, 4); run(5, 3)
    if FAIL:
        print("FAIL", len(FAIL)); [print(" ", f) for f in FAIL[:20]]; sys.exit(1)
    print("PASS")
