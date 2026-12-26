#!/usr/bin/env python3
"""Census builder for 2x2 nonnegative integer matrices with small trace.

For every 1 <= t <= 21 and every 3t < p <= 4t it lists all nonnegative integer
matrices of trace t and determinant -p, splits them into GL2(Z) similarity
classes, and joins the matrices of each class by explicit strong shift
equivalence chains over the nonnegative integers. Where no explicit chain is
found by the direct methods it uses the chains in found_chains.json (produced
by search_chains.py). For a class still split after that it records a cited
edge without a chain: Jeandel, arXiv:2609.03567, Theorem 3, case k = 3.

Standard library only, one process. Output: band_census_cert.json.gz next to
this file. It is checked by verify_band_census.py, which shares no code.

A matrix is the tuple (a, b, c, d), rows written one after the other.

How the river is walked. The "strict-sign" matrices of a given (t, p) are the
integer matrices with trace t, determinant -p and b > 0, c > 0 (the diagonal
may have a negative entry). There are finitely many. From M = [[a,b],[c,d]] put
delta = c - d + a - b. If delta < 0 step to U M U^-1, if delta > 0 step to
L M L^-1, if delta = 0 stop (a lake; this only happens for a square
discriminant). The stepped matrix again has b > 0 and c > 0. Classes are the
components under these forward steps and the swap M -> PMP.
"""

import gzip
import json
import os
import time
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, "band_census_cert.json.gz")
FOUND = os.path.join(HERE, "found_chains.json")

T_MAX = 21
RIVER_POINTS = 6          # nonnegative points looked at along each river walk
FAMILY_M, FAMILY_N = 8, 8  # bounds for the general ten-step family search
FACTOR_BOUND = 12         # largest entry of R in the 2x2 factorisation search

# the values that need more than swaps, shears, bridges and 2x2 factorisations
HARD_VALUES = [(5, 17), (5, 19), (6, 19), (6, 23), (7, 23), (8, 29), (9, 29),
               (9, 31), (10, 31), (12, 37), (12, 41), (14, 47), (16, 53),
               (18, 59)]

P = [[0, 1], [1, 0]]
U = [[1, 1], [0, 1]]
L = [[1, 0], [1, 1]]


# ---------------------------------------------------------------- matrices

def mul(X, Y):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*Y)] for row in X]


def mat(v):
    return [[v[0], v[1]], [v[2], v[3]]]


def tup(M):
    return (M[0][0], M[0][1], M[1][0], M[1][1])


def tr(M):
    return [list(r) for r in zip(*M)]


def swapv(v):
    return (v[3], v[2], v[1], v[0])


def nonneg(M):
    return all(x >= 0 for r in M for x in r)


def chain_end(start, chain):
    """Check a chain of factor pairs from `start` and return its end matrix."""
    cur = start
    for R, S in chain:
        assert nonneg(R) and nonneg(S), "negative factor"
        assert len(R[0]) == len(S) and len(S[0]) == len(R), "shape"
        assert mul(R, S) == cur, "chain mismatch"
        cur = mul(S, R)
    return cur


def transpose_chain(chain):
    """A chain for A ~ B gives a chain for A^T ~ B^T."""
    return [(tr(S), tr(R)) for R, S in chain]


def swap_move(A):
    return (mul(A, P), [r[:] for r in P])


# ---------------------------------------------------------------- vertices

def vertices(t, p):
    out = []
    for a in range(t + 1):
        d = t - a
        n = a * d + p
        for b in range(1, n + 1):
            if n % b == 0:
                out.append((a, b, n // b, d))
    return out


def strict_matrices(t, p):
    """All integer matrices of trace t, det -p with b > 0 and c > 0."""
    out = []
    a = 0
    while a * (t - a) + p > 0:
        a -= 1
    a += 1
    while a * (t - a) + p > 0:
        n = a * (t - a) + p
        for b in range(1, n + 1):
            if n % b == 0:
                out.append((a, b, n // b, t - a))
        a += 1
    return out


def forward(v):
    """One forward river step: (E, E v E^-1), or None at a lake."""
    a, b, c, d = v
    delta = c - d + a - b
    if delta < 0:
        return U, (a + c, b + d - a - c, c, d - c)
    if delta > 0:
        return L, (a - b, b, c + a - d - b, d + b)
    return None


class UF:
    def __init__(self):
        self.p = {}

    def find(self, x):
        self.p.setdefault(x, x)
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, x, y):
        x, y = self.find(x), self.find(y)
        if x == y:
            return False
        self.p[x] = y
        return True


def similarity_classes(t, p, verts):
    strict = strict_matrices(t, p)
    known = set(strict)
    uf = UF()
    for v in strict:
        uf.union(v, swapv(v))
        step = forward(v)
        if step:
            assert step[1] in known
            uf.union(v, step[1])
    groups = {}
    for i, v in enumerate(verts):
        groups.setdefault(uf.find(v), []).append(i)
    return sorted(groups.values())


# ---------------------------------------------------------------- printed chains

def theorem1(t):
    return [
        ([[0, 1], [1, t]], [[3*t+7, 0], [0, 1]]),
        ([[0, 4, 3*t-9], [1, 1, t-4]], [[1, 0], [0, 4], [0, 1]]),
        ([[1, 0, 0], [1, 1, 0], [0, 0, 1]], [[0, 4, 3*t-9], [4, 0, t-7], [1, 1, t-4]]),
        ([[1, 0, 2], [0, 1, 0], [0, 0, 1]], [[0, 2, t-1], [4, 0, t-7], [2, 1, t-4]]),
        ([[0, 0, 2, t-1], [4, 2, 0, t-3], [2, 1, 1, t-2]],
         [[1, 0, 0], [0, 0, 2], [0, 1, 0], [0, 0, 1]]),
        ([[1, 0, 0], [1, 1, 0], [0, 1, 0], [0, 0, 1]],
         [[0, 0, 2, t-1], [4, 2, 0, t-3], [2, 1, 1, t-2]]),
        ([[1, 0, 3], [1, 2, 1], [1, 1, 2]], [[0, 2, t-4], [3, 0, 0], [0, 0, 1]]),
        ([[1, 1, 0], [0, 1, 0], [0, 0, 1]], [[t-5, t, 2*t-15], [3, 0, 9], [1, 1, 2]]),
        ([[1, 0, 0], [0, 1, 1], [0, 0, 1]], [[t-5, 2*t-5, 2*t-15], [2, 1, 7], [1, 2, 2]]),
        ([[t-5, 2*t-5], [2, 1], [1, 2]], [[1, 0, 4], [0, 1, 0]]),
        ([[0, 1], [1, 0]], [[2, 1], [t-1, 2*t+3]]),
    ]


def theorem2(t):
    return [
        ([[0, 1], [1, t]], [[3*t+11, 0], [0, 1]]),
        ([[0, 4, 3*t-5], [1, 1, t-4]], [[1, 0], [0, 4], [0, 1]]),
        ([[1, 0, 0], [1, 1, 0], [0, 0, 1]], [[0, 4, 3*t-5], [4, 0, t-11], [1, 1, t-4]]),
        ([[1, 0, 2], [0, 1, 0], [0, 0, 1]], [[0, 2, t+3], [4, 0, t-11], [2, 1, t-4]]),
        ([[0, 4, 2, t-5], [4, 0, 0, t-3], [2, 2, 1, t-4]],
         [[1, 0, 0], [0, 0, 2], [0, 1, 0], [0, 0, 1]]),
        ([[1, 0, 0], [1, 1, 0], [0, 1, 0], [0, 0, 1]],
         [[0, 4, 2, t-5], [4, 0, 0, t-3], [2, 2, 1, t-4]]),
        ([[1, 2, 0], [1, 0, 2], [1, 1, 1]], [[4, 0, t-5], [0, 3, 0], [0, 0, 1]]),
        ([[1, 1, 0], [0, 1, 0], [0, 0, 1]], [[t-4, t+3, t-11], [3, 0, 6], [1, 1, 1]]),
        ([[1, 0, 0], [0, 1, 1], [0, 0, 1]], [[t-4, 2*t-1, t-11], [2, 1, 5], [1, 2, 1]]),
        ([[t-4, 2*t-1], [2, 1], [1, 2]], [[1, 0, 3], [0, 1, 0]]),
        ([[0, 1], [1, 0]], [[2, 1], [t-1, 2*t+5]]),
    ]


def _m(text):
    return [[int(x) for x in row.split()] for row in text.split("/")]


THEOREM3 = [(_m(r), _m(s)) for r, s in [
    ("0 0 1 / 1 1 0", "2 1 / 6 2 / 1 2"),
    ("1 0 0 / 0 2 0 / 0 0 1", "1 1 2 / 1 1 3 / 2 2 1"),
    ("1 1 1 2 / 2 1 1 2 / 0 1 2 4", "0 0 1 / 0 0 1 / 1 0 0 / 0 1 0"),
    ("4 2 1 0 / 4 2 1 0 / 1 1 1 1 / 0 1 1 2", "0 0 0 1 / 0 0 1 0 / 0 1 0 0 / 1 0 0 1"),
    ("0 0 1 2 / 1 0 1 1 / 4 1 1 0 / 4 1 2 2", "1 0 0 0 / 0 1 0 0 / 0 1 1 0 / 0 0 0 1"),
    ("0 0 1 2 / 1 0 1 1 / 5 1 2 0 / 4 1 2 1", "1 0 0 0 / 0 1 0 1 / 0 0 1 0 / 0 0 0 1"),
    ("0 1 0 0 / 1 0 1 0 / 0 0 1 0 / 0 0 0 1", "0 0 1 2 / 0 0 1 2 / 5 1 2 0 / 4 1 2 1"),
    ("1 0 0 / 1 0 0 / 0 1 0 / 0 0 1", "0 0 1 2 / 1 5 3 0 / 1 4 3 1"),
    ("1 0 0 / 0 0 3 / 0 1 0", "0 1 2 / 5 3 1 / 2 1 0"),
    ("3 2 0 / 4 1 5 / 1 0 2", "0 0 1 / 0 1 0 / 1 0 1"),
    ("1 0 0 / 0 1 0 / 0 0 2", "1 0 2 / 4 1 5 / 2 1 1"),
    ("0 1 0 / 1 0 1 / 0 0 1", "2 0 8 / 1 0 4 / 2 1 2"),
    ("1 1 0 / 0 1 0 / 0 0 1", "0 1 4 / 0 1 4 / 1 2 3"),
    ("1 0 / 1 0 / 0 1", "0 1 4 / 1 3 3"),
]]


def ten_step(m, N, a, b):
    """The ten factor pairs of the family: M K ~ K M. None if conditions fail."""
    a1, a2, a3 = a
    b1, b2, b3 = b
    if a2 < 0 or b1 < 0 or b2 < 0:
        return None
    if min(N*a3+a1, N*a3+a2, N*b3+b1, N*b3+b2) < 0:
        return None
    Pn = [x + y for x, y in zip(a, b)]
    s = [m*x + (m+1)*y for x, y in zip(a, b)]
    if any(Pn[i] < 0 or not 0 <= s[i] <= (2*m+1)*Pn[i] for i in range(3)):
        return None
    Us = [min(s[i], m*Pn[i]) for i in range(3)]
    Vs = [s[i] - Us[i] for i in range(3)]
    U1, U2, U3 = Us
    V1, V2, V3 = Vs
    x1, x2, x3 = [m*Pn[i] - Us[i] for i in range(3)]
    y1, y2, y3 = [(m+1)*Pn[i] - Vs[i] for i in range(3)]
    P1, P2, P3 = Pn
    s1, s2, s3 = s
    ab1, ab2 = N*a3+a1, N*a3+a2
    bb1, bb2 = N*b3+b1, N*b3+b2
    xx1, xx2 = N*x3+x1, N*x3+x2
    yy1, yy2 = N*y3+y1, N*y3+y2
    uu1, uu2 = N*U3+U1, N*U3+U2
    vv2 = N*V3+V2
    a12, b12 = N*a3+a1+a2, N*b3+b1+b2
    x12, u12 = N*x3+x1+x2, N*U3+U1+U2
    return [
        ([[0, 0, 1], [1, m, 0]],
         [[N*s2, P2], [N*(s1+s2), P1+P2], [N*s3, P3]]),
        ([[0, 1, 0], [1, 1, 0], [0, 0, 1]],
         [[P1, m*P1, N*s1], [P2, m*P2, N*s2], [P3, m*P3, N*s3]]),
        ([[N*U1, N*V1, m*P1, (m+1)*P1], [N*U2, N*V2, m*P2, (m+1)*P2],
          [N*U3, N*V3, m*P3, (m+1)*P3]],
         [[0, 0, 1], [0, 0, 1], [1, 0, 0], [0, 1, 0]]),
        ([[y3, N*U3, m*P3, V3], [y3, N*U3, m*P3, V3], [y1, N*U1, m*P1, V1],
          [y2, N*U2, m*P2, V2]],
         [[0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, N, 0, 1]]),
        ([[x2, y2, U2, V2], [x3, y3, U3, V3], [x1, y1, U1, V1],
          [xx2, yy2, uu2, vv2]],
         [[0, 0, 1, 0], [1, 0, 0, 0], [0, N, 1, 0], [0, 0, 0, 1]]),
        ([[y1, U1, b1, x1], [y2, U2, b2, x2], [yy1, uu1, bb1, xx1],
          [yy2, uu2, bb2, xx2]],
         [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 1]]),
        ([[a2, U2, b2, x2], [ab1, uu1, bb1, xx1], [ab2, uu2, bb2, xx2],
          [a12, u12, b12, x12]],
         [[1, 0, 0, 0], [1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]),
        ([[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0]],
         [[a2, U2, b2, x2], [a12, u12, b12, x12], [ab2, uu2, bb2, xx2]]),
        ([[b2, m*b2, a2], [b12, m*b12, a12], [bb2, m*bb2, ab2]],
         [[0, 0, 1], [0, 1, 0], [1, m, 0]]),
        ([[ab2, bb2], [a12, b12], [m*a12+a2, m*b12+b2]],
         [[0, 0, 1], [1, m, 0]]),
    ]


def family_chain(A, m, N):
    """Ten-move chain starting at A = M K, K = [[Nm,1],[N(m+1),1]]."""
    (p11, p12), (p21, p22) = A
    # M = A K^-1 and det K = -N
    num = [[p11 - N*(m+1)*p12, -p11 + N*m*p12],
           [p21 - N*(m+1)*p22, -p21 + N*m*p22]]
    if any(x % (-N) for r in num for x in r):
        return None
    M = [[x // (-N) for x in r] for r in num]
    K = [[N*m, 1], [N*(m+1), 1]]
    if not nonneg(mul(K, M)):
        return None
    a3, b3 = M[0]
    for a2 in range(0, (M[1][0] + m*N*a3) // (m+1) + 1):
        if (M[1][0] - (m+1)*a2) % m:
            continue
        a1 = (M[1][0] - (m+1)*a2) // m
        for b2 in range(0, M[1][1] // (m+1) + 1):
            if (M[1][1] - (m+1)*b2) % m:
                continue
            b1 = (M[1][1] - (m+1)*b2) // m
            chain = ten_step(m, N, (a1, a2, a3), (b1, b2, b3))
            if chain:
                assert chain_end(A, chain) == mul(K, M)
                return chain
    return None


def b1neg(T, W):
    """Three-move bridge X = TW ~ Y = WT with T negative in the top left."""
    (mn, B), (Q, H) = T
    (al, be), (ga, et) = W
    n = -mn
    if not (n >= 1 and B > 0 and Q > 0 and H >= 0 and be > 0 and mn*H - B*Q < 0):
        return None
    X = mul(T, W)
    (a, b), (c, d) = X
    j = -((-n*al) // be)
    R1 = [[0, 0, 1], [1, j, 0]]
    S1 = [[c - j*al, d - j*be], [al, be], [a, b]]
    E = [[1, 0, 0], [0, 1, 0], [0, n, 1]]
    Ei = [[1, 0, 0], [0, 1, 0], [0, -n, 1]]
    C1 = mul(S1, R1)
    R2, S2 = mul(C1, Ei), E
    Wi = [[et, -be], [-ga, al]]
    R3 = mul(mul(E, S1), Wi)
    S3 = mul(mul(W, R1), Ei)
    chain = [(R1, S1), (R2, S2), (R3, S3)]
    if not all(nonneg(R) and nonneg(S) for R, S in chain):
        return None
    assert chain_end(X, chain) == mul(W, T)
    return chain


def bridge(X, W):
    """Explicit chain X ~ W X W^-1 (both nonnegative, W >= 0, det W = 1)."""
    (al, be), (ga, et) = W
    T = mul(X, [[et, -be], [-ga, al]])
    Y = mul(W, T)
    if nonneg(T):
        return "single", [(T, W)]
    for swapped in (False, True):
        t2 = mul(mul(P, T), P) if swapped else T
        w2 = mul(mul(P, W), P) if swapped else W
        x2, y2 = mul(t2, w2), mul(w2, t2)
        chain = None
        kind = None
        if t2[0][0] < 0 and t2[1][1] >= 0:
            # det P W P = det W = 1, so the bridge applies to the swapped pair
            chain, kind = b1neg(t2, w2), "one-negative"
        elif t2[0][0] < 0 and t2[1][1] < 0:
            m = w2[0][1]
            if m >= 1 and w2 == [[1, m], [1, m+1]]:
                # family with N = 1: M = P T, K = W P, starting from P X P
                ten = family_chain(mul(mul(P, x2), P), m, 1)
                if ten:
                    chain, kind = [swap_move(x2)] + ten, "ten-step"
        if chain is None:
            continue
        assert chain_end(x2, chain) == y2
        if swapped:
            chain = [swap_move(X)] + chain + [swap_move(y2)]
        assert chain_end(X, chain) == Y
        return kind, chain
    return None


def factorisations(A, rs):
    """All 2x2 A = R S over the nonnegative integers with R taken from rs."""
    (a, b), (c, d) = A
    for r11, r12, r21, r22, det in rs:
        s11, s12 = r22*a - r12*c, r22*b - r12*d
        s21, s22 = r11*c - r21*a, r11*d - r21*b
        if det < 0:
            det, s11, s12, s21, s22 = -det, -s11, -s12, -s21, -s22
        if s11 < 0 or s12 < 0 or s21 < 0 or s22 < 0:
            continue
        if s11 % det or s12 % det or s21 % det or s22 % det:
            continue
        yield ([[r11, r12], [r21, r22]],
               [[s11//det, s12//det], [s21//det, s22//det]])


def factor_candidates():
    rs = []
    for r in product(range(FACTOR_BOUND+1), repeat=4):
        det = r[0]*r[3] - r[1]*r[2]
        if det:
            rs.append(r + (det,))
    return rs


# ---------------------------------------------------------------- one (t, p)

class Case:
    def __init__(self, t, p):
        self.t, self.p = t, p
        self.verts = vertices(t, p)
        self.index = {v: i for i, v in enumerate(self.verts)}
        self.classes = similarity_classes(t, p, self.verts)
        self.uf = UF()
        self.edges = []

    def split(self):
        """Indices of the classes that are not yet one component."""
        return [k for k, cl in enumerate(self.classes)
                if len({self.uf.find(i) for i in cl}) > 1]

    def add(self, x, y, kind, chain):
        u, v = self.index[x], self.index[y]
        if not self.uf.union(u, v):
            return
        assert chain_end(mat(x), chain) == mat(y)
        self.edges.append({"u": u, "v": v, "type": kind,
                           "chain": [[R, S] for R, S in chain]})

    def add_with_images(self, x, y, kind, chain):
        """Add a chain and its transpose."""
        self.add(x, y, kind, chain)
        tx, ty = tup(tr(mat(x))), tup(tr(mat(y)))
        self.add(tx, ty, kind, transpose_chain(chain))

    def linked(self, x, y):
        return self.uf.find(self.index[x]) == self.uf.find(self.index[y])

    # -- phase 1: single swaps and shears
    def single_moves(self):
        for v in self.verts:
            A = mat(v)
            if not self.linked(v, swapv(v)):
                self.add(v, swapv(v), "swap", [swap_move(A)])
            for E, Ei in ((U, [[1, -1], [0, 1]]), (L, [[1, 0], [-1, 1]])):
                B = mul(mul(E, A), Ei)
                if nonneg(B):
                    R = mul(A, Ei)
                    if nonneg(R):
                        self.add(v, tup(B), "shear", [(R, E)])

    # -- phase 2: printed chains
    def printed(self):
        t, p = self.t, self.p
        K0 = (0, 1, p, t)
        self.add(K0, tup(tr(mat(K0))), "K0-transpose",
                 [([[0, 1], [1, t]], [[p, 0], [0, 1]])])
        for name, cond, x, y, maker in (
                ("theorem1", p == 3*t+7 and t >= 8, K0,
                 (1, 2, 2*t+3, t-1), lambda: theorem1(t)),
                ("theorem2", p == 3*t+11 and t >= 11, K0,
                 (1, 2, 2*t+5, t-1), lambda: theorem2(t)),
                ("theorem3", (t, p) == (4, 13), (1, 2, 8, 3),
                 (1, 4, 4, 3), lambda: THEOREM3)):
            if cond:
                self.add_with_images(x, y, name, maker())

    # -- phase 3: bridges along the river
    def river_bridges(self):
        for x in self.verts:
            v, W, seen, visited = x, [[1, 0], [0, 1]], 0, {x}
            while seen < RIVER_POINTS:
                step = forward(v)
                if not step:
                    break
                E, v = step
                W = mul(E, W)
                if v in visited:
                    break
                visited.add(v)
                if v in self.index:
                    seen += 1
                    if not self.linked(x, v):
                        found = bridge(mat(x), W)
                        if found:
                            self.add_with_images(x, v, found[0], found[1])

    # -- phase 4: wider searches, only for split classes
    def wider(self, rs):
        for x in self.verts:
            A = mat(x)
            for m, N in product(range(1, FAMILY_M+1), range(1, FAMILY_N+1)):
                chain = family_chain(A, m, N)
                if chain:
                    y = tup(chain_end(A, chain))
                    if not self.linked(x, y):
                        self.add_with_images(x, y, "ten-step", chain)
        if not self.split():
            return
        for x in self.verts:
            for R, S in factorisations(mat(x), rs):
                y = tup(mul(S, R))
                if y in self.index and not self.linked(x, y):
                    self.add_with_images(x, y, "factorisation", [(R, S)])

    def explicit_phases(self, rs):
        self.single_moves()
        self.printed()
        self.river_bridges()
        if self.split():
            self.wider(rs)

    # -- phase 5: chains found by search_chains.py
    def stored(self, found):
        for c in found:
            if (c["t"], c["p"]) == (self.t, self.p):
                self.add_with_images(tuple(c["from"]), tuple(c["to"]), "search",
                                     [(R, S) for R, S in c["chain"]])

    # -- phase 6: cited edges, only for classes still split
    def jeandel(self):
        t = self.t
        for z in range(t//2 + 1):
            for x in range(t - 2*z + 1):
                y = t - 2*z - x
                C = (x+z, x+4*z, y+3*z, y+z)
                D = (x+z, (x+4*z)*(y+3*z), 1, y+z)
                for transposed in (False, True):
                    c, d = C, D
                    if transposed:
                        c, d = tup(tr(mat(C))), tup(tr(mat(D)))
                    if c not in self.index or d not in self.index:
                        continue
                    u, v = self.index[c], self.index[d]
                    home = {i: k for k, cl in enumerate(self.classes) for i in cl}
                    if home[u] not in self.split() and home[v] not in self.split():
                        continue
                    if self.uf.union(u, v):
                        self.edges.append({"u": u, "v": v, "type": "jeandel-cited",
                                           "xyz": [x, y, z],
                                           "transposed": transposed})

    def prune(self):
        """Drop Jeandel edges that are not needed to connect any class."""
        def connected(edges):
            uf = UF()
            for e in edges:
                uf.union(e["u"], e["v"])
            return all(len({uf.find(i) for i in cl}) == 1 for cl in self.classes)
        if not connected(self.edges):
            return
        for e in [e for e in reversed(self.edges) if "xyz" in e]:
            rest = [f for f in self.edges if f is not e]
            if connected(rest):
                self.edges = rest


def main():
    start = time.time()
    rs = factor_candidates()
    found = []
    if os.path.exists(FOUND):
        with open(FOUND, encoding="ascii") as f:
            found = json.load(f)["chains"]
    cases, counts, cited, unjoined, wider_used = [], {}, [], [], []
    n_vert = n_class = 0
    for t in range(1, T_MAX+1):
        for p in range(3*t+1, 4*t+1):
            case = Case(t, p)
            case.single_moves()
            case.printed()
            case.river_bridges()
            if case.split():
                wider_used.append((t, p))
                case.wider(rs)
            if case.split():
                case.stored(found)
            if case.split():
                case.jeandel()
                case.prune()
            for k in case.split():
                unjoined.append((t, p, [case.verts[i] for i in case.classes[k]]))
            for e in case.edges:
                counts[e["type"]] = counts.get(e["type"], 0) + 1
                if "xyz" in e:
                    cited.append((t, p, e["xyz"], e["transposed"]))
            n_vert += len(case.verts)
            n_class += len(case.classes)
            cases.append({"t": t, "p": p,
                          "vertices": [list(v) for v in case.verts],
                          "classes": case.classes, "edges": case.edges})
    data = json.dumps({"format": 1, "cases": cases},
                      separators=(",", ":")).encode("ascii")
    with open(CERT, "wb") as f:
        with gzip.GzipFile(filename="", mode="wb", fileobj=f, mtime=0) as g:
            g.write(data)
    print("values (t,p):", len(cases))
    print("vertices:", n_vert)
    print("classes:", n_class)
    print("edges by type:", dict(sorted(counts.items())))
    print("values needing the wider search:", wider_used)
    print("cited edges (t, p, (x,y,z), transposed):", len(cited))
    for c in cited:
        print("  ", c)
    print("values with a cited edge:", sorted({(c[0], c[1]) for c in cited}))
    print("classes left split:", len(unjoined))
    for u in unjoined:
        print("  ", u)
    print("seconds: %.1f" % (time.time() - start))


if __name__ == "__main__":
    main()
