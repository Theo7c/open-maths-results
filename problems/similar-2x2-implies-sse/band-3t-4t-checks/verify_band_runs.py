#!/usr/bin/env python3
"""Check sections 4.1, 4.2, 5.1, 5.2, 5.3 and Theorem 1 of the note.

"Similar implies strong shift equivalent for 2x2 matrices with 3t < -det <= 4t".
Everything here is written from the rules and tables printed in that note.

Part 1  runs and words (22 <= t <= 60, all 3t < p <= 4t): every maximal run of
        matrices with a negative diagonal entry is found by listing all matrices
        with positive off-diagonals. Each must be a single gap (5.1) or, up to
        swap and transpose, one of the runs in the table of 5.2, with the
        printed word and end matrix.
Part 2  bridges (same range): the factors named in 5.3 and 5.1 are built and
        multiplied. Then every similarity class of nonnegative matrices must be
        connected. The only cited edge is Jeandel's C ~ D at e = 5.
Part 3  Theorem F on a bounded grid, as explicit chains (swap + ten moves).
Also    Theorem 1 as an explicit chain for 8 <= t <= 200.

Standard library only, one process. The list of nonnegative matrices and the
similarity test are taken from verify_band_census.py, next to this file.
"""

import sys
import time
from math import isqrt
from operator import mul as times

from verify_band_census import all_matrices, class_keys

T_LO, T_HI = 22, 60
GRID_M, GRID_N_H, GRID_B, GRID_Q = 4, 5, 24, 12


class Bad(Exception):
    pass


def need(ok, what):
    if not ok:
        raise Bad(what)


# ---------------------------------------------------------------- matrices

def mul(X, Y):
    if len(Y) == 2 and len(Y[0]) == 2 and len(X[0]) == 2:
        (e, f), (g, h) = Y
        return tuple([(a*e + b*g, a*f + b*h) for a, b in X])
    cols = tuple(zip(*Y))
    return tuple([tuple([sum(map(times, r, c)) for c in cols]) for r in X])


def T_(M):
    return tuple(zip(*M))


P = ((0, 1), (1, 0))
I2 = ((1, 0), (0, 1))
U = ((1, 1), (0, 1))
L = ((1, 0), (1, 1))
Ui = ((1, -1), (0, 1))
Li = ((1, 0), (-1, 1))


def conj(E, Ei, M):
    return mul(mul(E, M), Ei)


def swapped(M):
    return conj(P, P, M)


def inv2(W):
    (a, b), (c, d) = W
    need(a*d - b*c == 1, "det W")
    return ((d, -b), (-c, a))


def nonneg(M):
    return all(x >= 0 for r in M for x in r)


def check_chain(start, chain, end):
    cur = start
    for R, S in chain:
        need(nonneg(R) and nonneg(S), "negative factor entry")
        need(len(R[0]) == len(S) and len(S[0]) == len(R), "shape")
        need(mul(R, S) == cur, "R S is not the current matrix")
        cur = mul(S, R)
    need(cur == end, "chain ends at the wrong matrix")
    return chain


def transpose_chain(chain):
    return [(T_(S), T_(R)) for R, S in chain]


def swap_move(A):
    return (mul(A, P), P)


def shear_move(A, B):
    """One move between nonnegative A and B = E A E^-1 with E = U or L."""
    for E, Ei in ((U, Ui), (L, Li)):
        R = mul(A, Ei)                           # B = E A E^-1
        if mul(E, R) == B:
            return check_chain(A, [(R, E)], B)
        R = mul(B, Ei)                           # A = E B E^-1
        if mul(E, R) == A:
            return check_chain(A, [(E, R)], B)
    raise Bad("not neighbours")


# ---------------------------------------------------------------- section 4.1

def b1neg(T, W):
    """Three moves X = TW ~ Y = WT, factors as printed in 4.1."""
    (mn, B), (Q, H) = T
    (al, be), (ga, et) = W
    n = -mn
    need(n >= 1 and B > 0 and Q > 0 and H >= 0 and mn*H - B*Q < 0, "4.1: T")
    need(nonneg(W) and al*et - be*ga == 1 and be > 0, "4.1: W")
    X, Y = mul(T, W), mul(W, T)
    need(nonneg(X) and nonneg(Y), "4.1: X or Y negative")
    (a, b), (c, d) = X
    j = -((-n*al) // be)
    R1 = ((0, 0, 1), (1, j, 0))
    S1 = ((c - j*al, d - j*be), (al, be), (a, b))
    E = ((1, 0, 0), (0, 1, 0), (0, n, 1))
    Ei = ((1, 0, 0), (0, 1, 0), (0, -n, 1))
    R2 = mul(mul(S1, R1), Ei)
    R3 = mul(mul(E, S1), inv2(W))
    S3 = mul(mul(W, R1), Ei)
    return check_chain(X, [(R1, S1), (R2, E), (R3, S3)], Y)


# ---------------------------------------------------------------- section 4.2

# the factor table of 4.2; a row is "R ; S", matrix rows are split by "/"
TEN_STEPS = [
    "0,0,1/1,m,0 ; N*s2,P2/N*(s1+s2),P1+P2/N*s3,P3",
    "0,1,0/1,1,0/0,0,1 ; P1,m*P1,N*s1/P2,m*P2,N*s2/P3,m*P3,N*s3",
    "N*U1,N*V1,m*P1,(m+1)*P1/N*U2,N*V2,m*P2,(m+1)*P2/N*U3,N*V3,m*P3,(m+1)*P3"
    " ; 0,0,1/0,0,1/1,0,0/0,1,0",
    "y3,N*U3,m*P3,V3/y3,N*U3,m*P3,V3/y1,N*U1,m*P1,V1/y2,N*U2,m*P2,V2"
    " ; 0,0,0,1/1,0,0,0/0,0,1,0/0,N,0,1",
    "x2,y2,U2,V2/x3,y3,U3,V3/x1,y1,U1,V1/N*x3+x2,N*y3+y2,N*U3+U2,N*V3+V2"
    " ; 0,0,1,0/1,0,0,0/0,N,1,0/0,0,0,1",
    "y1,U1,b1,x1/y2,U2,b2,x2/N*y3+y1,N*U3+U1,N*b3+b1,N*x3+x1/"
    "N*y3+y2,N*U3+U2,N*b3+b2,N*x3+x2 ; 0,1,0,0/0,0,1,0/0,0,0,1/1,0,0,1",
    "a2,U2,b2,x2/N*a3+a1,N*U3+U1,N*b3+b1,N*x3+x1/N*a3+a2,N*U3+U2,N*b3+b2,N*x3+x2/"
    "N*a3+a1+a2,N*U3+U1+U2,N*b3+b1+b2,N*x3+x1+x2 ; 1,0,0,0/1,1,0,0/0,0,1,0/0,0,0,1",
    "1,0,0/0,1,0/0,0,1/0,1,0 ; a2,U2,b2,x2/"
    "N*a3+a1+a2,N*U3+U1+U2,N*b3+b1+b2,N*x3+x1+x2/N*a3+a2,N*U3+U2,N*b3+b2,N*x3+x2",
    "b2,m*b2,a2/N*b3+b1+b2,m*(N*b3+b1+b2),N*a3+a1+a2/N*b3+b2,m*(N*b3+b2),N*a3+a2"
    " ; 0,0,1/0,1,0/1,m,0",
    "N*a3+a2,N*b3+b2/N*a3+a1+a2,N*b3+b1+b2/"
    "m*(N*a3+a1+a2)+a2,m*(N*b3+b1+b2)+b2 ; 0,0,1/1,m,0",
]
TEN_CODE = [[[compile("(%s,)" % row, "4.2", "eval") for row in part.split("/")]
             for part in line.split(";")[0:2]] for line in
            (s.replace(" ; ", ";") for s in TEN_STEPS)]


def ten_step(m, N, a, b):
    """A = MK ~ B = KM in ten moves (4.2)."""
    v = {"m": m, "N": N}
    for i in (1, 2, 3):
        ai, bi = a[i-1], b[i-1]
        Pi, si = ai + bi, m*ai + (m+1)*bi
        need(Pi >= 0 and 0 <= si <= (2*m+1)*Pi, "4.2 condition 3")
        Ui_ = min(si, m*Pi)
        v.update({"a%d" % i: ai, "b%d" % i: bi, "P%d" % i: Pi, "s%d" % i: si,
                  "U%d" % i: Ui_, "V%d" % i: si - Ui_,
                  "x%d" % i: m*Pi - Ui_, "y%d" % i: (m+1)*Pi - (si - Ui_)})
    (a1, a2, a3), (b1, b2, b3) = a, b
    need(min(a2, b1, b2) >= 0, "4.2 condition 1")
    need(min(N*a3+a1, N*a3+a2, N*b3+b1, N*b3+b2) >= 0, "4.2 condition 2")
    M = ((a3, b3), (m*a1 + (m+1)*a2, m*b1 + (m+1)*b2))
    K = ((N*m, 1), (N*(m+1), 1))
    chain = [tuple(tuple(eval(row, {"__builtins__": {}}, v) for row in part)
                   for part in step) for step in TEN_CODE]
    return check_chain(mul(M, K), chain, mul(K, M))


def theorem_F(m, T, W, h, b1, b2, q):
    """X = TW ~ Y = WT: one swap and ten moves."""
    (mn, B), (Q, mH) = T
    n, H = -mn, -mH
    need(W == ((1, m), (1, m+1)), "Theorem F: W")
    need(min(m, n, H, B, Q) > 0 and m*Q >= (m+1)*H, "Theorem F: T")
    need(min(h, b1, b2) >= 0 and 1 <= q <= Q and m*q == n + (m+1)*h,
         "Theorem F: h, q")
    need(m*b1 + (m+1)*b2 == B and b2 >= H and b1 >= H and m*b1 >= (m+1)*q,
         "Theorem F: b1, b2")
    X, Y = mul(T, W), mul(W, T)
    ten = ten_step(m, 1, (-q, h, Q), (b1, b2, -H))
    return check_chain(X, [swap_move(X)] + ten, Y)


# ---------------------------------------------------------------- Theorem 1

def theorem1(t):
    text = [
        "0,1/1,t ; 3*t+7,0/0,1",
        "0,4,3*t-9/1,1,t-4 ; 1,0/0,4/0,1",
        "1,0,0/1,1,0/0,0,1 ; 0,4,3*t-9/4,0,t-7/1,1,t-4",
        "1,0,2/0,1,0/0,0,1 ; 0,2,t-1/4,0,t-7/2,1,t-4",
        "0,0,2,t-1/4,2,0,t-3/2,1,1,t-2 ; 1,0,0/0,0,2/0,1,0/0,0,1",
        "1,0,0/1,1,0/0,1,0/0,0,1 ; 0,0,2,t-1/4,2,0,t-3/2,1,1,t-2",
        "1,0,3/1,2,1/1,1,2 ; 0,2,t-4/3,0,0/0,0,1",
        "1,1,0/0,1,0/0,0,1 ; t-5,t,2*t-15/3,0,9/1,1,2",
        "1,0,0/0,1,1/0,0,1 ; t-5,2*t-5,2*t-15/2,1,7/1,2,2",
        "t-5,2*t-5/2,1/1,2 ; 1,0,4/0,1,0",
        "0,1/1,0 ; 2,1/t-1,2*t+3",
    ]
    chain = [tuple(tuple(eval("(%s,)" % r, {"__builtins__": {}}, {"t": t})
                         for r in part.split("/")) for part in line.split(" ; "))
             for line in text]
    K0 = ((0, 1), (3*t+7, t))
    return check_chain(K0, chain, ((1, 2), (2*t+3, t-1)))


# ---------------------------------------------------------------- section 5.2

def delta(M):
    (a, b), (c, d) = M
    return c - d + a - b


def step(M):
    """One forward step: (letter, matrix), or None at a lake."""
    (a, b), (c, d) = M
    dl = c - d + a - b
    if dl < 0:                                   # U M U^-1
        return "U", ((a + c, b + d - a - c), (c, d - c))
    if dl > 0:                                   # L M L^-1
        return "L", ((a - b, b), (c + a - d - b, d + b))
    return None


def bad(M):
    return M[0][0] < 0 or M[1][1] < 0


def walk(start, word):
    """The matrices after each letter; the letters must obey the sign rule."""
    path = [start]
    for letter in word:
        got = step(path[-1])
        need(got is not None and got[0] == letter,
             "word %s does not follow the sign rule" % word)
        path.append(got[1])
    return path


def table_rows(t, p):
    """The runs listed in 5.2 for this (t, p): (from, word, end or None)."""
    e = p - 3*t
    K0 = ((0, 1), (p, t))
    R0 = ((1, 2), ((p+t-1)//2, t-1)) if (p+t-1) % 2 == 0 else None
    u = p - 3*t - 9
    v = u // 2
    Y2 = ((p-2*t-6, 3*t+9-p), (p-2*t-4, 3*t+6-p))
    Zu = ((u-3, t+7-u), (u, t+3-u))
    Zv = ((v-3, t+8-v), (v, t+3-v))
    K0T, PK0TP = T_(K0), swapped(T_(K0))
    R0T = T_(R0) if R0 else None
    PR0TP = swapped(R0T) if R0 else None
    rows = []

    def k(word, end):
        rows.append(("K0", K0, word, end))

    def r(word, end):
        if R0 and e >= 5:
            rows.append(("R0", R0, word, end))

    if 1 <= e <= 6:
        k("LLU", Y2)
        if e == 5:
            r("LUL", PR0TP)
    elif e == 7:
        k("LLUL", PR0TP)
        r("LULL", PK0TP)
    elif e == 8:
        k("LLULL", PK0TP)
    elif e == 9:
        k("LL", None)
        r("L", None)
    elif e == 10:
        k("LLLUUU", K0T)
    elif e == 11:
        k("LLLUU", R0T)
        r("LLUUU", K0T)
    elif e == 13:
        k("LLLU", Zu)
        r("LLUU", R0T)
    else:
        k("LLLU", Zu)
        if e % 2 and e >= 15:
            r("LLU", Zv)
    return rows


def strict(t, p):
    """All integer matrices with trace t, det -p, b > 0 and c > 0."""
    out = []
    r = isqrt(t*t + 4*p)
    for a in range((t - r)//2 - 1, (t + r)//2 + 2):
        n = a*(t - a) + p
        if n <= 0:
            continue
        for k in range(1, isqrt(n) + 1):
            if n % k == 0:
                for b in {k, n // k}:
                    out.append(((a, b), (n // b, t - a)))
    return out


def maximal_runs(t, p):
    """[(set of bad matrices, list of nonnegative neighbours)] and the
    pairs of neighbouring nonnegative matrices."""
    nodes = strict(t, p)
    known = set(nodes)
    near = {M: [] for M in nodes}
    for M in nodes:
        got = step(M)
        if got:
            need(got[1] in known, "step leaves the list")
            near[M].append(got[1])
            near[got[1]].append(M)
    done, runs = set(), []
    for M in nodes:
        if bad(M) and M not in done:
            comp, ends, todo = set(), [], [M]
            done.add(M)
            while todo:
                N = todo.pop()
                comp.add(N)
                for Q in near[N]:
                    if not bad(Q):
                        ends.append(Q)
                    elif Q not in done:
                        done.add(Q)
                        todo.append(Q)
            runs.append((comp, ends))
    plain = [(M, Q) for M in nodes if not bad(M) for Q in near[M] if not bad(Q)]
    return runs, plain


def single_gap(t, comp):
    """If the run is a single gap of 5.1, return (G, k, b, c) with G[0][0] = -k."""
    if len(comp) != 1:
        return None
    G = next(iter(comp))
    if G[0][0] >= 0:
        G = swapped(G)
    (mk, b), (c, d) = G
    k = -mk
    lo, hi = sorted((b, c))
    if k >= 1 and d == t + k and k <= lo <= hi <= t + k:
        return G, k, b, c
    return None


# ---------------------------------------------------------------- sections 5.1, 5.3

def single_gap_bridge(t, G, k, b, c, count):
    """X = L^-1 G L ~ Y = U G U^-1."""
    transposed = b > c
    if transposed:
        G, b, c = T_(G), c, b
    X, Y = conj(Li, L, G), conj(U, Ui, G)
    W = ((2, 1), (1, 1))
    T = ((-k, b+k), (c+k, t-b-c))
    need(mul(T, W) == X and mul(W, T) == Y, "5.1: middle matrix")
    if b + c <= t:
        count["single gap, 4.1"] += 1
        chain = b1neg(T, W)
    else:
        need(c >= 2*k and 2*t >= k + 2*b + c, "5.1: F1 test fails")
        count["single gap, F1"] += 1
        n = b + c - t
        PT, PW = swapped(T), swapped(W)
        need(PT == ((-n, c+k), (b+k, -k)), "5.1: sign pattern")
        inner = theorem_F(1, PT, PW, 0, c+k - 2*k, k, n)
        chain = ([swap_move(X)] + inner + [swap_move(swapped(Y))])
        check_chain(X, chain, Y)
    if transposed:
        return T_(X), T_(Y), transpose_chain(chain)
    return X, Y, chain


def listed_bridges(t, p, count):
    """The bridges of 5.3 for this (t, p): [(start, end, chain or None)]."""
    e = p - 3*t
    K0 = ((0, 1), (p, t))
    K0T = T_(K0)
    out = []

    def add(x, chain, y):
        if chain is not None:
            check_chain(x, chain, y)
        out.append((x, y, chain))

    k0_k0t = [(((0, 1), (1, t)), ((p, 0), (0, 1)))]
    add(K0, k0_k0t, K0T)
    R0 = ((1, 2), ((p+t-1)//2, t-1)) if (p+t-1) % 2 == 0 else None

    def bridge_run(T, W, x, y):
        X, Y = mul(T, W), mul(W, T)
        need({X, Y} == {x, y}, "5.3: middle matrix does not give the run ends")
        add(X, b1neg(T, W), Y)

    if e in (1, 2, 3, 4, 6):
        q = {1: 2, 2: 1, 3: 3, 4: 2, 6: 3}[e]
        need((2*q - e) % 3 == 0, "5.3: h")
        h = (2*q - e) // 3
        b2 = 2 if (t+e) % 2 == 0 else 3
        b1 = (t + e - 3*b2) // 2
        T, W = ((-e, t+e), (3, -2)), ((1, 2), (1, 3))
        Y2 = walk(K0, "LLU")[-1]
        need({mul(T, W), mul(W, T)} == {swapped(K0), swapped(Y2)},
             "5.3: P K0 P, P Y2 P")
        add(mul(T, W), theorem_F(2, T, W, h, b1, b2, q), mul(W, T))
        count["Theorem F, m = 2"] += 1
    elif e == 5:
        Y2 = walk(K0, "LLU")[-1]
        need(Y2 == ((t-1, 4), (t+1, 1)), "5.3: Y2")
        x, y, z = 0, t-2, 1
        C = ((x+z, x+4*z), (y+3*z, y+z))
        D = ((x+z, (x+4*z)*(y+3*z)), (1, y+z))
        need(C == ((1, 4), (t+1, t-1)) and D == ((1, 4*t+4), (1, t-1)), "C, D")
        need(swapped(Y2) == T_(C), "5.3: P Y2 P = C^T")
        need(T_(D) == conj(Li, L, K0), "5.3: D^T = L^-1 K0 L")
        add(Y2, [swap_move(Y2)], T_(C))
        add(T_(C), None, T_(D))             # cited: Jeandel, Theorem 3, k = 3
        add(T_(D), shear_move(T_(D), K0), K0)
        count["Jeandel C ~ D (cited)"] += 1
    elif e == 7:
        R0T = T_(R0)
        if t % 2:
            move = [(((0, 1), (2, 1)), ((p//2, (t-1)//2), (0, 1)))]
            add(K0, move, swapped(R0))
            add(K0T, transpose_chain(move), T_(swapped(R0)))
            count["one move K0 ~ P R0 P"] += 1
        chain = theorem1(t)                  # K0 ~ R0
        add(K0, chain, R0)
        add(K0T, transpose_chain(chain), R0T)
        add(R0T, [swap_move(R0T)], swapped(R0T))
        add(K0T, [swap_move(K0T)], swapped(K0T))
        count["Theorem 1"] += 1
    elif e == 11:
        T, W = ((-3, 7), (11, t-22)), ((7, 2), (3, 1))
        bridge_run(T, W, K0, T_(R0))
        # the R0 run is the transpose of the K0 run
        need(walk(R0, "LLUUU")[-1] == K0T, "5.3: e = 11 row")
        count["4.1, e = 11"] += 1
    elif e >= 12:
        end = walk(K0, "LLLU")[-1]
        T, W = ((-3, 4), (p-3*t, 4*t-p)), ((4, 1), (3, 1))
        bridge_run(T, W, K0, end)
        count["4.1, from K0"] += 1
        if R0 and e == 13:
            T, W = ((-3, 8), (8, t-17)), ((5, 2), (2, 1))
            bridge_run(T, W, R0, walk(R0, "LLUU")[-1])
            count["4.1, e = 13 from R0"] += 1
        elif R0 and e >= 15:
            r = (p+t-1)//2
            need((5*t-5-p) % 2 == 0, "5.3: parity")
            T, W = ((-3, 5), (r-2*t+2, (5*t-5-p)//2)), ((3, 1), (2, 1))
            need(r-2*t+2 == (e+3)//2, "5.3: entry (e+3)/2")
            bridge_run(T, W, R0, walk(R0, "LLU")[-1])
            count["4.1, odd e >= 15 from R0"] += 1
    return out


# ---------------------------------------------------------------- one (t, p)

def images(M):
    return [M, swapped(M), T_(M), swapped(T_(M))]


def check_value(t, p, count):
    e = p - 3*t
    D = t*t + 4*p
    need((isqrt(D)**2 == D) == (e == 9), "square discriminant outside e = 9")
    runs, plain = maximal_runs(t, p)

    # part 1: the table of 5.2
    listed = []
    for name, start, word, end in table_rows(t, p):
        path = walk(start, word)
        need(all(bad(M) for M in path[1:-1]) and not bad(path[0]),
             "5.2: %s %s is not a bad run" % (name, word))
        if end is None:
            need(bad(path[-1]) and delta(path[-1]) == 0,
                 "5.2: %s %s does not reach a lake" % (name, word))
            listed.append(frozenset(path[1:]))
        else:
            need(path[-1] == end and not bad(end),
                 "5.2: %s %s ends elsewhere" % (name, word))
            listed.append(frozenset(path[1:-1]))
        count["table words"] += 1
    images_of_listed = [frozenset(images(M)[i] for M in run)
                        for run in listed for i in range(4)]
    seen = set()
    gaps = []
    for comp, ends in runs:
        count["maximal runs"] += 1
        hit = [i for i, run in enumerate(images_of_listed) if run == comp]
        if hit:
            count["runs in the table"] += 1
            seen.update(i // 4 for i in hit)
            if e == 9:
                need(len(ends) <= 1, "e = 9: a listed tail separates matrices")
        else:
            gap = single_gap(t, comp)
            need(gap is not None, "run neither listed nor a single gap: %s"
                 % sorted(comp))
            count["single gaps"] += 1
            gaps.append(gap)
    need(len(seen) == len(listed), "5.2: a listed run is not a maximal run")

    # part 2: explicit bridges, then connectivity
    verts = [((a, b), (c, d)) for a, b, c, d in all_matrices(t, p)]
    keys = class_keys(t, p, all_matrices(t, p))
    parent = {M: M for M in verts}

    def find(M):
        while parent[M] != M:
            parent[M] = parent[parent[M]]
            M = parent[M]
        return M

    def join(x, y):
        need(x in parent and y in parent, "bridge end is not nonnegative")
        parent[find(x)] = find(y)

    for M in verts:                                    # swaps
        check_chain(M, [swap_move(M)], swapped(M))
        join(M, swapped(M))
    for M, N in plain:                                 # river neighbours
        shear_move(M, N)
        join(M, N)
        count["river moves"] += 1
    bridges = listed_bridges(t, p, count)
    bridges += [single_gap_bridge(t, *gap, count) for gap in gaps]
    for x, y, chain in bridges:
        join(x, y)
        # the same bridge holds for the swapped and transposed matrices
        join(swapped(x), swapped(y))
        join(T_(x), T_(y))
        join(swapped(T_(x)), swapped(T_(y)))
        if chain is not None:
            check_chain(T_(x), transpose_chain(chain), T_(y))
            count["explicit bridges"] += 1
    groups = {}
    for M, key in zip(verts, keys):
        groups.setdefault(key, set()).add(find(M))
    need(all(len(g) == 1 for g in groups.values()), "a similarity class is split")
    count["matrices"] += len(verts)
    count["classes"] += len(groups)


# ---------------------------------------------------------------- Theorem F grid

def theorem_F_grid():
    tuples = chains = 0
    for m in range(1, GRID_M+1):
        W = ((1, m), (1, m+1))
        for n in range(1, GRID_N_H+1):
            for H in range(1, GRID_N_H+1):
                for Q in range(1, GRID_Q+1):
                    if m*Q < (m+1)*H:
                        continue
                    # h and q with m q = n + (m+1) h and q <= Q
                    qs = [(h, (n + (m+1)*h)//m) for h in range(0, m*Q//(m+1) + 1)
                          if (n + (m+1)*h) % m == 0 and (n + (m+1)*h)//m <= Q]
                    for B in range(1, GRID_B+1):
                        found = False
                        for h, q in qs:
                            for b2 in range(H, B//(m+1) + 1):
                                if (B - (m+1)*b2) % m:
                                    continue
                                b1 = (B - (m+1)*b2) // m
                                if b1 >= H and m*b1 >= (m+1)*q:
                                    theorem_F(m, ((-n, B), (Q, -H)), W,
                                              h, b1, b2, q)
                                    chains += 1
                                    found = True
                        tuples += found
    return tuples, chains


def main():
    start = time.time()
    count = {key: 0 for key in (
        "values", "maximal runs", "runs in the table", "single gaps",
        "table words", "matrices", "classes", "river moves",
        "explicit bridges", "single gap, 4.1", "single gap, F1",
        "Theorem F, m = 2", "Jeandel C ~ D (cited)", "one move K0 ~ P R0 P",
        "Theorem 1", "4.1, e = 11", "4.1, from K0", "4.1, e = 13 from R0",
        "4.1, odd e >= 15 from R0")}
    errors = []
    for t in range(T_LO, T_HI+1):
        for p in range(3*t+1, 4*t+1):
            count["values"] += 1
            try:
                check_value(t, p, count)
            except Bad as exc:
                errors.append("t=%d p=%d: %s" % (t, p, exc))
    print("runs, words and bridges for %d <= t <= %d, 3t < p <= 4t" % (T_LO, T_HI))
    for key, value in count.items():
        print("   %-28s %d" % (key, value))
    try:
        for t in range(8, 201):
            theorem1(t)
        print("Theorem 1 chains checked, 8 <= t <= 200: %d" % len(range(8, 201)))
    except Bad as exc:
        errors.append("Theorem 1: %s" % exc)
    try:
        tuples, chains = theorem_F_grid()
        print("Theorem F grid (m <= %d, n, H <= %d, B <= %d, Q <= %d):"
              % (GRID_M, GRID_N_H, GRID_B, GRID_Q))
        print("   %d admissible (m,n,H,B,Q), %d explicit ten-step chains"
              % (tuples, chains))
    except Bad as exc:
        errors.append("Theorem F grid: %s" % exc)
    print("errors:", len(errors))
    for e in errors[:40]:
        print("  ", e)
    print("seconds: %.1f" % (time.time() - start))
    print("FAIL" if errors else "PASS (Jeandel C ~ D at e = 5 is cited)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
