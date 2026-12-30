"""Direct check over F_3: dim of commutative 2-cocycles vs symmetric invariant forms.
Full linear systems on all basis triples; uses no weight grading, so it is independent of PROOF.md.
Chevalley Z-forms: simply laced via the bimultiplicative sign; others by folding (A_{2n-1}->C_n,
D_{n+1}->B_n, D4->G2, E6->F4). Usage: python check.py TYPE...   e.g. A2 B2 G2 A2/Z A2ad G2/I
/Z: quotient by centre; /I: quotient by the short-root ideal (G2); ad: coweight Cartan (simply laced)."""
import itertools, random, sys, time
P = 3

def edges(t, n):
    if t == 'A': return [(i, i+1) for i in range(n-1)]
    if t == 'D': return [(i, i+1) for i in range(n-2)] + [(n-3, n-1)]
    if t == 'E': return [(0, 2), (2, 3), (1, 3), (3, 4)] + [(i, i+1) for i in range(4, n-1)]

def simply_laced(t, n, orient, ad=False):
    E = edges(t, n); C = [[2*(i == j) for j in range(n)] for i in range(n)]
    for i, j in E: C[i][j] = C[j][i] = -1
    ip = lambda a, b: sum(a[i]*C[i][j]*b[j] for i in range(n) for j in range(n) if a[i] and b[j])
    # eps(a,b) = (-1)^(sum a_i b_i + sum over oriented edges i->j of a_i b_j)
    O = [e if orient(e) else e[::-1] for e in E]
    eps = lambda a, b: -1 if (sum(x*y for x, y in zip(a, b)) + sum(a[i]*b[j] for i, j in O)) % 2 else 1
    S = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    R = set(S); new = list(S)
    while new:
        nxt = []
        for r in new:
            for s in S:
                k = ip(r, s); q = tuple(x-k*y for x, y in zip(r, s))
                if q not in R: R.add(q); nxt.append(q)
        new = nxt
    def br(x, y):  # x, y in ('h', i) or root tuples; returns dict
        hx, hy = x[0] == 'h', y[0] == 'h'
        if hx and hy: return {}
        if hx:
            c = y[x[1]] if ad else sum(C[x[1]][j]*y[j] for j in range(n))
            return {y: c} if c else {}
        if hy: return {k: -v for k, v in br(y, x).items()}
        s = tuple(a+b for a, b in zip(x, y))
        if not any(s):
            v = [sum(C[i][j]*x[j] for j in range(n)) for i in range(n)] if ad else x
            return {('h', i): eps(x, y)*v[i] for i in range(n) if v[i]}
        return {s: eps(x, y)} if s in R else {}
    return [('h', i) for i in range(n)] + sorted(R), br

def folded(t, n, perm, orient):
    B, br = simply_laced(t, n, orient)
    act = lambda b: ('h', perm[b[1]]) if b[0] == 'h' else tuple(b[perm.index(i)] for i in range(n))
    seen, orb = set(), []
    for b in B:
        if b in seen: continue
        o = [b]
        while act(o[-1]) != b: o.append(act(o[-1]))
        seen.update(o); orb.append(o)
    rep = {o[0]: k for k, o in enumerate(orb)}
    def table(i, j):
        r = {}
        for x in orb[i]:
            for y in orb[j]:
                for k, v in br(x, y).items(): r[k] = r.get(k, 0)+v
        for o in orb: assert len({r.get(b, 0) for b in o}) == 1   # result is fixed by the automorphism
        return {rep[b]: v for b, v in r.items() if b in rep and v}
    short = [k for k, o in enumerate(orb) if len(o) > 1]
    return len(orb), table, short

def build(name):
    ad = name.endswith('ad'); core = name.replace('ad', '').split('/')[0]
    t, n = core[0], int(core[1:]); short = []
    if t in 'ADE':
        B, br = simply_laced(t, n, lambda e: True, ad); ix = {b: i for i, b in enumerate(B)}
        N = len(B); f = lambda i, j: {ix[k]: v for k, v in br(B[i], B[j]).items()}
    elif t == 'C': N, f, short = folded('A', 2*n-1, [2*n-2-i for i in range(2*n-1)], lambda e: e[1] <= n-1)
    elif t == 'B':
        m = n+1
        if m == 3: N, f, short = folded('A', 3, [2, 1, 0], lambda e: e[1] <= 1)
        else: N, f, short = folded('D', m, list(range(m-2))+[m-1, m-2], lambda e: True)
    elif t == 'G': N, f, short = folded('D', 4, [2, 1, 3, 0], lambda e: e[0] == 1)
    elif t == 'F': N, f, short = folded('E', 6, [5, 1, 4, 3, 2, 0], lambda e: e in [(0, 2), (2, 3), (1, 3)])
    T = {}
    for i in range(N):
        for j in range(i+1, N):
            v = f(i, j); T[i, j] = v; T[j, i] = {k: -c for k, c in v.items()}
        T[i, i] = {}
    return N, T, short

def jacobi(N, T, cap=60000):
    tr = list(itertools.combinations(range(N), 3))
    if len(tr) > cap: tr = random.Random(1).sample(tr, cap)
    for x, y, z in tr:
        r = {}
        for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
            for k, v in T[a, b].items():
                for l, w in T[k, c].items(): r[l] = r.get(l, 0)+v*w
        assert not any(r.values()), (x, y, z)          # over Z, not only mod 3
    return len(tr)

class Elim:
    def __init__(s): s.p = {}
    def add(s, r):
        r = {k: v % P for k, v in r.items() if v % P}
        while r:
            k = min(r); q = s.p.get(k)
            if q is None:
                c = pow(r[k], -1, P); s.p[k] = {a: v*c % P for a, v in r.items()}; return
            c = r[k]
            for a, v in q.items():
                w = (r.get(a, 0)-c*v) % P
                if w: r[a] = w
                else: r.pop(a, None)

def kernel(rows, n):
    e = Elim()
    for r in rows: e.add(r)
    out = []
    for f in (i for i in range(n) if i not in e.p):
        v = {f: 1}
        for k in sorted(e.p, reverse=True):
            c = -sum(a*v.get(j, 0) for j, a in e.p[k].items() if j != k) % P
            if c: v[k] = c
        out.append(v)
    return out

def run(name):
    t0 = time.time(); N, T, short = build(name); nj = jacobi(N, T)
    ideal = []
    if name.endswith('/Z'):
        ideal = kernel([{x: T[x, y].get(k, 0) for x in range(N)} for y in range(N) for k in range(N)
                        if any(T[x, y].get(k, 0) % P for x in range(N))], N)
    if name.endswith('/I'): ideal = [{k: 1} for k in short]
    var = lambda i, j: (min(i, j), max(i, j))
    base = Elim(); 
    kill = []
    for v in ideal:
        for y in range(N):
            r = {}
            for k, c in v.items(): r[var(k, y)] = r.get(var(k, y), 0)+c
            kill.append(r)
    Z, I = Elim(), Elim()
    for r in kill: Z.add(r); I.add(r)
    def term(r, a, b, c, s):
        for k, v in T[a, b].items(): r[var(k, c)] = r.get(var(k, c), 0)+s*v
    for x, y, z in itertools.combinations(range(N), 3):   # d is alternating, so distinct triples suffice
        r = {}; term(r, x, y, z, 1); term(r, z, x, y, 1); term(r, y, z, x, 1); Z.add(r)
    for u in range(N):
        for x in range(N):
            for y in range(x, N):
                r = {}; term(r, u, x, y, 1); term(r, u, y, x, 1); I.add(r)
    tot = N*(N+1)//2
    print(f"{name}: dim L={N}, ideal={len(ideal)}, Jacobi triples={nj}, dim Z={tot-len(Z.p)}, "
          f"dim B={tot-len(I.p)}, {time.time()-t0:.1f}s", flush=True)

for a in sys.argv[1:]: run(a)
