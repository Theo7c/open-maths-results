#!/usr/bin/env python3
"""Stand-alone verifier for band_census_cert.json.gz.

Claim checked: for every 1 <= t <= 21 and 3t < p <= 4t, any two nonnegative
integer 2x2 matrices of trace t and determinant -p that are similar over Z are
strong shift equivalent over the nonnegative integers.

It shares no code with the builder. It lists the matrices itself, decides
similarity by classical number theory (not by walking the river), re-multiplies
every chain, and checks that every similarity class is connected. An edge
without a chain is a CITED edge: it is accepted only if its end points are the
matrices C, D of Jeandel, arXiv:2609.03567, Theorem 3, k = 3 (or both
transposes). Cited edges are counted and listed; PASS then holds modulo that
published theorem at the listed values.

Similarity test. Let D = t^2 + 4p.
  D not a square: M = [[a,b],[c,d]] corresponds to the form (c, d-a, -b) of
    discriminant D. M, N are conjugate under SL2(Z) exactly when the forms have
    the same cycle of reduced forms (Gauss). Conjugacy under GL2(Z) also allows
    one swap M -> PMP.
  D = s^2: M has integer eigenvalues, the larger one l = (t+s)/2. In a basis
    (v, w) of Z^2 with v a primitive eigenvector for l, M is
    [[l, k], [0, t-l]]; k is determined modulo s up to sign.

Exit code 0 and "PASS" if everything holds, otherwise 1 and "FAIL".
"""

import gzip
import json
import os
import sys
import time
from math import gcd, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_CERT = os.path.join(HERE, "band_census_cert.json.gz")
T_MAX = 21


class Bad(Exception):
    pass


def need(ok, message):
    if not ok:
        raise Bad(message)


def all_matrices(t, p):
    """Every nonnegative (a,b,c,d) with a+d = t and bc - ad = p."""
    found = []
    for a in range(t + 1):
        d = t - a
        n = a*d + p          # n > 0, so b and c are positive divisors of n
        for k in range(1, isqrt(n) + 1):
            if n % k == 0:
                for b in {k, n // k}:
                    found.append((a, b, n // b, d))
    return sorted(found)


# ---------------------------------------------------------------- similarity

def reduced_cycle(A, B, C, D):
    s = isqrt(D)

    def is_reduced(A, B):
        return 0 < B <= s and s - B + 1 <= 2*abs(A) <= s + B

    def rho(form):
        _, B, C = form
        m = 2*abs(C)
        low = -abs(C) + 1 if abs(C) > s else s - m + 1
        r = low + (-B - low) % m
        return (C, r, (r*r - D) // (4*C))

    form = (A, B, C)
    for _ in range(10000):
        if is_reduced(form[0], form[1]):
            break
        form = rho(form)
    need(is_reduced(form[0], form[1]), "reduction did not finish")
    cycle = [form]
    form = rho(form)
    while form != cycle[0]:
        need(len(cycle) < 100000, "cycle did not close")
        cycle.append(form)
        form = rho(form)
    return cycle


def class_keys(t, p, verts):
    """One key per matrix; equal keys exactly when similar over Z."""
    D = t*t + 4*p
    s = isqrt(D)
    keys = []
    if s*s == D:
        lam = (t + s) // 2
        for a, b, c, d in verts:
            g = gcd(b, lam - a)
            v0, v1 = b // g, (lam - a) // g
            # w with v0*w1 - v1*w0 = 1
            old_r, r, old_x, x, old_y, y = v0, v1, 1, 0, 0, 1
            while r:
                q = old_r // r
                old_r, r = r, old_r - q*r
                old_x, x = x, old_x - q*x
                old_y, y = y, old_y - q*y
            w0, w1 = -old_y * old_r, old_x * old_r
            need(abs(old_r) == 1 and v0*w1 - v1*w0 == 1, "basis")
            u0 = a*w0 + b*w1 - (t - lam)*w0
            u1 = c*w0 + d*w1 - (t - lam)*w1
            need(u0 % v0 == 0, "triangular form")
            k = u0 // v0
            need(u1 == k*v1, "triangular form")
            keys.append(min(k % s, -k % s))
        return keys
    cache = {}
    for a, b, c, d in verts:
        forms = [(c, d - a, -b), (b, a - d, -c)]      # M and PMP
        for f in forms:
            if f not in cache:
                cycle = reduced_cycle(*f, D)
                key = min(cycle)
                cache[f] = key
                for g in cycle:          # the whole cycle has the same key
                    cache[g] = key
        keys.append(min(cache[f] for f in forms))
    return keys


# ---------------------------------------------------------------- chains

def check_matrix(M):
    need(isinstance(M, list) and M, "not a matrix")
    width = len(M[0])
    need(width > 0, "empty row")
    for row in M:
        need(isinstance(row, list) and len(row) == width, "ragged matrix")
        for x in row:
            need(type(x) is int and x >= 0, "entry not a nonnegative integer")
    return len(M), width


def product(X, Y):
    return [[sum(X[i][k]*Y[k][j] for k in range(len(Y)))
             for j in range(len(Y[0]))] for i in range(len(X))]


def check_chain(start, end, chain):
    need(isinstance(chain, list) and chain, "empty chain")
    cur = start
    for pair in chain:
        need(len(pair) == 2, "not a factor pair")
        R, S = pair
        (r1, r2), (s1, s2) = check_matrix(R), check_matrix(S)
        need(r2 == s1 and s2 == r1, "shapes do not match")
        need(product(R, S) == cur, "R S differs from the current matrix")
        cur = product(S, R)
    need(cur == end, "chain does not reach the end matrix")


def square(v):
    return [[v[0], v[1]], [v[2], v[3]]]


def check_cited(t, u, v, edge):
    """Endpoints must be Jeandel's C, D (k = 3) or both transposes."""
    x, y, z = edge["xyz"]
    need(all(type(n) is int and n >= 0 for n in (x, y, z)), "bad x, y, z")
    C = (x+z, x+4*z, y+3*z, y+z)
    D = (x+z, (x+4*z)*(y+3*z), 1, y+z)
    Ct = (C[0], C[2], C[1], C[3])
    Dt = (D[0], D[2], D[1], D[3])
    need({u, v} in ({C, D}, {Ct, Dt}), "cited edge does not match C, D")


def main():
    start = time.time()
    path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_CERT
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt", encoding="ascii") as f:
        cert = json.load(f)

    errors = []
    cases = {}
    for case in cert["cases"]:
        key = (case["t"], case["p"])
        if key in cases:
            errors.append("duplicate case %s" % (key,))
        cases[key] = case

    wanted = [(t, p) for t in range(1, T_MAX+1) for p in range(3*t+1, 4*t+1)]
    if set(cases) - set(wanted):
        errors.append("unexpected cases in the certificate")

    n_vert = n_class = n_chain_pairs = 0
    types, cited, split = {}, [], []
    for t, p in wanted:
        verts = all_matrices(t, p)
        keys = class_keys(t, p, verts)
        classes = {}
        for v, k in zip(verts, keys):
            classes.setdefault(k, []).append(v)
        n_vert += len(verts)
        n_class += len(classes)

        parent = {v: v for v in verts}

        def find(v):
            while parent[v] != v:
                parent[v] = parent[parent[v]]
                v = parent[v]
            return v

        case = cases.get((t, p))
        if case is None:
            errors.append("missing case t=%d p=%d" % (t, p))
            continue
        listed = [tuple(v) for v in case["vertices"]]
        if sorted(listed) != verts:
            errors.append("vertex list differs at t=%d p=%d" % (t, p))
            continue
        for number, edge in enumerate(case["edges"]):
            try:
                i, j = edge["u"], edge["v"]
                need(type(i) is int and type(j) is int and 0 <= i < len(listed)
                     and 0 <= j < len(listed), "bad vertex index")
                u, v = listed[i], listed[j]
                if "chain" in edge:
                    check_chain(square(u), square(v), edge["chain"])
                    n_chain_pairs += len(edge["chain"])
                else:
                    check_cited(t, u, v, edge)
                    cited.append((t, p, tuple(edge["xyz"])))
            except (Bad, KeyError, TypeError, ValueError, IndexError) as exc:
                errors.append("t=%d p=%d edge %d: %s" % (t, p, number, exc))
                continue
            kind = ("explicit " if "chain" in edge else "cited ") + str(edge.get("type"))
            types[kind] = types.get(kind, 0) + 1
            parent[find(u)] = find(v)

        for members in classes.values():
            if len({find(v) for v in members}) > 1:
                split.append((t, p, members))

    print("values (t,p) checked:", len(wanted))
    print("matrices:", n_vert)
    print("similarity classes:", n_class)
    n_explicit = sum(n for k, n in types.items() if k.startswith("explicit"))
    print("edges: %d explicit, %d cited" % (n_explicit, len(cited)))
    for k in sorted(types):
        print("   %-28s %d" % (k, types[k]))
    print("factor pairs multiplied:", n_chain_pairs)
    print("cited edges (t, p, (x,y,z)):", cited if cited else "none")
    print("values resting on a cited edge:", sorted({(c[0], c[1]) for c in cited}))
    print("split classes:", len(split))
    for item in split[:50]:
        print("  ", item)
    print("errors:", len(errors))
    for e in errors[:50]:
        print("  ", e)
    print("seconds: %.1f" % (time.time() - start))
    if errors or split:
        print("FAIL")
        return 1
    note = " (%d edges cited, not explicit)" % len(cited) if cited else ""
    print("PASS: no class split for any t <= %d, 3t < p <= 4t%s" % (T_MAX, note))
    return 0


if __name__ == "__main__":
    sys.exit(main())
