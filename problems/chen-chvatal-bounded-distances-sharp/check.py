"""Deterministic diagnostics for the local arguments of PROOF.md.

Run with Python 3.10 or newer. All metric and line calculations use integers.
One representative of each vertex relabelling suffices in the small exhaustive
runs. For every space, line equality is computed in the whole original space.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

stats = Counter()
rng = Random(123043)


def matrix(n, values):
    d = [[0] * n for _ in range(n)]
    for (x, y), v in zip(combinations(range(n), 2), values, strict=True):
        d[x][y] = d[y][x] = v
    return d


def metric(d):
    return all(2 * max(t) <= sum(t)
               for a, b, c in combinations(range(len(d)), 3)
               for t in [(d[a][b], d[a][c], d[b][c])])


def small(n, maximum):
    pairs = list(combinations(range(n), 2))
    perms = [tuple(pairs.index(tuple(sorted((p[a], p[b])))) for a, b in pairs)
             for p in permutations(range(n))]
    counts = Counter()
    for v in product(range(1, maximum + 1), repeat=len(pairs)):
        # The first edge of a lexicographically least representative is minimal.
        if v[0] > min(v):
            continue
        if any(tuple(v[j] for j in p) < v for p in perms[1:]):
            continue
        d = matrix(n, v)
        if metric(d):
            counts["up to relabelling"] += 1
            counts["labelled"] += len({tuple(v[j] for j in p) for p in perms})
            verify(d, maximum // 2)
    print(f"n={n}, distances 1..{maximum}", dict(counts))


def verify(d, h):
    assert metric(d)
    X = set(range(len(d)))
    assert max(map(max, d)) <= 2 * h
    stats["metrics checked"] += 1
    pairs = list(combinations(sorted(X), 2))
    L = {}
    groups = defaultdict(list)
    for u, v in pairs:
        def col(x):
            lengths = d[u][x], d[v][x], d[u][v]
            return 2 * max(lengths) == sum(lengths)
        line = frozenset(x for x in X if col(x))
        L[u, v] = L[v, u] = line
        groups[line, d[u][v]].append((u, v))

    S = [{x for x in X if 0 < d[u][x] < h} for u in X]
    I = [{x for x in X if h < d[u][x] < 2*h} for u in X]
    V = {u for u in X if not S[u]}
    weighted = Fraction()
    for (line, b), es in groups.items():
        if h < b < 2*h:
            ends = [x for e in es for x in e]
            assert len(ends) == len(set(ends))
            for u in ends:
                assert len(S[u]) >= len(es)-1
            part = sum(Fraction(1, 1+len(S[u])) for u in ends)
            assert part <= 2
            weighted += part
            stats["repeated intermediate groups"] += len(es) > 1
        if b != h:
            continue
        adj = defaultdict(set)
        for u, a in es:
            adj[u].add(a)
            adj[a].add(u)
        sets = {}
        for u in adj:
            for a in adj[u]:
                if max(len(adj[u]), len(adj[a])) < 3:
                    continue
                witnesses = {x for x in S[u] if d[x][a] == h}
                assert not witnesses & line
                if witnesses:
                    stats["nonempty witness choices"] += 1
                for p, q in es:
                    if u in (p, q):
                        continue
                    assert sorted([d[u][p], d[u][q]]) == [h, 2*h]
                    assert witnesses <= I[p] | I[q]
                    if a in (p, q):
                        assert witnesses <= I[q if a == p else p]
                    elif witnesses:
                        stats["nonempty witness checks on disjoint generators"] += 1
                for v in adj:
                    if v != u:
                        assert not S[v] & witnesses
                sets[u, a] = witnesses
        for (u, a), (v, c) in combinations(sets, 2):
            if u != v:
                assert sets[u, a].isdisjoint(sets[v, c])
    assert weighted == sum(Fraction(len(I[u]), len(S[u])+1) for u in X)

    # Test all possible forks and all repeated diameter witnesses, even when
    # no later counting threshold would require using a particular one.
    for a in V:
        for u, w in permutations([x for x in V if d[a][x] == h], 2):
            if L[a, u] != L[a, w]:
                continue
            stats["forks"] += 1
            assert d[u][w] == 2*h
            for x in V:
                if d[x][u] == h and d[x][w] == 2*h:
                    assert x in I[a]
            for v in V - {w}:
                if d[u][v] != 2*h:
                    continue
                for x, y in groups[L[u, v], 2*h]:
                    if {x, y} <= V and u not in {x, y}:
                        assert {x, y} & (I[a] | I[w])
                        stats["forks against repeated diameter pairs"] += 1
    for u, v in permutations(V, 2):
        if d[u][v] != 2*h:
            continue
        for x, y in groups[L[u, v], 2*h]:
            if u in {x, y} or not {x, y} <= V:
                continue
            K = I[x] | I[y] | {v}
            D = {b for b in V if d[b][x] != h or d[b][y] != h}
            for a in V - D:
                if d[u][a] != h:
                    continue
                for e in groups[L[u, a], h]:
                    for z, w in (e, e[::-1]):
                        if {z, w} <= V and d[u][z] == 2*h:
                            assert z in K or w in D
                            stats["diameter witness implications"] += 1


def structured():
    # A star and disjoint generators with forced intermediate distances to a
    # short neighbour. Classes at distance four within, two across.
    for size in range(3, 9):
        labels = [0]*size + [1]*size
        n = len(labels)
        d = matrix(n, [4 if labels[i] == labels[j] else 2
                       for i, j in combinations(range(n), 2)])
        extra = [1] + [3]*(size-1) + [2]*size
        for i in range(n):
            d[i].append(extra[i])
        d.append(extra + [0])
        verify(d, 2)
        # Add multiple short neighbours on different sides of a line.
        for i in range(1, n):
            row = [1 if j == i else 3 if labels[i] == labels[j] else 2
                   for j in range(n)] + [2]*i
            for j, val in enumerate(row):
                d[j].append(val)
            d.append(row + [0])
        verify(d, 2)
    # Matched antipodes at twice the common distance between different pairs.
    for q in range(2, 9):
        n = 2*q
        d = matrix(n, [4 if i//2 == j//2 else 2
                       for i, j in combinations(range(n), 2)])
        verify(d, 2)
    for _ in range(1200):
        n = rng.randrange(6, 15)
        h = rng.randrange(2, 6)
        vals = [h, h, h, 2*h, 2*h, h+1]
        d = matrix(n, [rng.choice(vals) for _ in combinations(range(n), 2)])
        verify(d, h)
        # Shortest-path closure gives general small metrics with short pairs.
        for _ in range(rng.randrange(1, n)):
            x, y = rng.sample(range(n), 2)
            d[x][y] = d[y][x] = rng.randrange(1, h)
        for k in range(n):
            for i, j in combinations(range(n), 2):
                d[i][j] = d[j][i] = min(d[i][j], d[i][k]+d[k][j])
        verify(d, h)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    small(4, 6)
    small(5, 4)
    structured()
    for name, count in sorted(stats.items()):
        print(f"{name} = {count}")
        assert count > 0, name
    print("All diagnostics passed.")
