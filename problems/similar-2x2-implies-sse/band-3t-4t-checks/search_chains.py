#!/usr/bin/env python3
"""Search for explicit chains for the classes that band_census.py's other
methods leave split.

The search walks a graph of nonnegative integer matrices of size 2, 3 and 4.
Every step is one move C = R S -> S R, of one of these generic kinds:
  shear      conjugation by I + e_ij when an intermediate factor stays >= 0;
  split      one state is split in two (row or column split);
  merge      two states with equal rows, or equal columns, are merged;
  delete     a state with a zero row or zero column is removed.
Simultaneous permutations of states are absorbed into the factors. The search
runs from both sides at once, cheapest matrices (small entry sum) first.

Results are written to found_chains.json, which band_census.py reads. The
search is deterministic. Usage:
  python search_chains.py [seconds_per_pair] [name=value ...] [t,p ...]
where name is size, splits, weight or limit (see the constants below).
Existing results in found_chains.json are kept.
"""

import heapq
import json
import os
import sys
import time
from functools import lru_cache
from itertools import permutations, product

import band_census as bc

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "found_chains.json")

MAX_SIZE = 4
MAX_SPLITS = 40           # rows with more possible splits get a thinned set
SIZE_WEIGHT = 3.0         # priority penalty for each state beyond two
ENTRY_LIMIT = 0           # largest matrix entry; 0 means max(12, t + 2)


def canonical(B):
    """(smallest simultaneous permutation of B, permutation used)."""
    n = len(B)
    cols = list(zip(*B))
    keys = [(B[i][i], sorted(B[i]), sorted(cols[i])) for i in range(n)]
    order = sorted(range(n), key=keys.__getitem__)
    groups = [[order[0]]]
    for i in order[1:]:
        if keys[groups[-1][0]] == keys[i]:
            groups[-1].append(i)
        else:
            groups.append([i])
    if len(groups) == n:
        return tuple([tuple([B[i][j] for j in order]) for i in order]), order
    best = None
    for choice in product(*[permutations(g) for g in groups]):
        perm = [i for g in choice for i in g]
        C = tuple([tuple([B[i][j] for j in perm]) for i in perm])
        if best is None or C < best:
            best, used = C, perm
    return best, used


@lru_cache(maxsize=200000)
def halves(row, most):
    """The ways of writing row = v + w with v nonzero and v <= w.

    A row with more than `most` choices is thinned (for size 3 and more): at
    most one entry of v is then strictly between 0 and the row's entry.
    """
    count = 1
    for x in row:
        count *= x + 1
    if count <= most or len(row) == 2:
        options = product(*[range(x + 1) for x in row])
    else:
        ends = [(0, x) for x in row]
        options = set()
        for i, x in enumerate(row):
            options.update(product(*ends[:i], range(x + 1), *ends[i+1:]))
        options = sorted(options)
    out = []
    for v in options:
        w = tuple([x - y for x, y in zip(row, v)])
        if any(v) and v <= w:
            out.append((v, w))
    return tuple(out)


def children(B):
    """Pairs (child matrix, description of the move)."""
    n = len(B)
    T = tuple(zip(*B))
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            if all([x >= y for x, y in zip(T[j], T[i])]):
                X = [list(r) for r in B]
                for r in X:
                    r[j] -= r[i]
                X[i] = [x + y for x, y in zip(X[i], X[j])]
                yield tuple(map(tuple, X)), ("shear", i, j, 0)
            if all([x >= y for x, y in zip(B[i], B[j])]):
                X = [list(r) for r in B]
                X[i] = [x - y for x, y in zip(B[i], B[j])]
                for r in X:
                    r[j] += r[i]
                yield tuple(map(tuple, X)), ("shear", i, j, 1)
    if n < MAX_SIZE:
        for transposed, M in ((False, B), (True, T)):
            for i in range(n):
                wider = [r[:i+1] + r[i:] for r in M]
                for v, w in halves(M[i], MAX_SPLITS):
                    rows = wider[:i] + [v[:i+1] + v[i:], w[:i+1] + w[i:]] \
                        + wider[i+1:]
                    child = tuple(zip(*rows)) if transposed else tuple(rows)
                    yield child, ("split", transposed, i, v)
    if n > 2:
        for transposed, M, N in ((False, B, T), (True, T, B)):
            # N[j] is column j of M
            for i in range(n):
                for j in range(i+1, n):
                    if N[i] == N[j]:
                        rows = [list(r[:j] + r[j+1:]) for r in M]
                        rows[i] = [x + y for x, y in zip(rows[i], rows[j])]
                        del rows[j]
                        child = tuple(zip(*rows)) if transposed \
                            else tuple(map(tuple, rows))
                        yield child, ("merge", transposed, i, j)
            for j in range(n):
                if not any(N[j]):
                    child = tuple([r[:j] + r[j+1:]
                                   for k, r in enumerate(B) if k != j])
                    yield child, ("delete", transposed, j, 0)


def factors(B, move):
    """The pair (R, S) with R S = B and S R = child for a described move."""
    n = len(B)
    B = [list(r) for r in B]
    if move[0] == "shear":
        _, i, j, side = move
        E = [[int(a == b or (a == i and b == j)) for b in range(n)]
             for a in range(n)]
        X = [r[:] for r in B]
        if side == 0:
            for r in X:
                r[j] -= r[i]
            return X, E
        X[i] = [x - y for x, y in zip(X[i], X[j])]
        return E, X
    kind, transposed = move[0], move[1]
    M = bc.tr(B) if transposed else B
    if kind == "split":
        i, v = move[2], list(move[3])
        w = [x - y for x, y in zip(M[i], v)]
        S = M[:i] + [v, w] + M[i+1:]
        R = [[int(a == (k if k <= i else k-1)) for k in range(n+1)]
             for a in range(n)]
    else:
        j = move[2] if kind == "delete" else move[3]
        keep = [k for k in range(n) if k != j]
        if kind == "merge":
            i = move[2]
            R = [[r[k] for k in keep] for r in M]
            S = [[int(c == k or (k == i and c == j)) for c in range(n)]
                 for k in keep]
        else:
            # column j of M is zero (row j of B when transposed)
            R = [[r[k] for k in keep] for r in M]
            S = [[int(c == k) for c in range(n)] for k in keep]
    if transposed:
        R, S = bc.tr(S), bc.tr(R)
    return R, S


def priority(B, depth):
    n = len(B)
    return sum(map(sum, B)) + SIZE_WEIGHT*(n - 2) + 0.3*depth


def connect(left, right, limit, seconds):
    """Chain of factor pairs from a matrix in `left` to one in `right`."""
    start = time.time()
    seen = [{}, {}]
    queues = [[], []]
    order = 0
    for side, group in enumerate((left, right)):
        for v in group:
            key = canonical(((v[0], v[1]), (v[2], v[3])))[0]
            if key in seen[side]:
                continue
            seen[side][key] = (None, None, 0)
            heapq.heappush(queues[side], (priority(key, 0), order, key))
            order += 1
    meet = next((k for k in seen[0] if k in seen[1]), None)
    side = 0
    expanded = 0
    while meet is None and (queues[0] or queues[1]):
        side = 1 - side
        if not queues[side]:
            side = 1 - side
        if expanded % 64 == 0 and time.time() - start > seconds:
            break
        expanded += 1
        _, _, B = heapq.heappop(queues[side])
        depth = seen[side][B][2] + 1
        for child, move in children(B):
            if max(map(max, child)) > limit:
                continue
            key = canonical(child)[0]
            if key in seen[side]:
                continue
            seen[side][key] = (B, move, depth)
            if key in seen[1-side]:
                meet = key
                break
            order += 1
            heapq.heappush(queues[side], (priority(key, depth), order, key))
    stats = (expanded, len(seen[0]) + len(seen[1]))
    if meet is None:
        return None, stats

    def path(table, key):
        steps = []
        while table[key][0] is not None:
            parent, move, _ = table[key]
            R, S = factors(parent, move)
            child = tuple(map(tuple, bc.mul(S, R)))
            found_key, perm = canonical(child)
            assert found_key == key
            # absorb the permutation of states into the factors
            steps.append(([[row[k] for k in perm] for row in R],
                          [S[k] for k in perm]))
            key = parent
        return key, steps[::-1]

    first, ahead = path(seen[0], meet)
    last, back = path(seen[1], meet)
    chain = ahead + [(S, R) for R, S in reversed(back)]
    return (first, last, chain), stats


def as_vertex(key, members):
    """The 2x2 canonical matrix as a vertex of the group, plus a swap move."""
    v = (key[0][0], key[0][1], key[1][0], key[1][1])
    if v in members:
        return v, []
    w = bc.swapv(v)
    return w, [bc.swap_move(bc.mat(w))]


def main():
    global MAX_SIZE, MAX_SPLITS, SIZE_WEIGHT, ENTRY_LIMIT
    seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 20.0
    options = dict(a.split("=") for a in sys.argv[2:] if "=" in a)
    MAX_SIZE = int(options.get("size", MAX_SIZE))
    MAX_SPLITS = int(options.get("splits", MAX_SPLITS))
    SIZE_WEIGHT = float(options.get("weight", SIZE_WEIGHT))
    ENTRY_LIMIT = int(options.get("limit", ENTRY_LIMIT))
    wanted = [tuple(map(int, a.split(",")))
              for a in sys.argv[2:] if "=" not in a]
    found = []
    if os.path.exists(OUT):
        with open(OUT, encoding="ascii") as f:
            found = json.load(f)["chains"]
    if not wanted:
        wanted = bc.HARD_VALUES
    begin = time.time()
    rs = bc.factor_candidates()
    left_over = []
    for t, p in wanted:
        if time.time() - begin > 270:
            left_over.append((t, p, "not tried: run time limit"))
            continue
        case = bc.Case(t, p)
        case.explicit_phases(rs)
        case.stored(found)
        for k in case.split():
            while True:
                groups = {}
                for i in case.classes[k]:
                    groups.setdefault(case.uf.find(i), []).append(case.verts[i])
                if len(groups) == 1:
                    break
                parts = sorted(groups.values(), key=len)
                small = parts[0]
                rest = [v for g in parts[1:] for v in g]
                allowed = min(seconds, max(1.0, 270 - (time.time() - begin)))
                res, stats = connect(small, rest, ENTRY_LIMIT or max(12, t + 2),
                                     allowed)
                if res is None:
                    print((t, p), "not joined; expanded %d, stored %d" % stats,
                          "group sizes", [len(g) for g in parts])
                    left_over.append((t, p, "not joined"))
                    break
                first, last, chain = res
                x, pre = as_vertex(first, set(small))
                y, post = as_vertex(last, set(rest))
                chain = pre + chain + [(S, R) for R, S in reversed(post)]
                assert bc.chain_end(bc.mat(x), chain) == bc.mat(y)
                case.add_with_images(x, y, "search", chain)
                found.append({"t": t, "p": p, "from": list(x), "to": list(y),
                              "chain": [[R, S] for R, S in chain]})
                size = max(len(R) for R, _ in chain)
                print((t, p), "joined: %d moves, size <= %d; expanded %d, "
                      "stored %d" % ((len(chain), max(size, 2)) + stats))
        sys.stdout.flush()
        body = ",\n".join(json.dumps(c, separators=(",", ":")) for c in found)
        with open(OUT, "w", encoding="ascii", newline="\n") as f:
            f.write('{"chains": [\n' + body + "\n]}\n")
    print("left over:", left_over)
    print("seconds: %.1f" % (time.time() - begin))


if __name__ == "__main__":
    main()
