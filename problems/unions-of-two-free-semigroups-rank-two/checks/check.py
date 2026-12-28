"""Sanity check of Theorem 1 (UNION2F). Runs in seconds, one process."""
from itertools import product
X = [(l, i) for l in "ab" for i in (0, 1)]
def val(s):
    A = [i for l, i in s if l == "a"]
    return "".join(l for l, _ in s), (A[0] if A else max(i for _, i in s))
words = [w for n in range(1, 5) for w in product(X, repeat=n)]
seen = {}
for s in words:
    for t in words:
        assert seen.setdefault((val(s), val(t)), val(s + t)) == val(s + t)
assert all(val(tuple((l, i) for l in w)) == ("".join(w), i)
           for n in range(1, 7) for w in product("ab", repeat=n) for i in (0, 1))
print("congruence and pieces ok:", len(words) ** 2, "pairs")
def joined(n, maxlen):
    start = (("a", 0),) + (("b", 0),) * n + (("a", 1),)
    goal = start[:-1] + (("a", 0),)
    todo, done = [start], {start}
    while todo:
        w = todo.pop()
        for i in range(len(w)):
            for j in range(i + 1, min(len(w), i + maxlen) + 1):
                u = w[i:j]
                for idx in product((0, 1), repeat=j - i):
                    v = tuple((l, k) for (l, _), k in zip(u, idx))
                    if val(v) == val(u):
                        x = w[:i] + v + w[j:]
                        if x not in done:
                            done.add(x); todo.append(x)
    return goal in done
for n in range(1, 5):
    short, full = joined(n, n + 1), joined(n, n + 2)
    print(n, "joined by relations of length <= n+1:", short, "| <= n+2:", full)
    assert not short and full
