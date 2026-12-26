#!/usr/bin/env python3
"""Verify a strong shift equivalence over the nonnegative integers.

    python verify_sse_chain.py [certificate.json]

Claim checked: A = [[1,2],[7,3]] and B = [[2,3],[5,2]] are joined by 10 steps
    C_i = R_i S_i,   S_i R_i = C_(i+1),   C_1 = A,   C_11 = B,
with every R_i, S_i, C_i a nonnegative integer matrix.

The chain is written out below. The JSON copy (by default certificate.json next
to this script) is checked in the same way and compared with it, entry by entry.
Standard library only; exact integer arithmetic. Exit code 0 on PASS, 1 on FAIL.
"""
import json
import os
import sys

A = [[1, 2], [7, 3]]
B = [[2, 3], [5, 2]]
STEP_COUNT = 10

# (C_i, R_i, S_i) for i = 1, ..., 10
CHAIN = [
    ([[1, 2], [7, 3]],
     [[0, 0, 1], [1, 1, 0]],
     [[2, 1], [5, 2], [1, 2]]),
    ([[1, 1, 2], [2, 2, 5], [2, 2, 1]],
     [[0, 1, 0], [1, 1, 0], [0, 0, 1]],
     [[1, 1, 3], [1, 1, 2], [2, 2, 1]]),
    ([[1, 2, 3], [1, 2, 2], [2, 4, 1]],
     [[1, 2, 1, 2], [0, 2, 1, 2], [0, 1, 2, 4]],
     [[0, 0, 1], [0, 0, 1], [1, 0, 0], [0, 1, 0]]),
    ([[0, 1, 2, 4], [0, 1, 2, 4], [1, 2, 1, 2], [0, 2, 1, 2]],
     [[3, 0, 2, 1], [3, 0, 2, 1], [0, 1, 1, 2], [0, 0, 1, 2]],
     [[0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 1]]),
    ([[0, 0, 1, 2], [3, 0, 2, 1], [0, 1, 1, 2], [3, 0, 3, 3]],
     [[1, 0, 0, 2], [2, 3, 0, 1], [0, 0, 1, 2], [3, 3, 0, 3]],
     [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]]),
    ([[0, 0, 1, 2], [1, 0, 0, 2], [2, 3, 1, 3], [3, 3, 0, 3]],
     [[0, 1, 2, 0], [0, 0, 1, 1], [3, 1, 1, 2], [3, 0, 0, 3]],
     [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 1]]),
    ([[0, 0, 1, 1], [3, 1, 1, 2], [3, 0, 0, 3], [3, 1, 2, 3]],
     [[0, 0, 1, 1], [2, 1, 1, 2], [3, 0, 0, 3], [2, 1, 2, 3]],
     [[1, 0, 0, 0], [1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]),
    ([[0, 0, 1, 1], [2, 1, 2, 3], [3, 0, 0, 3], [2, 1, 2, 3]],
     [[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0]],
     [[0, 0, 1, 1], [2, 1, 2, 3], [3, 0, 0, 3]]),
    ([[0, 1, 1], [2, 4, 2], [3, 3, 0]],
     [[1, 1, 0], [2, 2, 2], [0, 0, 3]],
     [[0, 0, 1], [0, 1, 0], [1, 1, 0]]),
    ([[0, 0, 3], [2, 2, 2], [3, 3, 2]],
     [[3, 0], [2, 2], [2, 3]],
     [[0, 0, 1], [1, 1, 0]]),
]


class CheckFailed(Exception):
    pass


def require(condition, message):
    # Not "assert": the checks must also run under "python -O".
    if not condition:
        raise CheckFailed(message)


def shape(m, name):
    """Return (rows, columns) after checking m is a nonnegative integer matrix."""
    require(isinstance(m, list) and m, name + " is not a nonempty matrix")
    require(all(isinstance(row, list) and row for row in m), name + " has a bad row")
    require(len({len(row) for row in m}) == 1, name + " is not rectangular")
    require(all(type(x) is int and x >= 0 for row in m for x in row),
            name + " has an entry that is not a nonnegative integer")
    return len(m), len(m[0])


def product(x, y):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*y)] for row in x]


def check_chain(chain, start, end):
    require(len(chain) == STEP_COUNT, "expected %d steps" % STEP_COUNT)
    require(start == A and end == B, "endpoints are not the claimed A and B")
    require(chain[0][0] == A, "C_1 is not A")
    for i, (c, r, s) in enumerate(chain, 1):
        n, n2 = shape(c, "C_%d" % i)
        require(n == n2, "C_%d is not square" % i)
        rows, inner = shape(r, "R_%d" % i)
        require(rows == n and shape(s, "S_%d" % i) == (inner, n),
                "sizes do not match in step %d" % i)
        require(product(r, s) == c, "R_%d S_%d is not C_%d" % (i, i, i))
        following = chain[i][0] if i < len(chain) else B
        require(product(s, r) == following,
                "S_%d R_%d is not %s" % (i, i, "C_%d" % (i + 1) if i < len(chain) else "B"))


def main(argv):
    default = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json")
    path = argv[1] if len(argv) > 1 else default
    try:
        check_chain(CHAIN, A, B)
        print("built-in chain: ok")
        with open(path, encoding="utf-8") as handle:
            data = json.load(handle)
        loaded = [(step["C"], step["R"], step["S"]) for step in data["steps"]]
        check_chain(loaded, data["A"], data["B"])
        require([step["i"] for step in data["steps"]] == list(range(1, STEP_COUNT + 1)),
                "JSON steps are not numbered 1 to %d" % STEP_COUNT)
        require(loaded == CHAIN, "the JSON chain differs from the built-in chain")
        print("JSON chain: ok, identical to the built-in chain")
    except (CheckFailed, OSError, ValueError, KeyError, TypeError) as error:
        print("FAIL: %s: %s" % (type(error).__name__, error))
        return 1
    print("PASS: A=[[1,2],[7,3]] and B=[[2,3],[5,2]] are strong shift equivalent over Z+ "
          "(10 steps, all products exact)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
