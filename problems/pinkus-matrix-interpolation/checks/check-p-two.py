"""Exact construction checks, including every inconclusive numerical k=2 hit."""

from itertools import combinations, permutations, product
from random import Random

from sympy import Matrix, eye


HITS = (
    ([[-1, -3], [-3, 2], [0, 0], [-1, -2]], [[-2, -2], [-1, 1], [1, 3], [1, -2]]),
    ([[3, -1], [3, -2], [0, 2], [0, 0]], [[2, 3], [-3, -2], [-1, 2], [3, 2]]),
    ([[0, 3], [0, 3], [3, -2], [-1, 1]], [[-2, 0], [2, 1], [1, 1], [3, 3]]),
    ([[-3, -2], [0, -1], [2, 0], [3, 0]], [[-3, -1], [1, 1], [1, -1], [2, -3]]),
    ([[-2, 0], [2, -3], [3, 1], [3, -1]], [[2, 2], [3, 0], [-2, 2], [0, 2]]),
    ([[-2, 1], [1, -3], [-3, -1], [0, 0]], [[-1, -3], [-3, -2], [0, 3], [1, 2]]),
    ([[-2, -2], [1, -2], [-3, -3], [1, 1]], [[-1, 3], [2, -3], [-2, 3], [2, -2]]),
    ([[0, 1], [-3, -2], [1, -1], [1, 0]], [[2, -3], [0, 0], [2, -2], [3, 1]]),
    ([[0, 0], [2, -3], [3, 1], [0, 3]], [[-1, -2], [2, 1], [0, 1], [-2, 0]]),
    ([[2, -2], [1, -2], [-2, -1], [-3, 1]], [[0, 2], [3, -1], [-3, -1], [-1, 0]]),
    ([[-2, 1], [-1, -1], [0, 0], [3, 3]], [[2, 3], [3, -2], [3, 1], [1, 1]]),
    ([[-3, -2], [1, 3], [0, 0], [0, -1]], [[-2, 2], [1, 2], [3, -2], [0, 3]]),
)


def dot(left, right):
    return left[0] * right[0] + left[1] * right[1]


def wedge(left, right):
    return left[0] * right[1] - left[1] * right[0]


def positive_cover(x, y):
    rays = {(sign * -b, sign * a) for a, b in x + y if a or b for sign in (-1, 1)}
    if not any(wedge(a, b) for a, b in combinations(rays, 2)):
        return False
    # All boundary rays, plus at least one interior representative in every sector.
    interior = {(a+c, b+d) for (a, b), (c, d) in combinations(rays, 2)
                if wedge((a, b), (c, d))}
    return all(any(dot(a, c) * dot(b, c) > 0 for a, b in zip(x, y))
               for c in rays | interior)


def coefficients(source, following, target):
    determinant = wedge(source, following)
    if determinant == 0:
        return None
    return wedge(target, following) / determinant, wedge(source, target) / determinant


def check_cycle(x, y, cycle, exchanges):
    n = x.rows
    active = set(cycle)
    u, v = x.copy(), y.copy()
    for row in exchanges:
        u[row, :], v[row, :] = y.row(row), x.row(row)
    matrix = eye(n)
    cycle_product = 1
    for row, following in zip(cycle, cycle[1:] + cycle[:1]):
        expansion = coefficients(u.row(row), u.row(following), v.row(row))
        if expansion is None or expansion[0] <= 0:
            return None
        matrix[row, row], matrix[row, following] = expansion
        cycle_product *= expansion[1]
    if (-1) ** (len(cycle) - 1) * cycle_product < 0:
        return None
    first, second = cycle[:2]
    for row in set(range(n)) - active:
        matrix[row, first], matrix[row, second] = coefficients(
            u.row(first), u.row(second), v.row(row) - u.row(row)
        )
    assert matrix * u == v
    input_map, output_map = eye(n), matrix.copy()
    for row in exchanges:
        input_map[row, :], output_map[row, :] = matrix.row(row), eye(n).row(row)
    return output_map * input_map.inv()


def verify(x, y):
    assert positive_cover(x, y)
    x, y = Matrix(x), Matrix(y)
    for size in range(2, x.rows + 1):
        for active in combinations(range(x.rows), size):
            for tail in permutations(active[1:]):
                cycle = active[:1] + tail
                for choices in product((False, True), repeat=size):
                    exchanges = {row for row, swapped in zip(cycle, choices) if swapped}
                    matrix = check_cycle(x, y, cycle, exchanges)
                    if matrix is None:
                        continue
                    assert matrix * x == y
                    for minor_size in range(1, x.rows + 1):
                        for index in combinations(range(x.rows), minor_size):
                            assert matrix.extract(index, index).det() > 0
                    return size
    raise AssertionError("No construction found")


if __name__ == "__main__":
    print("Numerical search hits, all with exact P interpolants:",
          [verify(x, y) for x, y in HITS], flush=True)
    rng = Random(20261228)
    for n in range(2, 7):
        solved = 0
        for _ in range(40):
            x, y = ([[rng.randint(-3, 3) for _ in range(2)] for _ in range(n)]
                    for _ in range(2))
            if positive_cover(x, y):
                verify(x, y)
                solved += 1
        print("dimension", n, "exact interpolants", solved, flush=True)
