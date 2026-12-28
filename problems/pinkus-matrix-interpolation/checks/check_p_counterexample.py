r"""Self-contained exact rational verification of the n=4, k=3 P-matrix counterexample.

Uses only the Python standard library (fractions, itertools).
Verifies:
  1. X and Y have rank 3 (exact determinant of top 3x3 blocks).
  2. Premise: max_i (Xc)_i (Yc)_i > 0 for every c in R^3 \ {0}.
     Checked via ALL nonzero cross products of the 8 row forms (proven sufficient
     because any bad sign cone is pointed in R^3 since rows 0..2 of X are I_3).
  3. Completeness of parameterization: A(z) = A_0 + z * 1^T parameterizes ALL
     4x4 real matrices satisfying AX = Y.
  4. Infeasibility: computes the active principal minor determinants by direct
     symbolic Leibniz expansion over Q[z_0, z_1, z_2, z_3], confirms they are
     strictly affine, and verifies positive integer weights lambda_J > 0 such that
     sum_J lambda_J * det(A(z)[J, J]) is a strictly negative constant independent of z.
"""

from fractions import Fraction
import itertools

A0 = [
    [ 0,  20, -1,  2],
    [-9,   0, -1,  2],
    [16,   4,  0, -1],
    [-1, -12,  1,  0],
]

X = [
    [ 1,  0,  0],
    [ 0,  1,  0],
    [ 0,  0,  1],
    [-1, -1, -1],
]

Y = [
    [sum(A0[i][k] * X[k][j] for k in range(4)) for j in range(3)]
    for i in range(4)
]


def det_frac(M):
    m = len(M)
    if m == 1:
        return M[0][0]
    total = Fraction(0)
    for perm in itertools.permutations(range(m)):
        # Sign of permutation
        inv = sum(1 for i in range(m) for j in range(i + 1, m) if perm[i] > perm[j])
        prod = Fraction(-1 if inv % 2 else 1)
        for i in range(m):
            prod *= M[i][perm[i]]
        total += prod
    return total


def det_poly_leibniz(M):
    """Exact Leibniz expansion of determinant over Q[z_0, z_1, z_2, z_3].
    Each entry is a dict: monomial tuple -> Fraction.
    """
    m = len(M)
    total = {}
    for perm in itertools.permutations(range(m)):
        inv = sum(1 for i in range(m) for j in range(i + 1, m) if perm[i] > perm[j])
        acc = {(): Fraction(-1 if inv % 2 else 1)}
        for i in range(m):
            nxt = {}
            entry = M[i][perm[i]]
            for k1, v1 in acc.items():
                for k2, v2 in entry.items():
                    k = tuple(sorted(k1 + k2))
                    nxt[k] = nxt.get(k, Fraction(0)) + v1 * v2
            acc = {k: v for k, v in nxt.items() if v != 0}
        for k, v in acc.items():
            total[k] = total.get(k, Fraction(0)) + v
    return {k: v for k, v in total.items() if v != 0}


def solve_linear_frac(M, rhs):
    m = len(M)
    aug = [list(M[r]) + [rhs[r]] for r in range(m)]
    for col in range(m):
        piv = next(r for r in range(col, m) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(m):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(m + 1)]
    return [aug[r][m] for r in range(m)]


def main():
    print("A0 =", A0)
    print("X  =", X)
    print("Y  =", Y)

    # 1. Rank checks
    det_X_top = det_frac([[Fraction(X[r][c]) for c in range(3)] for r in range(3)])
    det_Y_top = det_frac([[Fraction(Y[r][c]) for c in range(3)] for r in range(3)])
    assert det_X_top == 1, f"Unexpected det(X[:3])={det_X_top}"
    assert det_Y_top != 0, "Top 3x3 of Y is singular"
    print(f"\n[1] Rank check PASSED: det(X[0:3,:]) = {det_X_top}, det(Y[0:3,:]) = {det_Y_top} != 0.")

    # 2. Verify A0 * X == Y and uniqueness of family A(z) = A0 + z * 1^T
    for i in range(4):
        for j in range(3):
            assert sum(A0[i][k] * X[k][j] for k in range(4)) == Y[i][j]
    # Nullspace of X^T is spanned by (1,1,1,1)^T since rank(X) = 3 and 1^T X = 0
    for j in range(3):
        assert sum(X[k][j] for k in range(4)) == 0
    print("[2] Interpolation check PASSED: A0*X = Y and 1^T*X = 0, so {A0 + z*1^T : z in R^4} is all extensions.")

    # 3. Exact premise check over all 28 cross products of the 8 row forms
    rows = [[Fraction(v) for v in r] for r in X] + [[Fraction(v) for v in r] for r in Y]
    nonzero_rays = 0
    min_max = None
    for i in range(len(rows)):
        for j in range(i + 1, len(rows)):
            u, v = rows[i], rows[j]
            d = [
                u[1] * v[2] - u[2] * v[1],
                u[2] * v[0] - u[0] * v[2],
                u[0] * v[1] - u[1] * v[0],
            ]
            if d == [0, 0, 0]:
                continue
            nonzero_rays += 1
            # Reduce d by gcd of integer entries for readability
            prods = [
                sum(X[r][k] * d[k] for k in range(3)) * sum(Y[r][k] * d[k] for k in range(3))
                for r in range(4)
            ]
            mx = max(prods)
            assert mx > 0, f"PREMISE FAILS at pair ({i},{j}), d={d}, prods={prods}"
            if min_max is None or mx < min_max[0]:
                min_max = (mx, i, j, [int(x) for x in d], [int(p) for p in prods])
    print(f"[3] Exact premise PASSED on all {nonzero_rays}/28 nonzero cross-product rays.")
    print(f"    Smallest max product among raw cross products: {min_max}")

    # 3b. Print exact table of all 28 reduced cross-product rays (for proof file audit)
    from math import gcd
    from functools import reduce
    print("\n    Complete 28-ray table (pair, reduced d, (Xc_i)(Yc_i) for i=1..4):")
    for i in range(len(rows)):
        for j in range(i + 1, len(rows)):
            u, v = rows[i], rows[j]
            d = [
                int(u[1] * v[2] - u[2] * v[1]),
                int(u[2] * v[0] - u[0] * v[2]),
                int(u[0] * v[1] - u[1] * v[0]),
            ]
            if d == [0, 0, 0]:
                continue
            g = reduce(gcd, [abs(x) for x in d if x != 0])
            d = [x // g for x in d]
            prods = [
                int(sum(X[r][k] * d[k] for k in range(3)) * sum(Y[r][k] * d[k] for k in range(3)))
                for r in range(4)
            ]
            assert max(prods) > 0
            print(f"    ({i},{j}) d={d} prods={prods}")

    # 4. Exact minor polynomials via direct Leibniz expansion
    Az = [
        [{(i,): Fraction(1), (): Fraction(A0[i][j])} for j in range(4)]
        for i in range(4)
    ]
    all_minors = {}
    for size in range(1, 5):
        for J in itertools.combinations(range(4), size):
            sub = [[Az[r][c] for c in J] for r in J]
            p = det_poly_leibniz(sub)
            assert all(len(k) <= 1 for k in p), f"Non-affine term in minor {J}: {p}"
            all_minors[J] = p

    # Find exact Farkas certificate on candidate active set
    # Check active set from LP: ((0,), (3,), (1,2), (2,3), (0,1,2,3))
    # First check ALL 5-subsets of minors that give positive weights and negative constant!
    found_cert = None
    for J_set in itertools.combinations(all_minors.keys(), 5):
        # Set lambda_4 = 1, solve M * lam[:4] = rhs
        M = [[all_minors[J_set[k]].get((j,), Fraction(0)) for k in range(4)] for j in range(4)]
        # Check non-singular
        if det_frac(M) == 0:
            continue
        rhs = [-all_minors[J_set[4]].get((j,), Fraction(0)) for j in range(4)]
        lams = solve_linear_frac(M, rhs) + [Fraction(1)]
        if all(l > 0 for l in lams):
            const = sum(lams[k] * all_minors[J_set[k]].get((), Fraction(0)) for k in range(5))
            if const < 0:
                found_cert = (J_set, lams, const)
                break
        elif all(l < 0 for l in lams):
            lams = [-l for l in lams]
            const = sum(lams[k] * all_minors[J_set[k]].get((), Fraction(0)) for k in range(5))
            if const < 0:
                found_cert = (J_set, lams, const)
                break

    assert found_cert is not None, "No 5-minor Farkas certificate found!"
    J_set, lams, const = found_cert

    # Scale to coprime positive integers
    from math import gcd
    from functools import reduce
    def lcm(a, b):
        return a * b // gcd(a, b)
    den = reduce(lcm, (l.denominator for l in lams), 1)
    int_lams = [int(l * den) for l in lams]
    g = reduce(gcd, int_lams)
    int_lams = [w // g for w in int_lams]
    int_const = int(const * den // g)

    print("\n[4] Exact affine polynomials of the 5 certificate minors:")
    for J, w in zip(J_set, int_lams):
        p = all_minors[J]
        c = p.get((), Fraction(0))
        coeffs = [p.get((j,), Fraction(0)) for j in range(4)]
        print(f"    weight {w:>6} * d_{J}(z)   where d_{J}(z) = {c} + " + " + ".join(f"({coeffs[j]})*z_{j}" for j in range(4)))

    # Double-check weighted sum identically equals int_const
    for j in range(4):
        s = sum(w * all_minors[J].get((j,), Fraction(0)) for J, w in zip(J_set, int_lams))
        assert s == 0, f"Coefficient of z_{j} is {s} != 0"
    total_c = sum(w * all_minors[J].get((), Fraction(0)) for J, w in zip(J_set, int_lams))
    assert total_c == int_const and int_const < 0
    print(f"\n    EXACT IDENTITY: sum_J w_J * d_J(z) = {int_const} < 0  (for ALL z in R^4).")
    print("\nALL CHECKS PASSED. COUNTEREXAMPLE VERIFIED EXACTLY.")


if __name__ == "__main__":
    main()
