"""Check of Theorem B (3x3, row) and Theorem C (4x4, col):
binary64 MSM with reused GEPP (P=L=I, U=A exact), residual in exact rationals.
order 'row': row-oriented back substitution, j increasing.
order 'col': column-oriented, last column first (reference BLAS dtrsv/dtrsm, upper, no transpose)."""
from fractions import Fraction as F
from math import sqrt
EPS = 2.0**-53

def solve(U, c, order):          # U upper triangular; GEPP gives L=P=I for these matrices
    n, x = len(c), list(c)
    if order == 'row':
        for i in range(n-1, -1, -1):
            s = x[i]
            for j in range(i+1, n):
                s = s - U[i][j]*x[j]
            x[i] = s/U[i][i]
    else:
        for j in range(n-1, -1, -1):
            x[j] = x[j]/U[j][j]
            for i in range(j):
                x[i] = x[i] - x[j]*U[i][j]
    return x

def msm(A, u, v, b, order):
    n = len(b)
    dot = lambda a, c: sum(a[i]*c[i] for i in range(n))
    y, z = solve(A, b, order), solve(A, u, order)
    beta = 1.0 + dot(v, z); theta = dot(v, y)/beta
    d = [b[i] - u[i]*theta for i in range(n)]
    w = solve(A, d, order)
    t1 = (dot(v, w) - theta)/beta
    return [w[i] - z[i]*t1 for i in range(n)]

def report(A, u, v, b, x):
    n = len(b)
    B = [[F(A[i][j]) + F(u[i])*F(v[j]) for j in range(n)] for i in range(n)]
    r = [F(b[i]) - sum(B[i][j]*F(x[j]) for j in range(n)) for i in range(n)]
    nr = sqrt(float(sum(t*t for t in r)))
    nx = sqrt(sum(t*t for t in x)); nb = sqrt(sum(t*t for t in b))
    nS = sqrt(sum(a*a for row in A for a in row)) + sqrt(sum(a*a for a in u))*sqrt(sum(a*a for a in v))
    return nr/(nS*nx + nb)/EPS      # lower bound for w_struct/eps (Frobenius >= 2-norm)

print("=== 3x3 family (Theorem B) ===")
for k in (18, 19, 20, 21):
    eta, delta = 2.0**-k, 3*2.0**(k-55)
    A = [[eta, 1.0, 1.0], [0.0, 1.0, 1.0], [0.0, 0.0, eta]]
    u, v, b = [0.0, delta, 1.0], [1.0, 0.0, 0.0], [eta - delta, 0.0, 1.0]
    assert F(b[0]) == F(eta) - F(delta)
    for order in ('row', 'col'):
        x = msm(A, u, v, b, order)
        print(f"k={k} {order}: w_struct/eps >= {report(A,u,v,b,x):10.3g}  x={x}")

print("=== 4x4 family (Theorem C) ===")
for k in (18, 19, 20, 21):
    eta, delta = 2.0**-k, 3*2.0**(k-55)
    A = [
        [eta, 1.0, -1.0, -1.0],
        [0.0, 1.0,  1.0,  0.0],
        [0.0, 0.0,  eta,  0.0],
        [0.0, 0.0,  0.0,  eta],
    ]
    u, v, b = [0.0, delta, 1.0, -2.0], [1.0, 0.0, 0.0, 0.0], [eta - delta, 0.0, 1.0, -2.0]
    assert F(b[0]) == F(eta) - F(delta)
    for order in ('row', 'col'):
        x = msm(A, u, v, b, order)
        print(f"k={k} {order}: w_struct/eps >= {report(A,u,v,b,x):10.3g}  x={x}")
