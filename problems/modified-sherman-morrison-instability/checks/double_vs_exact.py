"""Theorem D in ordinary double precision (p = 53, k = 21), next to the exact answer.
Python 3 standard library only. Python floats are IEEE binary64; Fraction arithmetic is exact."""
from fractions import Fraction as F
from math import sqrt
k = 21
h, delta = 2.0**-k, 5*2.0**(k-56)
A = [[h, 1.0, 1.0], [0.0, 1.0, 1.0], [0.0, 0.0, h]]
u, v, b = [0.0, delta, 1.0], [3.0, 0.0, 0.0], [h, 3*delta, 3.0]

def solve(c):                    # column-oriented back substitution (A is its own U factor, L = P = I)
    x = list(c)
    for j in (2, 1, 0):
        x[j] = x[j]/A[j][j]
        for i in range(j):
            prod = A[i][j]*x[j]
            x[i] = x[i] - prod
    return x
dot = lambda a, c: (a[0]*c[0] + a[1]*c[1]) + a[2]*c[2]

# Algorithm 3 (MSM)
y = solve(b); z = solve(u)
beta = 1.0 + dot(v, z); theta = dot(v, y)/beta
prod = [ui*theta for ui in u]; d = [bi - q for bi, q in zip(b, prod)]
w = solve(d)
theta1 = (dot(v, w) - theta)/beta
pvec = [zi*theta1 for zi in z]   # Step 7, stored
x = [wi - q for wi, q in zip(w, pvec)]   # Step 8

# Exact solution of (A + u v^T) x = b by Cramer's rule, same input
B = [[F(A[i][j]) + F(u[i])*F(v[j]) for j in range(3)] for i in range(3)]
rhs = [F(t) for t in b]
def det(M): return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1]) - M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
                    + M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
rep = lambda M, j, c: [[c[i] if t == j else M[i][t] for t in range(3)] for i in range(3)]
D = det(B); xs = [det(rep(B, j, rhs))/D for j in range(3)]
inv = [[det(rep(B, i, [F(int(r == j)) for r in range(3)]))/D for j in range(3)] for i in range(3)]
nrm = lambda t: sqrt(float(sum(F(s)**2 for s in t)))
flat = lambda M: [t for r in M for t in r]
eps = 2.0**-53
err = nrm([F(s)-t for s, t in zip(x, xs)])/nrm(xs)
ek = eps*nrm(flat(B))*nrm(flat(inv))
res = [rhs[i] - sum(B[i][j]*F(x[j]) for j in range(3)) for i in range(3)]
om = nrm(res)/((nrm(flat(A)) + nrm(u)*nrm(v))*nrm(x) + nrm(b))
print("p = 53, k = 21")
print("exact solution          ", [str(t) for t in xs])
print("MSM in double precision ", x)
print(f"relative forward error   {err:.4g}")
print(f"eps * kappa_F(B)         {ek:.4g}   (at least eps * kappa_2(B))")
print(f"ratio                    {err/ek:.4g}   (forward stability would need a bounded ratio)")
print(f"backward error / eps     at least {om/eps:.4g}")
