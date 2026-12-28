import numpy as np

eps = np.finfo(np.float64).eps / 2  # unit roundoff epsilon_M = 2^-53
print(f"IEEE 754 binary64 unit roundoff eps_M = {eps:.3e}")

def msm_solve(A, u, v, b, solver=np.linalg.solve):
    y = solver(A, b)
    z = solver(A, u)
    alpha = float(v @ y)
    beta = 1.0 + float(v @ z)
    theta = alpha / beta
    d = b - u * theta
    w = solver(A, d)
    theta1 = (float(v @ w) - theta) / beta
    p = z * theta1
    x = w - p
    return x, dict(y=y, z=z, alpha=alpha, beta=beta, theta=theta, d=d, w=w, theta1=theta1, p=p)

def back_err(A, u, v, b, x):
    B = A + np.outer(u, v)
    r = b - B @ x
    nA, nu, nv, nB, nb, nx = (
        np.linalg.norm(A, 2),
        np.linalg.norm(u, 2),
        np.linalg.norm(v, 2),
        np.linalg.norm(B, 2),
        np.linalg.norm(b, 2),
        np.linalg.norm(x, 2),
    )
    wb = np.linalg.norm(r, 2) / (nB * nx + nb)
    ws = np.linalg.norm(r, 2) / ((nA + nu * nv) * nx + nb)
    return wb, ws, np.linalg.norm(r, 2), nB, nA + nu * nv

print("\n=== TEST 1: Rotated 3x3 family A = Q diag(1, eta, eta) Q^T, u = Q e2, v = Q e3, x* = Q e3 ===")
rng = np.random.default_rng(42)
Q, _ = np.linalg.qr(rng.standard_normal((3, 3)))
e2 = np.array([0.0, 1.0, 0.0])
e3 = np.array([0.0, 0.0, 1.0])

print(f"{'eta':>9} {'k(A)':>9} {'k(B)':>9} {'|beta|':>9} {'|theta|':>10} {'|theta1|':>10} {'||p||':>10} {'||x||':>10} {'w_B/eps':>10} {'w_s/eps':>10} {'fwd/(eps*kB)':>12}")
for exp in [-4, -5, -6, -7, -7.5, -8, -8.5, -9, -10, -11, -12]:
    eta = 10.0 ** exp
    A = Q @ np.diag([1.0, eta, eta]) @ Q.T
    u = Q @ e2
    v = Q @ e3
    x_true = Q @ e3
    B = A + np.outer(u, v)
    b = B @ x_true
    x_hat, info = msm_solve(A, u, v, b)
    wb, ws, nr, nB, nS = back_err(A, u, v, b, x_hat)
    kA = np.linalg.cond(A, 2)
    kB = np.linalg.cond(B, 2)
    fwd = np.linalg.norm(x_hat - x_true, 2) / np.linalg.norm(x_true, 2)
    print(f"{eta:9.1e} {kA:9.1e} {kB:9.1e} {abs(info['beta']):9.2f} {abs(info['theta']):10.2e} {abs(info['theta1']):10.2e} {np.linalg.norm(info['p']):10.2e} {np.linalg.norm(x_hat):10.2e} {wb/eps:10.2e} {ws/eps:10.2e} {fwd/(eps*kB):12.2e}")

print("\n=== TEST 2: Random orthogonal Q (20 trials) at eta = 1e-8 ===")
max_wb = 0.0
for t in range(20):
    Qt, _ = np.linalg.qr(rng.standard_normal((3, 3)))
    eta = 1e-8
    A = Qt @ np.diag([1.0, eta, eta]) @ Qt.T
    u = Qt @ e2
    v = Qt @ e3
    x_true = Qt @ e3
    b = (A + np.outer(u, v)) @ x_true
    x_hat, info = msm_solve(A, u, v, b)
    wb, ws, nr, nB, nS = back_err(A, u, v, b, x_hat)
    if wb > max_wb:
        max_wb = wb
    if t < 8:
        print(f"trial {t:2d}: w_B = {wb:.2e} ({wb/eps:.2e} eps_M), w_struct = {ws:.2e} ({ws/eps:.2e} eps_M), |theta1| = {abs(info['theta1']):.2e}, ||p|| = {np.linalg.norm(info['p']):.2e}")
print(f"max w_B over 20 trials: {max_wb:.2e} ({max_wb/eps:.2e} eps_M)")
