"""Sanity check, not a proof: lower and upper estimates of W_n for the Julia set of z^2+c, c = 0.09.
Cap = 1, so W_n = min over monic Q of degree n of max |Q| on J.
Points: exact dyadic points psi(exp(2 pi i k/M)), found by pulling back the fixed point psi(1) along inverse branches.
Lower estimate: for ANY weights on points of J, the weighted least-squares minimum is <= the sup-norm minimum.
So it is a lower bound up to floating-point rounding. Upper estimate: max |Q| of the best Q found, on a 4x finer grid."""
import numpy as np
c = 0.09
mu = 1 - np.sqrt(1 - 4 * c)
bound = np.sqrt(1 + (mu**2 / 6) * (np.sqrt(3) / 8 - mu)**2)        # Theorem 2
def points(bits):
    M = 2**bits
    z = np.full(1, (1 + np.sqrt(1 - 4 * c)) / 2, dtype=complex)    # psi(1)
    for b in range(1, bits + 1):                                   # angles k/2^b from angles k/2^(b-1)
        m = 2**b
        t = np.exp(2j * np.pi * np.arange(m) / m)
        s = np.sqrt(z[np.arange(m) % (m // 2)] - c)
        z = np.where(np.abs(s - t) <= np.abs(s + t), s, -s)
    assert len(z) == M
    res = np.abs(z**2 + c - z[(2 * np.arange(M)) % M]).max()
    return z, res, np.abs(z - np.exp(2j * np.pi * np.arange(M) / M)).max()
z, res, dev = points(13)
zf, resf, _ = points(15)
print("c=%g mu=%.6f proved: W_n >= 1 + %.4e" % (c, mu, bound - 1))
print("points %d, max |psi^2+c-psi(w^2)| = %.1e, max |psi-w| = %.3f" % (len(z), res, dev))
ok = True
for n in range(1, 21):
    V = z[:, None]**np.arange(n)
    y = z**n
    w = np.full(len(z), 1 / len(z))
    low = 0.0
    best = (np.inf, None)
    for it in range(400):
        sw = np.sqrt(w)
        Q, R = np.linalg.qr(V * sw[:, None])
        a = np.linalg.solve(R, Q.conj().T @ (y * sw))
        r = y - V @ a
        a2 = np.abs(r)
        low = max(low, float(np.sqrt(np.sum(w * a2**2))))
        if a2.max() < best[0]:
            best = (float(a2.max()), a)
        w = w * a2
        w /= w.sum()
    up = float(np.abs(zf**n - (zf[:, None]**np.arange(n)) @ best[1]).max())
    margin = (low - 1) - (bound - 1)
    ok &= margin > 1e-10
    print("n=%2d  W_n lower %.10f  upper(grid) %.10f  gap %.1e  lower-1 %.4e  above proved bound by %.3e" % (n, low, up, up - low, low - 1, margin), flush=True)
print("ALL ABOVE THE PROVED BOUND" if ok else "SOME VALUE NOT ABOVE THE BOUND (by more than 1e-10): look")
