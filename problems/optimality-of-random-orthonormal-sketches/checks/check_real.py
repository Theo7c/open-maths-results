"""Illustration only: E[error]/(beta*tail) for the algorithm of proof-l-equals-n-minus-1.md, over R and C.
Matrices are built directly (not through the scalar formula); fixed seed."""
import numpy as np
rng = np.random.default_rng(57)

def run(real, q, l, spec, c, N=20000):
    n = l + 1; al = 1 if real else 0
    beta = (1/(n-q))*(1+q/(l-q-al))
    A = rng.normal(size=(n, n)) + (0 if real else 1j*rng.normal(size=(n, n)))
    U = np.linalg.qr(A)[0]; lam = np.sort(np.array(spec, float))[::-1]
    H = (U*lam) @ U.conj().T
    z = rng.normal(size=(N, n)) + (0 if real else 1j*rng.normal(size=(N, n)))
    O = np.zeros((N, n, l), complex)
    O[:, 0, :] = -z[:, 1:].conj()
    for j in range(l): O[:, j+1, j] = z[:, 0].conj()
    Os = O.conj().transpose(0, 2, 1); Y = H @ O; Ki = np.linalg.inv(Os @ Y)
    Nys = Y @ Ki @ Y.conj().transpose(0, 2, 1)
    g = 1/np.trace(O @ Ki @ Os, axis1=1, axis2=2).real
    Pp = np.eye(n) - O @ np.linalg.inv(Os @ O) @ Os
    tail = lam[q:].sum()
    e0 = np.linalg.svd(H-Nys, compute_uv=False).sum(1)/tail
    e1 = np.linalg.svd(H-Nys-(c*g)[:, None, None]*Pp, compute_uv=False).sum(1)/tail
    return beta, e0.mean(), e1.mean(), (e0-e1).mean(), (e0-e1).std()/N**.5, e0.std()/N**.5

print("field n l q spectrum | beta  Nystrom(+-se)  corrected  gain(+-se), c=0.05")
for real, q, l, spec in [(1,0,2,(1,1,1)), (1,0,2,(1,1,1e-3)), (1,0,2,(1,1e-3,1e-3)), (1,0,3,(1,1,1,1)),
                         (1,1,3,(1e4,1,1,1)), (1,1,3,(1e4,1,1,1e-3)), (1,1,4,(1e4,1,1,1,1)),
                         (0,1,2,(1e4,1,1)), (0,0,1,(1,1))]:
    b, e0, e1, d, sd, s0 = run(real, q, l, spec, 0.05)
    print("RC"[1-real], l+1, l, q, spec, f"| {b:.4f}  {e0:.4f}+-{s0:.4f}  {e1:.4f}  {d:.5f}+-{sd:.5f}")
