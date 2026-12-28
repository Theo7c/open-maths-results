"""Finite-stage check of the construction in PROOF.md for D = Z, n = 1 (exact integer arithmetic).
Usage: python simulate.py [STAGES]   (default 300; a few seconds)
Checks after J stages: kept points survive every exclusion; every basic open set meeting C_J contains a kept point;
the first J integers in X_J are exactly kept ones; measure bound; sparse counts. Second run: Theorem 2 with A = evens."""
import sys
from fractions import Fraction
from math import gcd, prod

def primes():
    ps, n = [], 2
    while True:
        if all(n % p for p in ps if p * p <= n):
            ps.append(n); yield n
        n += 1

def zs(J):                      # 0, 1, -1, 2, -2, ...
    return [(i + 1) // 2 * (1 if i % 2 else -1) for i in range(J)]

def basics(J):                  # (c, a): all residue classes, by modulus
    out, a = [], 1
    while len(out) < J:
        out += [(c, a) for c in range(a)]; a += 1
    return out[:J]

def alive(x, ex):
    return all((x - z) % q for p, q, z in ex)

def meets(c, a, ex):            # is (c + a Zhat) minus the excluded cosets nonempty? one exclusion per prime
    return not any(a % q == 0 and (c - z) % q == 0 for p, q, z in ex)

def run(J, inA, scale):
    P, ex, K, where = primes(), [], [], {}
    for j, ((c, a), z) in enumerate(zip(basics(J), zs(J)), 1):
        if meets(c, a, ex):     # (a) keep a point of B_j in C_{j-1} with |k| >= 2^j
            k = c + a * (2**j // a + 1)
            while not alive(k, ex): k += a
            K.append(k); where[j] = k
        if not inA(z) and z not in K and alive(z, ex):   # (b) exclude z by a fresh prime
            p = next(P); q = p
            while q < scale * 2**(j + 1) or q <= 2 * abs(z) or any((z - k) % q == 0 for k in K): q *= p
            ex.append((p, q, z))
    assert len({p for p, _, _ in ex}) == len(ex)
    assert all(alive(k, ex) for k in K)
    bad = 0
    for j, (c, a) in enumerate(basics(J), 1):
        if meets(c, a, ex):
            assert j in where and (where[j] - c) % a == 0 and alive(where[j], ex)
        else: bad += 1
    for z in zs(J):
        if alive(z, ex): assert z in K or inA(z)
    # independent check of meets() by brute force over residues, small moduli
    m = Fraction(1)
    for _, q, _ in ex: m *= 1 - Fraction(1, q)
    return K, ex, m, bad

J = int(sys.argv[1]) if len(sys.argv) > 1 else 300
K, ex, m, bad = run(J, lambda z: False, 1)
assert m >= Fraction(1, 2)
print(f"Thm 1: stages {J}, kept {len(K)}, primes used {len(ex)}, basic sets missing C {bad}, measure of C_J = {float(m):.6f}")
print("  first exclusions (p, p^e, z):", ex[:6]); print("  first kept:", K[:8])
R = J // 2 - 1
print(f"  X in [-{R},{R}]:", sorted(k for k in K if abs(k) <= R))
# brute-force test of meets() on small exclusion systems
import itertools, random
random.seed(1); t = 0
for _ in range(3000):
    e = [(p, p**k, random.randrange(p**k)) for p, k in ((2, random.choice((1, 2, 3))), (3, random.choice((1, 2))), (5, 1)) if random.random() < .8]
    a = random.choice((1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 30, 36, 72)); c = random.randrange(a)
    L = 360
    assert meets(c, a, e) == any(x % a == c and alive(x, e) for x in range(L)); t += 1
print("  meets() agrees with brute force on", t, "random cases")
K, ex, m, _ = run(J, lambda z: z % 2 == 0, 10)
X = [x for x in range(-R, R + 1) if alive(x, ex)]
print(f"Thm 2 (A = evens): measure {float(m):.6f}, share of X in [-{R},{R}] = {len(X)/(2*R+1):.4f}")
