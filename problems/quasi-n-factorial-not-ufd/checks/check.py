"""Sanity check of Lemma 3 on explicit finite stages (N=3, n=2,3). Not part of the proof.
Elements are evaluated at a random point mod P=2^61-1, so different values PROVE different products;
an equal value is a (nearly certain) coincidence. k=Q; degree-<=1 elements with coefficients 0/1."""
import itertools, random, sys
P = 2**61 - 1
def run(name, last, seed=1):
    rnd = random.Random(seed); R = lambda: rnd.randrange(2, P); inv = lambda z: pow(z, P-2, P)
    s, t, x1, x2, x3, x4, x5 = (R() for _ in range(7))
    p, w = s*s % P, s*t % P                 # degree 4 (N=3)
    y1 = w*inv(x1) % P                      # st = x1*y1            degrees 1,3
    y2 = (p + x1)*inv(x2) % P               # p+x1 = x2*y2          degrees 1,3  (involves p)
    y3 = y2*inv(x3) % P                     # y2 = x3*y3            degrees 1,2
    y4 = y3*inv(x4) % P                     # y3 = x4*y4            degrees 1,1
    assert (x2*x3*x4*y4 - x1 - p) % P == 0
    gens = [1, x1, x2, x3, x4, y4]
    if last:                                # split a degree-2 element q = x5*y5
        q = (x1*x2 + x3*x4) % P if last == "atom" else x1*x2 % P
        gens += [x5, q*inv(x5) % P]
    el = [sum(g for g, c in zip(gens, cs) if c) % P
          for cs in itertools.product((0, 1), repeat=len(gens)) if any(cs[1:])]
    out = []
    for n in (2, 3):
        # compare up to a sign/scale: 0/1 vectors are associate only if equal, and unit factors in Q
        # other than 1 are not tested
        seen = set(); cnt = 0
        for i, a in enumerate(el):
            tails = el[i:] if n == 2 else [b*c % P for j, b in enumerate(el[i:], i) for c in el[j:]]
            for b in tails: seen.add(a*b % P); cnt += 1
        out.append((n, cnt, cnt - len(seen)))
    print(name, "elements", len(el), "(n, multisets, collisions):", out, flush=True)
c = sys.argv[1]
run({"none": "stage4", "atom": "stage5 split atom x1x2+x3x4", "bad": "CONTROL split non-atom x1x2"}[c],
    None if c == "none" else c)
