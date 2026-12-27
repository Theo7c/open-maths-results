"""Independent look at the saved cells (Lean does its own check). usage: python3 search/report.py [L0_L1 ...]
Exact fractions: the cells are pairwise disjoint (interiors) and their volumes add up to the whole block, so no gap (both files)."""
import json, sys, glob, os
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__))
rd = lambda p: [json.loads(x) for x in open(p)]
box = lambda c: [(F(c['l0']), F(c['l1'])), (F(c['D0']), F(c['D1'])), (F(c['i0']), F(c['i1']))]
def vol(b):
    v = F(1)
    for x, y in b:
        assert x < y; v *= y - x
    return v
names = sys.argv[1:] or sorted(os.path.basename(p)[6:-6] for p in glob.glob(here + '/cells_*.jsonl'))
for n in names:
    a, c = rd(f'{here}/cells_{n}.jsonl'), rd(f'{here}/coarse_{n}.jsonl')
    l0, l1 = (F(int(t), 1000) for t in n.split('_'))
    D0 = min(F(x['D0']) for x in a)
    root = [(l0, l1), (D0, F(913, 500)), (F(0), F(1440))]
    for cells in (a, c):
        A = sorted(map(box, cells))
        assert all(r[0] <= s[0] and s[1] <= r[1] for b in A for r, s in zip(root, b))
        for i, p in enumerate(A):
            for q in A[i+1:]:
                if q[0][0] >= p[0][1]: break
                assert not all(max(s[0], t[0]) < min(s[1], t[1]) for s, t in zip(p, q)), 'overlap'
        assert sum(map(vol, A)) == vol(root), 'gap'
    acc = [x for x in a if x['kind'] == 'accepted']; ca = [x for x in c if x['kind'] == 'accepted']
    print(f"{n}: D >= {root[1][0]}, no gap, search: accepted {len(acc)}, empty {len(a)-len(acc)}; Lean: accepted {len(ca)}, empty {len(c)-len(ca)}; least margin {min(x['margin'] for x in acc):.2e} as searched, "
          f"{min(x['margin'] for x in ca):.2e} on the meshes used in Lean, shell steps {sum(2*x['N']**2*x['m'] for x in ca)}")
