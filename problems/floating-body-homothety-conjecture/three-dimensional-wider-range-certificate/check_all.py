"""Runs verify_zonal.verify on every certificate in certs.json.   usage: python check_all.py [part parts]   (default 0 1)"""
import json, sys
from verify_zonal import verify
p, q = map(int, sys.argv[1:3]) if len(sys.argv) > 2 else (0, 1)
for name, d in list(json.load(open("certs.json")).items())[p::q]:
    w = verify(d)
    print("PASS" if w[0] > 0 else "FAIL", "lam [%d/%d, %d/%d]" % (*d["l0"], *d["l1"]), "Dm %d/%d" % tuple(d["Dm"]), "margin %.5f" % float(w[0]), "at z-cell", w[1], "shell", w[2], flush=True)
    if w[0] <= 0: raise SystemExit("certificate failed: " + name)
