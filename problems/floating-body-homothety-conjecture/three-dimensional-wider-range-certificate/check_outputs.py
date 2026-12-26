"""Checks that out/ is complete and that every stored result was accepted. Exits with an error otherwise."""
import json, re
from pathlib import Path
p = Path("out")
def require(ok, label):
    if not ok: raise SystemExit("FAILED: " + label)
z = (p/"verify_all.out").read_text().splitlines()
want = sorted("lam [%d/%d, %d/%d] Dm %d/%d" % (*d["l0"], *d["l1"], *d["Dm"]) for d in json.load(open("certs.json")).values())
require(len(z) == 160 and all(x.startswith("PASS lam ") for x in z), "zonal")
require(sorted(x[5:].split(" margin ")[0] for x in z) == want, "zonal certificates do not match certs.json")
for i in range(16):
    s = (p/f"upper_{i}of16.out").read_text()
    require(f"part {i}/16 " in s and " COVERED accepted " in s, f"upper volume bound, part {i}")
t = list(p.glob("t_*.out"))
require(len(t) == 16 and all("]/200: COVERED accepted " in x.read_text() for x in t), "two-direction")
require(re.search(r"T=\s*0\.1859\s+slack .* PROVED", (p/"lower.out").read_text()), "lower volume bound")
require((p/"union.out").read_text().splitlines() == ["('zonal',) [(0.48, 0.67)]", "('zonal', 'both') [(0.44, 0.722)]"], "union")
print("All stored checks passed.")
