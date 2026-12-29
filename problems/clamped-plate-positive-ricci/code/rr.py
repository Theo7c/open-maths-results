"""Recomputes stored boxes of Theorems P (n=5) and W (n=6) with the present code: rr.py p|w first last SRC. SRC = folder with the old logs p-log-*.txt, w-log6-*.txt (only the box ends are read, plus old share and ratio for comparison).
Lines have the format of p-run.py / w-run.py, so p-check.py and w-check.py can read them; 'was' = old share and ratio."""
import sys,importlib,glob,time; sys.path.insert(0,'.'); sys.dont_write_bytecode=True
k,a,b,src=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]; rd=lambda g:[l.split() for f in glob.glob(src+'/'+g) for l in open(f) if l.startswith('OK')]
if k=='p': M=importlib.import_module('p-run'); L=sorted(rd('p-log-*.txt'),key=lambda t:-float(t[1]))
else: W=importlib.import_module('w-lib'); W.set_n(6); L=sorted(rd('w-log6-*.txt'),key=lambda t:float(t[1]))
for t in L[a:b]:
    q=time.time()
    try:
        if k=='p': ok,m,nc,s,d=M.box(t[1],t[2]); w='margin'
        else: r,sh,n,d,X=W.box(float(t[1]),float(t[2])); m=r[0]; ok=m>1; s=W.mp.nstr(sh,4); w='ratio'
    except AssertionError as e: print('OPEN',t[1],t[2],str(e)[:80],flush=True); continue
    print('OK' if ok else 'OPEN',t[1],t[2],'share',s,w,'%.4g'%m,'was',t[4],t[6],'t','%.1f'%(time.time()-q),flush=True)
