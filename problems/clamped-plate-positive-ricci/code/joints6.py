"""joints6.py n logfile...: at the lower end z of every chunk in the logs (T(R) and c* runs) the root bracket printed there ('ends', lossless doubles) holds the FIRST zero of the clamped determinant ch(.,z).
Replaces rerun-outside5/joints5.py (REVIEW-OUTSIDE-6, item 4), which tested a new bracket near a rounded K. Run in the folder with aa-box.py and the logs.
Proof per z. s=sign of ch_K on [0,a0]: with ch(0)=0 there is no zero in (0,a0] and ch has sign s there. The grid runs from a0 to the printed upper end exactly. Up to the first cell not cleared, ch has sign s; from there on ch_K has sign -s.
So there is at most one zero from that cell to the printed upper end and none before. The printed bracket has a verified sign change, so it holds that zero, and it is the first one. Inside a chunk, slices()/run() with follow() stay on one curve."""
if not __debug__: raise SystemExit('never run with python -O')
import sys,re,os; n=int(sys.argv[1]); os.environ['AAN']=str(n); sys.dont_write_bytecode=True; sys.path.insert(0,os.getcwd())
import importlib; b=importlib.import_module('aa-box'); np,I=b.np,b.I; assert b.n==n
def first(z,k0,k1):
    one=lambda m:I(np.full(m,z)); a0=.02*n; assert a0<=k0<k1<n*3
    p=b.Par(I(np.array([k0,k1])),one(2)).ch; assert (p.a[0]>0 and p.b[1]<0) or (p.b[0]<0 and p.a[1]>0),'no sign change on the printed bracket'
    P=b.Par(I(np.array([0.]),np.array([a0])),one(1)); s=np.sign(P.chK.a[0]); assert s*P.chK.a[0]>0 and s*P.chK.b[0]>0
    top=.985*k1; m=1000*n; g=np.concatenate([np.linspace(a0,top,m+1),np.linspace(top,k1,201)[1:]]); assert g[0]==a0 and g[-1]==k1 and np.all(np.diff(g)>0)
    lo,hi=g[:-1],g[1:]; P=b.Par(I(lo,hi),one(len(lo))); Pm=b.Par(I((lo+hi)/2),one(len(lo))).ch; r=b.up(P.chK.mag()*b.up(hi-lo))
    ok=np.where(s>0,b.dn(Pm.a-r)>0,b.up(Pm.b+r)<0); mono=(P.chK.a*s<0)&(P.chK.b*s<0); f=np.flatnonzero(~ok); assert len(f); return bool(np.all(mono[f[0]:]))
bad=c=0; seen={}
for f in sys.argv[2:]:
    for l in open(f):
        if l[0]=='#' or 'zR ' not in l or l.startswith('  '): continue
        m=re.search(r'zR ([\d.]+?)\.\.([\d.]+) .* ends (\S+) (\S+) (\S+) (\S+) ',l); assert m,('no ends',l); key=tuple(float(m[i]) for i in(1,3,4)); c+=1
        if key not in seen: seen[key]=first(*key)
        if not seen[key]: bad+=1; print('NOT FIRST',f,key)
assert c; print('n',n,'chunks',c,'different starts',len(seen),'not proved first zero',bad); sys.exit(bad>0)
