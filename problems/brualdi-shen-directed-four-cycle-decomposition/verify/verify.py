"""Independent exact verifier (stdlib only, no hashing tricks, shares no code with the search).
A net matrix (antisymmetric 8x8 integer matrix X, X[i][j]= #(i->j) - #(j->i)) is encoded exactly as
sum_{i<j} X[i][j]*16^idx, a Python integer. Entries used have |X|<=7, so the encoding is injective.
Certificate: sets C_0,C_1,C_2 of nets for S0={0,1,2,3}. Checks:
 (a) C_0 = the 24 matchings of S0;  (b) each C_t contains a matching of S0 (count printed);
 (c) for every t, every column v with <v,S0>=-4, every column w with <w,S0+v>=-4, with S'=S0+v+w:
     {P+Q+T : P in C_t, Q in M(v), T in M(w), |P+Q|<=6} contains g(C_u) for some u and some
     bijection g:[8]->[8] with g(S0)=S', or g(S0)=complement(S') composed with reversal."""
import json,time,sys
from itertools import permutations,combinations
if not __debug__: raise SystemExit("Verification requires assertions. Disable Python optimization.")
t0=time.time()
part=[int(x) for x in sys.argv[1:]] or [0,1,2]
IJ=[(i,j) for i in range(8) for j in range(i+1,8)]
E=[[0]*8 for _ in range(8)]
for k,(i,j) in enumerate(IJ): E[i][j]=16**k; E[j][i]=-16**k
cols=[tuple(1 if i in c else -1 for i in range(8)) for c in map(set,combinations(range(8),4))]
def M(s):
    p=[i for i in range(8) if s[i]>0]; q=[i for i in range(8) if s[i]<0]
    return [sum(E[a][b] for a,b in zip(p,r)) for r in permutations(q)]
MM={s:M(s) for s in cols}
OFF=sum(8*16**k for k in range(28))
def weight(x):
    x+=OFF; w=0
    while x: w+=abs((x&15)-8); x>>=4
    return w
S0=(1,)*4+(-1,)*4
raw=json.load(open('certificate_m8.json'))
if len(raw)!=3 or any(len(r)!=28 or any(type(e) is not int for e in r) for c in raw for r in c):
    raise ValueError("expected three classes of integer nets on 28 pairs")
C=[sorted((sum(e*16**k for k,e in enumerate(r)) for r in c)) for c in raw]
assert all(abs(e)<=6 for c in raw for r in c for e in r)
# sparse arcs for relabelling
A=[[[(IJ[k][0],IJ[k][1],e) for k,e in enumerate(r) if e] for r in c] for c in raw]
assert set(C[0])==set(MM[S0]); 
print('sizes',[len(c) for c in C],'matchings',[len(set(c)&set(MM[S0])) for c in C])
assert all(set(c)&set(MM[S0]) for c in C)
wc={}
def light(x):
    if x not in wc: wc[x]=weight(x)<=6
    return wc[x]
def find(B,Sp):
    pos=[i for i in range(8) if Sp[i]>0]; neg=[i for i in range(8) if Sp[i]<0]
    for u in (2,1,0):
        if len(A[u])>len(B): continue
        for sg,(p,q) in ((1,(pos,neg)),(-1,(neg,pos))):
            for a in permutations(p):
                for b in permutations(q):
                    g=a+b
                    if all(sum(sg*e*E[g[i]][g[j]] for i,j,e in r) in B for r in A[u]): return u,sg,g
    return None
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
n=0; used={}
for t in part:
    for v in cols:
        if dot(v,S0)!=-4: continue
        s=tuple(x+y for x,y in zip(S0,v))
        F={x for P in C[t] for Q in MM[v] if light(x:=P+Q)}
        for w in cols:
            if dot(w,s)>=0: continue
            Sp=tuple(x+y for x,y in zip(s,w)); assert Sp in MM
            B={x+T for x in F for T in MM[w]}
            r=find(B,Sp); assert r,('FAIL',t,v,w)
            used[t,r[0]]=used.get((t,r[0]),0)+1; n+=1
print('transitions verified',n,'t->u counts',used,'time',round(time.time()-t0,1))
