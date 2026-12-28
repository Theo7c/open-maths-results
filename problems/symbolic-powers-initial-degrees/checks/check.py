"""Finite checks for PROOF.md.  usage: check.py alpha p q r e nmax | formula | local
alpha: exact alpha(I^(n)) by linear algebra over F_p (w=1; u = x+prod y_j^e makes J^n monomial)."""
import sys, itertools, random
from math import comb
def rank_full(cols,p):
    """True if the sparse vectors (dicts) are linearly independent mod p"""
    piv={}
    for c in cols:
        c=dict(c)
        while c:
            k=min(c)
            if k not in piv: break
            f=c[k]
            for a,b in piv[k].items():
                v=(c.get(a,0)-f*b)%p
                if v: c[a]=v
                else: c.pop(a,None)
        if not c: return False
        k=min(c); i=pow(c[k],-1,p); piv[k]={a:b*i%p for a,b in c.items()}
    return True
def alpha(p,q,r,e,n):
    for d in range(1,10**6):
        cols=[]
        for m in itertools.product(range(d+1),repeat=r+1):
            if sum(m)>d: continue
            j,a=m[0],m[1:]; c={}
            for i in range(j+1):              # x^j=(u-Y)^j
                co=comb(j,i)*(-1)**(j-i)%p
                b=tuple(t+e*(j-i) for t in a)
                if co and i+sum(t//(e*q) for t in b)<n: c[(i,)+b]=co
            cols.append(c)
        if not rank_full(cols,p): return d
def mul(f,g,p):
    h={}
    for a,b in f.items():
        for c,d in g.items():
            k=tuple(map(sum,zip(a,c))); h[k]=(h.get(k,0)+b*d)%p
    return {k:v for k,v in h.items() if v}
def pw(f,n,p):
    h={(0,)*len(next(iter(f))):1}
    for _ in range(n): h=mul(h,f,p)
    return h
def der(f,j,p): 
    return {k[:j]+(k[j]-1,)+k[j+1:]:v*k[j]%p for k,v in f.items() if v*k[j]%p}
def rnd(D,p,deg,t): return {tuple(random.randrange(deg+1) for _ in range(D)):random.randrange(1,p) for _ in range(t)}
def formula():
    n=0
    for p,E in ((2,1),(2,2),(2,3),(3,1),(3,2),(5,1)):
        for D in (2,3):
            for _ in range(12):
                h=rnd(D,p,3,3); j=random.randrange(D); P=p**E; dh=der(h,j,p)
                g=mul(mul(pw(h,P-1,p),dh,p),{tuple(0 if i==j else P-1 for i in range(D)):1},p) if dh else {}
                k={tuple((a-P+1)//P for a in m):v for m,v in g.items() if all(a%P==P-1 for a in m)}
                assert k==dh,(p,E,h,j); n+=1
    print("trace formula: ok,",n,"cases")
def inpow(m,gens,n,memo):
    if n<=0: return True
    key=(m,n)
    if key not in memo:
        memo[key]=any(all(a>=b for a,b in zip(m,g)) and inpow(tuple(a-b for a,b in zip(m,g)),gens,n-1,memo) for g in gens)
    return memo[key]
def local():
    tot=sharp=0
    for D in (2,3):
        for p,q in ((2,2),(2,4),(3,3)):
            for _ in range(150):
                gens=[tuple(random.randrange(1,5) if i==j else 0 for i in range(D)) for j in range(D)]
                gens+=[tuple(random.randrange(4) for _ in range(D)) for _ in range(random.randrange(3))]
                gens=[g for g in gens if any(g)]; memo={}
                H=rnd(D,p,3,3)
                if (0,)*D in H: continue
                F={tuple(q*a for a in m):v for m,v in H.items()}
                n=0
                while all(inpow(m,gens,n+1,memo) for m in F): n+=1
                for j in range(D):
                    dh=der(H,j,p)
                    if not dh or n==0: continue
                    L=mul(pw(H,q-1,p),dh,p); tot+=1
                    if not L: continue
                    assert all(inpow(m,gens,n-D+1,memo) for m in L),(gens,H,p,q,n)
                    sharp+=not all(inpow(m,gens,n-D+2,memo) for m in L)
    print("local theorem: ok,",tot,"cases;",sharp,"where exponent n-D+2 fails")
random.seed(1)
if sys.argv[1]=="alpha":
    p,q,r,e,N=map(int,sys.argv[2:]); v=[alpha(p,q,r,e,n) for n in range(1,N+1)]
    print(f"p={p} q={q} r={r} e={e}: alpha={v} predicted={[q*-(-n//r) for n in range(1,N+1)]}")
else: globals()[sys.argv[1]]()
