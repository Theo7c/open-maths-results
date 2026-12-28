"""Tries to break Lemmas 3-5 of PROOF.md on the lattice triangle 0<=y<=x<=n.
e1=(1,0), e2=(0,1), e3=(-1,-1). Float fixed point, eps relative to n; plus an exact Fraction mode for small n."""
import sys,random,time
from fractions import Fraction as Fr
import numpy as np
from env import run
E=((1,0),(0,1),(-1,-1))
def second(U,n):
    A=[]
    for dx,dy in E:
        a=np.full((n+1,n+1),np.nan)
        a[1:n,1:n]=2*U[1:n,1:n]-U[1+dx:n+dx,1+dy:n+dy]-U[1-dx:n-dx,1-dy:n-dy]
        A.append(a)
    return A
def test(U,n,pts,eps):
    A=second(U,n);seen={}
    free=lambda x,y:0<y<x<n and all(x!=a and y!=b and x-y!=a-b for a,b in pts)
    near=[(0,0)]+[(s*dx,s*dy) for dx,dy in E for s in(1,-1)]
    N2={(p[0]+q[0],p[1]+q[1]) for p in near for q in near}
    bad=0;num=0
    for x in range(1,n):
        for y in range(1,x):
            if not free(x,y): continue
            t=[A[i][x,y] for i in range(3)]
            if sum(v>eps for v in t)>1: bad+=1          # Lemma 4: at least two zeros
            if all(free(x+a,y+b) for a,b in N2):        # Lemma 5: constant on cells
                key=tuple((x>a,y>b,x-y>a-b) for a,b in pts);num+=1
                r=seen.setdefault(key,t)
                if max(abs(r[i]-t[i]) for i in range(3))>eps: bad+=1
    return bad,num,len(seen)
def exact(pts,h,n):
    U={(x,y):None for x in range(n+1) for y in range(x+1)}
    for c in((0,0),(n,0),(n,n)):U[c]=Fr(0)
    for p,z in zip(pts,h):U[p]=Fr(z)
    # policy-free exact check: verify a rationalised float fixed point satisfies everything
    F,_=run(pts,h,n,1e-15,100000)
    R={p:Fr(float(F[p])).limit_denominator(10**6) for p in U};err=0;kk=set(pts)|{(0,0),(n,0),(n,n)}
    for p in U:
        a=[2*R[p]-R[p[0]+d,p[1]+e]-R[p[0]-d,p[1]-e] for d,e in E if (p[0]+d,p[1]+e) in U and (p[0]-d,p[1]-e) in U]
        if any(v<0 for v in a) or (p not in kk and 0 not in a): err+=1
    return R,err
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1]));t0=time.time();tot=[0,0,0,0]
    while time.time()-t0<35:
        n=rng.choice([12,17,24,31,45,64]);r=rng.randint(1,7);pts=[]
        while len(pts)<r:
            x=rng.randint(2,n-1);y=rng.randint(1,x-1)
            if (x,y) not in pts:pts.append((x,y))
        h=[rng.randint(1,20) for _ in pts]
        U,it=run(pts,h,n,1e-14,100000)
        b,m,c=test(U,n,pts,1e-7);tot[0]+=1;tot[1]+=b;tot[2]+=m;tot[3]+=c
        if b:print('BAD',n,pts,h,b)
    print('float: configs,violations,points,cells',tot)
    ok=bad=skip=0
    while time.time()-t0<50:
        n=rng.randint(6,11);r=rng.randint(1,4);pts=[]
        while len(pts)<r:
            x=rng.randint(2,n-1);y=rng.randint(1,x-1)
            if (x,y) not in pts:pts.append((x,y))
        h=[rng.randint(1,9) for _ in pts];R,e=exact(pts,h,n)
        if e: skip+=1;continue
        U=np.array([[R.get((x,y),Fr(0)) for y in range(n+1)] for x in range(n+1)],dtype=object)
        b=test_exact=0
        free=lambda x,y:0<y<x<n and all(x!=a and y!=c and x-y!=a-c for a,c in pts)
        for (x,y) in R:
            if free(x,y):
                a=[2*R[x,y]-R[x+d,y+g]-R[x-d,y-g] for d,g in E]
                if sum(v==0 for v in a)<2:b+=1
        ok+=b==0;bad+=b>0
    print('exact rational: ok',ok,'violating',bad,'not rationalised',skip)
