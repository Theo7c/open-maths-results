"""Sanity checks (not part of the proof) for GQ65, exact arithmetic mod a prime.
C = path algebra of a:1->2 with loops x at 1, y at 2 (e1 a = a = a e2), relation x a = a y.
Grading A: a in degree 0, x,y in degree 1  (A_0 = kA_2, not semisimple).
Grading B: a,x,y in degree 1 (B_0 = k x k), transported by a non-homogeneous automorphism phi.
Ext^1 dims are computed as dim Der - dim Hom_k + dim Hom_C from the presentation."""
import random
p=1000003; random.seed(65)
def mul(A,B): return [[sum(a*b for a,b in zip(r,c))%p for c in zip(*B)] for r in A]
def add(A,B,s=1): return [[(a+s*b)%p for a,b in zip(r,q)] for r,q in zip(A,B)]
def I(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def Z(m,n): return [[0]*n for _ in range(m)]
def sc(c,A): return [[c*a%p for a in r] for r in A]
def rank(M):
    M=[r[:] for r in M]; r=0
    for c in range(len(M[0]) if M else 0):
        k=next((i for i in range(r,len(M)) if M[i][c]%p),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; v=pow(M[r][c],-1,p); M[r]=[a*v%p for a in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]: f=M[i][c]; M[i]=[(a-f*b)%p for a,b in zip(M[i],M[r])]
        r+=1
    return r
# relations: list of (coeff, word); empty word = 1
def rels_C():
    R=[[(1,('e','e')),(-1,('e',))],[(1,('f','f')),(-1,('f',))],[(1,('e',)),(1,('f',)),(-1,())]]
    for g,l,r in (('a','e','f'),('x','e','e'),('y','f','f')): R+=[[(1,(l,g)),(-1,(g,))],[(1,(g,r)),(-1,(g,))]]
    return R+[[(1,('x','a')),(-1,('a','y'))]]
def ev(w,M,n):
    P=I(n)
    for g in w: P=mul(P,M[g])
    return P
def ismod(R,M,n):
    for r in R:
        S=Z(n,n)
        for c,w in r: S=add(S,ev(w,M,n),c)
        if any(any(q) for q in S): return False
    return True
def ext1(R,M,N):
    G=sorted(M); m=len(M[G[0]]); n=len(N[G[0]])
    cols=[]; hom=[]
    for g in G:
        for i in range(n):
            for j in range(m):
                E=Z(n,m); E[i][j]=1; col=[]
                for r in R:
                    S=Z(n,m)
                    for c,w in r:
                        for k,h in enumerate(w):
                            if h==g: S=add(S,mul(mul(ev(w[:k],N,n),E),ev(w[k+1:],M,m)),c)
                    col+=sum(S,[])
                cols.append(col)
    der=len(cols)-rank(cols)
    for i in range(n):
        for j in range(m):
            E=Z(n,m); E[i][j]=1; col=[]
            for g in G: col+=sum(add(mul(N[g],E),mul(E,M[g]),-1),[])
            hom.append(col)
    h=len(hom)-rank(hom)
    return der-n*m+h
def rnd(m,n): return [[random.randrange(p) for _ in range(n)] for _ in range(m)]
def block(d1,d2,X,a,Y):
    n=d1+d2; o=lambda B,i0,j0:[[B[i-i0][j-j0] if i0<=i<i0+len(B) and j0<=j<j0+len(B[0]) else 0 for j in range(n)] for i in range(n)]
    e=Z(n,n); f=Z(n,n)
    for i in range(n): (e if i<d1 else f)[i][i]=1
    return dict(e=e,f=f,x=o(X,0,0) if d1 else Z(n,n),y=o(Y,d1,d1) if d2 else Z(n,n),a=o(a,0,d1) if d1 and d2 else Z(n,n))
def twist(M,t,deg): return {g:sc(pow(t,deg[g],p),M[g]) for g in M}
gA=dict(e=0,f=0,a=0,x=1,y=1); gB=dict(e=0,f=0,a=1,x=1,y=1)
c,s=7,11
def phi(M):   # M o phi ; phi = conj by u=1+s*x*a  after  x->x+c e, y->y+c f
    n=len(M['e']); q=mul(M['x'],M['a']); u=add(I(n),q,s); v=add(I(n),q,-s)
    N=dict(M); N['x']=add(M['x'],M['e'],c); N['y']=add(M['y'],M['f'],c)
    return {g:mul(mul(u,N[g]),v) for g in N}
R=rels_C()
S=[block(1,0,[[0]],None,None),block(0,1,None,None,[[0]])]
T=[phi(m) for m in S]
assert all(ismod(R,m,1) for m in S+T)
QA=[[ext1(R,m,n) for n in S] for m in S]; QB=[[ext1(R,m,n) for n in T] for m in T]
print("Ext^1 on simples of A_0:",QA," on simples of B_0:",QB); assert QA==QB
strict=0
def rmod():
    d=random.choice([1,2]); X=rnd(d,d); return block(d,d,X,random.choice([I(d),Z(d,d)]),X)
for _ in range(25):
    M,N=rmod(),rmod()
    if random.random()<.5: M,N=phi(M),phi(N)
    m,n=len(M['e']),len(N['e']); assert ismod(R,M,m) and ismod(R,N,n)
    for deg in (gA,gB):
        E=[ext1(R,twist(M,t,deg),twist(N,t,deg)) for t in (1,5,0)]
        assert E[0]==E[1]<=E[2]; strict+=E[1]<E[2]
        ranks={rank(phi(twist(M,t,deg))['e']) for t in (0,1,2,3)}   # non-homogeneous idempotent phi(e)
        assert len(ranks)==1
print("semicontinuity and constant idempotent rank: 25 random pairs, 2 gradings, strict jumps:",strict)
# control: node k[x,y]/(xy): point (1,0) has Ext^1 = 1, origin has 2
N=[[(1,('x','y'))],[(1,('y','x'))]]
pt=lambda a,b:dict(x=[[a]],y=[[b]])
print("node: Ext^1 at (1,0), origin:",ext1(N,pt(1,0),pt(1,0)),ext1(N,pt(0,0),pt(0,0)))
