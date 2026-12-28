"""Linear-algebra check over F_101 of the two key annihilation facts (random finite length N):
 A = F[x,y]/(x,y)^3 : (x,y).Tor_2(N,E)=0          control: (x,y).Tor_1(N,E) != 0 sometimes, (x,y)^2 kills it
 B = F[[t^5,t^6,t^13,t^14]] : control t^5,t^6 do not kill Tor_1(Tr omega/trunc, omega), t^>=10 do;
     m.Tor_2(N,omega)=Tor_1(N,Y)^2.m=0 is checked by the exact factorisation Y->B->Y (last lines)
omega_B=(1,t,t^2).  Resolutions: for A computed by kernels over A; for B monomial, all pair syzygies."""
import random,sys
P=101
def rref(M,n):
    M=[r[:] for r in M];piv=[];r=0
    for c in range(n):
        k=next((i for i in range(r,len(M)) if M[i][c]),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r];iv=pow(M[r][c],-1,P);M[r]=[v*iv%P for v in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]:
                f=M[i][c];M[i]=[(a-f*b)%P for a,b in zip(M[i],M[r])]
        piv.append(c);r+=1
    return M[:r],piv
def null(M,n):   # vectors v with M v=0
    R,pv=rref(M,n);free=[c for c in range(n) if c not in pv];o=[]
    for f in free:
        v=[0]*n;v[f]=1
        for r,c in zip(R,pv): v[c]=-r[f]%P
        o.append(v)
    return o
def red(v,R,pv):
    v=v[:]
    for r,c in zip(R,pv):
        if v[c]:
            f=v[c];v=[(a-f*b)%P for a,b in zip(v,r)]
    return v
class Mod:  # quotient of Lam^r by random submodule; act[mon]=matrix rows: image of basis vector i
    def __init__(s,basis,mul,r,gens):
        n=len(basis);ix={b:i for i,b in enumerate(basis)}
        def act(m,v):
            w=[0]*(n*r)
            for k,c in enumerate(v):
                if c:
                    q=mul(basis[k%n],m)
                    if q in ix: w[(k//n)*n+ix[q]]=c
            return w
        sub=[act(m,g) for g in gens for m in basis];R,pv=rref(sub,n*r)
        keep=[c for c in range(n*r) if c not in pv];s.d=len(keep);s.act={}
        for m in basis:
            rows=[]
            for c in keep:
                e=[0]*(n*r);e[c]=1;w=red(act(m,e),R,pv);rows.append([w[k] for k in keep])
            s.act[m]=rows
        s.zero=[[0]*s.d for _ in range(s.d)]
    def poly(s,p):  # p: dict mon->coef
        M=[r[:] for r in s.zero]
        for m,c in p.items():
            if m in s.act:
                for i,r in enumerate(s.act[m]):
                    for j,v in enumerate(r): M[i][j]=(M[i][j]+c*v)%P
        return M
def bigmap(N,C): # C = list of columns (elements of F_{i-1}, dict per coordinate); returns rows=images of basis of N^cols
    rows=[]
    for col in C:
        ms=[N.poly(p) for p in col]
        for i in range(N.d): rows.append([v for m in ms for v in m[i]])
    return rows
def tor_killed(N,C1,C2,mons):
    """H=ker(N^{C1}->N^{C0})/im(N^{C2}); return dim, {mon: kills?}"""
    n=N.d*len(C1);B=bigmap(N,C1);tr=[list(x) for x in zip(*B)]
    Z=null(tr,n);I,pv=rref(bigmap(N,C2),n)
    out={}
    for m in mons:
        a=N.act.get(m,N.zero)
        def ap(v):
            w=[]
            for b in range(len(C1)):
                s=v[b*N.d:(b+1)*N.d];w+=[sum(s[i]*a[i][j] for i in range(N.d))%P for j in range(N.d)]
            return w
        out[m]=all(not any(red(ap(z),I,pv)) for z in Z)
    return len(Z)-len(I),out
random.seed(1)
def rnd(basis,r,supp):
    v=[0]*(len(basis)*r)
    for k in range(len(v)):
        if basis[k%len(basis)] in supp: v[k]=random.randrange(P) if random.random()<.6 else 0
    return v
# ---- A
bA=[(i,j) for d in range(3) for i in range(d,-1,-1) for j in [d-i]];mulA=lambda a,b:(a[0]+b[0],a[1]+b[1])
C1=[[{(0,1):1},{},{}],[{(1,0):1},{(0,1):P-1},{}],[{},{(1,0):1},{(0,1):P-1}],[{},{},{(1,0):1}]] # y e1, x e1-y e2, x e2-y e3, x e3
free=Mod(bA,mulA,1,[])
def kernel_cols(C,g):  # generators (all) of kernel of A^{len C}->A^g
    B=bigmap(free,C);Z=null([list(x) for x in zip(*B)],6*len(C))
    return [[{bA[i]:z[6*c+i] for i in range(6) if z[6*c+i]} for c in range(len(C))] for z in Z]
C2=kernel_cols(C1,3);C2=[c for c in C2]
assert len(C2)==24-(18-6)                       # Omega E has dim 12 => E=coker has dim 6
C3=kernel_cols(C2,4)
bad=ctrl=k2=0;T=int(sys.argv[1]) if len(sys.argv)>1 else 60
for t in range(T):
    r=random.choice([1,2,3]);N=Mod(bA,mulA,r,[rnd(bA,r,bA[1:]) for _ in range(random.randint(1,3))])
    d2,k=tor_killed(N,C2,C3,[(1,0),(0,1)]); d1,q=tor_killed(N,C1,C2,[(1,0),(0,1),(2,0),(1,1),(0,2)])
    bad+=not all(k.values());ctrl+=not(q[1,0] and q[0,1]);k2+=not(q[2,0] and q[1,1] and q[0,2])
print('A: trials',T,'| (x,y)Tor2!=0:',bad,'| control (x,y)Tor1!=0:',ctrl,'| (x,y)^2Tor1!=0:',k2)
# ---- B
TOP=int(sys.argv[2]) if len(sys.argv)>2 else 16;gB=(5,6,13,14);H=[h for h in range(60) if any(h==5*a+6*b+13*c+14*d for a in range(13) for b in range(11) for c in range(5) for d in range(5))]
Hs=set(H);bB=[h for h in H if h<TOP]
def pairs(g):      # all pair syzygies of monomial ideal (t^g_i); minimal n only
    o=[]
    for i in range(len(g)):
        for j in range(i+1,len(g)):
            S=[n for n in range(max(g),50) if n-g[i] in Hs and n-g[j] in Hs]
            for n in S:
                if not any(n-s in Hs and n!=s for s in S):
                    c=[{} for _ in g];c[i]={n-g[i]:1};c[j]={n-g[j]:P-1};o.append(c)
    return o
Y=(6,13,14,15)          # Omega(omega)=Y+Y, Y=(t^6,t^13,t^14,t^15), columns (t^u,-t^(u-1),0),(0,t^u,-t^(u-1))
D1Y=[[{u:1},{u-1:P-1},{}] for u in Y]+[[{},{u:1},{u-1:P-1}] for u in Y]
YS=pairs(Y);D2=[c+[{} for _ in Y] for c in YS]+[[{} for _ in Y]+c for c in YS]
# control: N = Tr(omega)/(t^TOP..), the module where Tor_1(N,omega) should detect tr(omega) exactly
def vec(col):           # row of the presentation matrix as an element of B^8
    v=[0]*(8*len(bB))
    for k,p in enumerate(col):
        for m,c in p.items(): v[k*len(bB)+bB.index(m)]=c
    return v
N=Mod(bB,lambda a,b:a+b,8,[vec([D1Y[c][r] for c in range(8)]) for r in range(3)])
d,q=tor_killed(N,D1Y,D2,(5,6,10,11,12,13,14))
print('B control N=Tr(omega) truncated at',TOP,': dim N',N.d,'dim Tor1',d,'killed by t^h:',q)
# exact factorisation proving m.Tor_2(N,omega)=0 : t^h on Y factors Y->B->Y by t^(h-g), t^g
Yset={g+h for g in Y for h in H if g+h<50}
for h in gB:
    f=[g for g in Yset if all((y+h-g) in Hs for y in Y)]
    print('  t^%d: Y->B->Y via t^(%d-g).t^g, g in'%(h,h),sorted(f)[:3])
