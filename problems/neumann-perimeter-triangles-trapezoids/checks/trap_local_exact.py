"""Rigorous version of trap_local.py .02 A: mu_3 p^2 <= 9 pi^2 for all trapezoids with 0<=g<=1/50, 0<=al<=1/50,
|be-1|<=1/50, equality only at (0,0,1), the 2:1 rectangle on its long side.  Proof: notes 13.7.
Every number below is an integer, a Fraction or an exact element of Q(sqrt2)[pi,1/pi]; no floating point is used except
to print.  Trusted: Python integers/Fractions, math.isqrt, 20 decimals of pi.
Usage: trap_local_exact.py          exit 0 = PASS, 1 = not proved (any error also gives a nonzero code)"""
import sys,time,itertools
from fractions import Fraction as Fr
from math import isqrt
r=Fr(1,50)

class Fail(Exception): pass
def need(ok,what):                      # explicit, so that python -O changes nothing
    if ok is not True: raise Fail(what)

# ---------- outward rational bounds
GR=1<<90
dn=lambda x: Fr((x.numerator*GR)//x.denominator,GR)
up=lambda x: -dn(-x)
PI=(Fr(314159265358979323846,10**20),Fr(314159265358979323847,10**20))
S2=(Fr(isqrt(2*GR*GR),GR),Fr(isqrt(2*GR*GR)+1,GR))
def _pw(e,f):
    lo,hi=(PI[0]**e,PI[1]**e) if e>=0 else (1/PI[1]**-e,1/PI[0]**-e)
    return (dn(lo*S2[0]),up(hi*S2[1])) if f else (dn(lo),up(hi))
_tab={}

class Q:
    """exact number sum q * pi^e * sqrt2^f, f in {0,1}; stored as {(e,f): q}, zero terms removed"""
    __slots__=('t','_b')
    def __init__(s,t): s.t={k:v for k,v in t.items() if v!=0}; s._b=None
    def __add__(s,o):
        t=dict(s.t)
        for k,v in o.t.items(): t[k]=t.get(k,0)+v
        return Q(t)
    def __mul__(s,o):
        t={}
        for (e,f),v in s.t.items():
            for (a,b),w in o.t.items():
                k=(e+a,(f+b)%2); t[k]=t.get(k,0)+(2*v*w if f and b else v*w)
        return Q(t)
    def __neg__(s): return Q({k:-v for k,v in s.t.items()})
    def __sub__(s,o): return s+(-o)
    def bounds(s):
        if s._b is None:
            lo=hi=Fr(0)
            for k,v in s.t.items():
                if k not in _tab: _tab[k]=_pw(*k)
                a,b=_tab[k]; lo+=v*(a if v>0 else b); hi+=v*(b if v>0 else a)
            s._b=(dn(lo),up(hi))
        return s._b
    def mag(s): lo,hi=s.bounds(); return max(-lo,hi)          # upper bound of the absolute value
    def zero(s): return not s.t                               # exact
    def inverse(s):
        need(len(s.t)==1,'inverse of a non-monomial'); (k,v),=s.t.items(); need(k[1]==0,'sqrt2 in a denominator')
        return Q({(-k[0],0):1/v})
def q(x,e=0,f=0): return Q({(e,f):Fr(x)})
ONE=q(1)

# ---------- Taylor models: polynomial of degree <=3 in th=(g,al,b), plus an error of size <= R|th|^4, |th|=max|th_i|<=r
O=(0,0,0)
class TM:
    __slots__=('c','R')
    def __init__(s,c,R=Fr(0)): s.c={k:v for k,v in c.items() if not v.zero()}; s.R=up(R)
    def __add__(s,o):
        c=dict(s.c)
        for k,v in o.c.items(): c[k]=c[k]+v if k in c else v
        return TM(c,s.R+o.R)
    def __neg__(s): return TM({k:-v for k,v in s.c.items()},s.R)
    def __sub__(s,o): return s+(-o)
    def __mul__(s,o):
        c={}; hi={}
        for k,v in s.c.items():
            for m,w in o.c.items():
                e=tuple(a+b for a,b in zip(k,m)); t=c if sum(e)<=3 else hi; x=v*w; t[e]=t[e]+x if e in t else x
        R=sum((v.mag()*r**(sum(e)-4) for e,v in hi.items()),Fr(0))
        return TM(c,R+s.sup()*o.R+s.R*o.sup()+s.R*o.R*r**4)
    def sup(s): return up(sum((v.mag()*r**sum(k) for k,v in s.c.items()),Fr(0)))      # polynomial part
    def dev(s): return up(sum((v.mag()*r**sum(k) for k,v in s.c.items() if k!=O),Fr(0))+s.R*r**4)
    def ser(s,a,rem):                   # f(c0+x)=a0+a1 x+a2 x^2+a3 x^3 + error, |error| <= rem |x|^4
        x=TM({k:v for k,v in s.c.items() if k!=O},s.R); out=const(a[0]); pw=const(ONE)
        for ak in a[1:]: pw=pw*x; out=out+pw*const(ak)
        lip=sum((v.mag()*r**(sum(k)-1) for k,v in x.c.items()),Fr(0))+x.R*r**3        # |x| <= lip |th|
        return TM(out.c,out.R+rem*lip**4)
def const(x): return TM({O:x})
def positive(s,what):                   # s>0 on the whole box; returns a positive lower bound
    m=s.c.get(O,Q({})).bounds()[0]-s.dev(); need(m>0,what+' not positive'); return m
def inv(s):                             # 1/(c+x) = 1/c-x/c^2+x^2/c^3-x^3/c^4 + x^4/(c^4 (c+x))
    m=positive(s,'denominator'); i=s.c[O].inverse(); a=[i]
    for _ in range(3): a.append(-(a[-1]*i))
    return s.ser(a,i.mag()**4/m)
def root1(s):                           # sqrt(1+x); 4th derivative/24 is -5/128 (1+x)^(-7/2)
    need(s.c[O].t==ONE.t,'root is not centred at 1'); m=positive(s,'radicand')
    return s.ser([ONE,q(Fr(1,2)),q(Fr(-1,8)),q(Fr(1,16))],Fr(5,128)/min(m,Fr(1))**4)
g,al,b=[TM({tuple(int(i==j) for j in range(3)):ONE}) for i in range(3)]
num=lambda x: const(q(x))

# ---------- exact integrals.  A trigonometric sum is {('c'|'s',n): Q}, meaning cos or sin of n*pi*x/2
def tmul(A,B):
    R={}
    def put(k,n,v):
        if n<0: n=-n; v=-v if k=='s' else v
        if not(k=='s' and n==0): R[k,n]=R[k,n]+v if (k,n) in R else v
    for (k,n),v in A.items():
        for (l,m),w in B.items():
            h=v*w*q(Fr(1,2))
            if k=='c' and l=='c': put('c',n-m,h); put('c',n+m,h)
            elif k=='s' and l=='s': put('c',n-m,h); put('c',n+m,-h)
            else:
                if k=='c': n1,m1=m,n    # sin(n1)cos(m1)
                else: n1,m1=n,m
                put('s',n1+m1,h); put('s',n1-m1,h)
    return R
SIN=(0,1,0,-1); COS=(1,0,-1,0)
def prim(k,n,m,x):                      # antiderivative of X^m cos|sin(n pi X/2) at the integer x
    if n==0: return q(Fr(x**(m+1),m+1)) if k=='c' else Q({})
    iw=q(Fr(2,n),-1); s=SIN[n*x%4]; c=COS[n*x%4]
    if k=='c': v=iw*q(x**m*s); return v-iw*q(m)*prim('s',n,m-1,x) if m else v
    v=-(iw*q(x**m*c)); return v+iw*q(m)*prim('c',n,m-1,x) if m else v
def integral(A,m,x0,x1):
    t=Q({})
    for (k,n),v in A.items(): t=t+v*(prim(k,n,m,x1)-prim(k,n,m,x0))
    return t
def diff(A): return {('s' if k=='c' else 'c',n):v*q(Fr(-n if k=='c' else n,2),1) for (k,n),v in A.items() if n}
SX=[{('c',0):ONE},{('s',1):ONE},{('c',2):ONE},{('s',3):ONE}]; SY=[{('c',2*k):ONE} for k in range(6)]
_int={}
def ten(i,j,mx,dx,my,dy):
    """int xi^mx Y^my over (-1,1)x(0,1) of factor_i factor_j; dx,dy = which of the two factors are differentiated"""
    def one(F,a,b,m,d,x0,name):
        key=(name,a,b,m,d)
        if key not in _int:
            A=diff(F[a]) if d[0] else F[a]; B=diff(F[b]) if d[1] else F[b]; _int[key]=integral(tmul(A,B),m,x0,1)
        return _int[key]
    return one(SX,i[0],j[0],mx,dx,-1,'x')*one(SY,i[1],j[1],my,dy,0,'y')

# ---------- the form N = 9pi^2/p^2 M - K, entry by entry
def lam():                              # 9 pi^2/p^2
    h=inv(b+num(1)); d=al*h; L=[root1(h*h+(d+s)*(d+s)) for s in (g,-g)]
    p=num(2)-g+(L[0]+L[1])*num(Fr(1,2)); return inv(p*p)*const(q(9,2))
def entry(i,j,L):
    XX=(1,1); NO=(0,0)
    def over(mx):                       # int xi^mx V_xi W_xi/(1-gY), remainder by Cauchy-Schwarz (notes 13.7)
        t=TM({}); gk=num(1)
        for k in range(4): t=t+gk*const(ten(i,j,mx,XX,k,NO)); gk=gk*g if k<3 else gk
        return TM(t.c,t.R+Fr(i[0]*j[0],20)*PI[1]**2/(1-r))
    cross=lambda mx: const(ten(i,j,mx,(1,0),0,(0,1))+ten(i,j,mx,(0,1),0,(1,0)))
    M=const(ten(i,j,0,NO,0,NO))-g*const(ten(i,j,0,NO,1,NO))
    A=over(0)
    B=const(ten(i,j,0,NO,0,XX))-g*const(ten(i,j,0,NO,1,XX))+g*cross(1)+g*g*over(2)
    C=cross(0)+num(2)*g*over(1); be=b+num(1)
    return L*M-(num(1)+al*al)*A-be*be*B+al*be*C

# trial vector v = sqrt2 cos(pi xi) - cos(pi Y) + g(..)+al(..)+b(..): given exact numbers, {(i,k): (g,al,b)}, over 1000
TRIAL={(2,0):(-1000,0,2000),(0,1):(-1414,0,2828),(1,1):(0,6114,0),(2,1):(1433,0,0),
       (3,0):(0,-324,0),(3,1):(0,408,0),(1,3):(0,185,0),(1,2):(0,-83,0),(3,3):(0,89,0),(0,3):(-72,0,0),(2,2):(-68,0,0)}
U1=(2,0); U2=(0,1); PHI=(1,0); CST=(0,0)

def prove(show=True):
    fmt=lambda x: '%.4f'%float(x)
    L=lam(); fs=sorted(set(TRIAL)|{U1,U2,PHI,CST}); N={}
    for x,i in enumerate(fs):
        for j in fs[x:]: N[i,j]=N[j,i]=entry(i,j,L)
    V={k:sum((v*num(Fr(t,1000)) for v,t in zip((g,al,b),TRIAL.get(k,(0,0,0)))),TM({})) for k in set(TRIAL)|{U1,U2}}
    V[U1]=V[U1]+const(q(1,0,1)); V[U2]=V[U2]-num(1)
    NV={i:sum((N[i,j]*V[j] for j in V),TM({})) for i in fs}
    t11,t12,t22,t13,t23=N[CST,CST],N[CST,PHI],N[PHI,PHI],NV[CST],NV[PHI]
    t33=sum((V[i]*NV[i] for i in V),TM({}))
    m1=positive(t11,'t11'); i1=inv(t11); s22=t22-t12*t12*i1; m2=positive(s22,'s22')
    s23=t23-t12*t13*i1; F=t33-t13*t13*i1-s23*s23*inv(s22)
    get=lambda *e: F.c.get(e,Q({}))
    for e in ((0,0,0),(0,1,0),(0,0,1)): need(get(*e).zero(),'coefficient %s of F is not exactly zero'%(e,))
    lin=get(1,0,0).bounds()[0]; need(lin>=0,'linear coefficient in g is negative')
    cub=sum((v.mag() for e,v in F.c.items() if sum(e)==3),Fr(0))*r+F.R*r*r
    # F >= (lin/r) g^2 + quadratic part - cub |th|^2; lower bounds on the diagonal, off-diagonal midpoint and radius
    def mid(x): lo,hi=x.bounds(); return (lo+hi)/2,(hi-lo)/2
    ga,e1=mid(get(1,1,0)); ga=min(ga,Fr(0)); gb,e2=mid(get(1,0,1)); ab,e3=mid(get(0,1,1))
    D=[get(2,0,0).bounds()[0]+lin/r,get(0,2,0).bounds()[0],get(0,0,2).bounds()[0]]
    def pd(mu):
        s=cub+e1+e2+e3+mu; a,d,f=[x-s for x in D]; u,v,w=ga/2,gb/2,ab/2
        return a>0 and a*d-u*u>0 and a*(d*f-w*w)-u*(u*f-w*v)+v*(u*w-d*v)>0
    need(pd(Fr(0)),'quadratic form minus cubic and remainder terms is not positive definite')
    mu=Fr(0)
    while pd(mu+Fr(1,100)): mu+=Fr(1,100)
    if show:
        print('t11 >=',fmt(m1),' s22 >=',fmt(m2),' lin >=',fmt(lin),' cubic+remainder <=',fmt(cub),' (R <= %s)'%fmt(F.R))
        print('diagonal (g with lin/r, al, b):',*map(fmt,D),' off-diagonal g*al, g*b, al*b:',fmt(ga),fmt(gb),fmt(ab))
        print('F >= %s (g^2+al^2+b^2) on the box'%fmt(mu))
    return mu,N,fs

def box():
    """the box proved here is the one trap_cert_exact.py leaves out (its region A)"""
    import trap_cert_exact as E
    B=(Fr(0),r,Fr(0),r,1-r,1+r); need(E.inside(B),'trap_cert_exact.py does not exclude this box'); e=Fr(1,10**9)
    for k,s in ((1,1),(3,1),(4,-1),(5,1)):
        W=list(B); W[k]+=s*e; need(not E.inside(tuple(W)),'trap_cert_exact.py excludes more than this box')
if __name__=='__main__':
    T0=time.time()
    try: prove(); box()
    except Fail as e: print('NOT PROVED:',e); sys.exit(1)
    print('PASS (exact arithmetic) %.1fs'%(time.time()-T0)); sys.exit(0)
