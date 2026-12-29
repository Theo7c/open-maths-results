"""Rigorous version of trap_cert.py: mu_3 p^2 < 9 pi^2 for the trapezoids of notes 13.1 outside Theorem 6 and
outside the box g, al, |be-1| <= 1/50 (that box is trap_local.py's, which is still floating point).
Proof of the cell test: notes 13.6.

What is trusted: Python integers/Fractions, math.isqrt, 20 digits of pi, j_{0,1} < 2.40483, Kroeger's bound (cited).
Floating point only PROPOSES: the trial polynomials, the direction in the 4-dimensional space and the margin.
They are turned into exact rationals first and everything after that is integer arithmetic. A wrong proposal can only
cause a split, never an acceptance.

Usage: trap_cert_exact.py run STATE [seconds]    resumable; exit 0 = all certified, 3 = unfinished, 1 = failed
       trap_cert_exact.py cells N [seconds]      N sample cells: timing and comparison with the floating-point matrices
"""
import os,sys,time,pickle,hashlib
for _v in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'): os.environ.setdefault(_v,'1')
from fractions import Fraction as Fr
from math import comb,isqrt,lcm,cos,sin,pi
import numpy as np
import trap_cert as fl                     # floating-point proposals only
T0=time.time(); D=fl.D; KM=2*D+2           # powers t^0..t^(2D+1) occur in the moments
SW=48; LB=80; SB=80; RB=20                 # binary digits: trial coefficients, lambda, square roots, directions
if not __debug__: raise SystemExit("Checks require assertions. Remove -O or -OO and unset PYTHONOPTIMIZE.")
# ---------- directed rational bounds
PI_LO=Fr(314159265358979323846,10**20); PI_HI=PI_LO+Fr(1,10**20)
def sq_lo(x): return Fr(isqrt((x.numerator<<(2*SB))//x.denominator),1<<SB)
def sq_hi(x): return Fr(isqrt((x.numerator<<(2*SB))//x.denominator)+1,1<<SB)
def flo(x): return (x.numerator<<LB)//x.denominator          # floor(x 2^LB)
def cei(x): return -((-x.numerator<<LB)//x.denominator)      # ceiling
def bep_hi(g,a,b): return (2-g)*b+(sq_hi(1+(a+g*b)**2)+sq_hi(1+(a-g*b)**2))/2     # be*p, from above
KR=Fr(11853,10000)
assert 3*PI_LO>KR*(2*Fr(240483,100000)+PI_HI)                # KR < 3pi/(2 j_{0,1}+pi)

def kroger(bx):
    """p < KR*(lower bound of the diameter) on the whole cell, both sides times be. Returns the relative margin or None"""
    g0,g1,a0,a1,b0,b1=bx
    up=max(bep_hi(g,a,b) for g in (g0,g1) for a in (a0,a1) for b in (b0,b1))
    lo=max(2*b0,sq_lo(1+((2-g1)*b0+a0)**2),sq_lo(1+(a0+g0*b0)**2))
    return KR*lo/up-1 if up<KR*lo else None

def inside(bx):
    g0,g1,a0,a1,b0,b1=bx
    A=g1<=Fr(1,50) and a1<=Fr(1,50) and b0>=Fr(49,50) and b1<=Fr(51,50)      # trap_local.py .02 A
    B=g1<=Fr(2,11) and a1<=Fr(1,5) and 1+a0*a0>=b1*(2-g0)                    # Theorem 6
    return A or B

# ---------- exact moments: int X^i Y^j over |X|<1-gY, 0<Y<1, i even, i+j<=2D, g=(g0+g1)/2+t(g1-g0)/2
MON=[(i,j) for i in range(0,2*D+1,2) for j in range(2*D+1-i)]
LI=lcm(*range(1,2*D+2,2)); LC=lcm(*range(1,4*D+3)); NP=2*D+1
MI=np.array([i for i,_ in MON]); MJ=np.array([j for _,j in MON])
_mom={}
def moments(g0,g1):
    """integer array T[monomial,k] and denominator: the moment is sum_k T[.,k] t^k / den"""
    if (g0,g1) in _mom: return _mom[g0,g1]
    if len(_mom)>300: _mom.clear()
    gc=(g0+g1)/2; dl=(g1-g0)/2; q=lcm(gc.denominator,dl.denominator)
    A=gc.numerator*(q//gc.denominator); B=dl.numerator*(q//dl.denominator)
    qp=[q**e for e in range(NP+1)]; T=np.zeros((len(MON),KM),dtype=object); r=0
    for i in range(0,2*D+1,2):                              # int_{|X|<w} X^i dX = 2 w^(i+1)/(i+1), w=(1-gc Y)-dl t Y
        for k in range(i+2):
            f=2*(LI//(i+1))*comb(i+1,k)*(-B)**k
            cm=[f*comb(i+1-k,m)*(-A)**m*qp[NP-k-m] for m in range(i+2-k)]
            for j in range(2*D+1-i): T[r+j,k]=sum(c*(LC//(j+k+m+1)) for m,c in enumerate(cm))
        r+=2*D+1-i
    _mom[g0,g1]=T,LI*LC*q**NP
    return _mom[g0,g1]

def mul(P,Q):                                               # product of two integer polynomials in X,Y
    R=np.zeros((2*D+1,2*D+1),dtype=object)
    for i,j in zip(*np.nonzero(P)): R[i:i+D+1,j:j+D+1]+=P[i,j]*Q
    return R
_e=np.array(range(D+1),dtype=object)
def ddX(P): R=np.zeros_like(P); R[:-1]=P[1:]*_e[1:,None]; return R
def ddY(P): R=np.zeros_like(P); R[:,:-1]=P[:,1:]*_e[None,1:]; return R

def forms(U,g0,g1):
    """exact 4x4 integer matrices M,X,Y,Z (each [k,a,b], coefficient of t^k) with one common denominator"""
    T,den=moments(g0,g1); UX=[ddX(u) for u in U]; UY=[ddY(u) for u in U]; rows=[]; pos=[]
    for a in range(4):
        for b in range(a,4):
            for P in (mul(U[a],U[b]),mul(UX[a],UX[b]),mul(UY[a],UY[b]),mul(UX[a],UY[b])+mul(UY[a],UX[b])): rows.append(P[MI,MJ])
            pos.append((a,b))
    S=np.array(rows,dtype=object).dot(T); out=[np.zeros((KM,4,4),dtype=object) for _ in range(4)]
    for r,(a,b) in enumerate(pos):
        for f in range(4): out[f][:,a,b]=out[f][:,b,a]=S[4*r+f]
    return out,den<<(2*SW)

def propose(bx):
    """floating point: 4 lowest Ritz functions at the cell centre, coefficients rounded to integers / 2^SW"""
    g0,g1,a0,a1,b0,b1=map(float,bx)
    _,V=fl.low(fl.get(g0,g1),(a0+a1)/2,(b0+b1)/2); W=fl.C.T@V; U=[]
    for c in range(4):
        P=np.zeros((D+1,D+1),dtype=object)
        for r,(i,j) in enumerate(fl.idx): P[i,j]=int(round(Fr(float(W[r,c]))*(1<<SW)))
        U.append(P)
    return U,W

DIRS=[(round(cos(x)*(1<<RB)),round(sin(x)*(1<<RB))) for x in np.linspace(0,pi,24,endpoint=False)]
RF=np.zeros((24,4,3)); RF[:,0,0]=RF[:,1,1]=1
for _r,(_c,_s) in enumerate(DIRS): RF[_r,2:,2]=np.array([_c,_s])/np.hypot(_c,_s)
tofloat=np.vectorize(lambda x,d: x/d,otypes=[float])        # int/int is correctly rounded

def posdef3(S):                                             # Sylvester, integers
    (a,b,c),(_,d,e),(_,_,f)=S
    return a>0 and a*d-b*b>0 and a*(d*f-e*e)-b*(b*f-c*e)+c*(b*e-c*d)>0

def curvature(bx):
    """upper bound for the interpolation error of 9pi^2/p^2 on the cell"""
    g0,g1,a0,a1,b0,b1=bx
    hm=1/b0; am2=1+a1*a1; pm=2-g1+sq_lo(1+a0*a0)/b1
    s=((g1-g0)**2+(a1-a0)**2*hm**2+(b1-b0)**2*hm**4*am2)*6/pm**4
    if (1+a0*a0)/b1<a1*g1: s+=(b1-b0)**2*2*hm**3*sq_hi(am2)/pm**3
    return 9*PI_HI**2/8*s

def test(bx):
    """None, or (mu, mu/lambda) with mu>0 PROVED: the form is >= mu*identity on one 3-dimensional space at every corner"""
    g0,g1,a0,a1,b0,b1=bx; U,_=propose(bx); (M,X,Y,Z),den=forms(U,g0,g1); ei=cei(curvature(bx)); cs=[]; lam=[]
    for a in (a0,a1):
        for b in (b0,b1):
            l0,l1=[flo(9*(PI_LO*b/bep_hi(g,a,b))**2) for g in (g0,g1)]          # lower bounds of 9pi^2/p^2, times 2^LB
            na,qa,nb,qb=a.numerator,a.denominator,b.numerator,b.denominator
            K=(qa*qa+na*na)*qb*qb*X+nb*nb*qa*qa*Y-na*nb*qa*qb*Z                 # energy times (qa qb)^2
            Q=np.zeros((KM+1,4,4),dtype=object); s=(qa*qb)**2
            Q[:KM]=(l0+l1-2*ei)*s*M-(K<<(LB+1)); Q[1:]+=(l1-l0)*s*M
            dn=(den*s)<<(LB+1)                                                  # Q/dn is the form
            pen=sum(isqrt(sum(int(x)**2 for x in Q[k].flat))+1 for k in range(3,KM+1))
            cs.append((dn,pen,[Q[0]+sg*Q[1]+tau*Q[2] for sg in (1,-1) for tau in (0,1)])); lam.append(max(l0,l1)/(1<<LB))
    # floating point: propose direction and margin
    F=np.array([tofloat(q,dn)-pen/dn*np.eye(4) for dn,pen,qs in cs for q in qs])
    ev=np.linalg.eigvalsh(np.einsum('rai,cab,rbj->rcij',RF,F,RF))[:,:,0].min(axis=1); r=int(np.argmax(ev))
    if not ev[r]>1e-9: return None
    mu=Fr(float(ev[r]))*Fr(99,100); c,s=DIRS[r]
    # exact decision
    R=np.array([[1,0,0],[0,1,0],[0,0,c],[0,0,s]],dtype=object); G=np.array([[1,0,0],[0,1,0],[0,0,c*c+s*s]],dtype=object)
    for dn,pen,qs in cs:
        sh=pen+cei(mu*dn/(1<<LB))
        for q in qs:
            if not posdef3(R.T.dot(q).dot(R)-sh*G): return None
    return float(mu),float(mu)/max(lam)

def split(b):
    h=2/(b[4]+b[5]); s=[b[1]-b[0],(b[3]-b[2])*min(h,Fr(3,2)),(b[5]-b[4])*h]; k=s.index(max(s))
    md=(b[2*k]+b[2*k+1])/2; l=list(b); r=list(b); l[2*k+1]=md; r[2*k]=md
    return tuple(l),tuple(r)
vol=lambda b: (b[1]-b[0])*(b[3]-b[2])*(b[5]-b[4])
def start():
    be=[Fr(s) for s in '.092 .12 .16 .2 .245 .255 .32 .42 .55 .7 .84 .98 1.02 1.2 1.5 1.9 2.3 2.7'.split()]
    ga=[Fr(0),Fr(1,50)]+[Fr(1,50)+Fr(49,400)*k for k in range(1,9)]
    aa=[Fr(s) for s in '0 .02 .14 .26 .38 .5 .75 1 1.5 2 3 4'.split()]
    st=[(ga[i],ga[i+1],aa[j],aa[j+1],be[k],be[k+1]) for k in range(len(be)-1) for i in range(len(ga)-1) for j in range(len(aa)-1)]
    st.sort(key=lambda b:(b[0],b[1]),reverse=True); return st
TOTAL=4*(Fr('2.7')-Fr('.092'))
show=lambda b: '('+', '.join('%.5g'%float(x) for x in b)+')'

def run(f,lim):
    here=os.path.dirname(os.path.abspath(__file__)); h=hashlib.sha256()
    for n in ('trap_cert_exact.py','trap_cert.py'): h.update(open(os.path.join(here,n),'rb').read())
    if os.path.exists(f):
        S=pickle.load(open(f,'rb'))
        if S['code']!=h.hexdigest(): sys.exit('state file belongs to another version of the scripts: start a new one')
    else: S=dict(code=h.hexdigest(),st=start(),n=dict(kroger=0,passed=0,inside=0,split=0),done=Fr(0),mu=None,rel=None,kr=None,secs=0.)
    assert S['done']+sum(map(vol,S['st']))==TOTAL
    base=S['secs']; n=S['n']; last=time.time()
    def save():
        S['secs']=base+time.time()-T0
        with open(f+'.tmp','wb') as o: pickle.dump(S,o)
        os.replace(f+'.tmp',f)
    def line(w):
        print('%s %.0fs (total %.0fs) done %.4f of volume, %d boxes waiting, %s'%(w,time.time()-T0,base+time.time()-T0,float(S['done']/TOTAL),len(S['st']),n),
              '| smallest margin',S['mu'] and '%.3e at %s'%(S['mu'][0],show(S['mu'][1])),'| relative',S['rel'] and '%.3e at %s'%(S['rel'][0],show(S['rel'][1])),
              '| Kroeger',S['kr'] and '%.3e'%S['kr'][0],flush=True)
    def least(key,v,b):
        if S[key] is None or v<S[key][0]: S[key]=(v,b)
    while S['st'] and time.time()-T0<lim:
        b=S['st'].pop(); ok=True
        if inside(b): n['inside']+=1
        else:
            k=kroger(b)
            if k is not None: n['kroger']+=1; least('kr',float(k),b)
            else:
                m=test(b)
                if m: n['passed']+=1; least('mu',m[0],b); least('rel',m[1],b)
                else:
                    ok=False
                    if max(b[1]-b[0],b[3]-b[2],b[5]-b[4])<Fr(1,5000):
                        S['st'].append(b); save(); line('FAIL near '+show(b)); return 1
                    n['split']+=1; S['st']+=split(b)
        if ok: S['done']+=vol(b)
        if time.time()-last>10: save(); line('...'); last=time.time()
    save()
    if S['st']: line('UNFINISHED (run again with the same state file)'); return 3
    assert S['done']==TOTAL                                 # exact: the accepted boxes fill the region
    line('ALL BOXES CERTIFIED (exact arithmetic)'); return 0

def cells(N,lim):
    st=[b for b in start() if not inside(b) and kroger(b) is None]; rng=np.random.default_rng(0)
    for i in rng.permutation(len(st))[:N]:
        if time.time()-T0>lim: print('time limit'); break
        b=st[i]; U,W=propose(b); t=time.time(); (E,den)=forms(U,b[0],b[1]); t1=time.time(); m=test(b); t2=time.time()
        V=np.linalg.solve(fl.C.T,W); err=max(abs(tofloat(e,den)-np.einsum('ia,kij,jb->kab',V,q,V)).max() for e,q in zip(E,fl.get(float(b[0]),float(b[1]))))
        print(show(b),'exact',m and '%.3e rel %.3e'%m,'| float test',bool(fl.test(tuple(map(float,b)))),'| matrix difference %.1e'%err,
              '| forms %.0f ms, whole test %.0f ms'%(1e3*(t1-t),1e3*(t2-t1)),flush=True)

if __name__=='__main__':
    lim=float(sys.argv[3]) if len(sys.argv)>3 else 50
    if sys.argv[1]=='run': sys.exit(run(sys.argv[2],lim))
    cells(int(sys.argv[2]),lim)
