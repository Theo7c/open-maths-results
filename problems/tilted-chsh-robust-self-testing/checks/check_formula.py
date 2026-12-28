"""Independent formula check: builds K, W, s from the definitions in arXiv:1902.00870v4 (dephasing channels applied to the target
state, no Pauli expansion), and tests that det(K-sW-mu)/s^3 lies in the interval enclosures of ffun.py, at random points of all charts."""
import mpmath as mp, numpy as np
from ffun import *
mp.mp.dps=60
X=mp.matrix([[0,1],[1,0]]); Z=mp.matrix([[1,0],[0,-1]]); I=mp.eye(2); r2=mp.sqrt(2)
def kr(A,B): return mp.matrix([[A[i//2,j//2]*B[i%2,j%2] for j in range(4)] for i in range(4)])
def dephase(M,x,side):
    g=(1+r2)*(mp.sin(x)+mp.cos(x)-1); G=X if x<=mp.pi/4 else Z; U=kr(G,I) if side==0 else kr(I,G)
    return (1+g)/2*M+(1-g)/2*(U*M*U)
def T_of(al,a,b):
    A=[mp.cos(a)*X+e*mp.sin(a)*Z for e in(1,-1)]; B=[mp.cos(b)*X+e*mp.sin(b)*Z for e in(1,-1)]
    W=al*kr(A[0],I)+kr(A[0],B[0]+B[1])+kr(A[1],B[0]-B[1])
    bs=mp.asin(mp.sqrt((4-al**2)/8)); q=mp.sqrt(8+2*al**2)
    Ao=[(X+e*Z)/r2 for e in(1,-1)]; Bo=[mp.cos(bs)*X+e*mp.sin(bs)*Z for e in(1,-1)]
    Wo=al*kr(Ao[0],I)+kr(Ao[0],Bo[0]+Bo[1])+kr(Ao[1],Bo[0]-Bo[1])
    ev,V=mp.eigsy(Wo); v=V[:,3]; assert abs(ev[3]-q)<1e-50 and ev[2]<q
    P=v*v.T                                                   # target state = top eigenvector of the ideal Bell operator
    h=mp.pi/4*b/bs if b<=bs else mp.pi/2-mp.pi/4*(mp.pi/2-b)/(mp.pi/2-bs)
    K=dephase(dephase(P,a,0),h,1)
    s=(q+2+al)*(3*q-mp.sqrt(4-al**2)-al*r2)/(4*(2-al)**2*q)
    return K-s*W-(1-s*q)*mp.eye(4),s
def params(ch,p):
    x,y,z=[mp.mpf(float(t)) for t in p]; H=mp.pi/2
    if ch in('I','IIA'):
        be=mp.asin(mp.sin(z)/r2); return 2*mp.cos(z),x,(y*be if ch=='I' else H-y*(H-be))
    if ch=='IIB': b=H-y; vs=mp.sin(z)**2/2; return 2*mp.cos(z),mp.asin(x*vs/mp.sin(b)**2)/2,b
    vs=(y*mp.sin(z))**2; return mp.sqrt(4-8*vs),(x if ch=='IICa' else mp.asin(x*y*y)/2),z
R={'I':((0,.785),(.01,1),(.02,1.57)),'IIA':((0,.785),(.01,1),(.5,1.57)),'IIB':((0,3),(.01,.85),(.02,.5)),'IICa':((0,.785),(.5,1),(.02,.7)),'IICn':((0,3),(.05,.5),(.02,.7))}
fn={'I':chart_I,'IIA':chart_IIA,'IIB':chart_IIB,'IICa':chart_IICa,'IICn':chart_IICn}; rng=np.random.default_rng(20261228); N=300; mn=mp.inf
for ch,rg in R.items():
    x=np.array([[rng.uniform(*u) for _ in range(N)] for u in rg]); f=fn[ch](*[var(x[i],x[i],i,1) for i in range(3)]).d; bad=0; wid=0
    for j in range(N):
        T,s=T_of(*params(ch,x[:,j])); v=mp.det(T)/s**3; bad+=not(f.lo[0,j]<=v<=f.hi[0,j]); wid=max(wid,f.hi[0,j]-f.lo[0,j]); mn=min(mn,mp.eigsy(T,eigvals_only=True)[0])
    print(ch,'points',N,'outside enclosure',bad,'widest enclosure %.1e'%wid,flush=True)
print('smallest eigenvalue of K-sW-mu met:',mp.nstr(mn,5))
