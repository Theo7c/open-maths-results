"""Baseline + kill scan (numpy double). T = K - sW - mu*1 exactly as in arXiv:1902.00870v4 app. C."""
import numpy as np
X=np.array([[0,1],[1,0.]]);Z=np.diag([1.,-1]);I=np.eye(2);Y=np.array([[0,-1j],[1j,0]]);k=np.kron
YY=k(Y,Y).real
r2=np.sqrt(2)
def consts(al):
    q=np.sqrt(8+2*al*al); s=(q+2+al)*(3*q-np.sqrt(4-al*al)-al*r2)/(4*(2-al)**2*q)
    return s,1-s*q,np.arcsin(np.sqrt((4-al*al)/8)),q
g=lambda x:(1+r2)*(np.sin(x)+np.cos(x)-1)
def h(x,bs): return np.pi/4*x/bs if x<=bs else np.pi/2-np.pi/4*(np.pi-2*x)/(np.pi-2*bs)
def deph(x,left): # -> multipliers of (X,Y,Z) Pauli coefficients
    gx=g(x); return (1,gx,gx) if left else (gx,gx,1)
def T(al,a,b):
    s,mu,bs,q=consts(al)
    ax,ay,az=deph(a,a<=np.pi/4); bx,by,bz=deph(h(b,bs),b<=bs)
    c=np.sqrt(2*al*al/(4+al*al)); S=np.sqrt((4-al*al)/(4+al*al))
    A=(ax*X+az*Z)/r2; Am=(ax*X-az*Z)/r2
    K=(np.eye(4)+c*(k(A,I)+bx*k(I,X))+bx*k(A,X)+S*(ay*by*YY+bz*k(Am,Z)))/4
    ca,sa,cb,sb=np.cos(a),np.sin(a),np.cos(b),np.sin(b)
    W=al*k(ca*X+sa*Z,I)+2*ca*cb*k(X,X)+2*ca*sb*k(X,Z)+2*sa*cb*k(Z,X)-2*sa*sb*k(Z,Z)
    return K-s*W-mu*np.eye(4),K,W
if __name__=='__main__':
    print('alpha=0 s',consts(0)[0],'Kaniewski (4+5sqrt2)/16',(4+5*r2)/16,'mu',consts(0)[1],'-(1+2sqrt2)/4',-(1+2*r2)/4)
    for al in (0,.5,1,1.5,1.9,1.99,1.999):
        s,mu,bs,q=consts(al)
        Ts,K,W=T(al,np.pi/4,bs); w=np.linalg.eigvalsh(W)
        U=k((X+Z)/r2,X); sym=np.abs(U@T(al,.3,.9)[0]@U.T-T(al,np.pi/2-.3,.9)[0]).max()
        print(f'al={al} s={s:.6g} maxW-q={w[-1]-q:.1e} |KW-WK|={np.abs(K@W-W@K).max():.1e} sym={sym:.1e} special',
          ['%.4g'%np.linalg.eigvalsh(T(al,a,b)[0])[0] for a,b in((0,0),(0,np.pi/2),(np.pi/2,0),(np.pi/2,np.pi/2),(np.pi/4,bs))])
        aa=np.linspace(0,np.pi/4,60); bb=np.unique(np.r_[np.linspace(0,np.pi/2,90),bs])
        M=np.array([[T(al,a,b)[0] for b in bb] for a in aa]); e=np.linalg.eigvalsh(M)[...,0]
        i,j=np.unravel_index(e.argmin(),e.shape); print(f'   grid min {e.min():.4g} (/s {e.min()/s:.3g}) at a={aa[i]:.4f} b={bb[j]:.4f} (b*={bs:.4f})')
