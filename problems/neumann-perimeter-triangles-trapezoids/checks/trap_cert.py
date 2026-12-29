"""Certificate: mu_3 p^2 < 9 pi^2 (p = half perimeter) for trapezoids, away from the two 2:1 rectangles.
Bases 2 and 2(1-g), height h, top shifted by d >= 0.  Parameters g in [0,1], al=d/h in [0,4], be=1/h in [.092,2.7]
(outside this box Kroeger's bound suffices, notes 13.1).  Reference domain |X|<1-gY, 0<Y<1; x=X+al*y, y=hY;
energy density u_X^2+(be u_Y-al u_X)^2, convex in (al,be).  Trial functions: polynomials of degree <= D.
Usage: trap_cert.py explore | trap_cert.py run STATE [seconds]   (STATE keeps the unfinished boxes)"""
import sys,time,pickle,os
import numpy as np
from math import comb,pi,sqrt
from scipy.linalg import eigh
from numpy.polynomial import legendre as Lg
T0=time.time(); D=8; MARG=1e-7
idx=[(i,j) for i in range(D+1) for j in range(D+1-i)]; n=len(idx)
I=np.array([a for a,_ in idx]); J=np.array([b for _,b in idx])
def legx(i): return np.pad(Lg.leg2poly([0]*i+[1]),(0,D-i))
def legy(j):                                  # P_j(2Y-1) in powers of Y
    r=np.zeros(1); 
    for c in Lg.leg2poly([0]*j+[1])[::-1]: r=np.polynomial.polynomial.polyadd(np.polynomial.polynomial.polymul(r,[-1,2]),[c])
    return np.pad(r,(0,D+1))[:D+1]
LX=[legx(i) for i in range(D+1)]; LY=[legy(j) for j in range(D+1)]
C=np.array([[LX[i][a]*LY[j][b] for a,b in idx] for i,j in idx])   # basis -> monomials
gx,gw=np.polynomial.legendre.leggauss(24); gy=(gx+1)/2; gw=gw/2
KM=2*D+2
def tens(g0,g1):
    """Taylor coefficients in t of M, XX, YY, XY for g=(g0+g1)/2+t(g1-g0)/2: lists of n x n matrices"""
    gc=(g0+g1)/2; dl=(g1-g0)/2; w=1-gc*gy
    Yp=np.array([gy**j for j in range(4*D+6)]); T=np.zeros((2*D+1,2*D+1,KM))
    for i in range(0,2*D+1,2):
        for k in range(i+2):
            T[i,:,k]=2/(i+1)*comb(i+1,k)*(-dl)**k*(Yp[k:k+2*D+1]@(gw*w**(i+1-k)))
    a=I[:,None];c=I[None,:];b=J[:,None];d=J[None,:]
    def tk(p,q,co): return np.where((co!=0)[...,None],co[...,None]*T[np.maximum(p,0),np.maximum(q,0)],0.)
    M=tk(a+c,b+d,np.ones((n,n))); X=tk(a+c-2,b+d,a*c); Y=tk(a+c,b+d-2,b*d); Z=tk(a+c-1,b+d-1,a*d+b*c)  # Z = 2 u_X u_Y
    return [np.einsum('ia,abk,jb->kij',C,m,C,optimize=True) for m in (M,X,Y,Z)]
cache={}
def get(g0,g1):
    if (g0,g1) not in cache:
        if len(cache)>300: cache.clear()
        cache[g0,g1]=tens(g0,g1)
    return cache[g0,g1]
def p_(g,al,be): 
    h=1/be; d=al*h; return 2-g+.5*(np.hypot(h,d+g)+np.hypot(h,d-g))
def low(t,al,be,k=4):
    K=(1+al*al)*t[1][0]+be*be*t[2][0]-al*be*t[3][0]
    return eigh((K+K.T)/2,t[0][0],subset_by_index=[0,k-1],driver='gvx')
KR=1.1853
def kroger(g0,g1,a0,a1,b0,b1):                # be*p is convex in (be,g*be,al): corners suffice
    up=max(b*p_(g,a,b) for g in (g0,g1) for a in (a0,a1) for b in (b0,b1))
    lo=max(2*b0, np.hypot(1,(2-g1)*b0+a0), np.hypot(1,a0+g0*b0))
    return up<KR*lo
ang=np.linspace(0,pi,24,endpoint=False)
R=np.zeros((24,4,3)); R[:,0,0]=R[:,1,1]=1; R[:,2,2]=np.cos(ang); R[:,3,2]=np.sin(ang)
def test(bx):
    g0,g1,a0,a1,b0,b1=bx; t=get(g0,g1)
    _,V=low(t,(a0+a1)/2,(b0+b1)/2)
    m,X,Y,Z=[np.einsum('ia,kij,jb->kab',V,q,V,optimize=True) for q in t]
    hm=1/b0; am=sqrt(1+a1*a1); pm=2-g1+sqrt(1+a0*a0)/b1
    flag=(1+a0*a0)/b1<a1*g1
    e=9*pi**2/8*((g1-g0)**2*6/pm**4+(a1-a0)**2*6*hm**2/pm**4+(b1-b0)**2*(6*hm**4*am**2/pm**4+(2*hm**3*am/pm**3 if flag else 0)))
    best=np.full(24,np.inf)
    for a in (a0,a1):
        for b in (b0,b1):
            l0=9*pi**2/p_(g0,a,b)**2; l1=9*pi**2/p_(g1,a,b)**2; lc=(l0+l1)/2-e; ld=(l1-l0)/2
            Q=lc*m-((1+a*a)*X+b*b*Y-a*b*Z); Q[1:]+=ld*m[:-1]; Q=np.append(Q,[ld*m[-1]],0)
            pen=max(0,-np.linalg.eigvalsh(Q[2])[0])+np.linalg.norm(Q[3:],axis=(1,2)).sum()
            for s in (1,-1):
                q=np.einsum('rai,ab,rbj->rij',R,Q[0]+s*Q[1],R)
                best=np.minimum(best,np.linalg.eigvalsh(q)[:,0]-pen)
    return best.max()>MARG
# excluded: A = long-base rectangle, g,al,|be-1|<=.02 (trap_local.py .02 A); B = Theorem 6 (notes 13.3)
def inside(b):
    A=b[1]<=.02+1e-12 and b[3]<=.02+1e-12 and b[4]>=.98-1e-12 and b[5]<=1.02+1e-12
    B=b[1]<=2/11 and b[3]<=.2 and (1+b[2]**2)>=b[5]*(2-b[0])
    return A or B
def split(b):
    g0,g1,a0,a1,b0,b1=b; h=2/(b0+b1); s=[(g1-g0),(a1-a0)*min(h,1.5),(b1-b0)*h]; k=int(np.argmax(s)); lo,hi=b[2*k],b[2*k+1]
    md=(lo+hi)/2; l=list(b); r=list(b); l[2*k+1]=md; r[2*k]=md; return tuple(l),tuple(r)
if __name__=='__main__':
    if sys.argv[1]=='explore':
        rng=np.random.default_rng(1); out=[]; lim=float(sys.argv[2]) if len(sys.argv)>2 else 40
        for g in list(np.linspace(0,1,21)):
            t=get(g,g)
            for al in np.linspace(0,1.6,17):
                for be in np.geomspace(.1,2.7,34):
                    p=p_(g,al,be); h=1/be; 
                    if kroger(g,g,al,al,be,be): continue
                    w,_=low(t,al,be,3); out.append((w[2]*p*p/pi**2,g,al,be))
            if time.time()-T0>lim: print('time limit at g',g); break
        out.sort(reverse=True); print(len(out),'shapes'); [print('%.4f g=%.2f al=%.2f be=%.3f'%o) for o in out[:25]]
        sys.exit()
    f=sys.argv[2]; lim=float(sys.argv[3]) if len(sys.argv)>3 else 50
    if os.path.exists(f): st,cnt=pickle.load(open(f,'rb'))
    else:
        be=[.092,.12,.16,.2,.245,.255,.32,.42,.55,.7,.84,.98,1.02,1.2,1.5,1.9,2.3,2.7]
        ga=[0,.02]+[.02+.98*k/8 for k in range(1,9)]; aa=[0,.02,.14,.26,.38,.5,.75,1,1.5,2,3,4]
        st=[(ga[i],ga[i+1],aa[j],aa[j+1],be[k],be[k+1]) for k in range(len(be)-1) for i in range(len(ga)-1) for j in range(len(aa)-1)]
        st.sort(key=lambda b:(b[0],b[1]),reverse=True); cnt=dict(kroger=0,passed=0,inside=0,split=0,mind=9.)
    while st and time.time()-T0<lim:
        b=st.pop()
        if inside(b): cnt['inside']+=1
        elif kroger(*b): cnt['kroger']+=1
        elif test(b): cnt['passed']+=1
        else:
            r=split(b); cnt['split']+=1; cnt['mind']=min(cnt['mind'],b[1]-b[0])
            if max(b[1]-b[0],b[3]-b[2],b[5]-b[4])<2e-4: print('FAIL near',b); sys.exit(1)
            st+=r
    pickle.dump((st,cnt),open(f,'wb'))
    vol=sum((b[1]-b[0])*(b[3]-b[2])*(b[5]-b[4]) for b in st)/(4*2.608)
    print('ALL BOXES CERTIFIED' if not st else 'unfinished: %d boxes, volume share %.4f, next %s'%(len(st),vol,st[-1]),cnt,'%.0fs'%(time.time()-T0))
