"""Kill test. (1) identities behind the bounded determinant F=det T/s^3; (2) mpmath 60-digit scan of lambda_min(T),
dense near tight points and alpha->2; reports min eigenvalue divided by a natural squared distance to the tight set."""
import mpmath as mp, numpy as np, sys, time
mp.mp.dps=50
X=mp.matrix([[0,1],[1,0]]);Z=mp.matrix([[1,0],[0,-1]]);I=mp.eye(2);YY=mp.matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]])
def k(A,B): return mp.matrix(4,4)+mp.matrix([[A[i//2,j//2]*B[i%2,j%2] for j in range(4)] for i in range(4)])
XI,ZI,IX,XX,XZ,ZX,ZZ=k(X,I),k(Z,I),k(I,X),k(X,X),k(X,Z),k(Z,X),k(Z,Z);E4=mp.eye(4)
r2=mp.sqrt(2)
def build(vs,a,b):  # vs=v*=(4-al^2)/8
    al=mp.sqrt(4-8*vs); q=mp.sqrt(8+2*al*al); tm=8*vs/(2+al)
    s=(q+2+al)*(3*q-mp.sqrt(8*vs)-al*r2)/(4*tm**2*q); bs=mp.asin(mp.sqrt(vs))
    g=lambda x:(1+r2)*(mp.sin(x)+mp.cos(x)-1)
    h=mp.pi/4*b/bs if b<=bs else mp.pi/2-mp.pi/4*(mp.pi-2*b)/(mp.pi-2*bs)
    ga,gb=g(a),g(h); ax,ay,az=1,ga,ga; bx,by,bz=(1,gb,gb) if b<=bs else (gb,gb,1)
    c=al*r2/mp.sqrt(4+al*al); S=mp.sqrt(8*vs/(4+al*al))
    K=(E4+c*((ax*XI+az*ZI)/r2+bx*IX)+bx*(ax*XX+az*ZX)/r2+S*(ay*by*YY+bz*(ax*XZ-az*ZZ)/r2))/4
    ca,sa,cb,sb=mp.cos(a),mp.sin(a),mp.cos(b),mp.sin(b)
    W=al*(ca*XI+sa*ZI)+2*(ca*cb*XX+ca*sb*XZ+sa*cb*ZX-sa*sb*ZZ)
    return al,q,s,bs,K,W
def tr(A): return sum(A[i,i] for i in range(4))
if __name__=='__main__':
    rng=np.random.default_rng(1); worst=0
    for _ in range(20):
        vs,a,b=mp.mpf(rng.uniform(.001,.5)),mp.mpf(rng.uniform(0,np.pi/4)),mp.mpf(rng.uniform(0,np.pi/2))
        al,q,s,bs,K,W=build(vs,a,b); M=q*E4-W; m=mp.sin(2*a)**2; v=mp.sin(b)**2
        d1=mp.det(M)-64*(m*(v-vs)**2+(1-m)*vs**2)
        ad=W*W*(W+q*E4); d2=mp.norm(ad*M-mp.det(M)*E4)
        worst=max(worst,abs(d1),d2)
    print('identities det(q-W), adj(q-W)=W^2(W+q): worst error',mp.nstr(worst,3)); sys.stdout.flush()
    t0=time.time(); n=0; mn={}
    part=int(sys.argv[1])
    while time.time()-t0<50:
        vs=mp.mpf(10)**rng.uniform(-12,np.log10(.5)) if part%2 else mp.mpf(rng.uniform(.0,.5))
        bs=mp.asin(mp.sqrt(vs)); mode=n%4
        if mode==0: a=mp.pi/4*rng.uniform(); b=bs*rng.uniform()
        elif mode==1: a=mp.pi/4*rng.uniform(); b=bs+(mp.pi/2-bs)*mp.mpf(rng.uniform())**rng.integers(1,8)
        elif mode==2: # near (0,pi/2), scaled
            r=mp.mpf(10)**rng.uniform(-6,0); ph=rng.uniform(0,np.pi/2); a=min(mp.pi/4,r*mp.cos(ph)*vs/2); b=max(bs,mp.pi/2-r*mp.sin(ph))
        else:
            r=mp.mpf(10)**rng.uniform(-6,0); ph=rng.uniform(0,2*np.pi); a=mp.pi/4-min(mp.pi/4,r*abs(mp.cos(ph))); b=bs*(1+r*mp.sin(ph)*.99)
        al,q,s,bs,K,W=build(vs,a,b); T=K-s*W-(1-s*q)*E4
        e=min(mp.eigsy(T,eigvals_only=True)); v=mp.sin(b)**2
        d1=mp.cos(2*a)**2+(mp.sin(b)/mp.sin(bs)-1)**2
        d2=(mp.sin(2*a)*v/vs)**2+mp.cos(b)**2
        rat=e/min(d1,d2,1)
        for key,val in((f'eig mode{mode}',e),(f'eig/dist2 mode{mode}',rat)):
            if key not in mn or val<mn[key][0]: mn[key]=(val,al,a,b)
        n+=1
    print('part',part,'points',n)
    for key in sorted(mn): print(key,'min',mp.nstr(mn[key][0],6),'at alpha,a,b=',*[mp.nstr(x,12) for x in mn[key][1:]])
