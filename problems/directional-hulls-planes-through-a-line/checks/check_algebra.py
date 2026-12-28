"""Symbolic/numeric checks of the algebra used in PROOF.md (Steps 5-8)."""
import sympy as sp, numpy as np
x,y,e,al,c,k=sp.symbols('x y epsilon alpha c k',positive=True)
# Step 5: with L1 u=(1+e)u_xx+e u_yy=0, mu^2=e/(1+e), P=-u_yy, R=-2u_xy
uxx,uxy,uyy=sp.symbols('uxx uxy uyy'); mu2=e/(1+e)
Lj=c**2*(al**2*uxx+2*al*uxy+uyy)+e*(uxx+uyy)
P=-uyy;R=-2*uxy
print('g_j formula',sp.simplify((-Lj).subs(uxx,-mu2*uyy)-((c**2*(1-al**2*mu2)+mu2)*P+c**2*al*R))==0)
# Cauchy-Riemann for Phi=P+iR/(2mu) in x+iY, y=mu Y, on a genuine solution of L1 u=0
mu=sp.sqrt(mu2); ok=True
for u in (sp.sin(k*x)*sp.exp(k*y/mu), sp.cos(k*x)*sp.sinh(k*y/mu), x*y+y**2-x**2/mu2*mu2**2):
    P_=-sp.diff(u,y,2);R_=-2*sp.diff(u,x,y)/(2*mu)
    ok&=sp.simplify(sp.diff(u,x,2)+mu2*sp.diff(u,y,2))==0
    ok&=sp.simplify(sp.diff(P_,x)-mu*sp.diff(R_,y))==0 and sp.simplify(mu*sp.diff(P_,y)+sp.diff(R_,x))==0
print('Cauchy-Riemann',ok)
# numeric: random direction sets
rng=np.random.default_rng(0);bad=0;worst=0;bad2=0
for _ in range(20000):
    n=rng.integers(3,8);th=np.sort(rng.uniform(0,np.pi,n))
    if min(np.diff(np.r_[th,th[0]+np.pi]))<.05: continue
    ep=10**rng.uniform(-6,-3);E=np.c_[np.cos(th),np.sin(th)]
    # edge rays: g_i=g_{i+1}=0, others >=0 ; invertible (det<0), other g>0 strictly on one side
    form=lambda v:np.array([v[0]**2+ep,2*v[0]*v[1],v[1]**2+ep])  # L_i on (h11,h12,h22)
    F=np.array([form(v) for v in E])
    for i in range(n):
        j=(i+1)%n;h=np.cross(F[i],F[j]);g=-F@h;o=[q for q in range(n) if q not in(i,j)]
        s=np.sign(g[o[0]]);bad+=not np.all(s*g[o]>0);bad2+=not(h[0]*h[2]-h[1]**2<0)
    # F(H)=0  =>  |H|^2 <= (C/ep)(-det H)
    h=rng.normal(size=3);i0=np.eye(3)[0]+np.eye(3)[2]
    H=h-i0*np.max(F@h/(1+2*ep));m=np.max(F@H)
    worst=max(worst,ep*(H[0]**2+2*H[1]**2+H[2]**2)/-(H[0]*H[2]-H[1]**2))
    assert abs(m)<1e-9*(1+abs(H).max())
print('edge rays bad:',bad,'det>=0:',bad2,' max eps|H|^2/(-det H):',worst)
# clean corners: consecutive a,b,c mapped to an equilateral triangle; bilinear barrier d_l d_c
bad=0
for _ in range(5000):
    n=rng.integers(3,8);th=np.sort(rng.uniform(0,np.pi,n))
    if min(np.diff(np.r_[th,th[0]+np.pi]))<.05: continue
    E=np.c_[np.cos(th),np.sin(th)];a,b,cc=E[:3]
    s=np.linalg.solve(np.c_[a,cc],b)            # b=s0 a+s1 c; triangle sides s0 a, s1 c, -b
    T=np.c_[[1,0],[-.5,np.sqrt(3)/2]]@np.linalg.inv(np.c_[s[0]*a,s[1]*cc])
    V=[np.zeros(2),np.array([1.,0]),np.array([.5,np.sqrt(3)/2])]  # sides: V0V1 dir a, V1V2 dir c, V2V0 dir b
    D=(T@E.T).T
    nrm=lambda p,q,r:(lambda m:m*np.sign(m@(r-p)))(np.array([-(q-p)[1],(q-p)[0]]))
    na,nc,nb=nrm(V[0],V[1],V[2]),nrm(V[1],V[2],V[0]),nrm(V[2],V[0],V[1])
    for u,v in((na,nb),(nb,nc)): bad+=np.max((D@u)*(D@v))>1e-9 or u@v>=0
print('clean-corner barrier failures:',bad)
