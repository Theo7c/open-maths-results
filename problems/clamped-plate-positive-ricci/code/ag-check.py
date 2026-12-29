"""Job AG checks. ag-check.py sym: every scaled form of aa-box.py against its definition (as review-round25/sym6.py), exact rational values at random points, n = 7 to 12.
AAN=n ag-check.py integ zR width seed: integ() of ag-box.py against quadrature at random radii inside the slice.  ag-check.py dd: the crude F'' bound of aa-cap.py near z=0.  ag-check.py join n: the logs cover the range and the c* used is certified."""
if not __debug__: raise SystemExit('never run with python -O: the asserts are proof steps')
import sys,importlib,random,re; from fractions import Fraction as Fq; sys.dont_write_bytecode=True; cmd=sys.argv[1]
if cmd=='sym':                                              # compiled to Python fractions, so every value is exact; s0=sqrt(sigma) is a symbol with ds0/dz=(1-z)/s0
    from sympy import *; from fractions import Fraction as Fr; Expr.sq=lambda s:s**2; b=importlib.import_module('aa-box'); random.seed(1); from sympy.printing.pycode import PythonCodePrinter
    class Pr(PythonCodePrinter):
        def _print_Rational(s,x): return f'Fr({x.p},{x.q})'
        _print_Half=_print_Rational
    n,Uh,ph,pz,r,rz,z,K,e,UU,PP,Q,RR,s0,hf=X_=symbols('n Uh ph pz r rz z K e UU PP Q RR s0 hf')
    C=1-z; sg=z*(2-z); rzz=(K**2*UU-n*C*RR)/sg; pzz=-(RR+(n+2)*C*Q-n*PP)/sg
    dt=lambda X: s0*(diff(X,z)+C/s0*diff(X,s0)-PP*diff(X,UU)+Q*diff(X,PP)+pzz*diff(X,Q)+rzz*diff(X,RR))
    P=s0*PP; s=UU/P; c=C/s0; V=RR/PP; A=-dt(P)/P; w=A+c; l=A+s*V+2*c; y=(w**2+1+V)/l; bb=1-s*A; D=dt(l)+2*l*(y-A); q=K**2/V**2; k=V+1-2*c*w; T1=(w*(w+2*c)+k*q/n)/l**2; T0=w*(w+2*c)/l**2; g=(1-s*y)/bb; yp=dt(y); d1=dt(T1)+2*(A-y)*T1; d0=dt(T0)+2*(A-y)*T0
    df=dict(L=l*s0*e,b=V*bb*sg*e,D=D*sg*e**2,k=k*e,W=w*e/s0,W2=(w+2*c)*s0*e,E2=n*l**2*sg*e**2*(yp-T1*D),E3=2*n*l**2*sg*e*(yp-T1*D-d1*l*hf),E4=(T1-g**2)*l**2*(V*bb)**2*sg**2*e**2,E0=(T0-g**2)*l**2*(V*bb)**2*sg**2*e**2,M0=d0*l**3*hf/w*sg*e*s0,t0=T0/sg,g2=g**2/sg,phi=2*(w-y)/s0,Z=yp/D/sg); df['n-q']=n-q
    df["KK'=2yH'"]=dt(D+(n-1)*c*l)+2*(y-A)*(D+(n-1)*c*l)-2*y*D; df['yl-T1l^2=k(1-q/n)']=y*l-T1*l**2-k*(1-q/n); nm=list(df); fd=lambdify(X_,[df[x] for x in nm],modules=[{'Fr':Fr}],printer=Pr({'fully_qualified_modules':False}),cse=True); bad=cnt=0; seen=set()
    for m in range(7,13):
        b.n=m; b.N=m+1; F,_=b.forms(Uh,ph,pz,r,rz,z,K,e); _,G=b.forms(Uh,ph,pz,r,rz,z,K,1.); cd={**F,**G}; cn=[x for x in cd if x not in('U','P','V')]; fc=lambdify(X_,[nsimplify(cd[x],rational=True) for x in cn],modules=[{'Fr':Fr}],printer=Pr({'fully_qualified_modules':False}),cse=True); assert set(cn)<=set(nm)
        for _ in range(12):
            R=lambda:Fr(random.randint(1,40),random.randint(3,30)); u,v,p,rr,kk=R(),R(),-R(),R(),R(); a=random.choice([Fr(3,5),Fr(-5,13),Fr(8,17),Fr(-7,25),Fr(20,29)]); zz=1-a; sq=Fr({5:4,13:12,17:15,25:24,29:21}[a.denominator],a.denominator)
            for ev in (R(),Fr(1)):
                rzv=(kk**2*ev**2*u-m*(1-zz)*rr)/(zz*(2-zz)); av=[Fr(m),u,v,p,rr,rzv,zz,kk,ev,ev**2*u,ev*v,p,rr,sq,Fr(1,2)]
                try: d=dict(zip(nm,fd(*av))); o=dict(zip(cn,fc(*av)))
                except ZeroDivisionError: continue
                for x in nm:
                    if x in G and ev!=1: continue
                    val=d[x]-o.get(x,0); assert isinstance(val,(Fr,int)),(x,type(val)); cnt+=1; bad+=val!=0; seen.add(x)
                    if val!=0: print('NONZERO',m,x,float(val))
    print('exact comparisons',cnt,'nonzero',bad,'forms',sorted(seen))
if cmd=='integ':
    G_=importlib.import_module('ag-box'); T=G_.T; np,I,D=T.np,T.I,T.D; z0=float(sys.argv[2]); w=float(sys.argv[3]); rg=np.random.default_rng(int(sys.argv[4])); z1=z0+w; k=T.Kroots(np.array([z0,(z0+z1)/2,z1]),T.Kguess(z0)); M=12; m=rg.uniform(.05,.8,M); h=10**rg.uniform(-3,-1.7,M); a,b=m-h/2,m+h/2; mid=(a+b)/2
    ZI,Zm=I(np.array([z0]),np.array([z1])),I(np.array([(z0+z1)/2])); P,Pm=T.Par(I(k[2,:1],k[0,1:]),ZI),T.Par(I(k[1,:1],k[1,1:]),Zm)
    def phi(P,x0,zR,ix):
        z=zR*x0; B=P.base(z.v,ix); B=[x if z.d[0] is None else D(x.v,[x.d[0]*z.d[0],x.d[0]*z.d[1]+x.d[1]]) for x in B]; return T.forms(*B[:5],z,P.KD[ix],1.)[1]['phi']
    ix=np.zeros(M,int); X=phi(P,D(I(a,b),[I(np.ones(M)),None]),D(ZI[ix],[None,I(1.)]),ix); rR=np.full(M,T.up(w/2*1.0001)); Y=phi(Pm,D(I(mid)),D(Zm[ix]),ix); lo,hi=G_.integ(X,Y,(np.maximum(T.up(b-mid),T.up(mid-a)),rR),a,b); gx,gw=np.polynomial.legendre.leggauss(8); bad=0; wd=0
    for _ in range(4):
        zz=rg.uniform(z0,z1); kk=T.Kroots(np.array([zz]),T.Kguess(zz)); p=T.Par(I(kk[:,0],kk[:,1]),I(np.array([zz]))); t=(mid[:,None]+h[:,None]/2*gx).ravel(); f=phi(p,D(I(t)),D(I(np.full(len(t),zz))),np.zeros(len(t),int)).v; q=((f.a+f.b)/2).reshape(M,8)@gw*h/2; bad+=int(np.sum((q<lo-1e-12)|(q>hi+1e-12))); wd=max(wd,float(np.max(np.abs(q-(lo+hi)/2)/((hi-lo)/2))))
    print('n',T.n,'zR',z0,'width',w,'cells',M,'x 4 radii: outside',bad,'; largest use of the enclosure %.2f'%wd)
if cmd=='dd':                                               # series with all signs +: |F_{-k}''(z)| <= F_{+k}''(z) <= F_{+k}''(zm), zm = largest z where the crude bound can be used
    from mpmath import mp,mpf; mp.dps=30; worst=0
    for n in range(6,13):
        for k in [mpf(x) for x in (2,5,10,20,40,80)]:
            c=mpf(1); s=mpf(0); zm=mpf('.026')+mpf('1.45')/40
            for j in range(200):
                c=c*(j*j+(n-1)*j+k)/((j+1)*(2*j+n)); s+=(j+1)*j*c*zm**(j-1) if j>0 else 0
            worst=max(worst,s/(4*k*k))
    print("max F''/(4k^2) on z<=%.4f, n=6..12, k in 2..80: %.4f (must be < 1)"%(float(zm),float(worst)))
if cmd=='join':
    n=int(sys.argv[2]); R=importlib.import_module('ag-run'); rd=lambda p:open(f'ag-log-{n}-{p}.txt').read()
    def cov(iv,lo,hi,what):
        x=lo
        for a,e in sorted(iv):
            assert a<=x,(what,'gap',x,a); x=max(x,e)      # exact: neighbouring chunks print the same decimals
        assert x>=hi,(what,'ends at',x); return x
    assert rd('f').split('\n')[1].endswith('True'); L=[l for l in rd('T').split('\n') if l and l[0]!='#']; assert all(l.endswith('COMPLETE') and ' open 0 ' in l for l in L); g=lambda l:tuple(map(float,re.search(r'zR ([\d.]+?)\.\.([\d.]+) ',l).groups())); Ks=sorted((g(l),tuple(map(float,re.search(r' ends (\S+) (\S+) (\S+) (\S+) ',l).groups()))) for l in L)
    for (a,ka),(b,kb) in zip(Ks,Ks[1:]): assert a[1]==b[0] and max(ka[2],kb[0])<=min(ka[3],kb[1]),(a,b,ka,kb)     # the certified brackets meet; that both hold the FIRST zero is proved by rerun-rigour/joints6.py
    e=cov([g(l) for l in L],1,R.END[n],'T'); sl=sum(int(re.search(r'closed slices (\d+)',l)[1]) for l in L); ce=sum(int(re.search(r'evaluated (\d+)',l)[1]) for l in L); mg=min(float(re.search(r'margin (\S+)',l)[1]) for l in L)
    Cs=[(g(l),Fq(re.search(r'c\* >= (\S+)',l)[1])) for l in rd('c').split('\n') if l.startswith('n ')]; cc=cov([a for a,v in Cs if v>=-4],1,R.END[n],'c*'); box=[]; ws=0
    for part in rd('k').split('# aa-cap.py ')[1:]:
        a=part.split('\n')[0].split(); i0,i1,cs=int(a[0]),int(a[1]),min(Fq(a[5]),Fq(float(a[5]))); bx=[l.split() for l in part.split('\n') if l.startswith(('OK','OPEN'))]; assert all(x[0]=='OK' for x in bx),('open box',a); cov([(int(x[1]),int(x[2])) for x in bx],i0,i1,'caps'); box+=[(int(x[1]),int(x[2])) for x in bx]; ws=max([ws]+[float(x[x.index('worst')+1]) for x in bx])
        us=[(p,v) for p,v in Cs if v>=-cs and p[1]>i0/512 and p[0]<i1/512]; cov([p for p,_ in us],i0/512,i1/512,'c* for caps'); m=min(v for _,v in us); print(f'   {i0/512:.4f}..{i1/512:.4f}: c* >= {float(m)}, used {float(-cs)}, p0 {a[4]}')
    ek=cov(box,512,R.CAP[n],'caps')/512; from scipy.special import betainc; end=min(e,cc,ek); sec=[sum(int(x) for x in re.findall(r'# (\d+)s\n',rd(p))) for p in 'Tck']
    print(f'n {n} JOIN OK: T(R) {sl} slices {ce} cells least margin {mg}; c* {len(Cs)} runs; caps {len(box)} boxes worst S ratio {ws}; common end zR {end:.5f} fraction {betainc(n/2,n/2,end/2):.4f}; seconds T,c,k {sec}')
