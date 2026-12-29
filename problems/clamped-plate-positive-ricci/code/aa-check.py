"""Job AA checks, not part of the proof. AAN=6 aa-check.py forms seed count: every scaled form of aa-box.py against the older 40-digit code (kill_test.py, weights_test.py), as t-check.py with n as a parameter.
AAN=6 aa-check.py S seed count: S(K;a,b)<0 at random R and shares (double precision, aa-map.py).    AAN=6 aa-check.py join: the logs of n = 6 cover the range."""
import sys,importlib,os,glob; sys.dont_write_bytecode=True; b=importlib.import_module('aa-box'); np=b.np; I,D=b.I,b.D; n=b.n
if sys.argv[1]=='S':
    M=importlib.import_module('aa-map'); r=np.random.default_rng(int(sys.argv[2])); c=[0,0,0]
    for _ in range(int(sys.argv[3])):
        zR=r.uniform(1,1.4766); K=M.bis(lambda K:b.chf(K,zR),b.Kguess(zR)*.97,b.Kguess(zR)*1.03); f=M.betainc(n/2,n/2,zR/2); p=.15*(.5/.15)**r.uniform(); x,_=M.h(K,M.zof(p*f)); y,J=M.h(K,M.zof((1-p)*f)); c[0]+=1; c[1]+=J>=0; c[2]+=J<0 and x+y>=0
    print('n',n,'points',c[0],'J(b)>=0:',c[1],'S>=0 with J(b)<0:',c[2]); sys.exit()
if sys.argv[1]=='join':
    def cov(iv,lo,hi):
        x=lo
        for a,e in sorted(iv):
            assert a<=x,(a,x); x=max(x,e)          # exact: neighbouring chunks print the same decimals
        assert x>=hi; return x
    g=lambda t:tuple(map(float,t.split('..'))); T=[l.split() for l in open('aa-log-6-T.txt')]; C=[l.split() for l in open('aa-log-6-c.txt')]; assert all(l[-1]=='COMPLETE' for l in T); k=[]
    for f in sorted(glob.glob('aa-log-6-k*.txt')):
        for l in open(f):
            t=l.split()
            if t[0]=='OK': k.append((int(t[1])/128,int(t[2])/128))
            elif t[0]=='n':                                    # CS of this group against the c* bounds on its range
                from fractions import Fraction as Fr; q=t[5].rstrip(':'); cs=min(Fr(q),Fr(float(q))); a,e=k[-int(t[9])][0],k[-1][1]; m=min(Fr(l[l.index('c*')+2]) for l in C if g(l[3])[1]>a and g(l[3])[0]<e); assert m>=-cs and t[7]==t[9]; print(f'  {a:.4f}..{e:.4f}: c* >= {float(m)}, used {float(-cs)}')      # exact comparison, printed bounds are rounded down
            else: raise SystemExit('OPEN box')
    print('T(R) on [1,%.4f], c* on [1,%.4f], caps on [1,%.7f]'%(cov([g(l[1]) for l in T],1,1.4765),cov([g(l[3]) for l in C],1,1.4765),cov(k,1,1.4765)),'boxes',len(k)); sys.exit()
import kill_test as kt; from mpmath import mp,mpf,acos,sqrt,log; from weights_test import Th0,Th1,der,prim; rng=np.random.default_rng(int(sys.argv[2])); bad=[]; cnt=0
for _ in range(int(sys.argv[3])):
    zR=float(rng.uniform(1,1.45)); R=acos(1-mpf(zR)); c=kt.Cap(n,R); La=c.K**2; kr=b.Kroots(np.array([zR]),float(c.K))[0]; P=b.Par(I(kr[:1],kr[1:]),I(np.array([zR]))); x0=np.array([0]); E=b.Edge(P,.15); assert kr[0]<=c.K<=kr[1]
    for zone in ('mid','mid','mid','edge','edge'):
        if zone=='mid': z=float(rng.uniform(.02,zR-.15)); e=1.; zz=I(np.array([z])); B=P.base(zz,x0); F,G=b.forms(*B[:5],D(zz),P.KD,1.)
        else: e=float(10**rng.uniform(-3,-.7)); z=zR-e; ee=D(I(np.array([e]))); zz=D(I(np.array([zR])))-ee; B=list(P.base(zz.v,x0)); B[0],B[1]=E(ee,x0); F,G=b.forms(*B[:5],zz,P.KD,ee)
        t=acos(1-(mpf(zR)-mpf(e))) if zone=='edge' else acos(1-mpf(z)); p=c.prof(t); w=p['A']-p['C']; v=p['V']; s=p['s']; ct=-p['C']; st=(w,v,s,ct); L,y,bb=prim(st,n); sg=1/(1+ct*ct); s0=sqrt(sg); e=mpf(e)
        T1=Th1(st,n,La); T0=Th0(st,n,La); d1=der(Th1,st,n,La)+2*(p['A']-y)*T1; d0=der(Th0,st,n,La)+2*(p['A']-y)*T0; g2=p['gf']**2; Vb=v*p['b']
        T=dict(E2=n*L**2*sg*e**2*(p['yp']-T1*p['D']),E3=2*n*L**2*sg*e*(p['yp']-T1*p['D']-d1*L/2),E4=(T1-g2)*L**2*Vb**2*sg**2*e**2,E0=(T0-g2)*L**2*Vb**2*sg**2*e**2,D=p['D']*sg*e**2,b=Vb*sg*e,L=L*s0*e,M0=d0*L**3/(2*w)*sg*e*s0,W=w*e/s0)
        C=F
        for k,x in T.items():
            r=max(abs(x),mpf(10)**-9)*mpf(10)**-9; cnt+=1
            if not (mpf(float(C[k].v.a[0]))-r<=x<=mpf(float(C[k].v.b[0]))+r): bad.append((k,zone,zR,z,float(x),float(C[k].v.a[0]),float(C[k].v.b[0])))
        if zone=='mid':
            for k,x in dict(g2=g2/sg,t0=T0/sg,Z=p['yp']/p['D']/sg,phi=2*(w-1/1*y)/s0).items():
                cnt+=1; r=abs(x)*mpf(10)**-9+mpf(10)**-12
                if not (mpf(float(G[k].v.a[0]))-r<=x<=mpf(float(G[k].v.b[0]))+r): bad.append((k,zone,zR,z,float(x),float(G[k].v.a[0]),float(G[k].v.b[0])))
print('comparisons',cnt,'failures',len(bad),bad[:4])
