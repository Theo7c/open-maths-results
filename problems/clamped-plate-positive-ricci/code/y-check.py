"""Job Y checks (evidence and controls, not part of the proof).  usage: y-check.py cstar R/pi ... | caps seed count | control | join"""
import sys,importlib,glob; sys.dont_write_bytecode=True; from mpmath import *; mode=sys.argv[1]
if mode=='cstar':                                          # certified bound on a thin slice against the older 40-digit profile code (kill_test.py)
    import numpy as np; Y=importlib.import_module('y-cstar'); kt=importlib.import_module('t-scan').kt; mp.dps=30
    for Rf in sys.argv[2:]:
        R=pi*mpf(Rf); c_,us,pr,lf,H,KK,g2=kt.run(5,Rf,8,48,False); kap=2*abs(cos(R)/sin(R)); v=[KK[i]-(H[i]+kap)**2 for i in range(len(us))]; f=min(v)
        z=float(1-cos(R)); zz=np.array([[z,z+1e-5]]); pts=np.array([z,z+5e-6,z+1e-5]); k=Y.T.Kroots(pts,float(c_.K)); (ed,(q,wh,wd)),s1=Y.run(zz,np.array([[k[0],k[2]]]),k[1:2],1200)
        lo_=min(float(q[0]),float(ed[0][0][0])) ; print(f"R/pi {Rf}: floating c* {nstr(f,6)}, certified bound outside the edge zone {q[0]:.4f}; edge: floating min there {nstr(min(v[i] for i in range(len(us)) if 1-cos(R/(1+exp(-us[i])))>z*(1-s1)),5)} certified {ed[0][0][0]:.3f}",'consistent' if lo_<=f+1e-6 else 'INCONSISTENT')
elif mode=='caps':                                         # S(K*;a,b) by plain mpmath at random R and shares, own formulas from the series; lambda_D by bisection
    import random; random.seed(int(sys.argv[2])); mp.dps=30; C=importlib.import_module('y-cap'); V=lambda r:3*r/8-sin(2*r)/4+sin(4*r)/32; bad=0; J0=0; w=-inf
    F=lambda lam,r:hyp2f1(2-sqrt(4-lam),2+sqrt(4-lam),mpf(5)/2,sin(r/2)**2).real; dF=lambda lam,r:(lam/(mpf(5)/2)*hyp2f1(3-sqrt(4-lam),3+sqrt(4-lam),mpf(7)/2,sin(r/2)**2)).real*sin(r)/2
    h=lambda K,r:sin(r)**4*(-dF(-K,r)/F(-K,r)+dF(K,r)/F(K,r))
    for _ in range(int(sys.argv[3])):
        R=mpf(random.uniform(1.5708,1.985)); a,b=C.K_(R); K=(a+b)/2; assert abs(h(K,R))<mpf(10)**-8; p=mpf(10)**random.uniform(log10(.0005),log10(.5)); inv=lambda v:C.B.bis(lambda r:V(r)-v,mpf(0),pi,90)
        x,y=inv(p*V(R)),inv((1-p)*V(R))
        if F(-K,y)>=0: J0+=1; continue
        S=h(K,x)+h(K,y); w=max(w,S); bad+=S>=0
    R=pi/2; K=sum(C.K_(R))/2
    for p in ('1e-6','1e-5','1e-4','1e-3'): print('hemisphere, share',p,': S =',nstr(h(K,inv(mpf(p)*V(R)))+h(K,inv((1-mpf(p))*V(R))),4))
    print('points',sys.argv[3],'S>=0:',bad,'J(b)>=0:',J0,'largest S',nstr(w,5))
elif mode=='control':
    C=importlib.import_module('y-cap'); R0,R1=mpf(1575)/1000,mpf(1580)/1000; Kl,Kh=C.K_(R1)[0],C.K_(R0)[1]
    print('J-ratio with share .45, c*>=-1 (must be < 1):',nstr(C.capJ(R0,R1,Kh,mpf('.45'),mpf(1))[0],4))
    D=C.Small9.Dup                                         # the small cap's D(a) made larger: the start must move up or the steps must fail
    for f in ('1','1.2','2'):
        C.Small9.Dup=lambda s,a,b,f=mpf(f):tuple(f*x for x in D(s,a,b))
        try: r=C.P.run(R0,R1,Kl,Kh); print('two-cap with D(a) times',f,': closes from share',nstr(r[0],3))
        except AssertionError as e: print('two-cap with D(a) times',f,': does not close',str(e)[:70])
else:                                                      # the accepted boxes join
    s=set()
    for f in ('y-log-a0.txt','y-log-a.txt','y-log-b.txt'):
        for l in open(f):
            t=l.split()
            if t[0]=='OK': s|=set(range(int(t[1]),int(t[2]))); assert t[3]=='1000' and float(t[10])>1 and float(t[12])<.05
    assert s==set(range(1570,1985)); L=[l.split() for l in open('y-log-c.txt')]; e=[tuple(map(mpf,l[1].split('..'))) for l in L]; assert all(l[-2]=='OK' for l in L) and all(a[1]==b[0] for a,b in zip(e,e[1:])) and e[0][0]==1 and e[-1][1]>1-cos(mpf('1.985'))
    print('R boxes cover [1.570,1.985]; c* slices cover zR in',nstr(e[0][0],6),nstr(e[-1][1],6),'>= 1-cos 1.985 =',nstr(1-cos(mpf('1.985')),8))
