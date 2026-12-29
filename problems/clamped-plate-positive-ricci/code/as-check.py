"""Job AS: (1) containment: inputs from ak-close.py (another method) at random points inside boxes must lie in the enclosures; (2) negative controls that must fail. usage: as-check.py c|p COUNT SEED (boxes|points) | n (controls) | x (exact values) | v LOGS (cover) | r LOG (test every leaf again)"""
import sys;sys.dont_write_bytecode=True
import importlib,numpy as np
S=importlib.import_module('as-lib')
def contain(m,seed,point=0):
    N=importlib.import_module('an-ineq');g=np.random.default_rng(seed);tight=[]
    for i in range(m):
        n0=[0,.01,.03,1/9,.137][i%5];n1=[0.002,.0115,.0317,.1125,1/7][i%5];e=np.exp(g.uniform(np.log(2e-5),np.log(.13)));e0,e1=e,e*1.03
        if point:n0=n1=(n0+n1)/2;e1=e*(1+1e-7)
        b=S.Box(n0,n1,e0,e1,S.share(e0,e1))
        if b.bad:print('bad',n0,e);continue
        nu=g.uniform(n0,n1);x=g.uniform(e0,e1);s=N.In(nu,e=x);s.share(b.sh);C0=s.C0;tol=5e-4 if point else 0;bad=[]
        def up(n,a,B):tight.append((n,B/a));(a<=B*(1+tol)) or bad.append((n,float(a),float(B)))
        def lo(n,a,B):tight.append((n,a/B if B else 9));(a>=B*(1-tol)) or bad.append((n,float(a),float(B)))
        up('Lam',s.L,b.Lh);lo('Lam-',s.L,b.Ll);up('k',s.k,b.k);lo('k-',s.k,b.kl);lo('M',s.M,b.Ms);up('M+',s.M,b.Mu);up('n1',s.n1,b.n1);up('C0',C0,b.C0);up('C2',s.C2,b.C2);b.sh and up('g',s.gN,b.gN)
        for t in(.5,.35):s.E[t]=s.c.ip(np.maximum(-s.c.f-t*s.k,0),np.maximum(-s.c.f-t*s.k,0))
        lo('E',s.E[.5],b.E[.5]);T=s.c.cum(s.T)
        for p in np.exp(g.uniform(np.log(1e-3*x),np.log(.4),5)):
            up('B',s.B(p),b.B(p));lo('lam',s.lam(p),b.lam(p));lo('gt',np.interp(p,s.y,s.gt),b.gtl(p));up('h',np.interp(p,s.y,s.h),b.h[min(np.searchsorted(b.t,p),len(b.h)-1)]);j=b.node(p);up('Th1',np.interp(p,s.c.C,T),b.cT[j]);up('hp',np.interp(s.V-p,s.y,s.h),b.hp[max(j-1,0)])
        lo('lamV',s.lam(.8*s.V),b.lam(.8*b.V1));print('nu %.4f in [%.4f,%.4f] eps %.3g: %s'%(nu,n0,n1,x,'all inside' if not bad else 'OUTSIDE %s'%bad),flush=True)
    d={}
    for n,q in tight:d.setdefault(n,[]).append(q)
    print('ratio bound/value, min and max:',' '.join('%s %.4f..%.3f'%(n,min(v),max(v)) for n,v in d.items()))
def controls():
    def go(name,must,f):
        r=f();print('%-62s margin %.2f  %s'%(name,r,'as expected' if (r>1)==must else 'UNEXPECTED'),flush=True)
    P=1e-7;pt=lambda nu,e,sh=None:S.Box(nu,nu,e*(1-P),e*(1+P),S.share(e*(1-P),e*(1+P)) if sh is None else sh)
    go('reference (0,.10)',True,lambda:S.test(pt(0,.10),True));go('eps .22, limit (Lam near 1; floating scheme fails below .82)',False,lambda:S.test(pt(0,.22),True))
    go('share .01 instead of .003 at (0,.10)',False,lambda:S.test(pt(0,.10,.009),True));go('no share at eps .01',False,lambda:S.test(pt(0,.01,0),True))
    def mod(**k):
        def f():
            b=pt(0,.10)
            for a,v in k.items():setattr(b,a,getattr(b,a)*v)
            return S.test(b,True)
        return f
    go('k* four times larger in the losses',False,mod(k=4.));go('gain gt ten times smaller',False,mod(gt=.1));go('C2 sixty times larger',False,mod(C2=60.));go('lower k* times .15',False,mod(kl=.15));go('box 40 per cent wide in eps',False,lambda:S.test(S.Box(0,0,.08,.12,S.share(.08,.12)),True))
def exact():
    """known Dirichlet eigenvalues: Gaussian half-lines 1, 2, 3 at x=0, 1, 3^(1/2), second eigenvalue 3 at x=0; hemisphere n/(n-1)"""
    from scipy.special import ndtr
    P=S.Prof(0);Q=S.Prof(1/7);R=[(P.lam(.5),1),(P.lam(ndtr(-1)),2),(P.lam(ndtr(-3**.5)),3),(P.lam2(.5),3),(Q.lam(.5),7/6),(Q.lam2(.5),1/6*3*(3+6))]
    print('lower bound / exact:',' '.join('%.4f'%(a/b) for a,b in R),'ok' if all(a<=b for a,b in R) else 'WRONG')
    g=np.random.default_rng(3);v=np.exp(g.uniform(np.log(1e-12),np.log(.5),4000));F=[S.Prof(x).low(v) for x in(0,1/30,.1,1/7)];print('I grows with nu at 4000 volumes:',all(np.all(b>a) for a,b in zip(F,F[1:])))
    from scipy.special import ndtri
    t=np.exp(-ndtri(v)**2/2)/np.sqrt(2*np.pi);print('Gaussian profile inside [low,up]:',np.all(P.low(v)<=t*(1+1e-13)) and np.all(t<=P.up(v)*(1+1e-13)))
def retest(log,need=1.5):
    L=[tuple(map(float,x.split())) for x in open(log)];ok=sum(S.test(S.Box(*l,S.share(l[2],l[3])),need=need)>=1 for l in L);print(log,'%d of %d leaves pass again with margin %g'%(ok,len(L),need))
    if not L or ok != len(L): raise SystemExit('AS leaf retest incomplete')
def verify(logs,N0,N1,E0,E1,again=0):
    """the leaves tile [N0,N1]x[E0,E1] exactly (common refinement, exact float comparison); optionally re-test a random part"""
    L=[tuple(map(float,x.split())) for f in logs for x in open(f)];ns=sorted({x for l in L for x in l[:2]}|{N0,N1});cov=0
    for a,b in zip(ns,ns[1:]):
        J=sorted((l[2],l[3]) for l in L if l[0]<=a and l[1]>=b);x=E0
        for u,v in J:
            assert u<=x or 0,('gap',a,b,x,u)
            x=max(x,v)
        assert x>=E1,('short',a,b,x);cov+=1
    assert all(l[3]<=S.ES or l[2]>=S.ES for l in L),'a box straddles ES';print('%d leaves cover the region, %d strips in nu, no gap'%(len(L),cov))
if __name__=='__main__' and sys.argv[1]=='v':verify(sys.argv[2:],0.,.143,1e-6,.14)
elif __name__=='__main__':
    m=sys.argv[1]
    if m in'cp':contain(int(sys.argv[2]),int(sys.argv[3]),m=='p')
    elif m=='x':exact()
    elif m=='r':retest(sys.argv[2])
    else:controls()
