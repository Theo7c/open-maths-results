"""Closing conditions of roundP-notes.md, section 2 (roundO-notes.md (a) to (d), modified): float search over parameters, then the chosen ones are re-verified in interval arithmetic
on the whole (Lambda,k) cell. Units: eta=(1+th)k Tn, h'/k on [0,z1] is the full profile (p(1-y)^2+r y(1-y)-q2 eta^2)/eta, y=z/c, r in units of Lambda.
The double .04 in EE is above 4/100 by about 1e-18, so x<=.04 of n5-note 9.3 is not literally true; the proof uses only p=.4-x>=.3 (R56)."""
import numpy as np, importlib; B=importlib.import_module('p-ball'); from mpmath import mpf,iv
T,Q,KA,WR,EE,TH=[a.ravel() for a in np.meshgrid(np.r_[np.geomspace(.006,.3,17),.35,.4,.45,.5,.55,.6]*(1-1e-9),(.1,.2,.3,.4,.5,.6,.7,.8,.9),(.1,.3,1.,2.,4.,8.,20.),(1.,4,15,60,250),(.01,.04),(.5,1.,2.,4.),indexing='ij')]
ok_=T*(1/Q-1)<=.2; PAR=[a[ok_] for a in (T,Q,KA,WR,EE,TH)]
def margin(d,L0,L1,k0,k1,par,iv_):
    """Works for float arrays and for iv; every quantity enters in the unfavourable direction."""
    t,q,kap,wr,ee,th=par; C=(lambda a,b:iv.mpf(a)/b) if iv_ else (lambda a,b:a/b)
    p=C(4,10)-ee; Cd=C(6,10)+C(4,100)/ee; r=t*(1/q-1); U2=(1+kap)*d['U1']; Jm=U2*(1+wr/2); G=8-t*k1*(1-q)/(wr*U2); a1=(1+t)**2
    ca=t*(p+t)/(L1*a1*a1/(4*G*G))                                          # (a) > 1
    eta=(1+th)*d['Tn']; q2=r*L1+10*L1*L1/(4*G*G); Bk=p/eta; Bl=Bk-q2*eta     # h'(0)/k between Bl and Bk
    cb=((p*(1-q)**2+r*q*(1-q))/eta-q2*eta)/(L1*a1*(1-q)/G+Jm*t*L1/(q*k0))   # (b) > 1 : room at z1 for the kink
    s1,s2=(2*p-r)/eta/(L1/G),(2*p*(1-q)-r*(1-2*q))/eta/(L1/G)               # (c) > 1 : -h'' >= Lambda^2/G1 on [0,z1]
    Am=(1+1/th)**2*(Bk/eta+q2); Ap=(L1*a1/(2*G))**2/p*(1+1/kap)**2
    need=d['tau']*2*L1*(Cd+Ap/d['l1']**2+2*Am*d['Tn']**2*(1+d['g2']*d['kf']))+d['kf']**C(1,2)
    return (Bl-r*L1*Jm/k0)/need,ca,cb,s1,s2,G                              # (d) > 1
def cell(d,L0,L1,k0,k1):
    with np.errstate(all='ignore'): m,*c,G=margin(d,L0,L1,k0,k1,PAR,False)
    g=G>1e-3
    for x in c: g&=x>1.0001
    m=np.where(g,m,0); j=int(np.argmax(m)); return float(m[j]),[float(a[j]) for a in PAR]
def verify(d,L0,L1,k0,k1,par):
    I=lambda x:iv.mpf(float(x)); di={a:I(b) for a,b in d.items()}; pr=[I(x) for x in par]; t,q=pr[:2]
    if not (t.b<=mpf(6)/10 and (t*(1/q-1)).b<=mpf(2)/10): return False
    *c,G=margin(di,I(L0),I(L1),I(k0),I(k1),pr,True); return G.a>0 and all(x.a>1 for x in c)
def close(d,ratio=1.25,need=1.02,show=False):
    """cover k in [Llo*clo, Lhi*khi] by cells (split when needed); returns (ok, worst float margin, cells, where)"""
    if not d['clo']>0: return False,0,0,None
    k0=d['Llo']*d['clo']*(1-1e-14); kend=d['Lhi']*d['khi']*(1+1e-14); n=0; worst=(9e99,None)
    if not 0<k0<kend<float('inf'): raise ValueError('k range %r %r'%(k0,kend))      # nan or empty range must never count as covered (R52)
    while k0<kend:
        rt=ratio
        while True:
            k1=min(k0*rt,kend); m,par=cell(d,d['Llo'],d['Lhi'],k0,k1); n+=1
            if m>=need and verify(d,d['Llo'],d['Lhi'],k0,k1,par): break
            rt=1+(rt-1)/3
            if rt<1.02: return False,m,n,(k0,k1,par)
        if m<worst[0]: worst=(m,(k0,k1),par)
        k0=k1
    assert n>0 and k0>=kend
    return True,worst[0],n,worst[1:]
