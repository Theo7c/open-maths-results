"""Job Y (b),(c): for boxes R in [Ra,Rb] (R=i/M, exact rationals), n = 5, K*=K*(R) (roundY-notes.md sections 3, 4).
(J)  : lambda_D(cap of share P0) * (4(1-cot^2 R) - CS) > K*^2, with c* >= -CS from y-cstar.py;   (C) two-cap step: for every share in [sh,1/2], S(K*;a,b) < 0 or J(b) >= 0; need sh < P0.
p-ball.py and p-cap.py (Job P) are imported unchanged; only the tail constant of SmallCap (K <= 6 there) is redone for K <= 9.
usage: y-cap.py M i0 i1 step [P0 CS]     boxes [i,i+step]/M; prints one line per box"""
import sys,time,importlib; sys.dont_write_bytecode=True; P=importlib.import_module('p-cap'); B=P.B; from mpmath import mp,iv,mpf; I,lo,hi=B.I,B.lo,B.hi; NT=P.NT
class Small9(P.SmallCap):
    """As p-cap.SmallCap, but K <= 9. Tail: |J_k| <= I_k, and I_(k+1)/I_k <= (k^2+4k+9)/((k+2.5)(k+1)) < 1.02 for k >= 44, since .02k^2-.43k-6.45 > 0 there. The rest of the bound does not use K."""
    def __init__(s,K):
        assert lo(K)>0 and hi(K)<=9 and NT==44
        def co(mu):
            c=[iv.mpf(1)]
            for k in range(NT): c.append(c[-1]*(k*k+4*k-mu)/((k+iv.mpf(5)/2)*(k+1)))
            return c
        s.J,s.I=co(K),co(-K); s.dJ=[(k+1)*s.J[k+1] for k in range(NT)]; s.dI=[(k+1)*s.I[k+1] for k in range(NT)]; s.H=max(hi(t) for t in s.I)
        s.M=[-sum(s.dJ[i]*s.I[k-i]+s.dI[i]*s.J[k-i] for i in range(k+1)) for k in range(1,NT)]
P.SmallCap=Small9
def Kst(R,l1):
    """p-ball.Kst with the search limit 10 instead of 8: the only root of p+q=0 between the first two Dirichlet values, by verified signs at two points."""
    def g(K):
        if B.nA(K,R).a>=0: return mpf(-1)
        p,q=B.pq(K,I(R)); return mpf((p+q).mid)
    x=l1*(1+mpf(10)**-9)
    while g(x)<=0: y=x; x*=mpf('1.0201'); assert x<10
    K=B.bis(g,y,x) if x>l1*mpf('1.01') else B.bis(g,l1*(1+mpf(10)**-9),x); a,b=K*(1-mpf(10)**-12),K*(1+mpf(10)**-12)
    for k,s in ((a,-1),(b,1)):
        assert abs(k-3)>mpf(10)**-13 and abs(k-4)>mpf(10)**-13 and hi(B.nA(k,R))<0 and hi(iv.sqrt(4+I(k))*R)<lo(3*iv.pi); p,q=B.pq(k,I(R)); assert (lo(p+q)>0 if s>0 else hi(p+q)<0)
    return a,b
_c={}
def K_(R):
    if R not in _c: _c[R]=Kst(R,B.lam1_low(R))
    return _c[R]
def capJ(Ra,Rb,Kh,p0,cs):                                  # ratio lambda_D * bracket / K^2, lower bound
    r=B.invV(mpf(hi(I(p0)*B.V(I(Rb)))))[1]; lam=B.lam1_low(r); ct=iv.cos(I(Rb))/iv.sin(I(Rb)); br=4*(1-ct*ct)-I(cs); assert lo(br)>0 and hi(iv.cos(I(Ra)))<=mpf(10)**-3
    return lo(I(lam)*br/I(Kh)**2),lam
if __name__=='__main__':
    M,i0,i1,st=map(int,sys.argv[1:5]); p0=mpf(sys.argv[5]) if len(sys.argv)>5 else mpf('.05'); cs=mpf(sys.argv[6]) if len(sys.argv)>6 else mpf(1); T=time.time(); ok=0; tot=0
    for i in range(i0,i1,st):
        t=time.time(); j=min(i+st,i1); Ra,Rb=mpf(i)/M,mpf(j)/M; Kl,Kh=K_(Rb)[0],K_(Ra)[1]; tot+=1
        try: q,lam=capJ(Ra,Rb,Kh,p0,cs); sh,n,w=P.run(Ra,Rb,Kl,Kh)
        except AssertionError as e: print('OPEN',i,j,M,str(e)[:90],flush=True); continue
        good=q>1 and sh<p0; ok+=good
        print('OK' if good else 'OPEN',i,j,M,'fraction',mp.nstr(lo(B.V(I(Ra))/B.VT),6),'K',mp.nstr(Kl,8),mp.nstr(Kh,8),'J-ratio',mp.nstr(q,4),'share',mp.nstr(sh,3),'steps',n,'worst',mp.nstr(w,4),f'{time.time()-t:.1f}',flush=True)
    print(f'boxes {tot} ok {ok} {time.time()-T:.0f}s',flush=True)
