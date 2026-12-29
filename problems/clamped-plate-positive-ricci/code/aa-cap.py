"""Job AA: hypothesis (J) and the two-cap step for general n, on boxes zR in [z0,z1] (zR=1-cos R), point evaluations only (roundAA-notes.md section 3).
F_k(z)=sum c_j z^j, Lap F=kF; I=F_K, J=F_{-K}, K=Kh >= K*(z0) >= K* on the box. h=sigma^(n/2)(I'/I-J'/J) (z-derivatives; = sin^(n-1) times the t-one), V(z)=int_0^z sigma^((n-2)/2).
usage: AAN=6 aa-cap.py i0 i1 step M P0 CS [strips]      boxes [i,i+step]/M; mpmath intervals"""
if not __debug__: raise SystemExit('never run with python -O: the asserts are proof steps')
import sys,os,time; from mpmath import iv,mp,mpf; mp.dps=iv.dps=26; n=int(os.environ.get('AAN','6')); I=iv.mpf; lo=lambda x:mpf(x.a); hi=lambda x:mpf(x.b); Q=lambda a,b=1: I(a)/b
def ser(k,z,D=1):                                           # F_k, F_k' at z (z point or box, 0<=z<=1.7), tail: ratio of terms <= q for j>=J
    c=I(1); F=I(1); G=I(0); p=I(1); j=0; ak=max(abs(lo(k)),abs(hi(k)))
    while True:
        c=c*(j*j+(n-1)*j+k)/((j+1)*(2*j+n)); G+=c*(j+1)*p; p=p*z; F+=c*p; j+=1
        if j>=2*n+20 and j%10==0:
            q=hi(I(1+((mpf(n)/2-2)*j+ak)/mpf(j)**2)/2*I(hi(z))*(1+I(1)/j))       # |c_(i+1)/c_i| z (i+2)/(i+1) for i>=j
            if q<mpf('.97') and hi(abs(c*p))*j<mpf(10)**-18:
                e=hi(abs(c))*hi(I(hi(z)))**(j-1)*(j+1)*2/(1-q); e*=1+mpf(10)**-20; return F+I([-e*2,e*2]),G+I([-e,e])
Hf=I(n-2)/2
def V(z):                                                   # z a point: 2^h z^(h+1) sum_j C(h,j)(-z/2)^j/(h+1+j), h=(n-2)/2; for j>h+1 the terms are below (z/2)^j in size
    s=I(0); b=I(1); p=I(1); j=0
    while True:
        s+=b*p/(Hf+1+j); b=b*(Hf-j)/(j+1); p=-p*z/2; j+=1
        if j>n and hi(abs(p))<mpf(10)**-20: e=hi(abs(b*p)/(1-z/2)); return iv.exp(Hf*iv.log(I(2))+(Hf+1)*iv.log(z))*(s+I([-e,e]))
def hJ(K,z):
    F,G=ser(K,z); f,g=ser(-K,z); s=z*(2-z); return iv.exp(I(n)/2*iv.log(s))*(G/F-g/f),f,g
Vp=lambda z:lo(V(I(z)))
from scipy.special import betainc,betaincinv,beta
VT=2.**(n-1)*beta(n/2,n/2)
def inv(v,up):                                              # point z with V(z)>=v (up) or <=v: floating guess, then verified
    z=mpf(2*float(betaincinv(n/2,n/2,min(1.,float(v)/VT)))); e=mpf(2)**-36
    while True:
        c=z+e if up else z-e; x=V(I(c)); e*=4
        if (lo(x)>=v if up else hi(x)<=v): return c
        assert e<mpf('1e-3')
def Kbox(z0):                                               # Kh with a verified clamped determinant sign change just below it: Kh >= K*(z0)
    def ch(K): F,G=ser(K,I(z0)); f,g=ser(-K,I(z0)); return F*g-f*G
    K=mpf(n)/4; s=ch(I(K)); assert not (0 in s); sg=lo(s)>0
    while (mpf(ch(I(K*mpf('1.04'))).mid)>0)==sg: K*=mpf('1.04')
    a,b=K,K*mpf('1.04')
    for _ in range(30):
        c=(a+b)/2
        if (mpf(ch(I(c)).mid)>0)==sg: a=c
        else: b=c
    x=ch(I(b)); assert (hi(x)<0 if sg else lo(x)>0); return b
def pos(k,z1,which,N=40):                                   # F_{-k}>0 (which 0) or F_{-k}'<0 (which 1) on [0,z1], by boxes
    st=[(mpf(z1)*i/N,mpf(z1)*(i+1)/N if i<N-1 else mpf(z1),0) for i in range(N)]      # the last box ends at z1 itself, not at a rounded z1*N/N
    while st:
        a,b,d=st.pop(); f=ser(-k,I([a,b]))[which]
        if lo(f)>0 if which==0 else hi(f)<0: continue
        m=(a+b)/2                                             # mean-value form
        f=ser(-k,I(m))[which]; sl=ser(-k,I([a,b]))[1] if which==0 else dd(k,I([a,b])); f=f+sl*(I([a,b])-m)      # interval subtraction: a-m in mpf rounds to nearest
        if lo(f)>0 if which==0 else hi(f)<0: continue
        if d>4: return False
        st+=[(a,m,d+1),(m,b,d+1)]
    return True
def d2up(k,z):                                              # upper bound of sum_(j>=2) j(j-1)|c_j| z^(j-2) for F_(-k), k>0, z>=0 (all signs taken +): terms (j+1)j c_(j+1) z^(j-1); ratio of successive terms <= q for j>=J
    c=I(1); s=I(0); j=0; k=I(hi(abs(k))); z=I(hi(z))
    while True:
        c=c*(j*j+(n-1)*j+k)/((j+1)*(2*j+n)); j+=1                # c=|c_j| bound
        if j>=2: t=c*j*(j-1)*z**(j-2); s+=t
        if j>=2*n+20 and j%10==0:
            q=hi((1+((I(n)/2-2)*j+k)/I(j)**2)/2*z*I(j+1)/(j-1))
            if q<mpf('.97') and hi(t)<mpf(10)**-12: return hi(s+t*q/(1-I(q)))
def dd(k,z):                                                # F'' from the equation, or near 0 the absolute series d2up (repair after REVIEW-OUTSIDE-5: was the unproved 4k^2)
    f,g=ser(-k,z); s=z*(2-z); return (-k*f-n*(1-z)*g)/s if lo(s)>mpf('.05') else I([-1,1])*d2up(k,z)
def box(z0,z1,p0,cs,N):
    assert hi(p0)<mpf('.5'),'P0 must be below 1/2: else the strip loop below is skipped'      # (R56)
    Kh=Kbox(z0); K=I(Kh); V1=V(I(z1)); V0=V(I(z0)); C=1-I(z1); br=(n-1)*(1-C*C/(1-C*C))-cs; assert lo(br)>0,'bracket'
    a0=inv(hi(p0*V1),True); lam=hi(K*K/br); J1=pos(I(lam),a0,0)                             # lambda_D(share p0) > lam
    ratio=None
    if not J1: return False,'J',Kh,0,0
    if not pos(K,z1,1): return False,"J' sign",Kh,0,0                                        # so J has at most one zero on (0,zR]
    a=inv(lo(p0*V0),False); aend=inv(hi(V1/2),True); assert pos(K,aend,0),'J(a)'; k=0; worst=mpf(-1); st=(aend-a)/N
    while a<aend:                                           # strip [a,a1] in the small cap; b belongs to a and z1 (largest b)
        b=inv(hi(V1-V(I(a))),True); hb,f,g=hJ(K,I(b)); sh=mp.nstr(lo(V(I(a))/V1),3)
        if lo(f)>=0: return True,'J(b)>=0 from share '+sh,Kh,k,worst
        if not (hi(f)<0 and hi(hb)<0): return False,'sign of J(b) or h(b) at share '+sh,Kh,k,worst
        while True:
            a1=min(a+st,aend); r=hi(hJ(K,I(a1))[0]/(-hb))
            if r<1: break
            st/=2
            if st<a/4000: return False,'S at share '+sh,Kh,k,r
        k+=1; worst=max(worst,r); a=a1; st*=mpf('1.4') if r<mpf('.97') else mpf('.9')
    return True,'half reached',Kh,k,worst
if __name__=='__main__':
    i0,i1,st,M=map(int,sys.argv[1:5]); p0=I(sys.argv[5]); cs=I(sys.argv[6]); N=int(sys.argv[7]) if len(sys.argv)>7 else 24; T=time.time(); ok=t=0; w=mpf(0)
    for i in range(i0,i1,st):
        q=time.time(); r=box(mpf(i)/M,mpf(min(i+st,i1))/M,p0,cs,N); t+=1; ok+=r[0]; w=max(w,r[4]); print('OK' if r[0] else 'OPEN',i,min(i+st,i1),M,'n',n,'Kh',mp.nstr(r[2],7),r[1],'strips',r[3],'worst',mp.nstr(r[4],4),f'{time.time()-q:.1f}',flush=True)
    print(f'n {n} P0 {sys.argv[5]} CS {sys.argv[6]}: boxes {t} ok {ok} worst {mp.nstr(w,4)} {time.time()-T:.0f}s',flush=True)
