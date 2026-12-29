"""CERTIFICATE for n=4 (interval arithmetic, boxes in (K,x)); see roundB-notes.md section 4.
Claim C: for 0<K<=36/5 and 0<a<=pi/2 with v(a)<v*(K):  J(a)>0 and  p(1/s^3-s^3) < K/2+q(s^3+1/s^3),
p=-J'/J, q=I'/I, s=sin a. Region s^2<=3/10 is done by hand in the notes.
Divided by K s/4 with p=(K s/4) R, q=(K s/4) Q: R(1-s^6) < 2s^2+Q(1+s^6).  x=sin^2(a/2), s^2=4x(1-x)."""
if not __debug__: raise SystemExit('never run with python -O: the asserts are proof steps')
import sys,importlib,time; sys.dont_write_bytecode=True
B=importlib.import_module('b-ivl');iv,I,Fr,PI=B.iv,B.I,B.Fr,B.PI
H=importlib.import_module('b-halfcap-cert')
def JR(K,x):
    """J(x)=2F1, ab=-K, a+b=3, c=2 at rational K,x<=1/2; returns J and G=-(2/K) J'(x), so R=(-J_t)/(J K s/4)=G/J (J_t=J_x s/2). K<0 gives I and Q=G/J"""
    c=iv(1);J=iv(1);G=iv(0);p=iv(1);N=70
    for j in range(N):
        c=c*((j*j+3*j-K)*Fr(1,(j+1)*(j+2))); G=G+c*p*(j+1); p=p*x; J=J+c*p
    # |c_{j+1}/c_j|<=1+6/((j+1)(j+2)) for |K|<=8 and j>=2, so |c_j|<=1.1|c_N|<=71 beyond N=70;
    # sum_{j>=N}(j+1)x^j<=2(N+2)x^N for x<=1/2, hence both tails are below 71*144*2^-70<2^-50
    assert max(abs(c.a),abs(c.b))<64*B.ONE; t=iv(-Fr(1,2**50),Fr(1,2**50))
    return J+t,-(G+t)*Fr(2)/K
def vstar(K): # int_0^inf dy/(2K+Ky/2+y^2), lower bound at rational K (decreasing in K)
    w=(iv(2*K)-K*K/16).sqrt(); z=(K/4)/w           # =(pi/2-atan z)/w, 0<z<1; atan z <= z-z^3/3+z^5/5
    return (PI*Fr(1,2)-(z-z**3*Fr(1,3)+z**5*Fr(1,5)))/w
def main():
    t0=time.time()
    from mpmath import mp,mpf,hyp2f1,sqrt,quad,inf,diff
    for K,x in ((Fr(7),Fr(1,3)),(Fr(1,2),Fr(1,2))):      # rule tests
        k=mpf(K.numerator)/K.denominator;X=mpf(x.numerator)/x.denominator;d=sqrt(mpf(9)/4+k)
        f=lambda y:hyp2f1(1.5-d,1.5+d,2,y); J,G=JR(K,x)
        assert abs(f(X)-mpf(J.a)/B.ONE)<1e-13 and abs(-2/k*diff(f,X)-mpf(G.a)/B.ONE)<1e-9
        assert mpf(vstar(K).a)/B.ONE<=quad(lambda y:1/(2*k+k*y/2+y*y),[0,1,10,inf])
    # K(L)<=36/5 at the hemisphere, n=4: trial u=z^2+c z^3 (scaled), checked by the moment routine
    c=(Fr(-163,1000),Fr(0)); assert H.Kok(Fr(1,4),Fr(1,4),Fr(0),c,Fr(9,5),H.polys(Fr(0),c)); print("K(pi/2)<7.2 for n=4: certified")
    x0=Fr(8,100); assert 4*x0*(1-x0)<=Fr(3,10)
    v=lambda x:4*x*x-Fr(8,3)*x**3                         # int_0^a sin^3 = 2/3-cos a+cos^3 a/3, cos a=1-2x
    todo=[(Fr(0),Fr(36,5),x0,Fr(1,2))];n=sk=0
    while todo:
        k1,k2,x1,x2=todo.pop()
        if k1>0 and v(x1)>vup(k1): sk+=1; continue
        J,G=JR(k2,x2); ok=False
        if J.a>0:
            s1=4*x1*(1-x1);s2=4*x2*(1-x2)
            # R <= sup: s^4 R=4 s^3 p/K is increasing in a and in K
            # s^4 Q=4 s^3 q/K is increasing in a, Q decreasing in K; also Q>=1
            Ii,Gi=JR(-k2,x1); Q=Gi/Ii*(s1/s2)**2; Q=I(max(Q.a,B.ONE),max(Q.b,B.ONE))
            R=G/J*(s2/s1)**2; ok=(R*(1-s1**3)).b<(2*s1+Q*(1+s1**3)).a
        if ok: n+=1; continue
        assert n+sk<40000 and k2-k1>Fr(1,10**4),('stuck',float(k1),float(k2),float(x1),float(x2))
        if (k2-k1)/8>(x2-x1): m=(k1+k2)/2; todo+=[(m,k2,x1,x2),(k1,m,x1,x2)]
        else: m=(x1+x2)/2; todo+=[(k1,k2,m,x2),(k1,k2,x1,m)]
    print(f"claim C certified for 0<K<=7.2, x in [0.08,0.5]: {n} boxes checked, {sk} boxes excluded by v>v*; {time.time()-t0:.1f}s")
def vup(K): # upper bound for v*(K): atan z >= z-z^3/3+z^5/5-z^7/7
    w=(iv(2*K)-K*K/16).sqrt(); z=(K/4)/w; return ((PI*Fr(1,2)-(z-z**3*Fr(1,3)+z**5*Fr(1,5)-z**7*Fr(1,7)))/w).hi
if __name__=='__main__': main()
