"""Endgame near fraction 1 (roundP-notes section 6): all rho=pi-R in (0,rho1]. Uses only K*(rho)<=K1=K*(rho1). Interval arithmetic; each inequality is
checked at rho1 in a form where, multiplied by rho^9, the left side is non-increasing and the right side non-decreasing in rho."""
import sys,importlib; sys.dont_write_bytecode=True; B=importlib.import_module('p-ball'); C=importlib.import_module('p-close'); from mpmath import mp,iv,mpf; I,lo,hi=B.I,B.lo,B.hi
q_=lambda a,b=1:iv.mpf(a)/b
def end(rs):
    r=I(mpf(rs)); R=mp.pi-mpf(rs); K=I(mpf(B.Kst(R-mpf('1e-30'),B.lam1_low(R-mpf('1e-30')))[1])); L=K*K; VT=B.VT; h=VT/2      # V(pi/2)=VT/2
    assert hi(K)<1 and hi(r)<mpf('.1')
    k0=q_(3,8); J0=1-K*k0*iv.pi**2/8; cp=k0/J0; assert lo(J0)>0                        # V/sin^4<=3r/8 on [0,pi/2]; p<=cp K r, q<=k0 K r
    CD=(cp*cp+k0*k0)*k0*(cp+k0)                                                       # D(a)<=CD K^3 a^4
    va=h/(iv.pi/2)**5; Ca=CD*(1/va)**q_(4,5)                                         # D(a)<=Ca K^3 v^(4/5)
    m0=iv.exp(K*k0*iv.pi**2/8)/(VT/2-r**5/5)                                          # I(pi/2)/m, m>=V-V/2
    W=lambda s:m0*s**8+K*(s**7+s**5/3)                                                # D(b)>=2K^2 v/W(sin beta)
    # beta>=2rho: v>=(1-1/30)V(beta)>=(29/30) va beta^5 ; need v^(1/5)>(Ca K/2) W(sin beta)
    assert hi(B.V(r)*30)<lo(B.V(2*r))
    e=(va*29/30)**q_(1,5); n=400; assert hi(Ca*K/2*(m0+K*4/3)*(iv.mpf(3)/10)**4)<lo(e)       # beta<=.3: W(s)<=(m0+4K/3)s^5<=... beta*.3^4
    for i in range(n):
        b=iv.mpf(3)/10+(iv.pi/2-iv.mpf(3)/10)*i/n; b2=iv.mpf(3)/10+(iv.pi/2-iv.mpf(3)/10)*(i+1)/n; assert hi(Ca*K/2*W(iv.sin(I(lo(b2),hi(b2)))if i<n-1 else iv.mpf(1)))<lo(e*b)
    # beta<=2rho: S<0 beyond nu^(1/5)=N rho^5 (there D(a)<D(b)); below 10/9 of it only the integral matters
    N=q_(10,9)*Ca*K/2*(m0*256*r**3+K*(128*r**2+q_(32,3)))
    assert hi((N*r**5)**5)<lo(B.V(2*r)-B.V(r))                                           # so S<0 is reached while beta<2rho
    a1=N*5**q_(1,5)*(1+r**4); a=a1*r**5; assert hi(5*(N*r**5)**5)<=lo(a**5*(1-a*a/6)**4); T1=a1**2/10/(1-a*a/6)**4                # T(nu)<=T1 rho^10
    tau1=k0*iv.pi**2/8*r**3+VT*(r**2+q_(1,3)); G0=q_(67,100)+q_(312,10)*(1/r+1/(3*r**3)+1); G1=G0*r**3                                     # int_1^R sin^-4<=Psi+1
    s1=T1*r**10+(N*r**5)**5*G0/a**3; g2=tau1/r**3*s1; assert hi(g2*L)<mpf('1e-3'); kf=L*q_(1002,1000)
    n1=iv.sqrt(G1**2/25+(G1/5+r**3/2)**2/5); U=L*(n1*r**3*q_(4,3)+tau1*iv.sqrt(VT)*(r**2+q_(1,3)+r**3))                                     # U1<=U rho^-6
    x=iv.sqrt(1/L*q_(998,1000)); c=iv.sqrt(x*(x-q_(1,5))/VT); assert lo(x)>mpf('.2')
    t,q,kap,ee,th=q_(2,100),q_(1,2),q_(4),q_(4,100),q_(1); p=q_(36,100); rh=t; U2=(1+kap)*U; Jm=U2*q_(3,2); a_=(1+t)**2
    kmax=L*tau1/iv.sqrt(VT)*q_(1001,1000)                                           # k<=kmax rho^-3
    G=8-t*kmax*r**3*(1-q)/U2; assert lo(G)>7 and lo(t*(p+t))>hi(L*a_*a_/(4*G*G))
    eta=2*T1; q2=rh*L+10*L*L/(4*G*G); tiny=q2*eta*r**19                              # everything below times rho^9
    A1=p*(1-q)**2/eta/r-tiny; A2=L*a_*(1-q)/G*r**9+Jm*t/(q*c)*r**3; assert lo(A1)>hi(A2)
    assert lo(2*p*(1-q)-rh)/hi(eta*r**10)>hi(L/G)
    Bk=p/eta; Am=4*(Bk/eta+q2*r**20); Ap=(L*a_/(2*G))**2/p*(1+1/kap)**2
    need=tau1*2*L*((q_(8,5)*r**6)+Ap*tau1**2+2*Am*T1**2*(1+g2*kf)*r**6)+iv.sqrt(kf)*r**9; have=Bk/r-tiny-rh*Jm/c*r**3
    assert hi(A2)>0 and hi(need)>0 and lo(have)>hi(need)                              # (d), checked and not only printed (R52)
    return hi(K),lo(A1)/hi(A2),lo(have)/hi(need),1-hi(B.V(r)/VT)
if __name__=="__main__":
    for s in sys.argv[1:]:
        try: z=end(s); print("END OK for rho<=",s,"K1<=%s ratios (b) %s (d) %s ; fractions >= 1-%s"%(mp.nstr(z[0],6),mp.nstr(z[1],4),mp.nstr(z[2],4),mp.nstr(1-z[3],4)))
        except AssertionError as e:
            import traceback; print(s,"FAIL",traceback.format_exc().splitlines()[-3:-1])
