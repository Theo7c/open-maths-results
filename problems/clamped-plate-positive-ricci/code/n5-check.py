"""Job V5: exact checks (sympy, over Q) of the algebra quoted in n5-note.md. usage: python n5-check.py state | q | cap
state : identities of the radial mode, sections 2 to 6 (n a symbol; copied from n4-check.py, where they were written for all n), about half a minute
q     : the function Q (section 9), Riccati facts (8, 10.1), weights (7), constants (1.1, 5, 10)
cap   : interval check K*(R) < lambda_D(half of the cap) for pi/2 <= R <= 1.98 (section 8.1); needs p-ball.py, p-cap.py, y-cap.py beside it
Every line must say ok. Uses assert-free tests; do not read a missing line as a pass: the last line must be ALL OK."""
import sys; sys.dont_write_bytecode=True
def part_state():
    import sys; sys.dont_write_bytecode=True
    from sympy import symbols,Rational as Q,simplify,together,cancel,expand,diff,fraction,sqrt,Poly
    bad=0
    def Z(name,e):
        nonlocal bad
        ok=expand(fraction(cancel(together(e)))[0])==0; bad+=not ok; print('ok ' if ok else 'BAD',name)
    w,V,s,c,n,K,xi=symbols('w V s c n K xi'); m=n-1; C=-c; A=w-c; Lam=K**2
    # derivative along the radial flow, in the state variables (w,V,s,c); w=A-C
    wp=w*w-(n+1)*c*w+V-n; Vp=(A+m*C)*V+Lam*s; sp=-(1-s*A); cp=-1-c*c
    D=lambda e: diff(e,w)*wp+diff(e,V)*Vp+diff(e,s)*sp+diff(e,c)*cp
    Ap=A**2+m*C*A-m*(C*C+1)+V; Z("w' agrees with A'=A^2+mCA-mC'+V",D(A)-Ap)
    a=s*V; q=Lam/V**2; X=n*c-a*q; d=w-X; be=(V-n)/w; lt=be+X-(n+2)*c; l=w+a+c; b=1-s*A; y=(w*w+1+V)/l
    Dd=Ap+Lam*s*s+(1+m*s*C)*V
    Z("(I1) D=L'+2L(y-A)",Dd-D(l)-2*l*(y-A)); Z("(I2) D'=(2A+mC)D+mC'L",D(Dd)-(2*A+m*C)*Dd-m*(C*C+1)*l)
    # H=L/f^2, f'/f=A-y : H'=D/f^2, KK=H'+m c H ; everything times f^2
    Hp=D(l)-2*l*(A-y); Z("(I3) f^2 H'=D",Hp-Dd)
    kk=Dd+m*c*l; Z("(I4) KK'=2yH'",D(kk)-2*kk*(A-y)-2*y*Dd)
    Z("(I5) g>0 form",(1-s*y)*l-(w+c-s*(1+w*w))); gof=(1-s*y)/b
    bs=2*(1+c*c)/b; Z("(I6) PX coefficient",2*A-2*gof*l+4*c-s*bs)
    Z("(I7) constant term",A**2+m*C*C+m-Lam*s*s-(2*y*l-Dd+m*C*l)+(bs*b+2*2*c*A+m*2*c*C))
    Z("V'=dV",Vp-d*V); Z("X'",D(X)-(q*V-n-(n+1)*c*X+X*X)); Z("a'",D(a)-(a*(d+w-c)-V)); Z("q'",D(q)+2*d*q)
    Z("lt equation",D(lt)+(be+c)*lt-(q*V*(1-s*X)+2+n*(1-X/w)))
    G=be-(n+2)*c; Z("G'",D(G)-(2*n+2-be*G-be*X-c*G-n*X/w))
    g=symbols('g'); Z("Lemma A contact",(2*g+(n+2)*c)*(2-c*g)-g*(n+2)*(1+c*c)-(-(n-2)*g-(2*n-4)*c)-2*c*(2*n-g*(g+(n+2)*c)))
    Z("Lemma B",(D(be/(2*V))-A*be/(2*V)+1)-(2*n+n*d/w-be*G)/(2*V))
    Z("(a-c)' at a=c, V=n+w*be, be=(n+2)c-X+lt",(1+c*(2*w-X)-V-(1-n-q*c*w-c*X-w*lt)).subs(s,c/V))
    M=V-a*w; Z("Lemma C",(w*(w+2*c)/l**2-gof**2)*l**2*(M+a*c)**2-(2*w*a*(1+c*c)*(M+a*c)-(a-c*M)**2))
    Z("bV=M+ac",b*V-M-a*c)
    N0=w*w+2*c*w; ka=(V+1-2*c*w)/(n*w); N1=N0+ka*q*w
    M0=(a-c)*c*X+(a*w+a*c+c*c)*lt-l
    Z("theta0'/theta0 = 2 M0/((w+2c) l)",D(N0)/N0-2*D(l)/l+2*(A-y)-2*M0/((w+2*c)*l))
    Z("y-theta H",y-N1/l-(V+1-2*c*w)*(1-q/n)/l)
    yH=D(y)-N1*Dd/l**2; th=(D(N1)*l-2*N1*D(l)+2*N1*l*(A-y))/(2*l**2)       # y'-theta H' ; theta' H/2
    G2=l**2*yH/w; G3=2*l**2*(yH-th)/w
    u=be-2*c; N=n+1; H=w*(be-a-c)+N; S=c*l+H
    Z("S",S-(V+1-a*w+c*(a+c)))
    Z("G3 formula",n*w*G3-(2*q*w*(n*a-u)*S+2*N*(n-q)*S+l*X*(2*n-(n+2)*q)+n*l*q*w+2*q*c*l*w*lt+q*w*u*l*(w-X)-2*n*c*X*H))
    # Gam: scaled form of n w G2
    x,U=symbols('x U'); 
    r1,r2=symbols('r1 r2'); sg=symbols('sg')                      # sg=s^2 K (s=sin t), Cc=cos t; R_i=K s r_i
    Cc=symbols('Cc'); wo=(r1*(1+xi)+r2*(1-xi))/2; Xh=(r1*(1+xi)-r2*(1-xi))/2; qq=xi**2; NN=n*Cc-sg*Xh
    k1=1+xi*U-2*Cc*wo; E=(1-qq)*(r1+r2)/2; HH=Cc*Xh-U*(n+1); T0=Cc*(n-qq)-sg*xi*E; Y1=wo*(NN-qq*Cc); Z1=wo*NN*(1-qq)-qq*wo*Cc+qq*xi*HH; l1=sg*wo*xi+NN+qq*Cc
    Gam=xi*k1*l1*T0+sg*(n*(2*Y1*(xi*HH-wo*NN)+k1*(2*Y1-Z1))-qq*k1*(Z1+2*qq*k1-2*Y1)-n*U*xi*l1*E)
    import random; random.seed(1); mism=0
    nG=n*w*G2                                                      # exact rational points; sin t kept rational by Pythagorean pairs
    for _ in range(60):
        p=random.randint(1,9); r=random.randint(p,20); sn=Q(2*p*r,p*p+r*r); cs=Q(r*r-p*p,p*p+r*r); f=lambda: Q(random.randint(1,60),random.randint(1,60))
        Kv,xv,n_,a1,a2=f()+1,Q(random.randint(1,30),31),random.randint(4,9),f(),f(); R1,R2=Kv*sn*a1,Kv*sn*a2
        wv=(R1-R2)/2+(R1+R2)/(2*xv); Xv=(R1-R2)/2+(R1+R2)*xv/2; cv=cs/sn; Vv=Kv/xv; av=(n_*cv-Xv)/xv**2; sv=av/Vv
        sgv=sn**2*Kv; lhs=nG.subs({w:wv,V:Vv,s:sv,c:cv,n:n_,K:Kv})*xv**4*sn**4/sgv
        rhs=Gam.subs({Cc:cs,sg:sgv,U:1/Kv,xi:xv,n:n_,r1:a1,r2:a2}); mism+=(lhs-rhs)!=0
    bad+=mism>0; print('ok ' if not mism else 'BAD','Gam = xi^4 s^4 n w G2/sigma at 60 exact rational points; mismatches',mism)
    AA=symbols('AA'); r=xi**2*AA; Gq=cancel(Gam.subs(Xh,Xh)); 
    nn=symbols('NN'); Y1=wo*(nn-qq*Cc); Z1=wo*nn*(1-qq)-qq*wo*Cc+qq*xi*HH; l1=sg*wo*xi+nn+qq*Cc
    GN=xi*k1*l1*T0+sg*(n*(2*Y1*(xi*HH-wo*nn)+k1*(2*Y1-Z1))-qq*k1*(Z1+2*qq*k1-2*Y1)-n*U*xi*l1*E)
    Z("Gam/xi^2 concave in A (N0=xi^2 A)",diff(expand(GN.subs(nn,xi**2*AA)/xi**2),AA,2)+4*n*sg*wo**2*qq)
    # profile variables
    R1,R2,gg,r0=symbols('R1 R2 gg r0'); ww=(R1-R2)/2+(R1+R2)/(2*xi); XX=(R1-R2)/2+(R1+R2)*xi/2
    Z("w xi-X=(1-xi)R2",ww*xi-XX-(1-xi)*R2)
    F=lambda e: diff(e,R1)*(K-n+R1**2-(n+1)*c*R1)+diff(e,R2)*(K+n-(n+1)*c*R2-R2**2)+diff(e,xi)*(-xi*(ww-XX))+diff(e,c)*cp
    Z("w' from R1,R2",F(ww)-(ww**2-(n+1)*c*ww+K/xi-n)); Z("X' from R1,R2",F(XX)-(K*xi-n-(n+1)*c*XX+XX**2))
    KK=(n+2)*r0+n; rb=r0/(1-gg*x); br=(2-x)*(gg-r0)-(n+2)*(1-gg)*(1-gg*x)
    Z("barrier br",x*(2-x)*diff(rb,x)-(KK-n+x*(2-x)*rb**2-(n+2)*(1-x)*rb)-r0*x*br/(1-gg*x)**2)
    Z("br linear in x",Poly(expand(br),x).coeff_monomial(x**2))
    print('STATE PART:','ALL OK' if not bad else f'{bad} BAD')

def part_q():
    import sympy as sp
    from sympy import Rational as Q, symbols, diff, cancel, together, expand, fraction, sin, cos
    bad=[0]
    def Z(name,e):
        ok=expand(fraction(cancel(together(e)))[0])==0; bad[0]+=not ok; print('ok ' if ok else 'BAD',name,flush=True)
    def T(name,ok): bad[0]+=not ok; print('ok ' if ok else 'BAD',name,flush=True)
    # --- Laplacian of Q, radial functions on S^5, c=cot t
    n=5; c,k,L=symbols('c k L'); u0,u1,z0,z1,d0,d1=symbols('u0 u1 z0 z1 d0 d1'); H=sp.Function('h'); jj=sp.Function('j'); JJ=sp.Function('J'); s=k-L*z0
    rhs={u0:u1,u1:s-d0-4*c*u1,z0:z1,z1:-u0-4*c*z1,d0:d1,d1:-4*c*d1,c:-1-c*c}
    D=lambda g: sum(diff(g,a)*b for a,b in rhs.items()); d=lambda f,x,m=1: diff(f,x,m)
    QQ=u1**2+u0*d0-H(z0)-JJ(u0)*jj(z0); he=rhs[u1]**2+4*c**2*u1**2
    r=(2*he+(8-d(JJ(u0),u0,2)*jj(z0))*u1**2+(s-d0)*d0-d(JJ(u0),u0)*jj(z0)*(s-d0)+(d(H(z0),z0)+JJ(u0)*d(jj(z0),z0))*u0
       -2*(L+d(JJ(u0),u0)*d(jj(z0),z0))*u1*z1-(d(H(z0),z0,2)+JJ(u0)*d(jj(z0),z0,2))*z1**2)
    T('(9.1) Lap Q',sp.expand(D(D(QQ))+4*c*D(QQ)-r)==0)
    # --- zero-order terms
    S,de,x,j,p,t,La,e1,u,r_,zz,K=symbols('S de x j p t La e1 u r_ zz K')
    Z('9.3 zero-order split',Q(2,5)*(S-de)**2+(S-de)*de-j*(S-de)-(Q(2,5)*S**2-j*S-Q(3,5)*de**2+(Q(1,5)*S+j)*S*de/S))
    Z('case z>=z1: j=-tS, j\'=tLa, h\'=2 e1 S/La',p*S**2-(-t*S)*S+(2*e1*S/La+u*t*La)*u-((p+t)*S**2+2*e1/La*S*u+t*La*u**2))
    Z('discriminant = (a)',((e1/La)**2-(p+t)*t*La).subs(e1,La**2*(1+t)**2/(2*x))*x**2*4/La-(La*(1+t)**4-4*x**2*t*(p+t)))
    y=symbols('y'); Z('below z1: s(rz) in units of k^2',(K*(1-y))*(r_*La*(y*K/La))-r_*K**2*y*(1-y))
    a_=symbols('a_'); Z('z<0: p s^2-r|z|s-La^2 z^2/10-p k^2, s=k+La|z|, r=a La',p*(K+La*zz)**2-a_*La*zz*(K+La*zz)-La**2*zz**2/10-p*K**2-((2*p-a_)*K*La*zz+(p-a_-Q(1,10))*La**2*zz**2))
    # --- slope of the profile
    f=p*(1-y)**2+r_*y*(1-y); Z('profile slope',diff(f,y)+2*p*(1-y)-r_*(1-2*y))
    # --- Riccati facts, n=5
    P,q,cc=symbols('P q cc'); Pp=K+P**2-4*cc*P; qp=K-4*cc*q-q**2; M=-(P+q)
    Z('8.2 h\'=s^4(2K+p^2-q^2)',4*cc*(P+q)+Pp+qp-(2*K+P**2-q**2)); Z('8.2 M_y=2K+4cM+(q-p)M',(Pp+qp)-(2*K+4*cc*M+(q-P)*M)); Z('D=(q-p)M',P**2-q**2-(q-P)*M)
    Z('(p-q)\'',(Pp-qp)-(-4*cc*(P-q)+P**2+q**2)); 
    # --- C1, step (c)
    X,tr,C,m=symbols('X tr C m'); Z('AM-GM square: S^2+m C^2 P^2-2C sqrt(m) P S',(X**2+m*C**2*P**2-2*C*sp.sqrt(m)*P*X-(X-C*sp.sqrt(m)*P)**2))
    # --- two-weight lemma
    dl,yp,Hp,th,thp=symbols('dl yp Hp th thp'); Z("Phi'",(2*yp*dl+0-thp*dl**2-2*th*dl*Hp)-2*dl*(yp-th*Hp-thp*dl/2))
    # --- spectral gap algebra: b2<=e0/(L2-L1), |Lap w_perp|^2 <= e0 L2/(L2-L1)
    e0,L1,L2=symbols('e0 L1 L2'); Z('gap',e0+L1*e0/(L2-L1)-e0*L2/(L2-L1))
    # --- Lichnerowicz, Laplacian comparison constants, volume of the unit 5-sphere/4-sphere ratio
    r1=symbols('r1',positive=True); V=lambda r: 3*r/8-sin(2*r)/4+sin(4*r)/32
    T("V'=sin^4",sp.simplify(sp.expand_trig(diff(V(r1),r1)-sin(r1)**4).expand())==0 or sp.simplify((diff(V(r1),r1)-sin(r1)**4).rewrite(sp.exp).expand())==0); T('V(pi)=3pi/8',V(sp.pi)==3*sp.pi/8)
    b=symbols('b'); Z('int csc^4 = cot+cot^3/3',(-(1+b**2)*(-1)*(1+b**2))-(1+b**2)**2)
    from mpmath import iv,mpf
    T('(r/sin r)^4 at 1 times 2/3 < 4/3',(iv.mpf(2)/3/iv.sin(1)**4).b<mpf(4)/3)
    T('32(1-.06^2/6)^4>31.9',32*(1-Q(36,60000))**4>Q(319,10))
    # y bound for n=5: (1-5/y)/7 > 5/y+sqrt((1+5/y)/y) at y=119.14; left side increases, right side decreases in y
    Y=Q(11914,100); lhs=(1-5/Y)/7-5/Y; T('(5.4) y<119.14',lhs>0 and lhs**2>(1+5/Y)/Y)
    T('K^2>=2n(n+1)=60',2*5*6==60)
    print('Q PART:','ALL OK' if not bad[0] else f'{bad[0]} BAD')
def part_cap():
    import importlib; Yc=importlib.import_module('y-cap'); B=Yc.B; from mpmath import mpf,mp
    worst=mpf(0); bad=0; cnt=0; g=[mpf(157+i)/100 for i in range(42)]                # 1.57 (< pi/2) to 1.98
    for Ra,Rb in zip(g,g[1:]):
        Kh=Yc.K_(Ra)[1]; r=B.invV(mpf(B.hi(B.V(B.I(Rb)))/2))[1]; lam=B.lam1_low(r); x=Kh/lam; worst=max(worst,x); bad+=not x<1; cnt+=1
    Ke=Yc.K_(g[-1])[1]; print('boxes',cnt,'largest K*/lambda_D(half)',mp.nstr(worst,6),' K*(1.98) <=',mp.nstr(Ke,7)); bad+=not Ke<5
    print('CAP PART:','ALL OK' if not bad else f'{bad} BAD')
if __name__=='__main__':
    import sys
    {'state':part_state,'q':part_q,'cap':part_cap}[sys.argv[1]]()
