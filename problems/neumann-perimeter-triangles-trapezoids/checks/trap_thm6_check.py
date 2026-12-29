"""Machine check of every numerical constant and inequality in the proofs of sections 2, 3 and 6 of trapezoid_theorem.md
(Kroeger constant, compact region, Theorem 6).  Names K, C, I, S, M refer to the numbered steps there.
Fractions only; floats appear only in printing.  Exact integrals reuse trap_local_exact.py (standard library only).
Usage: python trap_thm6_check.py      exit 0 only if every line is OK.  Runs in about a second."""
import sys
from fractions import Fraction
import trap_local_exact as T
F=Fraction; bad=0; n=0
def line(ok,name,extra=''):
    global bad,n
    n+=1; bad+=(ok is not True); print('OK  ' if ok is True else 'FAIL',name,extra,flush=True)
def le(name,x,y): line(x<=y,name,'slack %.3e'%float(y-x))
def lt(name,x,y): line(x<y,name,'slack %.3e'%float(y-x))
P0,P1=T.PI; Q0,Q1=P0**2,P1**2; R0,R1=P0**4,P1**4           # bounds of pi, pi^2, pi^4
A,B=F('.04'),F('.01'); OM=F(1,10)                          # 0<=a<=A, 0<=b<=B, b=om^2

# ---- K: Kroeger constant
z=F('2.40483')**2/4; s=F(0); t=F(1)
for k in range(11): s+=t; t*=-z/(k+1)**2                   # last term added is k=10, positive: s>=J0(2.40483)
line(z<4,'K1 terms of the J0 series decrease from k=1 on')
lt('K2 J0(2.40483)<0, so j01<2.40483',s,F(0))
k0=F('1.1853'); lt('K3 1.1853(2 j01+pi)<3 pi',k0*(2*F('2.40483')+P1),3*P0)
# ---- C: compact region
le('C1 be>=.092',F('.092'),(k0-1)/2)
le('C2 be<=2.7',1/(2*k0-2),F('2.7'))
dm=4*(2*k0-2); lt('C3 al>4 gives d>1',F(1),dm)
le('C4 sqrt(17/16)<=1.0308',F(17,16),F('1.0308')**2); le('C5 1/(2 sqrt(17/16))<=.4851',F(1),4*F(17,16)*F('.4851')**2)
lt('C6 al>4 is settled',F('.4851')/dm,k0-1+(k0-F('1.0308'))*dm)

# ---- I: exact averages. E = average over xi in (-1,1); Ey = average over Y in (-1/2,1/2), through Y=x/2
q,m,d=T.q,T.tmul,T.diff
E=lambda f,k=0: q(F(1,2))*T.integral(f,k,-1,1)
def eq(name,x,y): line((x-y).zero(),name)
f=T.SX[1]; C=T.SX[2]; df,dC=d(f),d(C); O=q(0)
for name,x,y in [
 ('I1 E[xi f]=4/pi^2',E(f,1),q(4,-2)),('I2 E[f^2]=1/2',E(m(f,f)),q(F(1,2))),('I3 E[xi f^2]=0',E(m(f,f),1),O),
 ('I4 E[C]=0',E(C),O),('I5 E[xi C]=0',E(C,1),O),('I6 E[C^2]=1/2',E(m(C,C)),q(F(1,2))),('I7 E[xi C^2]=0',E(m(C,C),1),O),
 ('I8 E[f C]=0',E(m(f,C)),O),('I9 E[xi f C]=-20/(9 pi^2)',E(m(f,C),1),q(F(-20,9),-2)),
 ('I10 E[f1^2]=pi^2/8',E(m(df,df)),q(F(1,8),2)),('I11 E[xi f1^2]=0',E(m(df,df),1),O),
 ('I12 E[C1^2]=pi^2/2',E(m(dC,dC)),q(F(1,2),2)),('I13 E[xi C1^2]=0',E(m(dC,dC),1),O),
 ('I14 E[f1 C1]=0',E(m(df,dC)),O),('I15 E[xi f1 C1]=-8/9',E(m(df,dC),1),q(F(-8,9))),
 ('I16 E[C1 f]=-4/3',E(m(dC,f)),q(F(-4,3))),('I17 E[f1 f]=0',E(m(df,f)),O),
 ('I18 E[f1]=1',E(df),q(1)),('I19 E[xi f1]=0',E(df,1),O),
 ('I20 Ey[S]=0',E(f),O),('I21 Ey[Y S1]=0',E(df,1),O),('I22 Ey[S1]=2',q(2)*E(df),q(2)),
 ('I23 Ey[S1^2]=pi^2/2',q(4)*E(m(df,df)),q(F(1,2),2)),('I24 Ey[Y S1^2]=0',q(2)*E(m(df,df),1),O),
 ('I25 Ey[S S1]=0',q(2)*E(m(f,df)),O),('I26 Ey[Y S S1]=1/4',E(m(f,df),1),q(F(1,4))),
 ('I27 Ey[Y^2 S1^2]=pi^2/24-1/4',E(m(df,df),2),q(F(1,24),2)-q(F(1,4)))]: eq(name,x,y)
def pm(p,r):                                               # polynomials {(i,j): c} in xi^i om^j
    o={}
    for (i,j),c in p.items():
        for (k,l),e in r.items(): o[i+k,j+l]=o.get((i+k,j+l),0)+c*e
    return o
def av(p):
    o={}
    for (i,j),c in p.items():
        if i%2==0: o[j]=o.get(j,0)+F(c)/(i+1)
    return {j:c for j,c in o.items() if c}
h={(0,0):1,(1,1):1}; g={(0,0):1,(1,1):6}; hm={(0,0):1,(1,1):-1}; x2={(2,0):1}; g2=pm(g,g)
line(av(pm(h,g2))=={0:1,2:16},'I28 E[h g^2]=1+16b'); line(av(pm(hm,g2))=={0:1,2:8},'I29 E[g^2(1-om xi)]=1+8b')
line(av(pm(x2,pm(hm,g2)))=={0:F(1,3),2:F(24,5)},'I30 E[xi^2 g^2(1-om xi)]=1/3+24b/5')
line(av(pm(x2,pm(x2,g2)))=={0:F(1,5),2:F(36,7)},'I31 E[xi^4 g^2]=1/5+36b/7')

# ---- S: constants
le('S1 .27018<=8/(3 pi^2)',F('.27018')*3*Q1,F(8)); le('S2 2(8/(3 pi^2))^2<=.1461',2*F(64,9)/R0,F('.1461'))
le('S3 8/pi^4<=.082128',8/R0,F('.082128')); Y2=F(1,24)-1/(4*Q1)
le('S4 Y-constant/(2(1-b))<=.0083',Y2/(2*(1-B)),F('.0083')); le('S5 2 Y-constant<=.0327',2*Y2,F('.0327'))
le('S6 q<=1+8.4094b',8+F(1,3)+F(24,5)*B+B*(F(1,5)+F(36,7)*B)/(1-OM),F('8.4094'))
c=F('3.0751'); le('S7 c<=3.0751',30/Q0+F('.0327')*(1+F('8.4094')*B),c); e16=16*B/R0; le('S8 16b/pi^4<=.0016427',e16,F('.0016427'))
cb=F(1,2)-F('.0016427')
# at l0=1-.8a+2.4b
l0m,l0M=1-F('.8')*A,1+F('2.4')*B; line(l0m==F('.968') and l0M==F('1.024'),'S9 .968<=l0<=1.024')
t0,t1=F('.2441'),F('.2686'); le('S10 th>=.2441',t0,1/(4*l0M)); le('S11 th<=.2686',(1+A)/(4*l0m),t1)
q0m,q0M=3-F('1.1')*A,3+(F('4.8')+t1)*B
le('S12 .7333<=2.2/3',F('.7333'),F('2.2')/3); le('S13 (9.6+2th)/3<=3.3792',(F('9.6')+2*t1)/3,F('3.3792'))
u=F('1.1')*A/3; le('S14 La upper, a-part',F('2.2')/3+(3-2*u)/(1-u)**2*(F('1.1')/3)**2*A,F('.7499'))
le('S15 La upper, b-part',F('3.2749')+3*((F('4.8')+t1)/3)**2*B,(F('9.6')+2*t0)/3)
w=F('.8')*A; le('S16 sig upper, a-part',F('2.6')+2*w+(1+A)*(3-2*w)/(1-w)**2*F('.64')*A,F('2.7477'))
le('S17 sig upper, b-part',F('4.6191')+(1+A)*3*F('5.76')*B,F('4.8'))
L0,L1,s0,s1=F('.966'),F('1.03'),F('.9536'),F('1.11')
le('S18 La>=.966',L0,9/q0M**2); le('S19 La<=1.03',9/q0m**2,L1); le('S20 sig>=.9536',s0,1/l0M**2); le('S21 sig<=1.11',(1+A)/l0m**2,s1)
ph=F('.3426'); le('S22 Phi>=.3426',ph,cb*L0-s1/8)
le('S23 1/(1-b)<=1+1.0102b',1/(1-B),F('1.0102')); k2=F('1.0102')+F('3.3792')
le('S24 gain denominator, a-part',F('1.74'),4*F('.7333')*l0m**2-1); le('S25 gain denominator, b-part',4*k2*l0M**2+F('.1328')*(1+A),F('18.56'))
G=2*F('.27018')**2*16; le('S26 gain>=2.3359a(...)',F('2.3359'),G); mix=G*F('18.56')/2
lt('S27 0<20La-8sig',F(0),20*L0-8*s1); zM=20*L1-8*s0
le('S28 last term<=.1246b',2*zM**2/(81*R0*ph),F('.1246'))
lt('S29 (I) at l0: coefficient of a',F(0),F('2.3359')-mix*B+F('.7333')-F('2.7477'))
lt('S30 (I) at l0: coefficient of b',F(0),F('4.6191')-F('3.3792')-mix*A-F('.1246'))
le('S31 phi term of (II)<=.2559a',F('.082128')/(l0m**2*ph),F('.2559'))
lt('S32 (II) at l0: coefficient of a',F(0),F('.7333')-F('.2559'))
lt('S33 (II) at l0: coefficient of b',F(0),16-F('3.3792')-16*F('3.3792')*B-F('8.4094')-c*s1)

# ---- M: monotonicity in l
le("M1 q0'>=1.989 for l>=1/2",F('1.989'),2-(1+A)*B); h2=F(1,2)
qh=1+A/2+1+(1+A)*B/2; le('M2 q0(1/2)<=2.0252',qh,F('2.0252'))
J=cb*F(1,4)*9/qh**2-(1+A)/8; le('M3 l^2 Phi>=.1433 at l=1/2',F('.1433'),J)
dx=18*F(1,16)*(1+A/2+(1+A)*B); le("M4 x'<=1.16 for l>=1/2",dx,F('1.16'))
r2=F('.082128')*A*F('.58')/F('.1433')**2; le('M5 rate of the phi term<=.094',r2,F('.094'))
le('M6 rate of the sig term<=.0641/l^3',2*c*B*(1+A),F('.0641'))
le('M7 (l/q0)>=.2468 at l=1/2',F('.2468'),h2/qh)
lt('M8 (II) decreases on [1/2,l0]',F('.0641')+F('.094')*l0M**3,18*F('1.989')*F('.2468')**3)
le("M9 x'>=17.4/q0^3 for l>=l0",F('17.4'),18*l0m)
lt('M10 E0 lower bound increases',1+A,36*F('1.989')*(l0m/q0M)**3)
le('M11 E0>=.0625-.025a, a-part',(F('.7499')/4-F('.1625')),F('.025')); le('M12 E0, b-part',F('.3')+F('.3')*A,F('3.2749')/4)
em=F('.0625')-F('.025')*A; line(em==F('.0615'),'M13 E0>=.0615')
le('M14 gain loses at rate<=13.92/q0^3',F('.1461')*A*9/em**2,F('13.92'))
le("M15 last term: F'<=.0041",2*B/(81*R0)*400/cb,F('.0041'))
lt('M16 (I) l^2 increases for l>=l0',F('13.92'),F('17.4')*(1-F('.0041')))
print('ALL %d STEPS OK'%n if bad==0 else '%d OF %d STEPS FAILED'%(bad,n)); sys.exit(0 if bad==0 else 1)
