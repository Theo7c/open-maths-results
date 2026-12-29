"""Job D: chart C, the corner xi<=xi0, y=K(1-cos t)<=2.  U=xi*v, y=xi^3*k.  Interval proof that Mf/xi^2>0 there (roundD-notes.md).
lw is replaced by its value at the UPPER ends of gamma1,gamma2 (it decreases in both: checked below).  usage: d-chartC.py nlo nhi xi0"""
import sys,importlib; sys.dont_write_bytecode=True
import numpy as np
bx=importlib.import_module('d-boxes'); I,J=bx.I,bx.J; np.seterr(all='ignore')
def hull(a,b): return I(np.minimum(a.a,b.a),np.maximum(a.b,b.b))
def cap(v,b): return I(np.minimum(v.a,b),np.minimum(v.b,b))
def test(B,n):
    xi,v,k=[I(B[:,i,0],B[:,i,1]) for i in range(3)]; m=n+2; U=xi*v; out=xi.a*xi.a*xi.a*k.a>2.001
    y=cap(xi.sq()*xi*k,2.0); et=cap(xi.sq()*k,np.inf); x=y*U; C=1-x; tx=2-x; sg=y*tx; nU=n*U; r0=(1-nU)/m; q0=(1+nU)/m
    mag=lambda z:np.maximum(abs(z.a),abs(z.b)); z0=0*xi.a
    def gup(r):                                                       # upper end of gamma/K = g0+y*e, 0<=e<=E
        g0=(m*U+2*r)/(n+4); G=I(-1.5*mag(g0)-.02,1.5*mag(g0)+.02); E=((m*G.sq()+U*(m-1)*I(z0,mag(G))+U*I(z0,mag(r)))/(m+2)).b
        e=I(z0,E); g=g0+y*e; return g0,e,g,(g.a>=G.a)&(g.b<=G.b)
    g1,e1,G1,o1=gup(r0); g2,e2,G2,o2=gup(-q0); good=o1&o2
    P1=I(z0,G1.b); P2=I((-2*(1+nU)/(m*(m+1))).a,G2.b)               # full gamma ranges
    d1,d2=1-P1*y,1-P2*y; D1,D2=1-G1*y,1-G2*y; good&=(d1.a>0)&(d2.a>0)
    a_,b_=1+xi,1-xi
    dl1=2*y*r0.sq()/d1.sq()/d1+r0*m/tx*(-1/d1+(U-P1)*y/d1.sq())-b_*y*r0.sq()/d1.sq()/d1        # d/dgamma1 of A1-(1-xi)r1^2/2
    dl2=-(2-a_)*y*q0.sq()/d2.sq()/d2+q0*m/tx*(-1/d2+(U-P2)*y/d2.sq())                           # d/dgamma2 of A2+(1+xi)r2^2/2
    good&=(dl1.b<0)&(dl2.b<0)
    def dr(p1,p2,f1,f2): return (-2*n*v/m-r0*p2*et+q0*p1*et)/(f1*f2)  # (r1-r2)/xi
    r1,r2=r0/d1,q0/d2; X1=(dr(P1,P2,d1,d2)+r1+r2)*.5                  # Xh/xi
    wo=(r1*a_+r2*b_)*.5; good&=wo.a>0
    R1,R2=r0/D1,q0/D2; f=2/(n+4)
    t1=et*(-U*r0-m*e1-m*(U-G1)*G1); t2=et*(U*q0-m*e2-m*(U-G2)*G2)     # O(y) rests /xi
    lead=f*((-8*n*v/m.sq()+2*v)/D1.sq()+q0*(m*U-2*q0)*et*(G2-G1)*(D1+D2)/(D1.sq()*D2.sq()))
    A=(lead+r0*t1/D1.sq()+q0*t2/D2.sq())/tx
    al1=r0*(f*(2*r0+m*U)+xi*t1)/D1.sq()/tx; al2=q0*(f*(m*U-2*q0)+xi*t2)/D2.sq()/tx
    l1=(A+al1-al2-(1-xi.sq())*(R1+R2)*dr(G1,G2,D1,D2)*.5)*.5          # lower value of lw/xi
    lh=I(np.maximum((l1/wo).a,0),np.full_like(z0,np.inf))
    N0=n*C-sg*xi*X1; good&=N0.a>0
    bad=(X1.b<0)|((N0*(v+k*tx*wo.sq())-(et*xi*0+xi.sq()*k*tx*wo+C)).a>0)                          # X<0 or g<0 (g divided by xi^3)
    Xp=I(np.maximum(X1.a,0),X1.b); S=C*(Xp+I(lh.a))-v                                             # S/xi, lower end used
    F=N0*S+xi*C*(-C*xi*Xp-U)-sg*U*wo                                  # <= Mf/xi^2 (terms with lh,lw>=0 dropped)
    return out|(good&(bad|(F.a>0)))
def run(nlo,nhi,x0,cap_=3000000):
    n=I(nlo,nhi); m=nlo+2; Km=6*(nhi+2)**2/nlo; B=np.array([[[0,x0],[0,1.2/nlo],[0,Km]]],float); W=B[0,:,1]-B[0,:,0]; ev=lv=0
    while len(B) and ev<cap_:
        ok=test(B,n); ev+=len(B); lv+=ok.sum(); B=B[~ok]
        if len(B): w=(B[:,:,1]-B[:,:,0])/W; j=w.argmax(1); i=np.arange(len(B)); md=B[i,j].mean(1); L=B.copy(); L[i,j,1]=md; R=B.copy(); R[i,j,0]=md; B=np.concatenate([L,R])
    print('chart C n',nlo,nhi,'xi0',x0,'leaves',lv,'evaluated',ev,'open',len(B),'COMPLETE' if not len(B) else B[0].tolist())
def outer(nlo,nhi,x0):
    '''xi<=x0,y<=2: g fails if k>=Km; and if k<=Km (so y<=Km*x0^3) g fails for v>=1.2/nlo.  Boxes in (U,y,xi,p1,p2).'''
    b2=importlib.import_module('d-box2'); D=b2.D; n=I(nlo,nhi); Km=6*(nhi+2)**2/nlo; U1=1/np.sqrt(2*nlo*(nlo+1))*(1+1e-15)
    for part,y1 in (('k',2.0),('v',min(2.0,Km*(x0*x0*x0)*1.001))):
        b0=np.array(b2.box0(nlo,nhi,'A',0,U1,0,y1),float); b0[2]=(0,x0); B=b0[None]; W=b0[:,1]-b0[:,0]; ev=0
        while len(B) and ev<1500000:
            P=[D(I(B[:,i,0],B[:,i,1])) for i in range(5)]; F=b2.forms(P,n,'A'); N0=-F['nN'].v; wo=F['wo'].v; x=P[0].v*P[1].v; C=1-x; H=N0*wo-P[2].v.sq(); sm=(F['dom'].v.a>0)&(H.a>0)
            ok=sm&((((2-x)*wo*H*Km-C).a>0) if part=='k' else ((N0*(1.2/nlo)-C).a>0)); ok|=(F['nX'].v.a>0)&(F['dom'].v.a>0); ev+=len(B); B=B[~ok]
            if len(B): w=(B[:,:,1]-B[:,:,0])/W; w[:,2]*=.3; j=w.argmax(1); i=np.arange(len(B)); md=B[i,j].mean(1); L=B.copy(); L[i,j,1]=md; R=B.copy(); R[i,j,0]=md; B=np.concatenate([L,R])
        print('  outer check',part,'evaluated',ev,'open',len(B),'COMPLETE' if not len(B) else B[0].tolist())
if __name__=='__main__': run(*map(float,sys.argv[1:4]),400000); outer(*map(float,sys.argv[1:4]))
