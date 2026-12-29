"""Job M: chart C, the corner xi<=x0, y=K(1-cos t)<=2, for G2.  Two parts:
 k    : if y>=Km xi^3 then X<0 or g<0 (same test as Job D's outer check 'k'), so the state is excluded;
 inner: y=xi^3 k, 0<=k<=Km: Gam/xi>0 by plain intervals (sigma/xi = xi^2 k (2-x), so nothing is singular).
usage: m-chartC.py nlo nhi x0"""
import sys,importlib; sys.dont_write_bytecode=True
import numpy as np
b2=importlib.import_module('m-box'); bx=b2.bx; I=bx.I; D=b2.D; np.seterr(all='ignore')
def cut(B,W):
    w=(B[:,:,1]-B[:,:,0])/W; j=w.argmax(1); i=np.arange(len(B)); md=B[i,j].mean(1); L=B.copy(); L[i,j,1]=md; R=B.copy(); R[i,j,0]=md; return np.concatenate([L,R])
def main(nlo,nhi,x0,cap=1500000):
    n=I(nlo,nhi); m=n+2; Km=6*(nhi+2)**2/nlo; U1=1/np.sqrt(2*nlo*(nlo+1))*(1+1e-15)
    b0=np.array(b2.box0(nlo,nhi,'A',0,U1,0,2.),float); b0[2]=(0,x0); W=b0[:,1]-b0[:,0]; W[2]*=3; B=b0[None]; ev=0
    while len(B) and ev<cap:
        F=b2.forms([D(I(B[:,i,0],B[:,i,1])) for i in range(5)],n,'A'); N0=-F['nN'].v; wo=F['wo'].v; x=I(B[:,0,0],B[:,0,1])*I(B[:,1,0],B[:,1,1]); H=N0*wo-I(B[:,2,0],B[:,2,1]).sq(); dom=F['dom'].v.a>0
        ok=dom&(H.a>0)&(wo.a>0)&(((2-x)*wo*H*Km-(1-x)).a>0); ok|=dom&(F['nX'].v.a>0); ev+=len(B); B=B[~ok]
        if len(B): B=cut(B,W)
    print('chart C part k n',nlo,nhi,'xi0',x0,'evaluated',ev,'open',len(B),'COMPLETE' if not len(B) else B[0].tolist())
    b0[1]=(0,Km); W=b0[:,1]-b0[:,0]; B=b0[None]; ev=0
    while len(B) and ev<cap:
        U,k,xi,p1,p2=[I(B[:,i,0],B[:,i,1]) for i in range(5)]; q=xi.sq(); y=q*xi*k; x=y*U; C=1-x; tx=2-x; sg=y*tx; se=q*k*tx; r0=(1-n*U)/m; q0=(1+n*U)/m; d1,d2=1-p1*y,1-p2*y
        good=(d1.a>0)&(d2.a>0)&(C.a>=0); r1,r2=r0/d1,q0/d2; wo=(r1*(1+xi)+r2*(1-xi))*.5; Xh=(r1*(1+xi)-r2*(1-xi))*.5; N0=n*C-sg*Xh
        k1=1+xi*U-2*C*wo; Ee=(1-q)*(r1+r2)*.5; H=C*Xh-U*(n+1); T0=C*(n-q)-sg*xi*Ee; Y1=wo*(N0-q*C); Z1=wo*N0*(1-q)-q*wo*C+q*xi*H; l1=sg*wo*xi+N0+q*C
        G=k1*l1*T0+se*(n*(2*Y1*(xi*H-wo*N0)+k1*(2*Y1-Z1))-q*k1*(Z1+2*q*k1-2*Y1)-n*U*xi*l1*Ee)       # = Gam/xi
        ok=good&(G.a>0); ev+=len(B); B=B[~ok]
        if len(B): B=cut(B,W)
    print('chart C part inner n',nlo,nhi,'xi0',x0,'Km',Km,'evaluated',ev,'open',len(B),'COMPLETE' if not len(B) else B[0].tolist())
if __name__=='__main__': main(*map(float,sys.argv[1:4]))
