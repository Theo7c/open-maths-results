"""Corner patches at the double zeros (alpha=0). T restricted to (a,d)=(r cos p, r sin p), d=b (P3) or pi/2-b (P2).
Proves E=L-C H^-1 C^T >0 (H>0) after dividing L by r^2, C by r. Low diagonal constants at a=d=0 are >=0 (PROOF.md) and dropped."""
import sys; from ffun import *
def ent(which,r,p,g,r0):
    r,p,g=[J(Iv(x.lo[None],x.hi[None])) for x in (r,p,g)]
    cp,sp=p.cos(),p.sin(); a,d=r*cp,r*sp; cg,sg=g.cos(),g.sin(); al=cg*2.; w=(cg.sq()+1.).sqrt(); q=w*(R2*2.); c=cg/w*R2; S=sg/w
    s=(q+al+2.)*(q*3.-sg*2.-cg*(R2*2.))/(q*16.*(1.-cg).sq())*1.
    s=s*4./4. ; be=(sg/R2).asin(); i4r=iv(.25)/R2
    ca,sa,cd,sd=a.cos(),a.sin(),d.cos(),d.sin()
    v2=lambda u,x:u.sq()*(x*.5).sinc().sq()*.5            # (1-cos x)/r^2, x=r u
    qa,qd=v2(cp,a),v2(sp,d); saR=cp*a.sinc(); sdR=sp*d.sinc(); gaR=(saR-r*qa)*K2
    er=sp*(PI*.25)/(be if which=='P3' else PI*.5-be); e=r*er; gbR=(er*e.sinc()-r*v2(er,e))*K2; ga=gaR*r; gb=gbR*r
    mix=qa+qd-r.sq()*qa*qd                               # (1-ca cd)/r^2
    L11=s*(al*qa+mix*2.); L22=s*(mix*2.-al*qa); base=s*q-.75
    kXI=c*i4r
    cap=1./(iv(r0).sq())      # low diagonal constants D>=0 enter as D/r^2 >= D/r0^2
    if which=='P3':
        L11=L11+(c+(1.-S)/R2)*.25*cap; L22=L22+cg*(s*4.-w.inv()*(R2+2.)*.25)*cap
        kIX=c*.25; kXX=i4r; tXX=kXX-s*ca*cd*2.; tXI=kXI-s*al*ca
        Hmp=base-tXI+kIX-tXX; Hpm=base+tXI-kIX-tXX
        ZI=kXI*gaR-s*al*saR; ZX=gaR*i4r-s*saR*cd*2.; XZ=S*gbR*i4r-s*ca*sdR*2.
        ZZ=s*saR*sdR*2.-S*gaR*gbR*i4r; YY=S*gaR*gbR*.25
        # C[low,high]; low ++,--; high -+,+-
        C=[[ZI+ZX,XZ],[-XZ,ZI-ZX]]; L12=ZZ-YY; H12=(ZZ+YY)*r.sq()
    else:
        L22=L22+cg*(s*4.-w.inv()*.5)*cap
        tXI=kXI-s*al*ca; tXZ=S*i4r-s*ca*cd*2.
        Hmp=base-tXI-tXZ; Hpm=base+tXI-tXZ
        ZI=kXI*gaR-s*al*saR; ZZ=s*saR*cd*2.-S*gaR*i4r; IX=c*gbR*.25; XX=gbR*i4r-s*ca*sdR*2.
        ZX=r*0.+gaR*gbR*i4r-s*saR*sdR*2.; YY=S*gaR*gbR*.25
        C=[[ZI+ZZ,IX+XX],[IX-XX,ZI-ZZ]]; L12=ZX+YY; H12=(ZX-YY)*r.sq()
    dH=Hmp*Hpm-H12.sq()
    def quad(x,y): return (x[0]*y[0]*Hpm+x[1]*y[1]*Hmp-(x[0]*y[1]+x[1]*y[0])*H12)
    E11=L11*dH-quad(C[0],C[0]); E22=L22*dH-quad(C[1],C[1]); E12=L12*dH-quad(C[0],C[1])
    return Hmp,dH,E11,E22,E11*E22-E12.sq(),(L11,L22,L12,C,Hpm,H12,s)
def run(which,r0,g1,nr,np_,ng):
    grid=lambda lo,hi,n:np.linspace(lo,hi,n+1)
    R,P,G=grid(0,r0,nr),grid(0,1.5707963267948968,np_),grid(g1,1.5707963267948968,ng)
    i,j,k=[t.ravel() for t in np.meshgrid(range(nr),range(np_),range(ng),indexing='ij')]
    o=ent(which,Iv(R[i],R[i+1]),Iv(P[j],P[j+1]),Iv(G[k],G[k+1]),r0); m=[float(x.d.lo.min()) for x in o[:5]]
    bad=np.any([x.d.lo[0]<=0 for x in o[:5]],axis=0)
    print(which,'r0',r0,'gamma>=',g1,'boxes',len(i),'min lower bounds H11,detH,E11,E22,detE:',*['%.4g'%x for x in m],'FAILED boxes',bad.sum(),flush=True); return bad.sum()
if __name__=='__main__':
    for r0 in (.1,.2,.3,.4):
      for w in('P2','P3'):
        for g in (1.5707963267948966,1.5,1.4,1.2,.8,.5):   # point look
            r,p=[x.ravel() for x in np.meshgrid(np.linspace(0,r0,9),np.linspace(0,np.pi/2,40),indexing='ij')]
            o=ent(w,Iv(r),Iv(p),Iv(np.full(len(r),g)),r0); print(r0,w,g,'min H11,dH,E11,E22,detE',*['%.3g'%x.d.lo.min() for x in o[:5]])
