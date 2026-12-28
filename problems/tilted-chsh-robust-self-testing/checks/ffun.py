"""F = det(T)/s^3 (bounded form) in compact charts. See PROOF.md. Works on jets J."""
from ivjet import *
def core(ca,sa,s2a,c2a,cb,sb,ga,gb,cg,sg,first,left):
    """first = m(v/v*-1)^2+1-m ; left = (b<=b*)"""
    al=cg*2.; w=(cg.sq()+1.).sqrt(); q=w*(R2*2.); iw=w.inv(); c=cg*iw*R2; S=sg*iw
    br=q*3.-sg*2.-cg*(R2*2.); qp=q+al+2.
    S0=qp*br*((cg+1.)*.5).sq()/(q*16.)
    sig=q*16.*(1.-cg).sq()/(qp*br)      # 1/s ; 64 sin^4(g/2)=16(1-cos g)^2
    i4r=iv(.25)/R2; q4=iv(.25)
    # K coefficients (a<=pi/4: ax=1, ay=az=ga)
    kXI=c*i4r; kZI=kXI*ga; one=None
    if left: # bx=1, by=bz=gb
        kIX=c*q4; kXX=None; kZX=ga*i4r; kXZ=S*gb*i4r
    else:    # bx=by=gb, bz=1
        kIX=c*gb*q4; kXX=gb*i4r; kZX=ga*gb*i4r; kXZ=S*i4r
    kZZ=-(kXZ*ga); kYY=S*ga*gb*q4
    if left: kXX=ga*0.+i4r
    wXI=al*ca; wZI=al*sa; wXX=ca*cb*2.; wXZ=ca*sb*2.; wZX=sa*cb*2.; wZZ=-(sa*sb*2.)
    # W^2 = c0 + c1 IX + c2 IZ + c3 YY
    c0=al.sq()+4.; c1=al*cb*4.; c2=al*c2a*sb*4.; c3=s2a*sb*cb*8.
    trW2G=c0*.75-c1*kIX-c3*kYY
    trW3G=-(kXI*(c0*wXI+c1*wXX+c2*wXZ)+kZI*(c0*wZI+c1*wZX+c2*wZZ)+kXX*(c0*wXX+c1*wXI-c3*wZZ)
        +kZX*(c0*wZX+c1*wZI+c3*wXZ)+kXZ*(c0*wXZ+c2*wXI+c3*wZX)+kZZ*(c0*wZZ+c2*wZI-c3*wXX))
    lin=(q*trW2G+trW3G)*4.
    # matrices M=q-W, G=1-K, basis 00,01,10,11
    def mat(d,xi,zi,ix,xx,zx,xz,zz,yy):
        A={}
        z0=0. if ix is None else ix
        A[0,0]=d+zi+zz; A[1,1]=d+zi-zz; A[2,2]=d-zi-zz; A[3,3]=d-zi+zz
        A[0,1]=zx if ix is None else ix+zx; A[2,3]=-zx if ix is None else ix-zx
        A[0,2]=xi+xz; A[1,3]=xi-xz
        A[0,3]=xx if yy is None else xx-yy; A[1,2]=xx if yy is None else xx+yy
        for (i,j) in list(A): A[j,i]=A[i,j]
        return A
    M=mat(q,-wXI,-wZI,None,-wXX,-wZX,-wXZ,-wZZ,None)
    G=mat(ga*0.+.75,-kXI,-kZI,-kIX,-kXX,-kZX,-kXZ,-kZZ,-kYY)
    def minor(r,c):
        (i,j),(k,l)=r,c
        a2=M[i,k]*M[j,l]-M[i,l]*M[j,k]; a0=G[i,k]*G[j,l]-G[i,l]*G[j,k]
        a1=M[i,l]*G[j,k]+G[i,l]*M[j,k]-M[i,k]*G[j,l]-G[i,k]*M[j,l]
        return a2,a1,a0
    C2=C1=C0=0.
    for (cc,co,sgn) in (((0,1),(2,3),1),((0,2),(1,3),-1),((0,3),(1,2),1),((1,2),(0,3),1),((1,3),(0,2),-1),((2,3),(0,1),1)):
        A,B=minor((0,1),cc),minor((2,3),co)
        t2=A[0]*B[2]+A[1]*B[1]+A[2]*B[0]; t1=A[1]*B[2]+A[2]*B[1]; t0=A[2]*B[2]
        C2=t2*float(sgn)+C2; C1=t1*float(sgn)+C1; C0=t0*float(sgn)+C0
    return S0*first*64.-lin+sig*(C2+sig*(C1+sig*C0))
K2=R2+1.
def gofh4(x): return (x.sin()*R2-1.)*K2            # x=h+pi/4
def alice_a(a):
    ca,sa=a.cos(),a.sin(); s2=ca*sa*2.; return ca,sa,s2,(ca-sa)*(ca+sa)
def chart_I(a,y,g):      # b=y*beta, y in[0,1], g=gamma in[0,pi/2], alpha=2cos g
    ca,sa,s2,c2=alice_a(a); cg,sg=g.cos(),g.sin(); be=(sg/R2).asin(); b=y*be
    r=(y*b.sinc()/be.sinc()).sq(); m=s2.sq()
    return core(ca,sa,s2,c2,b.cos(),b.sin(),(ca+sa-1.)*K2,gofh4((y+1.)*(PI*.25)),cg,sg,m*(r-1.).sq()+c2.sq(),True)
def _II(ca,sa,s2,c2,b_c,b_s,yp,cg,sg,first): # yp=(pi/2-b)/(pi/2-beta)
    return core(ca,sa,s2,c2,b_c,b_s,(ca+sa-1.)*K2,gofh4((3.-yp)*(PI*.25)),cg,sg,first,False)
def chart_IIA(a,y,g):    # pi/2-b = y*(pi/2-beta); y=1 at b*, y=0 at pi/2; for gamma>=0.5
    ca,sa,s2,c2=alice_a(a); cg,sg=g.cos(),g.sin(); sbe=sg/R2; be=sbe.asin(); e=y*(PI*.5-be)
    sb,cb=e.cos(),e.sin(); r=(sb/sbe).sq(); return _II(ca,sa,s2,c2,cb,sb,y,cg,sg,s2.sq()*(r-1.).sq()+c2.sq())
def _alice_n(s2):
    c2=(1.-s2.sq()).sqrt(); ca=((c2+1.)*.5).sqrt(); return ca,s2/(ca*2.),s2,c2
def chart_IIB(n,e,g):    # e=pi/2-b, sin2a=n*rho, rho=v*/v
    cg,sg=g.cos(),g.sin(); sbe=sg/R2; be=sbe.asin(); sb,cb=e.cos(),e.sin(); rho=(sbe/sb).sq()
    A=_alice_n(n*rho); return _II(*A,cb,sb,e/(PI*.5-be),cg,sg,n.sq()*(1.-rho*2.)+1.)
def _C(z,b):             # sin beta = z sin b
    sb,cb=b.sin(),b.cos(); sbe=z*sb; be=sbe.asin(); sg=sbe*R2; cg=(1.-sg.sq()).sqrt(); return sb,cb,sg,cg,(PI*.5-b)/(PI*.5-be)
def chart_IICa(a,z,b):
    sb,cb,sg,cg,yp=_C(z,b); ca,sa,s2,c2=alice_a(a); r=z.sq().inv()
    return _II(ca,sa,s2,c2,cb,sb,yp,cg,sg,s2.sq()*(r-1.).sq()+c2.sq())
def chart_IICn(n,z,b):
    sb,cb,sg,cg,yp=_C(z,b); rho=z.sq(); return _II(*_alice_n(n*rho),cb,sb,yp,cg,sg,n.sq()*(1.-rho*2.)+1.)
