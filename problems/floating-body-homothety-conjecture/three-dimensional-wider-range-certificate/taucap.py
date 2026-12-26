"""Upper bound: every K in inertia position (min h=1 at u0, max h=D at u1) has V(u1,l*D)/|K| < T.   (note, section 5)
usage: taucap.py l_num l_den T_num T_den part parts     Integers scale 2^20, outward; LP only proposes Q."""
import sys, time, numpy as np, numba as nb
from fractions import Fraction as Fr
from twocap import CP, CA, NA, QE_lo, QE_hi, ZE, NZ, NP, S, imul, fl, ce
from scipy.optimize import linprog
import scipy.sparse as sp
def up(a): return -((-a)>>20)
upj=nb.njit(up)
@nb.njit(cache=True)
def root_up(v):                    # integer r with r*r>=v
    r=int(np.sqrt(v))+2
    while r*r<v: r+=1
    return r
@nb.njit(cache=True)
def total(ZE,Ql,Qh,Cl,Ch,ca,sa,extra,A,B,C,K,lD,D1,To,Aup):
    """sum over cells of an upper bound of sup_{1<=p<=hi} [ (p^3-(lD/s1)^3)_+/6 - T p^3/3 + Q p^5/5 ].
    lD<=S*l*D0; To<=S*T/3; Aup>=S*(1/6-T/3)>0"""
    tot=0
    for i in range(len(ZE)-1):
        z0,z1=ZE[i],ZE[i+1]; q0,q1=Ql[i+1],Qh[i]; zz0,zz1=(z0*z0)>>20,upj(z1*z1)
        hi=D1
        if z0>0: hi=min(hi,(S*S)//z0+1)
        for j in range(len(Cl)-1):
            x0,x1=imul(q0,q1,Cl[j+1],Ch[j])
            if x0>=0: xx0,xx1=(x0*x0)>>20,upj(x1*x1)
            elif x1<=0: xx0,xx1=(x1*x1)>>20,upj(x0*x0)
            else: xx0,xx1=0,upj(max(x0*x0,x1*x1))
            xz=imul(x0,x1,z0,z1)
            Q=K+imul(A,A,xx0,xx1)[1]+imul(B,B,zz0,zz1)[1]+imul(C,C,xz[0],xz[1])[1]
            s=0
            for e in range(2):
                u=imul(ca[e,0],ca[e,1],z0,z1); v=imul(sa[e,0],sa[e,1],x0,x1); s=max(s,u[1]+v[1],-(u[0]+v[0]))
            s+=extra
            # value off(p)= -T p^3/3 + Q p^5/5 : maximum at an end of [1,hi]
            h3lo=(((hi*hi)>>20)*hi)>>20; h2up=upj(hi*hi); h3up=upj(h2up*hi); h5up=upj(h3up*h2up)
            best=-To-((-Q)//5)
            if Q>0: best=max(best,-((To*h3lo)>>20)-((-upj(Q*h5up))//5))
            c=(lD*S)//s if s>0 else 4*S          # lower bound of the threshold lD/s1
            if c<hi:
                c3=(((c*c)>>20)*c)>>20; sub=c3//6
                lo=max(c,S)
                if Q>=0: v=upj(Aup*h3up)-((-upj(Q*h5up))//5)
                else:
                    ps=root_up(((3*Aup*S)//(-Q)+1)*S)      # >= S*sqrt(3A/|Q|)
                    if ps<=lo:                              # decreasing beyond lo
                        l3u=upj(upj(lo*lo)*lo); l5d=((((((lo*lo)>>20)*lo)>>20)*((lo*lo)>>20))>>20)
                        v=upj(Aup*l3u)-((-Q)*l5d>>20)//5
                    else:
                        ph=min(ps,hi)                       # value at min(p*,hi)
                        if ph==hi:
                            h5d=(h3lo*((hi*hi)>>20))>>20; v=upj(Aup*h3up)-((-Q)*h5d>>20)//5
                            v=max(v,-((-2*upj(Aup*h3up))//5))      # covers a stationary point just below hi
                        else: v=-((-2*upj(Aup*upj(upj(ps*ps)*ps)))//5)
                best=max(best,v-sub)
            tot+=best
    return tot
def verify(l,T,D0,D1,i0,i1,q):
    A,B,C,K=q; assert 3*K+A+B==0 and max(map(abs,(A,B,C)))<=4*S+3 and abs(K)<=3*S and 0<T<Fr(1,2) and 1<=D0<=D1<2
    ca=np.array([[CA[0][i],CA[1][i]] for i in (i0,i1)],np.int64); sa=np.array([[CA[0][NA-i],CA[1][NA-i]] for i in (i0,i1)],np.int64)
    da=Fr(i1-i0,NA)*Fr(1571,1000)
    return -int(total(ZE,QE_lo,QE_hi,CP[0],CP[1],ca,sa,ce(S*da*da/8)+2,A,B,C,K,fl(S*l*D0),ce(S*D1),fl(S*T/3),ce(S*(Fr(1,6)-T/3))))/(NZ*NP*S*float(T)/3)
g=14; _z=(np.arange(g)+.5)/g; _f=(np.arange(2*g)+.5)*np.pi/(2*g); Z,P=[a.ravel() for a in np.meshgrid(_z,_f,indexing="ij")]; X=np.sqrt(1-Z*Z)*np.cos(P)
def propose(l,D,al,R=12):
    n=len(Z); s1=np.maximum(abs(np.cos(al)*Z+np.sin(al)*X),1e-9); hi=np.minimum(D,1/Z); F=np.c_[X*X-1/3,Z*Z-1/3,X*Z]; A=[];b=[]
    for k in range(R):
        p=1+(hi-1)*k/(R-1); A.append(sp.hstack([sp.csr_matrix(np.c_[-p**3/3,F*(p**5/5)[:,None]]),-sp.eye(n)])); b.append(-np.maximum(p**3-(l*D/s1)**3,0)/6)
    r=linprog(np.r_[1,0,0,0,np.zeros(n)],A_ub=sp.vstack(A).tocsr(),b_ub=np.concatenate(b),A_eq=sp.csr_matrix(np.r_[np.zeros(4),np.ones(n)]),b_eq=[0],bounds=[(0,None)]+[(-4,4)]*3+[(None,None)]*n,method="highs")
    a,b_,c=r.x[1:4]; A_=3*round(a*S/3);B_=3*round(b_*S/3); return r.x[0],(A_,B_,int(round(c*S)),-(A_+B_)//3)
if __name__=="__main__":
    a=list(map(int,sys.argv[1:])); l=Fr(a[0],a[1]); T=Fr(a[2],a[3]); t0=time.time(); st=[0,9.,0.]; bad=[]
    memo={}
    def cover(D0,D1,i0,i1,dep=0):
        if Fr(int(CA[0][i1]),S)*D0>1: return
        key=(min(1.8,1.02+.04*round((float(D0+D1)/2-1.02)/.04)),max(1.5,3*round((i0+i1)/32/3)))   # shared node
        if key not in memo: memo[key]=propose(float(l),key[0],key[1]*np.pi/180)
        tl,q=memo[key]; v=verify(l,T,D0,D1,i0,i1,q); st[2]=max(st[2],tl)
        if v>0: st[0]+=1; st[1]=min(st[1],v); return
        if dep>=9 or time.time()-t0>110: bad.append((float(D0),float(D1),i0/16,i1/16,round(v,3),round(tl,4))); return
        if float(D1-D0)>=(i1-i0)/NA*1.57 or i1-i0<2: h=(D0+D1)/2; cover(D0,h,i0,i1,dep+1); cover(h,D1,i0,i1,dep+1)
        else: h=(i0+i1)//2; cover(D0,D1,i0,h,dep+1); cover(D0,D1,h,i1,dep+1)
    G=[Fr(x,100) for x in range(100,184,3)]; G[-1]=max(G[-1],Fr(183,100))
    if G[-1]<Fr(183,100): G.append(Fr(183,100))
    c=[(x,y) for x,y in zip(G,G[1:])][a[4]::a[5]]
    for x,y in c:
        for i in range(0,NA,48): cover(x,y,i,i+48)
    print(f"l {l} T {T} part {a[4]}/{a[5]} D cells",[(float(x),float(y)) for x,y in c][0],"..",float(c[-1][1]),"COVERED" if not bad else f"NOT COVERED {len(bad)}","accepted",st[0],"least rel. margin %.5f"%st[1],"largest LP T %.4f"%st[2],"time %.0f"%(time.time()-t0),bad[:3])
