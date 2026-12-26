import os
for name in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMBA_NUM_THREADS'):
    os.environ[name]='1'
import itertools,sys,time,math
import numpy as np
from fractions import Fraction as F
from math import isqrt,ceil
from numba import njit
T=time.perf_counter()
PL,PH=F(31415926,10**7),F(31415927,10**7)
S=10**10
def mesh(n):
    pts=[]; w=[]; rad=[]
    for i in range(n):
        for j in range(i+1):
            pts.append([2*n,2*i+1,2*j+1])
            z=n*n+i*i+j*j
            w.append(ceil(F((24 if i==j else 48)*n*S*100000,z*isqrt(z*10**10))))
            rad.append(ceil(F(7072*100000,isqrt(z*10**10))))
    return np.array(pts,np.int64),np.array(w,np.int64),np.array(rad,np.int64)
perm=np.array(list(itertools.permutations(range(3))),np.int64)
@njit
def profiles(u,Y,R,per):
    m=len(Y)
    P=np.zeros((101,m),np.int16)
    Q=np.zeros_like(P)
    for i in range(m):
        y=Y[i]
        z=(u[0]**2+u[1]**2+u[2]**2)*(y[0]**2+y[1]**2+y[2]**2)
        factor=10000/math.sqrt(z)
        for p in per:
            a,b,c=u[0]*y[p[0]],u[1]*y[p[1]],u[2]*y[p[2]]
            for d in (a+b+c,a+b-c,a-b+c,a-b-c):
                t=int(abs(d)*factor)
                assert 0<=t<=10001
                h=d*d*100000000
                assert max(0,t-1)**2*z<=h<=(t+1)**2*z
                P[min(100,(t+1+R[i])//100),i]+=1
                Q[max(0,(t-1-R[i])//100),i]+=1
    for j in range(99,-1,-1):
        for i in range(m):
            P[j,i]+=P[j+1,i]
            Q[j,i]+=Q[j+1,i]
    return P,Q
@njit
def run(U,Y,R,W,per,A,B,K):
    M=np.zeros((2,len(A)),np.int64)
    for u in U:
        p,q=profiles(u,Y,R,per)
        for j in range(len(A)):
            x=y=0
            for i in range(len(Y)):
                x+=max(0,100*p[A[j],i]-K[j,i])*W[i]
                y+=max(0,K[j,i]-100*q[B[j],i])*W[i]
            M[0,j]=max(M[0,j],x)
            M[1,j]=max(M[1,j],y)
    return M

def refs(Y,U):
    Z=Y/np.linalg.norm(Y,axis=1)[:,None]
    X=U/np.linalg.norm(U,axis=1)[:,None]
    dots=np.array([abs(X@(Z[:,p]*[1,b,c]).T) for p in perm for b,c in itertools.product([1,-1],repeat=2)])
    return np.array([(dots>=h/100).sum(0) for h in range(101)],dtype=np.int16)
corners=np.array([[1,0,0],[1,1,0],[1,1,1]])
def pilot(Y,pairs):
    y,w,_=mesh(16)
    C=refs(y,np.vstack([corners,mesh(5)[0]]))
    H=refs(Y,corners)
    choices=np.array([[a,b,5-a-b] for a in range(6) for b in range(6-a)],np.int16)
    out=[]
    for a,b in pairs:
        L=choices@C[a,:3]
        J=choices@C[b,:3]
        # candidates include the midpoint and separate blends at the two thresholds
        cand=np.vstack([2*L,2*J,L+J,2*np.minimum(L,J)])
        def cost(z):
            return (np.maximum(z,0)@w).max(1)
        idx=(cost(10*C[a]-cand[:,None,:])+cost(cand[:,None,:]-10*C[b])).argmin()
        mode,k=divmod(idx,len(choices))
        x=choices[k]@H[a]; y1=choices[k]@H[b]
        out.append([20*x,20*y1,10*(x+y1),20*np.minimum(x,y1)][mode])
    return np.array(out,np.int16)
def vol(s):
    return max(0,1-s)**2*(2+s)/3
def grid(n,m):
    for i in range(n):
        l=1+F(733*i,1000*n); h=1+F(733*(i+1),1000*n)
        bins=[]
        for j in range(m):
            x,y=F(j,m),F(j+1,m)
            r=lambda q,t:1+t*(q-1)
            bins.append((l/r(l,y),1/r(l,x), (r(h,y)**3-r(h,x)**3)/3,1/r(h,y),h/r(h,x)))
        yield l,h,bins
def bounds(pairs,K,U,Y,R,W,n):
    A,B=np.array(pairs,np.int64).T.copy()
    M=run(U,Y,R,W,perm,A,B,K)
    def val(x,h):
        return F(int(x),4800*S)+F(2*7072,10000*n)*F(isqrt((10000-h*h)*10**8)+1,10**6)
    return {ab:(val(x,a),val(y,b)) for ab,(x,y) in zip(pairs,M.T) for a,b in [ab]}
def main():
    n,m=map(int,sys.argv[2:4])
    U=mesh(n)[0]; Y,W,R=mesh(m)
    assert 10<=n<=60 and 16<=m<=120 and sum(map(int,W))*2400<2**62
    if sys.argv[1]=='tau':
        # split into separate runs for the two constants
        Z={}
        for k in (504,672):
            ps=[(i,i) for i in (range(43,101) if k==504 else range(28,89))]
            Z.update({ (k,i):v for (i,_),v in bounds(ps,np.full((len(ps),len(Y)),k,np.int16),U,Y,R,W,n).items()})
        def P(s):
            j=int(75*s)
            return 0 if j>=100 else min(Z[504,j][0],2*PH*(1-F(j,100)))
        def Q(s):return Z[672,ceil(50*s)][1]
        up=[];lo=[]
        for l,h,bins in grid(80,40):
            up.append((min(PH*vol(F(3,4)*l)+sum(w*P(a) for a,b,w,c,d in bins),
                           PH*vol(F(3,4))+sum(w*P(c) for a,b,w,c,d in bins))-PL*F(14,100),l))
            lo.append((max(PL*vol(h/2)-sum(w*Q(d) for a,b,w,c,d in bins),
                           PL*vol(F(1,2))-sum(w*Q(b) for a,b,w,c,d in bins))-PH*F(14,75),l))
        print('upper, lower',[(float(x),float(l)) for x,l in (max(up),min(lo))])
        assert max(up)[0]<0<min(lo)[0]
    else:
        rows=[]; need=set()
        for l,h,bins in grid(24,20):
            for i in range(int(sys.argv[1]),int(sys.argv[4])):
                terms=[((int(i*a),ceil((i+1)*b)),w) for a,b,w,c,d in bins if int(i*a)<100]
                need.update(ab for ab,w in terms)
                rows.append((i,l,terms,PL*min(vol(t)-vol(h*t) for t in [F(i,100),F(i+1,100)])))
        ps=sorted(need)
        print('pairs',len(ps),flush=True)
        K=pilot(Y,ps)
        assert K.min()>=0 and K.max()<=2400
        Z=bounds(ps,K,U,Y,R,W,n)
        D={(a,b):min(x+y,2*PH*(1-F(a,100))) for (a,b),(x,y) in Z.items()}
        scores=[(sum(D[ab]*w for ab,w in terms)/den,i,l) for i,l,terms,den in rows]
        for i in sorted(set(i for r,i,l in scores)):
            r,_,q=max(row for row in scores if row[1]==i)
            print(i,float(r),float(q))
        assert max(scores)[0]<1
    print('seconds',time.perf_counter()-T)
if __name__=='__main__':main()

