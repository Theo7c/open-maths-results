"""Seeded sanity checks for uniform-power.md. Evidence only."""
import numpy as np, math, time
from scipy.special import ive
t0=time.time(); rng=np.random.default_rng(20261226)
def build(X):
    d=X.shape[0]; V=X/np.linalg.norm(X,axis=0); A=np.eye(d)
    for i in range(d): A-=np.outer(V[:,i],V[:,i]@A)
    return A
def zmodel(X):
    d=X.shape[0]; W=X.T@X/d; g,O=np.linalg.eigh(W)
    l=np.tril(W); S=l-l.T; Del=np.diag(np.diag(W))
    T=O.T@(Del-np.eye(d)+S)@O; h=1/g; r=np.sqrt(h)
    Z=np.diag(h)+r[:,None]*T*r[None,:]
    return g,T,Z,np.eye(d)-2*np.linalg.inv(Z+np.eye(d)),(h-1)/(h+1)
print("1. model identity: tr A^s and ||A^s||_F^2, direct vs Z-model")
for d in (6,30):
    X=rng.standard_normal((d,d)); A=build(X); B=zmodel(X)[3]
    for s in (1,2,5,20):
        P=np.linalg.matrix_power(A,s); Q=np.linalg.matrix_power(B,s)
        print(d,s,abs(np.trace(P)-np.trace(Q)),abs((P**2).sum()-(Q**2).sum()))
print("2. c_k (renewal increments), a_s, b_s")
K=26
U=[math.fsum((-1)**j*math.exp(k-j)*(k-j)**j/math.factorial(j) for j in range(k+1)) for k in range(13)]
c=[1.0]+[U[k]-U[k-1] for k in range(1,13)]; print([round(x,6) for x in c], "bound e^(e-2)=",math.exp(math.e-2))
pi=lambda s,j: math.exp(-s+j*math.log(s)-math.lgamma(j+1))
for s in (1,2,3,4,6,10):
    a=pi(s,s); b=sum(c[k]*pi(s,s-k)**2 for k in range(s+1))
    print("s",s,"a",round(a,6),"b",round(b,6),"analytic upper for b",round(a*a+math.exp(math.e-2)/2*ive(0,2*s),6))
d=400; X=rng.standard_normal((d,d)); A=build(X); P=np.eye(d); 
for s in range(1,11):
    P=P@A
    if s in(1,2,3,4,6,10): print("  d=400 sim s",s,round(np.trace(P)/d,5),round((P**2).sum()/d,5))
print("3. perturbation: d, s, |D|op, |D|op*s^(1/4), N/(d/sqrt s), |tr D|/(d/sqrt s), (tr-F2)/(d/sqrt s)")
for d in (100,300):
    X=rng.standard_normal((d,d)); g,T,Z,A,a=zmodel(X)
    print(" |T|",np.linalg.norm(T,2),"block ratios |P_k T P_k|/sqrt(k/d):",[round(np.linalg.norm(T[:k,:k],2)/math.sqrt(k/d),2) for k in (2,5,20,50)])
    k=np.arange(1,d+1); r=g*d*d/k**2; print(" g_k d^2/k^2 k=1,3,10,30:",r[[0,2,9,29]])
    s=1; P=A.copy()
    while s<=4*d*d:
        D=P-np.diag(a**s); u=d/math.sqrt(s)
        print(d,s,*(round(float(x),4) for x in (np.linalg.norm(D,2),np.linalg.norm(D,2)*s**.25,(P**2).sum()/u,abs(np.trace(D))/u,(np.trace(P)-(P**2).sum())/u)))
        P=P@P; P=P@P; s*=4
print("sec",time.time()-t0)
