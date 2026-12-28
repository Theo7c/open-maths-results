"""Floating-point checks (not a proof) of PROOF2.md: constants of s.6, and random/ascent tests of
(T), Lemma 3 (U), Lemma 1 hypothesis and (V). usage: check_proof2.py SECONDS"""
import sys,time,numpy as np
rng=np.random.default_rng(5)
H=lambda r:r**(1/r)-1
Phi=lambda C,th:C/4+(1+th*C/2)**2/(2-C*th**2)
print("Phi(1.5) at r=7:",Phi(1.5,1.5*H(7)))
for r0,C,n in ((3,1,1),(4,0,2),(5,1,2),(6,0,3)):
    th=1.5*H(r0); o=[]
    for _ in range(n): C=Phi(C,th); o.append(round(C,4))
    print("r0",r0,"theta",round(th,4),o)
rr=np.linspace(3,200,20000); e=3*(2/3)**rr/(rr+2); th=1.5*e/(1-e); v=th*(rr-1)/2
print("case 2b max of (1+v)^2-(2-v th):",((1+v)**2-(2-v*th)).max(), " max k/A - rhs:",((rr+1)/2*(2/3)**(rr-1)-((rr-1)/3+1-(2/3)**rr)).max())
def pw(M,p): x,V=np.linalg.eigh(M); return (V*np.maximum(x,0)**p)@V.conj().T
lo=lambda M:np.linalg.eigvalsh(M)[0]
def psd(d,k,sc):
    g=(rng.normal(size=(d,k))+1j*rng.normal(size=(d,k)))*np.exp(sc*rng.normal(size=k)); m=g@g.conj().T; return m/np.trace(m).real
RS=(1.05,1.3,1.5,1.8,2,2.3,3,3.5,4.4,6,9,15); best={}
t0=time.time(); N=0
while time.time()-t0<float(sys.argv[1]):
    N+=1; d=int(rng.integers(2,4)); a=rng.choice([rng.uniform(),1-10**rng.uniform(-4,-.3)]); e=1-a
    S=a*psd(d,d,rng.choice([0,1,3])); K=e*psd(d,int(rng.integers(1,d+1)),1); B=e*psd(d,int(rng.integers(1,d+1)),1); I=np.eye(d); h=pw(S,.5); b=S+B
    for r in RS:
        s=r-1; U=a*((1-a**r)*I+pw(b,r)); c={}
        c['Lemma1hyp']=lo(U-h@pw(S+K,s)@h)
        if r<=2: c['T']=lo(U-S@pw(S+e*I,s))
        else: c['U']=lo((1-a**s)*I+pw(S,s)-pw(S+K,s)); c['V']=lo(U-(1-a**s)*S-pw(S,r))
        for k,x in c.items(): best[k,r]=min(best.get((k,r),9),x)
print("samples",N); print({k:"%.1e"%x for k,x in sorted(best.items())})
