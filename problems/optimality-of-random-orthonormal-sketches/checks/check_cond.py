"""Part (c), q=1, a->infinity: gain conditional on |Omega* Q| = s (rare for small s, so sampled conditionally)."""
import numpy as np
from check import orth,perp,H,nuc,ms
def run(cx,n,l,r,s,N=20000,a=1e6,lm=.2):
    Psi=orth(cx,N,n-1,l); w=np.ones(l); w[0]=(1-s*s)**.5
    Om=np.concatenate([np.zeros((N,1,l)),Psi*w],1); Om[:,0,0]=s   # Q=e_1, c=(s,0,..)
    lam=np.array([a]+[1.]*(r-1))
    B=perp(Om[:,:r,:]); K=np.linalg.inv(H(B)@(B/lam[:,None]))
    S=np.zeros((N,n,n),Om.dtype); S[:,:r,:r]=B@K@H(B)
    v=-Om@H(Om[:,:1,:]); v[:,0]+=1
    print(f"cx={cx} n,l,r={n,l,r} s={s}: gain/lam {ms((nuc(S)-nuc(S-lm*v@H(v)))/lm)}")
for p in ((True,12,3,4),(True,8,2,3),(False,8,3,4)):
    for s in (.35,.1,.03): run(*p,s)
