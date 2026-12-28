"""Numerical checks for proof.md (illustration only; no proof depends on them).
Usage: python check.py   (one process, seeds fixed)"""
import numpy as np
rng=np.random.default_rng(20261228)
H=lambda X:np.conj(np.swapaxes(X,-1,-2))
def gau(cx,*s): return (rng.normal(size=s)+1j*rng.normal(size=s))/2**.5 if cx else rng.normal(size=s)
def orth(cx,N,n,l): return np.linalg.qr(gau(cx,N,n,l))[0]
def perp(X):  # orthonormal basis of the complement of range X (batch, full column rank)
    return np.linalg.qr(X,mode='complete')[0][...,X.shape[-1]:]
fro2=lambda X:(abs(X)**2).sum((-1,-2)); nuc=lambda X:np.linalg.svd(X,compute_uv=False).sum(-1)
def ms(x): return f"{x.mean():.4f}+-{x.std()/len(x)**.5:.4f}"

def part_ab(cx,N=20000):
    al=0 if cx else 1; n,l,r=9,5,2
    Om=orth(cx,N,n,l); U=orth(cx,N,n,n); Q=U[...,:r]; Qp=U[...,r:]
    M=H(Om)@Q; Nn=H(Om)@Qp; P=M@np.linalg.pinv(M)
    W=np.eye(n-r)-2*np.linalg.pinv(Nn)@P@Nn
    z=gau(cx,N,n-r,1); z/=np.sqrt(fro2(z))[:,None,None]; x=gau(cx,N,r,1)
    x2=x+2*np.linalg.pinv(M)@Nn@z
    b=Q@x+Qp@z; b2=Q@x2+Qp@(W@z)
    e=fro2((x-x2)/2)
    print(f" (a) cx={cx} data diff {abs(H(Om)@(b-b2)).max():.1e} unitary {abs(W@H(W)-np.eye(n-r)).max():.1e}"
          f" half-gap^2 {ms(e)} formula {(n-l)/(n-r)*r/(l-r-al):.4f}")
    d=7;q=1;r=6
    D=np.diag([1e4]*q+[1.]*(r-q)+[0]*(d-r)); D=np.hstack([D,np.zeros((d,n-d))])
    A=orth(cx,N,d,d)@D@H(orth(cx,N,n,n)); Y=A@Om; Qy=np.linalg.qr(Y)[0]; T=2*Qy@(H(Qy)@A)-A
    print(f" (b) cx={cx} data diff/scale {max(abs(T@Om-Y).max()/1e4,abs(H(T)@T@Om-H(A)@Y).max()/1e8):.1e}"
          f" half-gap^2/tail {ms(fro2((A-T)/2)/(r-q))} formula {(r-l)/(r-q)*(1+q/(l-q-al)):.4f}")

def schur(cx,N,n,l,lam):
    """H=diag(lam) with r nonzeros; S=H/Om, N=H-S for random orthonormal Om."""
    r=len(lam); Om=orth(cx,N,n,l)
    # F = E cap Om^perp, E = first r coordinates
    B=perp(H(np.swapaxes(H(Om[:,:r,:]),-1,-2)).conj() if False else Om[:,:r,:])
    K=np.linalg.inv(H(B)@(B/np.asarray(lam)[:,None])); S=np.zeros((N,n,n),complex if cx else float)
    S[:,:r,:r]=B@K@H(B); Hm=np.diag(list(lam)+[0.]*(n-r))
    return Om,S,Hm-S
def part_c_q(cx,n,q,l,r,a=1e5,dl=.35,lm=.5,N=40000,lam=None):
    al=0 if cx else 1
    lam=np.array([a]*q+[1.]*(r-q)) if lam is None else np.array(lam,float)
    Om,S,Ny=schur(cx,N,n,l,lam); w,V=np.linalg.eigh((Ny+H(Ny))/2)
    Qh=V[...,-q:]; nu=w[:,-q-1]
    _,s,Vh=np.linalg.svd(H(Om)@Qh,full_matrices=False)
    v=Qh@H(Vh)[...,-1:]; v=v-Om@(H(Om)@v)
    ev=s[:,-1]<dl
    if q>1: ev&=s[:,-2]>.5
    G=lm*(nu*ev)[:,None,None]*(v@H(v)); t=lam[q:].sum()
    e0=np.trace(S,axis1=1,axis2=2).real/t; e1=nuc(S-G)/t
    print(f" (c) cx={cx} n,q,l,r={n,q,l,r} spec {lam[:4]} nystrom {ms(e0)} bound {(r-l)/(r-q)*(1+q/(l-q-al)):.4f} paired gain {ms(e0-e1)} event {ev.mean():.3f}")
def part_c_0(cx,n,l,r,N=20000,lm=.5):
    Om,S,Ny=schur(cx,N,n,l,[1.]*r); m=min(l,n-r); C=Ny@Om; C=C-Om@(H(Om)@C)
    U=np.linalg.svd(C)[0][...,:m] if m else np.zeros((N,n,0))
    G=np.eye(n)-Om@H(Om)-U@H(U)
    print(f" (c) q=0 cx={cx} n,l,r={n,l,r} gain/lam {ms((nuc(S)-nuc(S-lm*G))/lm)} predicted {2*r-n if n-r>=l else r-l}")
def part_gn(cx,N=20000):
    al=0 if cx else 1; d,n,l,k=9,8,2,5
    A=np.diag([5,2,1.5,1,.7,.5,.2,.1]); A=np.vstack([A,np.zeros((1,8))])
    Om=orth(cx,N,n,l); Ps=orth(cx,N,d,k); Y=A@Om; Z=H(Ps)@A
    g=Y@np.linalg.pinv(H(Ps)@Y)@Z; c=g+Ps@(Z-H(Ps)@g)
    Qy=np.linalg.qr(Y)[0]; R=fro2(A-Qy@(H(Qy)@A)).mean()
    print(f" (d) cx={cx} GN/res {fro2(A-g).mean()/R:.4f} formula {1+(d-k)/(d-l)*l/(k-l-al):.4f};"
          f" corrected {fro2(A-c).mean()/R:.4f} formula {(d-k)/(d-l)*(k-al)/(k-l-al):.4f}")
def part_free(cx,N=1500,m=150):
    al=0 if cx else 1; q,l,k=1,4,9
    s=np.r_[[1e4]*q,np.full(m,m**-.5)][:,None]
    Om=gau(cx,N,m+q,l); Ps=gau(cx,N,m+q,k); Y=s*Om; Z=H(s*Ps)
    Qy,Ry=np.linalg.qr(Y); Qz,Rz=np.linalg.qr(H(Z)); C=Ry@np.linalg.pinv(H(Ps)@Y)@H(Rz)
    u,w,vh=np.linalg.svd(C); L=Qy@u; Rr=Qz@H(vh)[...,:l]
    def err(kk):
        g=(L[...,:kk]*w[:,None,:kk])@H(Rr[...,:kk]); return fro2(np.diag(s[:,0])-g)
    c=(1+q/(l-q-al))*(1+l/(k-l-al))
    print(f" (e) cx={cx} GN {ms(err(l))} limit C {c:.4f}; truncated {ms(err(q))} limit {c-(l-q)/(k-l-al):.4f}")
if __name__=="__main__":
    for cx in (True,False): part_ab(cx); part_gn(cx); part_free(cx)
    for a in ((True,8,1,2,3),(True,12,1,3,4),(True,8,2,3,4),(False,8,2,4,5),(False,8,1,3,4)): part_c_q(*a)
    for a in ((True,6,2,3),(True,6,2,4),(True,6,2,5),(True,4,1,2),(False,7,2,4),(True,2,1,2)): part_c_0(*a)
