"""Branch and bound: F>0 on boxes (centre form + natural). Hessian prover on patches."""
import sys,time; from ffun import *
CH={'I':chart_I,'IIA':chart_IIA,'IIB':chart_IIB,'IICa':chart_IICa,'IICn':chart_IICn}
def low(ch,lo,hi):
    f=CH[ch](*[var(lo[i],hi[i],i,4) for i in range(3)]).d
    c=np.clip((lo+hi)/2,lo,hi); fc=CH[ch](*[var(c[i],c[i],i,1) for i in range(3)]).d
    t=iv(fc[0]); 
    for i in range(3): t=t+f[1+i]*(Iv(lo[i],hi[i])-Iv(c[i]))
    w=np.stack([np.maximum(abs(f.lo[1+i]),abs(f.hi[1+i]))*(hi[i]-lo[i]) for i in range(3)])
    return np.maximum(f.lo[0],t.lo),w
WS={}
def low2(ch,lo,hi):
    f=CH[ch](*[var(lo[i],hi[i],i,6) for i in range(3)]).d
    d=f[3]*f[5]-f[4].sq(); ok=(f.lo[3]>0)&(f.lo[5]>0)&(d.lo>0)
    return np.where(ok,1.,-1.),np.stack([(hi[i]-lo[i])*WS.get(ch,(1,1,1))[i] for i in range(3)])
def prove(ch,box,fn=low,T=50,B=4000,maxn=10**7):
    """box: list of (lo,hi). returns (#boxes proved, #left, min lower bound)"""
    t0=time.time(); many=isinstance(box[0][0],tuple); bl=box if many else [box]
    st=[(np.array([[b[i][0] for b in bl] for i in range(3)],float),np.array([[b[i][1] for b in bl] for i in range(3)],float))]; n=0; mn=np.inf; ev=0
    while st and time.time()-t0<T:
        lo,hi=st.pop()
        while lo.shape[1]<B and st: l,h=st.pop(); lo=np.hstack([lo,l]); hi=np.hstack([hi,h])
        if lo.shape[1]>B: st.append((lo[:,B:],hi[:,B:])); lo,hi=lo[:,:B],hi[:,:B]
        v,w=fn(ch,lo,hi); ev+=lo.shape[1]; ok=v>0; n+=ok.sum()
        if ok.any(): mn=min(mn,v[ok].min())
        lo,hi,w=lo[:,~ok],hi[:,~ok],w[:,~ok]
        if lo.shape[1]:
            i=w.argmax(0); k=np.arange(lo.shape[1]); m=(lo[i,k]+hi[i,k])/2; h2,l2=hi.copy(),lo.copy(); h2[i,k]=m; l2[i,k]=m
            st.append((np.hstack([lo,l2]),np.hstack([h2,hi])))
    left=sum(s[0].shape[1] for s in st)
    ex='' if not left else ' first open %s'%[(float(st[-1][0][i,0]),float(st[-1][1][i,0])) for i in range(3)]
    print(ch,fn.__name__,'%d start boxes'%len(box) if many else box,'proved',int(n),'evals',ev,'LEFT',left,'min bound %.3g'%mn,'t=%.0fs'%(time.time()-t0)+ex,flush=True); return left
