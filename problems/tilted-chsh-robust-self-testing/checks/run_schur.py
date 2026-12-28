from schur import *
import time; t=time.time(); bad=0
E=1.5707963267948968
def rn(w,r0,g0,g1,nr,np_,ng):
    R,P,G=np.linspace(0,r0,nr+1),np.linspace(0,E,np_+1),np.linspace(g0,g1,ng+1)
    i,j,k=[t.ravel() for t in np.meshgrid(range(nr),range(np_),range(ng),indexing='ij')]; todo=[np.stack([R[i],P[j],G[k]]),np.stack([R[i+1],P[j+1],G[k+1]])]; n=0; mn=[np.inf]*5
    for it in range(25):
        lo,hi=todo; rest=[]
        for q in range(0,lo.shape[1],5000):
            l,h=lo[:,q:q+5000],hi[:,q:q+5000]; o=ent(w,*[Iv(l[x],h[x]) for x in range(3)],r0); v=np.array([x.d.lo[0] for x in o[:5]]); f=(v<=0).any(0) 
            if (~f).any(): mn=np.minimum(mn,v[:,~f].min(1)); n+=(~f).sum()
            rest.append((l[:,f],h[:,f]))
        l=np.hstack([x[0] for x in rest]); h=np.hstack([x[1] for x in rest])
        if l.shape[1]==0: break
        d=it%3; m=(l[d]+h[d])/2; l2,h2=l.copy(),h.copy(); l2[d]=m; h2[d]=m; todo=[np.hstack([l,l2]),np.hstack([h2,h])]
        if time.time()-t>55: break
    print(w,'r0',r0,'gamma',(g0,g1),'proved',n,'LEFT',l.shape[1],'min lower bounds H11,detH,E11,E22,detE',*['%.3g'%x for x in mn],'t=%.0f'%(time.time()-t),flush=True)
rn('P3',.3,1.2,E,4,16,16); rn('P2',.3,1.2,E,4,16,16)
# P2 for gamma in [0.5,1.2] is covered by the IIB Hessian patch (n,e<=0.3, gamma<=1.2), so it is not run here.
