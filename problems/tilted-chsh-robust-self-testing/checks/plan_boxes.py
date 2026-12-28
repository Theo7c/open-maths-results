"""Domain decomposition for the full proof. Each patch (excluded from the F>0 run) is proved by run_hess2.py or run_schur.py."""
import numpy as np
Q=np.pi/4; Qu=np.nextafter(Q,1); E=1.5707963267948968
def cut(dom,patches):
    """rectangles covering dom minus patches (each patch a sub-box)"""
    ds=[sorted({dom[i][0],dom[i][1],*[p[i][j] for p in patches for j in (0,1) if dom[i][0]<p[i][j]<dom[i][1]]}) for i in range(3)]
    out=[]
    for x in zip(ds[0],ds[0][1:]):
        for y in zip(ds[1],ds[1][1:]):
            for z in zip(ds[2],ds[2][1:]):
                if not any(all(p[i][0]<=t[0] and t[1]<=p[i][1] for i,t in enumerate((x,y,z))) for p in patches): out.append((x,y,z))
    return out
HP={'I':[[(Q-.1,Qu),(.9,1.),(0,1.2)],[(Q-.05,Qu),(.95,1.),(1.2,E)]],
    'IIA':[[(Q-.03,Qu),(.97,1.),(.5,.8)],[(Q-.05,Qu),(.95,1.),(.8,E)]],
    'IIB':[[(0,.3),(0,.3),(0,1.2)]],'IICa':[[(Q-.05,Qu),(.95,1.),(0,.7)]],'IICn':[]}
gs=[.5,.65,.8,1.,1.2]
P2a=[[(0,float(.149*np.sin(g)**2/2)),(0,.24),(g,g2)] for g,g2 in zip(gs,gs[1:])]   # inside IIB Hessian patch, see PROOF.md
SP={'I':[[(0,.21),(0,.26),(1.2,E)]],'IIA':[[(0,.21),(0,.17),(1.2,E)]]}
DOM={'I':[(0,Qu),(0,1.),(0,E)],'IIA':[(0,Qu),(0,1.),(.5,E)],'IIB':[(0,3.),(0,.8708),(0,.5)],'IICa':[(0,Qu),(.5,1.),(0,.7)],'IICn':[(0,3.),(0,.5),(0,.7)]}
def pieces(ch):
    dom=DOM[ch]; pp=[[tuple((max(a,dom[i][0]),min(b,dom[i][1]))) for i,(a,b) in enumerate(p)] for p in HP[ch]+SP.get(ch,[])+(P2a if ch=='IIA' else [])]
    return cut(dom,pp)

def shard(L,g0,g1):
    """intersect boxes with g0<=gamma<=g1"""
    return [(x,y,(max(z[0],g0),min(z[1],g1))) for x,y,z in L if max(z[0],g0)<min(z[1],g1)]
G={'I':[0,1.2,1.35,1.45,1.52,1.545,E],'IIA':[.5,1.2,1.35,1.45,1.52,E],'IIB':[0,.5],'IICa':[0,.7],'IICn':[0,.7]}
GH={'I':[0,1.2,1.35,1.5,1.535,1.555,1.564,E],'IIA':[.5,1.2,1.35,1.5,1.535,1.555,E],'IIB':[0,1.2],'IICa':[0,.7]}
