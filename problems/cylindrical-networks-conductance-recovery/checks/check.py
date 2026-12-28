"""Numerical check of the peeling proof (NOTE.md). Usage: check.py SEED0 NSEEDS
Builds random critical canonical cylindrical networks around N(m), by adding boundary
spikes / boundary edges / isolated vertices, tracking medial wires by endpoint matching.
Checks: (A) max flow = (W-eps)/2 for random cuts; (B) finite-minor recovery of every
peeled conductance and agreement of the peeled response, down to N(m)."""
import sys, random, numpy as np, networkx as nx
WIN=9      # half-window (periods) of cover used for flows
NF=512
class Net:
    # boundary B[side]=list of vertices (one period); lift index i -> B[i%n], shift i//n
    def __init__(s,k,m,rng):
        s.k,s.m,s.nv,s.edges,s.rng=k,m,0,[],rng   # edge: [u,v,shift,c] joins u@t to v@(t+shift)
        cols=[[s.new() for _ in range(k)] for _ in range(m+1)]
        for j in range(m):
            for i in range(k):
                s.add(cols[j][i],cols[j+1][i],0)
                q,r=divmod(i-1,k); s.add(cols[j][i],cols[j+1][r],q)
        s.B=[cols[0][:],cols[m][:]]; s.core=len(s.edges)
        s.p=[[(1,j-m) for j in range(2*k)],[(0,j+m) for j in range(2*k)]]
        s.hist=[]
    def new(s): s.nv+=1; return s.nv-1
    def add(s,u,v,sh): s.edges.append([u,v,sh,float(np.exp(s.rng.uniform(-.7,.7)))])
    def part(s,sd,j):
        M=len(s.p[sd]); q,r=divmod(j,M); t,i=s.p[sd][r]; return t,i+q*len(s.p[t])
    @staticmethod
    def key(e): return (e[0],e[1] if e[0]==0 else -e[1])
    def crosses(s,x,y):
        a,b=sorted(map(s.key,(x,s.part(*x)))); c,d=sorted(map(s.key,(y,s.part(*y))))
        return a<c<b<d or c<a<d<b
    def setp(s,x,y):
        for u,v in((x,y),(y,x)):
            q,r=divmod(u[1],len(s.p[u[0]])); s.p[u[0]][r]=(v[0],v[1]-q*len(s.p[v[0]]))
    def insert(s,sd,g):           # isolated vertex before vertex g
        n=len(s.B[sd]); f=lambda i:(i//(2*n))*(2*n+2)+i%(2*n)+(2 if i%(2*n)>=2*g else 0)
        np_=[[None]*len(s.p[0]),[None]*len(s.p[1])]; np_[sd]=[None]*(2*n+2)
        for t in(0,1):
            for i,(u,v) in enumerate(s.p[t]):
                np_[t][f(i) if t==sd else i]=(u,f(v) if u==sd else v)
        np_[sd][2*g]=(sd,2*g+1); np_[sd][2*g+1]=(sd,2*g); s.p=np_
        s.B[sd].insert(g,s.new()); s.hist.append(('ins',sd,g))
    def swap(s,sd,j):             # new crossing of endpoints j,j+1
        x,y=(sd,j),(sd,j+1); px,py=s.part(*x),s.part(*y)
        if px==y or s.crosses(x,y): return False
        if sd==1 and px[0]!=sd and py[0]!=sd and s.m: return False   # canonical: I-I only on left
        M=len(s.p[sd])              # orbit swap: new matching = sig.p.sig (wire may meet its own translate)
        s.selfx=getattr(s,'selfx',0)+((px[0]==sd and (px[1]-j-1)%M==0))
        sig=lambda e:(e[0],e[1]+(1 if (e[1]-j)%M==0 else -1 if (e[1]-j-1)%M==0 else 0)) if e[0]==sd else e
        s.p=[[sig(s.part(*sig((t,i)))) for i in range(len(s.p[t]))] for t in(0,1)]
        n=len(s.B[sd]); q,r=divmod(j,2)
        if r==0: v=s.new(); s.add(v,s.B[sd][q],0); s.B[sd][q]=v; kind='spike'
        else: s.add(s.B[sd][q],s.B[sd][(q+1)%n],(q+1)//n); kind='edge'
        s.hist.append((kind,sd,j)); return True
    def symbol(s):
        bd=s.B[0]+s.B[1]; it=[v for v in range(s.nv) if v not in bd]
        z=np.exp(2j*np.pi*np.arange(NF)/NF); K=np.zeros((NF,s.nv,s.nv),complex)
        for u,v,h,c in s.edges:
            K[:,u,u]-=c;K[:,v,v]-=c;K[:,u,v]+=c*z**h;K[:,v,u]+=c*z**(-h)
        S=K[:,bd][:,:,bd]
        if it: S=S-K[:,bd][:,:,it]@np.linalg.solve(K[:,it][:,:,it],K[:,it][:,:,bd])
        return S
def four(S): return np.fft.fft(S,axis=0).real/NF     # coeff of z^h at index h
class Resp:
    def __init__(s,net,S): s.n=[len(b) for b in net.B]; s.F=four(S)
    def __call__(s,x,y):
        (a,i),(b,j)=x,y; qi,ri=divmod(i,s.n[a]); qj,rj=divmod(j,s.n[b])
        return s.F[(qj-qi)%NF, ri+a*s.n[0], rj+b*s.n[0]]
    def det(s,P,Q): return np.linalg.det(np.array([[s(x,y) for y in Q] for x in P])) if P else 1.
def flow(net,s_,t_):
    full=flow0(net,s_,t_,WIN)
    for w in range(1,WIN):          # nearest endpoints: far ones give tiny determinants
        r=flow0(net,s_,t_,w)
        if r[0]==full[0]: return r
    return full
def flow0(net,s_,t_,WIN,skip=None,contract=None):
    """max disjoint paths between the two arcs cut at circle points s_,t_ (medial intervals
    (side,j)=(j,j+1)); even j = vertex interval, that vertex is excluded. Returns P,Q."""
    G=nx.DiGraph(); lab={}
    for a in(0,1):
        n=len(net.B[a])
        for i in range(-WIN*n,WIN*n+n): lab[(net.B[a][i%n],i//n)]=(a,i)
    k=lambda e:(e[0],e[1]+.5 if e[0]==0 else -e[1]-.5)
    lo,hi=sorted((k(s_),k(t_)))
    def cls(l):
        x=k((l[0],2*l[1])); return None if x in(lo,hi) else lo<x<hi
    def o(v): return ('o',)+v
    def ii(v): return ('i',)+v
    con=None
    if contract: con=contract       # (interior lifted vertex) treated as boundary excluded
    for u,v,h,_ in net.edges:
        for t in range(-WIN,WIN+1):
            a,b=(u,t),(v,t+h)
            if skip==(a,b) : continue
            if con in(a,b): continue
            for x,y in((a,b),(b,a)):
                lx,ly=lab.get(x),lab.get(y)
                if (lx is not None and cls(lx) is not True) or (ly is not None and cls(ly) is not False): continue
                G.add_edge(o(x),ii(y),capacity=1)
                for w,l in((x,lx),(y,ly)):
                    G.add_edge(ii(w),o(w),capacity=1)
                    if l is not None: G.add_edge('S',ii(w),capacity=1) if cls(l) else G.add_edge(o(w),'T',capacity=1)
    if 'S' not in G or 'T' not in G: return 0,[],[]
    f,d=nx.maximum_flow(G,'S','T')
    return f,[lab[w[1:]] for w,c in d['S'].items() if c],[lab[w[1:]] for w in G.predecessors('T') if d[w].get('T')]
def W(net,s_,t_):
    k=lambda e:(e[0],e[1]+.5 if e[0]==0 else -e[1]-.5); lo,hi=sorted((k(s_),k(t_))); c=0
    ins=lambda e: lo<net.key(e)<hi
    R=6*max(len(net.p[0]),len(net.p[1]),1)
    seen=set()
    for a in(0,1):
        for j in range(-R,R):
            x=(a,j); y=net.part(a,j)
            if ins(x)!=ins(y): seen.add(frozenset((x,y)))
    return len(seen)+(net.m if s_[0]!=t_[0] else 0)
def clone(net):
    import copy; return copy.deepcopy(net)
def run(seed):
    rng=random.Random(seed); k=rng.choice([1,2]); m=rng.choice([1,2,3])
    net=Net(k,m,rng); snaps=[]; kinds=[]
    for _ in range(rng.randint(4,9)):
        sd=rng.choice([0,0,1])
        if rng.random()<.3 and len(net.B[sd])<4: snaps.append(clone(net)); net.insert(sd,rng.randrange(len(net.B[sd]))); continue
        j=rng.randrange(len(net.p[sd])); old=clone(net)
        if net.swap(sd,j): snaps.append(old)
    flows=0; selfx=getattr(net,'selfx',0)
    for _ in range(6):
        s_=(rng.choice([0,1]),rng.randrange(6)); t_=(rng.choice([0,1]),rng.randrange(6))
        if s_==t_: continue
        f,_,_=flow(net,s_,t_); w=W(net,s_,t_); eps=(s_[1]%2==0)+(t_[1]%2==0)
        assert 2*f==max(w-eps,0),(seed,'flow',f,w,eps,s_,t_); flows+=1
    err=perr=0.; cnt=0; ii=0; mind=1.
    while net.hist:
        kind,sd,j=net.hist[-1]; prev=snaps.pop(); S=net.symbol(); L=Resp(net,S)
        if kind!='ins':
            c=net.edges[-1][3]; n=len(net.B[sd]); d=net.part(sd,j); b=net.part(sd,j+1)
            # t: interval between the far ends, on the arc avoiding j,j+1
            cand=[(e[0],e[1]+q) for e in(b,d) for q in(-1,0)]
            kk=lambda e:(e[0],e[1]+.5 if e[0]==0 else -e[1]-.5)
            ends=sorted([net.key(b),net.key(d)]); me=ends[0]<net.key((sd,j))<ends[1]
            t_=[x for x in cand if (ends[0]<kk(x)<ends[1])!=me][0]; s_=(sd,j)
            if kind=='edge':
                i=j//2; e=net.edges[-1]; f,P,Q=flow(net,s_,t_)
                p,q=(sd,i),(sd,i+1)
                if q in P: P,Q=Q,P
                assert p in P and q in Q,(seed,'edge not used')
                got=L.det(P,Q); P2=[x for x in P if x!=p]; Q2=[x for x in Q if x!=q]
                got=L.det([p]+P2,[q]+Q2)/L.det(P2,Q2)
                S=S.copy(); off=0 if sd==0 else len(net.B[0]); z=np.exp(2j*np.pi*np.arange(NF)/NF)
                a,bb=off+i,off+(i+1)%n; h=(i+1)//n
                S[:,a,a]+=got;S[:,bb,bb]+=got;S[:,a,bb]-=got*z**h;S[:,bb,a]-=got*z**(-h)
            else:
                i=j//2; v,w=net.edges[-1][:2]
                f,P,Q=flow(net,s_,t_)
                if w in prev.B[0]+prev.B[1] and prev.B[sd][i]!=w: raise AssertionError
                got=-L.det(P+[(sd,i)],Q+[(sd,i)])/L.det(P,Q)
                off=0 if sd==0 else len(net.B[0]); N=S.shape[1]; D=np.zeros((N,N)); D[off+i,off+i]=1/got
                S=S@np.linalg.inv(np.eye(N)+D@S)      # u' = u + I_v/c (I=S u)
            mind=min(mind,abs(L.det(P2,Q2) if kind=='edge' else L.det(P,Q)))
            err=max(err,abs(got/c-1)); cnt+=1
            T=prev.symbol(); perr=max(perr,abs(S-T).max())
            ii+=(d[0]==sd)+(b[0]==sd)>0
        net=prev
    return dict(k=k,m=m,flows=flows,peeled=cnt,typeII=ii,relerr=err,resp_err=perr,mindet=mind,selfx=selfx)
if __name__=='__main__':
    a,b=int(sys.argv[1]),int(sys.argv[2]); tot=[0,0,0,0]; mx=[0,0]
    for s in range(a,a+b):
        r=run(s); tot[0]+=r['flows'];tot[1]+=r['peeled'];tot[2]+=r['typeII'];tot[3]+=r['selfx']; mx=[max(mx[0],r['relerr']),max(mx[1],r['resp_err'])]
        if s<a+2 or r['relerr']>1e-6: print(s,{x:(y if isinstance(y,int) else float('%.2g'%y)) for x,y in r.items()},flush=True)
    print('seeds',a,a+b-1,'flow checks',tot[0],'peeled',tot[1],'with type II',tot[2],'wire x own translate',tot[3],'max rel err',mx[0],'max response err',mx[1])
