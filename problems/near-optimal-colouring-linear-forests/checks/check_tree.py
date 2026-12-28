"""Check G(q,h) from counterexamples-p9.md (which uses h = q). Standard library, one process, own time cap.
usage: check_tree.py q h [colour|path|struct] [cap seconds]"""
import sys, itertools, time
q,h,mode=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; cap=float(sys.argv[4]) if len(sys.argv)>4 else 50
T0=time.time()
def build(q,h):
    # nodes = tuples over range(q); y_c for nonempty tuples of length<=h; leaves x = tuples of length h
    V=[('y',c) for k in range(1,h+1) for c in itertools.product(range(q),repeat=k)]
    V+=[('x',c) for c in itertools.product(range(q),repeat=h)]
    ix={v:i for i,v in enumerate(V)}; adj=[set() for _ in V]
    def e(a,b): adj[ix[a]].add(ix[b]); adj[ix[b]].add(ix[a])
    for t,c in V:
        if t=='y':
            for b in range(c[-1]): e(('y',c),('y',c[:-1]+(b,)))
        else:
            for k in range(1,h+1): e(('x',c),('y',c[:k]))
    return V,adj
V,adj=build(q,h); n=len(V)
def colourable(k):
    """exact DSATUR backtracking; returns True/False, None on time-out"""
    col=[-1]*n; cnt=[[0]*k for _ in range(n)]; nodes=0
    def rec(done,used):
        nonlocal nodes; nodes+=1
        if nodes%2000==0 and time.time()-T0>cap: raise TimeoutError
        if done==n: return True
        v=max((u for u in range(n) if col[u]<0),key=lambda u:(sum(1 for z in cnt[u] if z),len(adj[u])))
        for c in range(min(k,used+1)):
            if cnt[v][c]==0:
                col[v]=c
                for w in adj[v]: cnt[w][c]+=1
                if rec(done+1,max(used,c+1)): return True
                col[v]=-1
                for w in adj[v]: cnt[w][c]-=1
        return False
    sys.setrecursionlimit(10000)
    try: r=rec(0,0)
    except TimeoutError: r=None
    return r,nodes
if mode=='struct':
    # diamond-free: every neighbourhood is a disjoint union of cliques; clique number from those
    w=1
    for v in range(n):
        for x in adj[v]:
            c=(adj[x]&adj[v])|{x}; w=max(w,len(c)+1)
            assert all(((adj[y]&adj[v])|{y})==c for y in c),"diamond"
    print(f"q={q} h={h} n={n}: diamond-free, omega={w}")
elif mode=='colour':
    for k in (q,q+1): print(f"q={q} h={h} n={n}: {k}-colourable (result, nodes) =",colourable(k),round(time.time()-T0,1),"s")
else:
    best=[]; cnt=0
    def dfs(path,cand,forb):
        # cand: neighbours of the end not adjacent to earlier path vertices
        global best,cnt; cnt+=1
        if len(path)>len(best): best=path[:]
        if cnt%5000==0 and time.time()-T0>cap: raise TimeoutError
        end=path[-1]; f2=forb|adj[end]|{end}
        for w in cand:
            path.append(w); dfs(path,[z for z in adj[w] if z not in f2],f2); path.pop()
    try:
        # one start per level and type is enough by symmetry of the tree
        starts=[i for i,(t,c) in enumerate(V) if not any(c)]
        for s in starts: dfs([s],list(adj[s]),set())
        ok="complete"
    except TimeoutError: ok="TIME-OUT"
    print(f"q={q} h={h} n={n}: longest induced path has {len(best)} vertices ({ok}, {cnt} paths)",[V[i] for i in best])
