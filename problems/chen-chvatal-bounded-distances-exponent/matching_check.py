"""Test of the matching lemma (CC-EXT-PROOF.md, Lemma 3) and its private-line statement. Line counts and privacy are
checked on the all-red and all-purple families; exhaustive mode also enumerates other types and skips their line counts.
Families of Q disjoint pairs of length L; every two pairs are related red, purple or green
(the only options when diameter <= 2L); integer distances. Usage: matching_check.py MODE L Q [trials seed]"""
import sys, itertools, random
def opts(L):
    o=[]
    for y in range(1,L+1):                      # red: near distance y, far L+y
        o+= [('R',(y,L+y,L+y,y)),('R',(L+y,y,y,L+y))]
    for x in range(1,L):                        # purple
        o.append(('P',(x,L-x,L-x,x)))
    for v in range(1,L):                        # green: interlaced p q p' q'
        base={(0,0):v,(1,0):L-v,(1,1):v,(0,1):L+v}   # (end of i, end of j)
        for fi in (0,1):
            for fj in (0,1):
                o.append(('G',tuple(base[(a^fi,b^fj)] for a in(0,1) for b in(0,1))))
    return o
def d3ok(L,ij,ir,jr):
    # ij etc: 4-tuples indexed 2*end_first+end_second
    for a in(0,1):
        for b in(0,1):
            x=ij[2*a+b]
            for c in(0,1):
                u=ir[2*a+c]; v=jr[2*b+c]
                if x>u+v or u>x+v or v>x+u: return False
    return True
def analyse(L,Q,M):
    P=[(i,e) for i in range(Q) for e in(0,1)]
    def d(p,q):
        if p==q: return 0
        if p[0]==q[0]: return L
        return M[p[0],q[0]][2*p[1]+q[1]] if p[0]<q[0] else M[q[0],p[0]][2*q[1]+p[1]]
    D=[[d(p,q) for q in P] for p in P]; n=2*Q; owner={}; lines=set()
    for a in range(n):
        for b in range(a):
            s=0
            for c in range(n):
                x,y,z=D[a][b],D[a][c],D[b][c]
                if c in(a,b) or x==y+z or y==x+z or z==x+y: s|=1<<c
            lines.add(s)
            if a//2!=b//2: owner.setdefault(s,set()).add((b//2,a//2))
            else: assert s==(1<<n)-1
    private=set()
    for s,o in owner.items():
        if len(o)==1: private|=o
    return len(lines),len(private)==Q*(Q-1)//2
def run(L,Q,rnd=None,trials=0):
    O=opts(L); idx=range(len(O)); sw=lambda t:(t[0],t[2],t[1],t[3])
    comp={}
    def third(a,b):   # options for jr given ij=a, ir=b
        if (a,b) not in comp: comp[a,b]=[c for c in idx if d3ok(L,O[a][1],O[b][1],O[c][1])]
        return comp[a,b]
    cnt={'R':0,'P':0,'G':0,'mixed':0}; bad=0; minl=10**9
    def leaf(M):
        nonlocal bad,minl
        kinds={O[c][0] for c in M.values()}
        k=kinds.pop() if len(kinds)==1 else 'mixed'
        cnt[k]+=1
        if k in 'RP':
            l,ok=analyse(L,Q,{e:O[c][1] for e,c in M.items()})
            minl=min(minl,l)
            if l<Q*(Q-1)//2 or not ok: bad+=1; print('FAIL',L,Q,M,l,ok)
    order=[(i,j) for j in range(Q) for i in range(j)]
    def rec(t,M):
        if t==len(order): leaf(M); return True
        i,j=order[t]
        c=[c for c in idx] if i==0 else third(M[0,i],M[0,j])
        c=[x for x in c if all(d3ok(L,O[M[h,i]][1],O[M[h,j]][1],O[x][1]) for h in range(1,i))]
        if rnd:
            rnd.shuffle(c); c=c[:2]
        for x in c:
            M[i,j]=x; r=rec(t+1,M); del M[i,j]
            if rnd and r: return True
        return False
    if rnd:
        kinds='RP'
        full=O
        for t in range(trials):
            k=kinds[t%2]; keep=[o for o in full if o[0]==k]
            if not keep: continue
            O=keep; idx=range(len(O)); comp={}
            if t%4>1: # restrict lengths to few values, makes coincidences likely
                sub=rnd.sample(range(len(O)),min(len(O),rnd.choice([2,3,4]))); idx=sub
            rec(0,{})
    else: rec(0,{})
    print(f'L={L} Q={Q} counts={cnt} min lines={minl} need={Q*(Q-1)//2} failures={bad}',flush=True)
mode,L,Q=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
if mode=='all': run(L,Q)
else: run(L,Q,random.Random(int(sys.argv[5])),int(sys.argv[4]))
