"""Strict checker for the order-free certificate of D(k); replaces check_tree.py (same mathematics, repaired input validation).
usage: check_tree_v2.py k FILE        (one file may hold several complete trees; prints which roots it excludes)
Sets are multisets of column occurrences.  Facts used about a smallest failing array A (merged columns, zero sum):
 (Z) no proper nonempty part of A sums to 0;  (R) A contains no part H replaceable by one column t with the same sum and nets(t) inside nets(H);
 (S) if f(sum h) > 0 for a part h of A, then A minus h contains a column v with f(v) < 0.
File = JSON lines in the order: top*, root*, (n+ done)+, solved*, replace*.  Any deviation raises Reject with the reason."""
import sys,json,itertools,collections,re,hashlib,time
if not __debug__: raise SystemExit('REFUSED: do not run under python -O')
class Reject(Exception): pass
def need(c,*m):
    if not c: raise Reject(' '.join(map(str,m)))
def isint(x): return type(x) is int
def _bad(s): raise Reject('non-integer number in file: '+s)
def _obj(p):
    d=dict(p); need(len(d)==len(p),'duplicate JSON key'); return d
def parse(l): return json.loads(l,object_pairs_hook=_obj,parse_float=_bad,parse_constant=_bad)
KEYS={'top':{'top','f','why'},'root':{'root','h'},'n':{'n','new','f','kids','why'},'done':{'done'},'solved':{'solved','w'},'replace':{'replace','by','w'}}
PHASE={'top':0,'root':1,'n':2,'done':2,'solved':3,'replace':4}
REASON=re.compile(r'(?:F|[ZRL](?:[1-9][0-9]*))'); EDGE=re.compile(r'[0-9][0-9](?: [0-9][0-9])*')

class Checker:
    def __init__(s,k):
        need(isint(k) and k in(4,6,8),'k must be 4, 6 or 8'); s.k=k
        s.TY=[a+''.join(w) for a,p in(('P',k//2-1),('0',k//2),('Q',k//2+1)) for w in itertools.product('+-',repeat=k) if w.count('+')==p]
        s.V={t:({'P':1,'Q':-1,'0':0}[t[0]],)+tuple(1 if x=='+' else -1 for x in t[1:]) for t in s.TY}
        s.NEG={t:{'P':'Q','Q':'P','0':'0'}[t[0]]+''.join('-' if x=='+' else '+' for x in t[1:]) for t in s.TY}
        s.memo={}; s.lem={}; s.mnets={}; s.headers={}
    def tot(s,h): return tuple(map(sum,zip(*(s.V[t] for t in h)))) if h else (0,)*(s.k+1)
    def cols(s,h,m):
        need(type(h) is list and h and all(type(t) is str and t in s.V for t in h),m,'is not a nonempty list of columns'); return h
    def func(s,f): need(type(f) is list and len(f)==s.k+1 and all(isint(a) for a in f),'functional is not k+1 integers'); return f
    def refine(s,h):  # returns a relabelled copy of h, so equal outputs mean equivalent inputs
        k=s.k; n=len(h); best=None
        def leaf(g,col):
            nonlocal best
            o=sorted(range(k),key=lambda i:col[i]); x=tuple(sorted(t[0]+''.join(t[1+i] for i in o) for t in g))
            if best is None or x<best: best=x
        def go(g,col):
            while True:
                cc=[(t[0],tuple(sorted((col[i],t[1+i]) for i in range(k)))) for t in g]; r={c:i for i,c in enumerate(sorted(set(cc)))}
                new=[(col[i],tuple(sorted((r[cc[j]],g[j][1+i]) for j in range(n)))) for i in range(k)]; q={c:i for i,c in enumerate(sorted(set(new)))}
                new=[q[x] for x in new]; same=len(set(new))==len(set(col)); col=new
                if same: break
            cl=collections.defaultdict(list)
            for i in range(k): cl[col[i]].append(i)
            for c in sorted(cl):
                pats={}
                for i in cl[c]: pats.setdefault(tuple(t[1+i] for t in g),[]).append(i)
                if len(pats)>1:
                    for I in pats.values(): go(g,[2*x+(1 if (x==c and i not in I) else 0) for i,x in enumerate(col)])
                    return
            leaf(g,col)
        go(list(h),[0]*k); go([s.NEG[t] for t in h],[0]*k); return best
    def canon(s,h):
        h=tuple(sorted(h)); r=s.memo.get(h)
        if r is None:
            r=s.refine(h)
            if len(s.memo)>1000000: s.memo.clear()
            s.memo[h]=r
        return r
    def netof(s,E):
        n=collections.Counter()
        for a,b in E: n[min(a,b),max(a,b)]+=1 if a<b else -1
        return frozenset((e,x) for e,x in n.items() if x)
    def nets(s,t):  # all nets of all tilings of the single column t
        r=s.mnets.get(t)
        if r is None:
            v=s.V[t]; up=[i for i in range(1,s.k+1) if v[i]>0]+[0]*(2*(v[0]>0)); dn=[i for i in range(1,s.k+1) if v[i]<0]+[0]*(2*(v[0]<0)); need(len(up)==len(dn),'internal')
            r=s.mnets[t]={s.netof(zip(up,p)) for p in itertools.permutations(dn)}
        return r
    def edges(s,t,w):
        need(type(w) is str and EDGE.fullmatch(w),'malformed edge list',repr(w)); v=s.V[t]; E=[(int(x[0])+1,int(x[1])+1) for x in w.split(' ')]; seen=[a for e in E for a in e]
        need(max(seen)<=s.k and len(set(seen))==len(seen),'edge list repeats a row or leaves the array'); need(all(v[a]>0>v[b] for a,b in E),'edge with wrong signs')
        left=[i for i in range(1,s.k+1) if i not in seen]; need(len(left)==2*abs(v[0]) and all(v[i]==-v[0] for i in left),'edge list does not cover the column')
        return E+[(0,i) if v[0]>0 else (i,0) for i in left]
    def total(s,h,w):
        need(type(w) is list and len(w)==len(h),'witness length'); return s.netof([e for t,x in zip(h,w) for e in s.edges(t,x)])
    def lemma(s,line,x):  # fully checks one witness line; an identical line already checked by this process is not repeated
        d=hashlib.sha256(line.encode()).digest(); r=s.lem.get(d)
        if r: return r
        if 'solved' in x:
            h=s.cols(x['solved'],'solved'); need(not any(s.tot(h)),'solved array has nonzero sum'); need(not s.total(h,x['w']),'solved array: witness has nonzero net'); r=('S',s.canon(h))
        else:
            h=s.cols(x['replace'],'replace'); t=x['by']; s.cols([t],'by'); need(len(h)>1,'replacement not shorter'); need(s.tot(h)==s.V[t],'replacement has another sum')
            need(type(x['w']) is dict,'replacement witness'); need(s.nets(t)<={s.total(h,w) for w in x['w'].values()},'replacement: a net is not matched'); r=('R',s.canon(h))
        if len(s.lem)<1500000: s.lem[d]=r
        return r
    def negs(s,f,h):
        need(sum(a*b for a,b in zip(f,s.tot(h)))>0,'functional is not positive on the set'); return [t for t in s.TY if sum(a*b for a,b in zip(f,s.V[t]))<0]
    def why(s,r,h,v,own,C):
        need(type(r) is str and REASON.fullmatch(r),'malformed reason',repr(r))
        if r=='F': need(not any(s.tot(h+[v])) and s.canon(h+[v]) in C['SOL'],'F reason without solved array'); return
        m=int(r[1:]); need(m<1<<len(h),'reason mask too large'); g=[h[j] for j in range(len(h)) if m>>j&1]+[v]
        if r[0]=='Z': need(len(g)<=len(h) and not any(s.tot(g)),'Z reason is false')
        elif r[0]=='R': need(s.canon(g) in C['REP'],'R reason without a checked replacement')
        else: i=C['ROOT'].get(s.canon(g)); need(i is not None and i<own,'L reason does not name an earlier root')
    def header(s,tops,roots,C):
        ID={};ROOT={}
        for x in roots:
            i=x['root']; need(isint(i) and 0<=i<len(roots),'root ID is not an integer in range:',repr(i)); h=s.cols(x['h'],'root')
            need(len(h)==4,'root does not have four columns'); c=s.canon(h); need(i not in ID,'root ID',i,'declared twice'); need(c not in ROOT,'two root IDs for one set:',ROOT.get(c),i); ID[i]=h; ROOT[c]=i
        need(ID and set(ID)==set(range(len(roots))),'root IDs are not 0..R-1'); C['ID']=ID; C['ROOT']=ROOT
        TOP=set()
        for x in tops: c=s.canon(s.cols(x['top'],'top')); need(c not in TOP,'top set declared twice'); TOP.add(c)
        need(all(s.canon([t]) in TOP for t in s.TY),'a single column is missing from the top list')
        for x in tops:
            h=x['top']; N=s.negs(s.func(x['f']),h); need(type(x['why']) is dict and set(x['why'])<=set(N),'top: reason for a column that needs none')
            for v in N:
                if v in x['why']: s.why(x['why'][v],h,v,-1,C)
                else: c=s.canon(h+[v]); need(c in TOP or c in ROOT,'top: continuation not covered',h,v)
    def swap(s,t,i,j): a=list(t); a[1+i],a[1+j]=a[1+j],a[1+i]; return ''.join(a)
    def tree(s,nodes,own,C):
        k=s.k; need(isint(own) and own in C['ID'],'done: not a declared integer root ID:',repr(own)); need(nodes,'done without an active root')
        st=[(C['ID'][own],frozenset())]
        for x in nodes:
            need(st,'records left over after the tree is complete'); h,ex=st.pop(); need(isint(x['n']) and x['n']==len(h) and x['new']==h[-1],'set record does not match the expected set')
            f=s.func(x['f']); K=x['kids']; W=x['why']; need(type(K) is list and all(type(c) is str and c in s.V for c in K),'kids'); need(type(W) is dict,'why')
            sw=[(i,j) for i in range(k) for j in range(i+1,k) if all(t[1+i]==t[1+j] for t in h) and all(s.swap(t,i,j) in ex for t in ex)]
            e=set(ex); ch=[]
            for c in K:
                need(c not in e,'child already covered'); ch.append((h+[c],frozenset(e))); q=[c]; e.add(c)
                while q:
                    y=q.pop()
                    for i,j in sw:
                        z=s.swap(y,i,j)
                        if z not in e: e.add(z); q.append(z)
            N=s.negs(f,h); need(set(W)<=set(N),'reason for a column that needs none')
            for v in N:
                if v not in e: need(v in W,'continuation without reason or child'); s.why(W[v],h,v,own,C)
            st.extend(reversed(ch))
        need(not st,'tree unfinished: %d sets open'%len(st))
    def check(s,raw):
        """raw bytes of one file -> summary; raises Reject"""
        need(raw.endswith(b'\n'),'file is truncated: last line has no end')
        try: lines=raw.decode('ascii').split('\n')[:-1]
        except UnicodeDecodeError: raise Reject('non-ASCII bytes')
        tops=[];roots=[];trees=[];cur=[];C=dict(SOL=set(),REP=set()); head=[]; phase=0; big=0; nn=0
        for no,l in enumerate(lines,1):
            try:
                try: x=parse(l)
                except ValueError: raise Reject('not valid JSON')
                need(type(x) is dict,'not a record'); kd=[t for t in KEYS if t in x]; need(len(kd)==1 and set(x)==KEYS[kd[0]],'unknown or malformed record kind'); kd=kd[0]
                need(PHASE[kd]>=phase,kd,'record out of order'); phase=PHASE[kd]
                if kd=='top': tops.append(x); head.append(l)
                elif kd=='root': roots.append(x); head.append(l)
                elif kd=='n': cur.append(x); nn+=1
                elif kd=='done': trees.append((x['done'],cur)); cur=[]
                else: t,c=s.lemma(l,x); C['SOL' if t=='S' else 'REP'].add(c)
            except Reject as e: raise Reject('line %d: %s'%(no,e))
        need(trees or cur,'no tree in file'); need(not cur,'truncated or unfinished: set records without a done line')
        hh=hashlib.sha256('\n'.join(head).encode()).hexdigest(); s.header(tops,roots,C); done=set()
        for own,nodes in trees:
            try: s.tree(nodes,own,C)
            except Reject as e: raise Reject('tree of root %r: %s'%(own,e))
            need(own not in done,'root',own,'completed twice'); done.add(own); big=max([big]+[x['n'] for x in nodes])
        return dict(done=sorted(done),roots=len(roots),tops=len(tops),sets=nn,largest=big,solved=len(C['SOL']),replace=len(C['REP']),head=hh)
if __name__=='__main__':
    if len(sys.argv)!=3: raise SystemExit(__doc__)
    t=time.time(); k=int(sys.argv[1])
    try: r=Checker(k).check(open(sys.argv[2],'rb').read())
    except Reject as e: print('REJECTED:',e); sys.exit(1)
    full=r['done']==list(range(r['roots'])); print(json.dumps(r)); print('%.1fs %s'%(time.time()-t,'=> D(%d) VERIFIED for all n'%k if full else 'PARTIAL: %d of %d roots excluded'%(len(r['done']),r['roots']))); sys.exit(0 if full else 2)
