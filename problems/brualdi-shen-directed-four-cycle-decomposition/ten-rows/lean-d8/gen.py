"""Turn the certificate files into Lean modules for Checker.lean.  usage: gen.py OUTDIR CERTDIR[:CERTDIR2] table|ROOT...   or: gen.py final OUTDIR ENTRIES
Nothing here is trusted: the Lean checker rechecks every record and every relabelling hint.
Table entries: roots 0..258, then the top sets, three columns first. Entry e uses only entries < e."""
import sys,gzip,json,os,collections,hashlib
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
import check_tree_v2 as ct
PIECE=int(os.environ.get('D8_PIECE','8000'))       # records per Lean theorem
class C(ct.Checker):
    def __init__(s,k): super().__init__(k); s.m2={}
    def canon2(s,h):
        "canonical copy of h, with the row order and sign that produce it"
        h=tuple(sorted(h)); r=s.m2.get(h)
        if r is None:
            r=s.search(h)
            if len(s.m2)>500000: s.m2.clear()
            s.m2[h]=r
        return r
    def search(s,h):
        k=8;n=len(h);best=None
        def leaf(g,col,e):
            nonlocal best
            o=sorted(range(k),key=lambda i:col[i]); x=tuple(sorted(t[0]+''.join(t[1+i] for i in o) for t in g))
            if best is None or x<best[0]: best=(x,o,e)
        def go(g,col,e):
            while True:
                cc=[(t[0],tuple(sorted((col[i],t[1+i]) for i in range(k)))) for t in g]; r={c:i for i,c in enumerate(sorted(set(cc)))}
                rr=[r[c] for c in cc]
                new=[(col[i],tuple(sorted((rr[j],g[j][1+i]) for j in range(n)))) for i in range(k)]; q={c:i for i,c in enumerate(sorted(set(new)))}
                new=[q[x] for x in new]; same=len(set(new))==len(set(col)); col=new
                if same: break
            cl=collections.defaultdict(list)
            for i in range(k): cl[col[i]].append(i)
            for c in sorted(cl):
                pats={}
                for i in cl[c]: pats.setdefault(tuple(t[1+i] for t in g),[]).append(i)
                if len(pats)>1:
                    for I in pats.values(): go(g,[2*x+(1 if (x==c and i not in I) else 0) for i,x in enumerate(col)],e)
                    return
            leaf(g,col,e)
        go(list(h),[0]*k,0); go([s.NEG[t] for t in h],[0]*k,1); return best
s=C(8)
MASK={t:sum(1<<i for i in range(8) if t[1+i]=='+') for t in s.TY}
ORDER=sorted(s.TY,key=lambda t:[t[1+i]!='+' for i in range(8)])      # order in which `negs` lists the columns
def hint(g,target):
    "row order and sign taking the set g to a set with canonical data `target`"
    c1,o1,e1=s.canon2(g); c2,o2,e2=target; assert c1==c2
    p=0
    for i in range(8): p|=o1[i]<<(3*o2[i])
    return p,e1^e2
word=lambda kind,m,idx,p,e: kind+4*(e+2*(p+(1<<24)*(idx+(1<<17)*m)))
lst=lambda h:'['+','.join(str(MASK[t]) for t in h)+']'
def negs(f):
    v=[2*f[1+i]-f[0] for i in range(8)]
    return v,[t for t in ORDER if sum(a if t[1+i]=='+' else -a for i,a in enumerate(v))<0]
def read(path):
    "everything except the node records, which are only counted (they are streamed by `nodes`)"
    d=collections.defaultdict(list); d['count']=0
    for l in gzip.open(path,'rt'):
        if l.startswith('{"n":'): d['count']+=1; continue
        x=json.loads(l)
        for k in ('top','root','done','solved','replace'):
            if k in x: d[k].append(x); break
    return d
def table(d):
    roots=[x['h'] for x in sorted(d['root'],key=lambda x:x['root'])]; tops=sorted(d['top'],key=lambda x:-len(x['top']))
    T=roots+[x['top'] for x in tops]; idx={s.canon2(h)[0]:(i,s.canon2(h)) for i,h in enumerate(T)}; assert len(idx)==len(T)
    return roots,tops,T,idx
def nodes(path):
    for l in gzip.open(path,'rt'):
        if l.startswith('{"n":'): yield json.loads(l)
class Lemmas:
    def __init__(l,d):
        l.src={}; l.used={}
        for kind in ('replace','solved'):
            for x in d[kind]: c=s.canon2(x[kind]); l.src.setdefault((kind,c[0]),(c,x))
    def ref(l,kind,g):
        k=(kind,s.canon2(g)[0]); i=l.used.setdefault(k,len(l.used)); return (i,)+hint(g,l.src[k][0])
    def text(l):
        out=[]
        for (kind,_) ,_i in sorted(l.used.items(),key=lambda kv:kv[1]):
            x=l.src[(kind,_)][1]; h=x[kind]; W=x['w'].values() if kind=='replace' else [x['w']]
            def targets(t,w):
                E=collections.defaultdict(list)
                for a,b in s.edges(t,w): E[(a-1)%9].append((b-1)%9)
                return ' '.join(str(b) for a in sorted(E) for b in E[a])       # row order of `up`: 0..7, then 8 twice
            out.append('%s|%s|%s'%(' '.join(str(MASK[t]) for t in h),MASK[x['by']] if kind=='replace' else '',
                '/'.join('!'.join(targets(t,w) for t,w in zip(h,ws)) for ws in W)))
        return ';'.join(out)
def record(h,ex,x,L,idx,own):
    "one node: the text of its record and its children"
    v,N=negs(x['f']); K=x.get('kids',[]); W=x['why']; e=set(ex); ch=[]
    sw=[(i,j) for i in range(8) for j in range(i+1,8) if all(t[1+i]==t[1+j] for t in h) and all(s.swap(t,i,j) in ex for t in ex)] if K else []
    for c in K:
        ch.append((h+[c],frozenset(e))); q=[c]; e.add(c)
        while q:
            y=q.pop()
            for i,j in sw:
                z=s.swap(y,i,j)
                if z not in e: e.add(z); q.append(z)
    ws=[]; full=(1<<len(h))-1
    for t in N:
        if t in e: continue
        r=W.get(t)
        if r is None: i,c=idx[s.canon2(h+[t])[0]]; assert i<own; ws.append(word(2,full,i,*hint(h+[t],c))); continue   # top sets only
        if r=='F': ws.append(word(1,full,*L.ref('solved',h+[t]))); continue
        m=int(r[1:]); g=[h[j] for j in range(len(h)) if m>>j&1]+[t]
        if r[0]=='Z': ws.append(word(0,m,0,0,0))
        elif r[0]=='R': ws.append(word(1,m,*L.ref('replace',g)))
        else: i,c=idx[s.canon2(g)[0]]; assert i<own; ws.append(word(2,m,i,*hint(g,c)))
    return '%s|%s|%s'%(' '.join(map(str,v)),' '.join(str(MASK[c]) for c in K),' '.join(map(str,ws))),ch
def stack(st): return '['+', '.join('(%s, %d)'%(lst(h),sum(1<<MASK[c] for c in ex)) for h,ex in reversed(st))+']'
HEAD='import Table\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace D8\n'
def write(out,name,txt):
    with open(os.path.join(out,name+'.lean.tmp'),'w') as f: f.write(txt)
    os.replace(os.path.join(out,name+'.lean.tmp'),os.path.join(out,name+'.lean'))
def tree(out,own,start,n,nodes,d,idx):
    "modules E<own>L (lemmas) and E<own>P<k> (pieces)"
    L=Lemmas(d); st=[(start,frozenset())]; k=0; j=0; nodes=iter(nodes); s0=stack(st)
    while j<n:
        rec=[]
        while j<n and len(rec)<PIECE:
            h,ex=st.pop(); x=next(nodes); j+=1
            assert 'n' not in x or (x['n']==len(h) and x['new']==h[-1])
            r,ch=record(h,ex,x,L,idx,own); rec.append(r); st.extend(reversed(ch))
        s1=stack(st)
        write(out,'E%dP%d'%(own,k),HEAD.replace('import Table\n','import Table\nimport E%dL\n'%own)+
            'def b%d_%d : String := "%s"\ndef s%d_%d : List (List Nat × Nat) := %s\ndef t%d_%d : List (List Nat × Nat) := %s\n'%(own,k,';'.join(rec),own,k,s0,own,k,s1)+
            'theorem p%d_%d : checkPiece T (lemParts L%d) %d s%d_%d t%d_%d (parseNodes b%d_%d) = true := by native_decide\nend D8\n'%((own,k,own,own)+(own,k)*3))
        s0=s1; k+=1
    assert not st,'tree unfinished'
    write(out,'E%dL'%own,HEAD+'def L%d : List Lem := parseLems "%s"\ntheorem l%d : L%d.all checkLem = true := by native_decide\nend D8\n'%(own,L.text(),own,own))
    with open(os.path.join(out,'E%d.done'%own),'w') as f: f.write('%d\n'%k)       # marker: number of pieces, all files written
    print(json.dumps(dict(entry=own,pieces=k,records=n,lemmas=len(L.used))),flush=True)
def main():
    out,dirs,what=sys.argv[1],sys.argv[2].split(':'),sys.argv[3:]
    find=lambda i: next(p for p in (os.path.join(q,'root_%d.jsonl.gz'%i) for q in dirs) if os.path.exists(p))
    head=None
    for w in what:
        if w=='table':
            d=read(find(0)); roots,tops,T,idx=table(d)
            sg=[]
            for t in s.TY:
                i,c=idx[s.canon2([t])[0]]; p,e=hint([t],c); sg.append((i,p,e))
            sg=sorted(set(sg))
            write(out,'Table','import Checker\nnamespace D8\n/-- entries 0..%d: the roots; then the top sets -/\ndef T : Array (List Nat) := #[%s]\ndef W : List (Nat × Nat × Nat) := [%s]\ntheorem singles_ok : checkSingles T W = true := by native_decide\nend D8\n'%(len(roots)-1,',\n '.join(map(lst,T)),', '.join(map(str,sg))))
            for j,x in enumerate(tops):
                tree(out,len(roots)+j,x['top'],1,[x],d,idx)
        else:
            i=int(w); d=read(find(i)); roots,tops,T,idx=table(d); (dn,)=d['done']; assert dn['done']==i
            h=hashlib.sha256(json.dumps([d['top'],d['root']]).encode()).hexdigest(); assert head in (None,h); head=h
            tree(out,i,roots[i],d['count'],nodes(find(i)),d,idx)
def final(out,entries):
    "the assembly: one theorem per table entry, in order"
    A=['import Matrix','import Lift','import Table']+['import E%dP%d'%(e,k) for e in range(entries) for k in range(int(open(os.path.join(out,'E%d.done'%e)).read()))]
    A+=['set_option maxRecDepth 100000','namespace D8','theorem a0 : AllRef T 0 := allRef_zero T']
    for e in range(entries):
        n=int(open(os.path.join(out,'E%d.done'%e)).read()); p='(by intro s hs; exact absurd hs List.not_mem_nil)'
        for k in reversed(range(n)): p='(piece_sound p%d_%d a%d (lems_sound l%d) %s)'%(e,k,e,e,p)
        A.append('theorem a%d : AllRef T %d := allRef_succ (own := %d) rfl a%d %s'%(e+1,e+1,e,e,p))
    assert entries==291
    A+=['theorem core : Core := core_of_table singles_ok (by exact a%d)'%entries,
        '/-- D(8), for every width. -/','theorem D8_holds : StatementD8 := statementD8_of_core core',
        '/-- Every Eulerian orientation of K_{10,n} splits into directed 4-cycles, for every n. -/',
        'theorem sizeTen : OMA.S_brualdi_shen_directed_four_cycle_decomposition.SizeTen :=',
        '  OMA.S_brualdi_shen_directed_four_cycle_decomposition.sizeTen_of_D8 D8_holds','end D8',
        '#check (D8.D8_holds : StatementD8)','#print axioms D8.D8_holds','#print axioms D8.sizeTen']
    write(out,'Final',chr(10).join(A)+chr(10))
if __name__=='__main__':
    if sys.argv[1]=='final': final(sys.argv[2],int(sys.argv[3]))
    else: main()
