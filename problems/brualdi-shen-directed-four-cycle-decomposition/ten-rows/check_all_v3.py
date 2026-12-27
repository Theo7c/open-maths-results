"""Driver for D(8): applies check_tree_v2.py to one file per root, DIR/root_<i>.jsonl.gz (or .jsonl), i = 0..258.
usage: check_all_v3.py DIR [--budget SECONDS] [--only i,j,...]
Says D(8) only if: exactly the files 0..258 are there, each holds exactly one nonempty completed tree with its own ID, all top/root lines are identical,
the 259 roots are distinct four-column sets, and every record of every file passed.  Every passing root is checked in this invocation; there is no resume from saved results (v2 had one, and it trusted the file)."""
import sys,os,gzip,hashlib,time,re,argparse
if not __debug__: raise SystemExit('REFUSED: do not run under python -O')
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
import check_tree_v2 as ct
K=8; N=259; sha=lambda b: hashlib.sha256(b).hexdigest()
PROG={f:sha(open(os.path.join(HERE,f),'rb').read()) for f in('check_tree_v2.py','check_all_v3.py')}
def one(C,p,i,head):
    data=open(p,'rb').read()
    try: raw=gzip.decompress(data) if p.endswith('.gz') else data
    except Exception as e: raise ct.Reject('compressed file damaged or truncated: %r'%e)
    r=C.check(raw)
    ct.need(r['done']==[i],'file named root %d completes roots %s'%(i,r['done'])); ct.need(r['roots']==N,'%d roots declared, not %d'%(r['roots'],N)); ct.need(r['sets']>0,'empty tree')
    ct.need(head is None or r['head']==head,'top/root lines differ from the other files: %s, expected %s'%(r['head'][:16],(head or '')[:16]))
    r['sha_content']=sha(raw); return r
def main(argv):
    a=argparse.ArgumentParser(); a.add_argument('dir'); a.add_argument('--budget',type=float,default=1e9); a.add_argument('--only'); a=a.parse_args(argv)
    files={};bad=[];T=time.time();good={};head=None;stopped=False
    for f in sorted(os.listdir(a.dir)):
        m=re.fullmatch(r'root_(0|[1-9][0-9]*)\.jsonl(\.gz)?',f)
        if not m: 
            if f.startswith('root_'): bad.append((f,'unexpected file name'))
        elif int(m[1])>=N: bad.append((f,'root number out of range'))
        elif int(m[1]) in files: bad.append((f,'root %s is given by two files'%m[1]))
        else: files[int(m[1])]=f
    C=ct.Checker(K)
    for i in ([int(x) for x in a.only.split(',')] if a.only else range(N)):
        if i not in files: bad.append(('root %d'%i,'missing')); continue
        p=os.path.join(a.dir,files[i]); fh=sha(open(p,'rb').read())
        if time.time()-T>a.budget: stopped=True; break
        t=time.time(); r=dict(root=i,file=files[i],sha_file=fh,prog=PROG)
        try: r.update(one(C,p,i,head),ok=True); head=r['head']; good[i]=r
        except ct.Reject as e: r.update(ok=False,reason=str(e)); bad.append((files[i],str(e)))
    for f,w in bad: print('REJECTED',f,'-',w)
    print('passed %d of %d roots; %d sets, largest %d; top/root hash %s; %.0fs'%(len(good),N,sum(x['sets'] for x in good.values()),max([x['largest'] for x in good.values()] or [0]),head,time.time()-T)); print('programs',PROG)
    if stopped: print('INCOMPLETE: time budget used'); return 2
    if not bad and sorted(d for x in good.values() for d in x['done'])==list(range(N)) and len({x['head'] for x in good.values()})==1: print('ALL 259 ROOTS PASS => D(8) VERIFIED for all n'); return 0
    print('D(8) NOT ESTABLISHED'); return 1
if __name__=='__main__': sys.exit(main(sys.argv[1:]))
