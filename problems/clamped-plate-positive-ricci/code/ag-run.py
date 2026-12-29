"""Job AG: runs the certificate in short chunks, one subprocess each, and appends each result line to ag-log-<n>-<part>.txt; chunks already in the log are skipped.
usage: ag-run.py seconds job [job ...]    job = part:n, part in T (ag-box.py), c (aa-cstar.py), k (aa-cap.py), f (aa-first.py). Stops starting new chunks after the given seconds. 'ag-run.py list' prints all chunks."""
import sys,os,subprocess,time,numpy as np
END={7:1.43,8:1.415,9:1.4,10:1.39,11:1.386,12:1.389}; CAP={7:732,8:724,9:716,10:711,11:709,12:711}      # ends in zR; for the caps in 512ths
TS={7:'1,.3,1.25,.3,1.3,.34,1.35,.6,1.39,.71,1.44,.8',8:'1,.3,1.259,.3,1.311,.52,1.363,.694,1.415,.816',9:'1,.3,1.253,.3,1.304,.56,1.354,.716,1.405,.836',10:'1,.3,1.25,.3,1.3,.6,1.35,.751,1.4,.854',11:'1,.3,1.244,.3,1.2925,.639,1.341,.766,1.39,.874',12:'1,.3,1.2,.3,1.25,.44,1.294,.674,1.343,.804,1.392,.905'}
Z=[({},.001),(dict(AGNM='64',AGPH='.05',AGT1='.8',AGT2='.05'),.0005),(dict(AGNM='64',AGPH='.05',AGT1='.8',AGT2='.05'),.00025),(dict(AGNM='128',AGPH='.03',AGT1='.9',AGT2='.02'),.0001)]
BR={7:[1,1.39,1.42,9],8:[1,1.36,1.395,9],9:[1,1.34,1.38,9],10:[1,1.32,1.37,1.387],11:[1,1.31,1.36,1.38],12:[1,1.29,1.36,1.38]}   # where each setting of Z starts
def chunks(part,n):
    if part=='f': return [(['aa-first.py'],{})]
    o=[]
    if part=='T':
        b=[min(x,END[n]) for x in BR[n]]+[END[n]]
        for (env,w),x,y in zip(Z,b[:-1],b[1:]):
            if y-x<1e-9: continue
            if n>=11 and w==.001: w=.00075
            m=int(np.ceil((y-x)/w/40-1e-9)); g=np.round(np.linspace(x,y,m+1),5); o+=[(['ag-box.py',f'{p}',f'{q}',str(int(np.ceil((q-p)/w-1e-6)))],env) for p,q in zip(g[:-1],g[1:])]
    if part=='c':
        lo=[(1,1.065,.001,300,-1.2),(1.06,1.19,.002,300,0) if n==7 else (1.06,1.19,.001,300,0),(1.18,1.26,.001,300,1)]+([(1.18,1.22,.0005,300,1),(1.22,1.26,.0005,300,1)] if n==12 else [])
        for x,y,w,nc,cs in lo+([(1.25,1.34,.001,600,2),(1.34,END[n],.0005,900,2)] if n<=10 else [(1.25,1.3,.0005,300,4),(1.3,1.34,.0005,600,4),(1.34,1.365,.0005,900,4),(1.365,END[n],.0004,900,4)]):   # n=10: one chunk only reaches -3.72, used as >= -4
            m=int(np.ceil((y-x)/w*nc/30000-1e-9)); g=np.round(np.linspace(x,y,m+1),5); o+=[(['aa-cstar.py',f'{p}',f'{q}',str(int(np.ceil((q-p)/w-1e-6))),str(nc),str(cs)],{}) for p,q in zip(g[:-1],g[1:])]
    if part=='k':
        for i,j,s,d,p0,cs in (*(((512,528,1,16,'.2','-1.2'),(528,544,2,16,'.2','-1.2')) if n>=10 else ((512,544,2,16,'.2','-1.2'),)),(544,608,4,64,'.2','0'),(608,640,4,32,'.2','1'),(640,CAP[n],8,48,'.15','4' if n>=10 else '2')):
            for a in range(i,j,d): o.append((['aa-cap.py',str(a),str(min(a+d,j)),str(s),'512',p0,cs],{}))
    return o
if __name__=='__main__':
    if sys.argv[1]=='list':
        for n in range(7,13):
            for p in 'fTck': print(n,p,len(chunks(p,n)),[c[0][1:4] for c in chunks(p,n)][-3:])
        sys.exit()
    t0=time.time()
    for job in sys.argv[2:]:
        p,n=job.split(':'); n=int(n); log=f'ag-log-{n}-{p}.txt'; old=open(log).read() if os.path.exists(log) else ''
        for a,env in chunks(p,n):
            tag='# '+' '.join(a)+' '+' '.join(f'{k}={v}' for k,v in env.items())
            if tag+'\n' in old: continue
            if time.time()-t0>float(sys.argv[1]): print('budget reached before',job,tag); sys.exit()
            q=time.time(); r=subprocess.run([sys.executable,'-B']+a,env={**os.environ,**env,'AAN':str(n),'AAT':TS[n],'OMP_NUM_THREADS':'1','OPENBLAS_NUM_THREADS':'1'},capture_output=True,text=True); out=r.stdout.strip() or 'ERROR '+r.stderr.strip()[-300:]
            open(log,'a').write(tag+'\n'+out+f'\n# {time.time()-q:.0f}s\n'); bad=[l for l in out.splitlines() if 'ERROR' in l or l.startswith('OPEN') or l.endswith('OPEN') or (p=='T' and not l.endswith('COMPLETE')) or (p=='f' and not l.endswith('True'))]
            if bad: print(job,tag,'->',bad[0][:300],flush=True)
    print('done',round(time.time()-t0),'s')
