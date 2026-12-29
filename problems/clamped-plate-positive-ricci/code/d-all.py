"""Job D: whole static lemma for one integer n: chart C, chart A, chart B in dyadic y-slabs up to Y(n).  usage: d-all.py n [procs] [seconds per slab]"""
import sys,subprocess,time; sys.dont_write_bytecode=True
from math import sqrt
from concurrent.futures import ThreadPoolExecutor
n=int(sys.argv[1]); procs=int(sys.argv[2]) if len(sys.argv)>2 else 4; sec=sys.argv[3] if len(sys.argv)>3 else '50'; Y=n+1.
while (1-n/Y)/(n+2)<=1.01*(n/Y+sqrt((1+n/Y)/Y)): Y*=1.001            # for y>=Y: R1>=r0 sin t contradicts a>0 (roundD-notes.md)
x0=.05 if n<=40 else .02
jobs=[['d-chartC.py',n,n,x0],['d-box2.py',n,n,'A',0,1,0,2,sec,x0,1]]; y=2.
if n>=12: jobs+=[['d-box2.py',n,n,'A',0,1,2,n/6,sec,0,1]]; y=n/6      # chart A further out; range asserted in box0
while y<Y: z=min(Y,y*2**.5 if n>8 else y*1.6); jobs+=[['d-box2.py',n,n,'B',0,1,y,z,sec,0,1]]; y=z
f=lambda j:subprocess.run([sys.executable,*map(str,j)],stdout=subprocess.PIPE,text=True,check=True).stdout
t=time.time()
with ThreadPoolExecutor(procs) as p: out=''.join(p.map(f,jobs))
L=[l for l in out.splitlines() if 'evaluated' in l]; ev=sum(int(l.split('evaluated ')[1].split()[0]) for l in L); done=all('COMPLETE' in l for l in L) and len(L)==len(jobs)+2
print(f"n={n} Y={Y:.1f} parts {len(L)} boxes evaluated {ev} wall {time.time()-t:.0f}s ->",'ALL COMPLETE' if done else 'NOT COMPLETE')
for l in L:
    if 'COMPLETE' not in l: print('   ',l)
if not done: raise SystemExit('incomplete certificate')
