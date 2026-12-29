"""Job M: G2 > 0 for one integer n, whole range: chart C (xi<=x0,y<=2), chart A (xi>=x0,y<=2; on to n/6 if n>=12), chart B in y-slabs up to Y(n).
A slab that does not finish in time is halved in y and both halves are run again, so nothing is skipped; the parts are checked to tile [2,Y].
usage: m-all.py n [procs] [seconds per part] [slab ratio]   appends the parts to m-log-n.txt in the current folder; finished parts are reused"""
import sys,subprocess,time,os; sys.dont_write_bytecode=True
from math import sqrt
from concurrent.futures import ThreadPoolExecutor
n=int(sys.argv[1]); procs=int(sys.argv[2]) if len(sys.argv)>2 else 4; sec=int(sys.argv[3]) if len(sys.argv)>3 else 60; rat=float(sys.argv[4]) if len(sys.argv)>4 else 1.1
budget=float(sys.argv[5]) if len(sys.argv)>5 else 1e9; here=os.path.dirname(os.path.abspath(__file__)); Y=n+1.
while (1-n/Y)/(n+2)<=1.01*(n/Y+sqrt((1+n/Y)/Y)): Y*=1.001            # y>=Y: R1>=r0 sin t contradicts a>0 (roundD-notes.md, section 2)
x0=.05; log=f'm-log-{n}.txt'; done={}
if os.path.exists(log):
    for l in open(log): k,ev,c=l.rstrip('\n').split('|')[:3]; done[k]=int(ev) if c=='COMPLETE' else done.get(k)
t0=time.time()
def part(j):                                                        # returns (ok, evaluated)
    k=' '.join(map(str,j))
    if done.get(k): return [(j,done[k])]
    if time.time()-t0>budget: return [(j,None)]
    o=subprocess.run([sys.executable,os.path.join(here,j[0]),*map(str,j[1:])],stdout=subprocess.PIPE,text=True,check=True).stdout; L=[l for l in o.splitlines() if 'evaluated' in l]
    ev=sum(int(l.split('evaluated ')[1].split()[0]) for l in L); ok=len(L)==(2 if j[0]=='m-chartC.py' else 1) and all('COMPLETE' in l for l in L)
    open(log,'a').write(f"{k}|{ev}|{'COMPLETE' if ok else 'OPEN'}\n")
    if ok: return [(j,ev)]
    if j[0]=='m-chartC.py': return [(j,None)]
    a,b=j[6],j[7]; m=(a+b)/2; return part(j[:7]+[m]+j[8:])+part(j[:6]+[m]+j[7:])
jobs=[['m-chartC.py',n,n,x0],['m-box.py',n,n,'A',0,1,0.,2.,sec,x0,1]]; y=2.
if n>=12: jobs+=[['m-box.py',n,n,'A',0,1,2.,n/6,sec,0,1]]; y=n/6
while y<Y: z=min(Y,y*rat); jobs.append(['m-box.py',n,n,'B',0,1,y,z,sec,0,1]); y=z
with ThreadPoolExecutor(procs) as p: R=[r for q in p.map(part,jobs) for r in q]
B=sorted((j[6],j[7]) for j,e in R if j[0]=='m-box.py'); tile=B[0][0]==0 and B[-1][1]==Y and all(u[1]==v[0] for u,v in zip(B,B[1:])); bad=[j for j,e in R if e is None]
print(f"n={n} Y={Y:.2f} parts {len(R)} boxes {sum(e or 0 for _,e in R)} wall {time.time()-t0:.0f}s tiling {tile} ->",'ALL COMPLETE' if tile and not bad else f'NOT COMPLETE, open parts {len(bad)}')
if bad or not tile: raise SystemExit('incomplete certificate')
