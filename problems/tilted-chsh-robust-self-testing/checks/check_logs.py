"""Reads raw logs: every shard must say LEFT 0 and the shard ranges must tile the third coordinate of each chart."""
import re,glob
from plan_boxes import DOM,HP
R={}
for f in glob.glob('logs/*.log.txt'):
    for l in open(f):
        m=re.match(r'RESULT (\w) (\w+) gamma/third in \[(\S+), (\S+)\] LEFT (\d+)',l)
        if m: assert m[5]=='0',(f,l); R.setdefault((m[1],m[2]),set()).add((float(m[3]),float(m[4])))
want={('F',c):[tuple(map(float,DOM[c][2]))] for c in DOM}; want.update({('H',c):[(float(HP[c][0][2][0]),float(HP[c][-1][2][1]))] for c in HP if HP[c]})
for k,[(a,b)] in want.items():
    s=sorted(R[k]); assert s[0][0]==a and s[-1][1]==b and all(x[1]==y[0] for x,y in zip(s,s[1:])),(k,s); print(k,'covers',(a,b),'in',len(s),'shards, all LEFT 0')
s=open('logs/schur.log.txt').read(); assert s.count('LEFT 0 ')==2 and 'P2' in s and 'P3' in s; assert 'TAIL OK' in open('run_tail.log.txt').read(); print('schur P2,P3 LEFT 0; tail OK; ALL PIECES PROVED')
n=sum(int(re.search(r'proved (\d+)',l)[1]) for f in glob.glob('logs/*.log.txt') for l in open(f) if 'proved' in l); print('boxes certified',n)
