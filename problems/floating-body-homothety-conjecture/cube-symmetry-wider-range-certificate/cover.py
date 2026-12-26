# reads the output files and checks that accepted closed cells cover [296/1000, 500/1000]
import re,glob
c=sorted((int(a),int(b),f) for f in glob.glob('out/[pq]*.out') for a,b in re.findall(r'\[(\d+)/1000,(\d+)/1000\] PROVED',open(f).read()))
x=296
while x<500:
    n=max((b for a,b,_ in c if a<=x<b),default=None);assert n,('gap at',x);x=n
print('accepted cells',len(c),'cover [.296,.500]')
