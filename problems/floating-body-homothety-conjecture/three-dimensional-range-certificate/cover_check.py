import re,glob
I=[]
for f in glob.glob("out/c*.out"):
    t=open(f).read(); m=re.search(r"^lam \[(\d+),(\d+)\]/1000: COVERED",t,re.M)
    if m and len(re.findall(r"^  D \[.*\] bad 0 ",t,re.M))==13: I.append((int(m[1]),int(m[2])))
I.sort(); e=I[0][0]
for a,b in I:
    assert a<=e,("GAP",e,a)
    e=max(e,b)
print(len(I),"blocks, union from",I[0][0],"to",e,"/1000")
