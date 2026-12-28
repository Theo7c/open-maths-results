"""Checks Lemma 3: B1=+C_{q^(A+c_i)} (c_i>=1, A=max a_i), Z1=+<q^(A+c_i-a_i) e_i>. Points of Z1 fixed by all
invertible 1+phi, phi in Hom(B1,Z1), are exactly q^A B1 = +C_{q^c_i}. phi enumerated on elementary homs, plus all homs when few."""
import itertools
def run(q,a,c):
    A=max(a); n=len(a); o=[q**(A+x) for x in c]; h=[q**(A+x-y) for x,y in zip(c,a)]
    Z=list(itertools.product(*[range(0,o[i],h[i]) for i in range(n)]))
    B=list(itertools.product(*map(range,o)))
    def ordd(z): 
        k=1
        while any(k*z[i]%o[i] for i in range(n)): k*=q
        return k
    imgs=[[z for z in Z if o[i]%ordd(z)==0] for i in range(n)]
    tot=1
    for x in imgs: tot*=len(x)
    zero=(0,)*n
    H=itertools.product(*imgs) if tot<=3000 else (tuple(z if k==i else zero for k in range(n)) for i in range(n) for z in imgs[i])
    fixed=set(Z)
    for ph in H:
        f=lambda b:tuple((b[j]+sum(b[i]*ph[i][j] for i in range(n)))%o[j] for j in range(n))
        soc=[tuple(e*o[i]//q for i,e in enumerate(v)) for v in itertools.product(range(q),repeat=n) if any(v)]
        if any(f(b)==zero for b in soc): continue     # not injective
        fixed={z for z in fixed if f(z)==z}
    want={tuple(q**A*x%o[i] for i,x in enumerate(b)) for b in B} if len(B)<=70000 else None
    size=1
    for x in c: size*=q**x
    assert len(fixed)==size and (want is None or fixed==want),(q,a,c,len(fixed),size)
N=0
for q,mx,rk in((2,3,2),(3,2,2),(2,2,3),(3,1,3),(5,1,2)):
    for r in range(1,rk+1):
        for a in itertools.combinations_with_replacement(range(1,mx+1),r):
            for c in itertools.product(*[range(1,x+1) for x in a]): run(q,a,c); N+=1
print("Lemma 3 ok in",N,"cases")
