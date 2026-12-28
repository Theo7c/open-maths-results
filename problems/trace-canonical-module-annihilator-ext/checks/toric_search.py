"""Monomial search for rings B with tr(omega) != T(B) := intersection of tr(Y_i), where Omega(omega)=sum Y_i.
(a) cyclic quotient surfaces 1/n(1,q); (b) numerical semigroup rings whose omega has the interval property.
Characteristic free (pure combinatorics).  Usage: python toric_search.py"""
from math import gcd
from itertools import combinations
def mods(n,q,c,B):  # exponents of M_c inside box
    return {(a,b) for a in range(B) for b in range(B) if (a+q*b-c)%n==0}
def mingens(S):
    out=[];best=10**9
    for a,b in sorted(S):
        if b<best: out.append((a,b));best=b
    return out            # a increasing, b decreasing : minimal for the order of N^2
# M_c is generated over B=M_0 by N^2-minimal elements (difference has character 0 and is in N^2)
def ideal(n,q,c):         # min gens of tr(M_c)=M_c*M_-c  as subset of N^2 char 0
    G=mingens(mods(n,q,c,n+1));H=mingens(mods(n,q,-c,n+1))
    return mingens({(a+x,b+y) for a,b in G for x,y in H})
def leq(I,J): return all(any(a>=x and b>=y for x,y in J) for a,b in I)
def surf(N):
    res=[]
    for n in range(2,N):
        for q in range(1,n):
            if gcd(n,q)>1 or (1+q)%n==0: continue
            c=-(1+q);T=ideal(n,q,c);g=mingens(mods(n,q,c%n,n+1))
            chars={(c-(g[i+1][0]+q*g[i][1]))%n for i in range(len(g)-1)}
            Ys=[ideal(n,q,x) for x in chars]
            assert all(leq(T,Y) for Y in Ys)
            # intersection of monomial ideals strictly bigger than T?
            bad=[m for m in mods(n,q,0,2*n+1) if all(leq([m],Y) for Y in Ys) and not leq([m],T)]
            if bad: res.append((n,q,g,sorted(chars),T,mingens(set(bad))))
    return res
r=surf(20); print('cyclic quotient failures n<20:',len(r)); 
for x in r[:6]: print(x)
def nsg(gens,L):
    S=[False]*L;S[0]=True
    for i in range(1,L): S[i]=any(i>=g and S[i-g] for g in gens)
    return S
def num(emax,gmax):
    res=[];cnt=0
    for k in (3,4,5):
        for gens in combinations(range(3,gmax),k):
            if gens[0]>emax: continue
            d=0
            for g in gens:d=gcd(d,g)
            if d>1: continue
            L=6*gmax*2; S=nsg(gens,L)
            if any(nsg([h for h in gens if h!=g],g+1)[g] for g in gens): continue
            F=max(i for i in range(L) if not S[i])
            if 4*F+2*gmax>L: continue
            inH=lambda n:n>=0 and (n>=L or S[n])
            K=[n for n in range(0,2*F+3) if not inH(F-n)]; Ks=set(K)
            G=[n for n in K if not any(n-g in Ks for g in gens)]
            if len(G)<3: continue
            W=range(0,3*F+3)
            pat={tuple(inH(m-g) for g in G) for m in W}
            def interval(p):
                s=''.join('01'[v] for v in p).strip('0'); return '0' not in s
            if not all(interval(p) for p in pat): continue
            cnt+=1
            def trace(Y): # Y set within window as predicate list on range(0,W)
                Yl=[m for m in W if Y(m)]; lo=Yl[0]
                gm=[m for m in Yl if not any((m-g)>=lo and Y(m-g) for g in gens)]
                inv=[u for u in range(-lo-1,2*F+3) if all(inH(u+m) for m in gm)]
                return {u+m for u in inv for m in gm}, gm
            def closed(I): return {n for n in range(0,2*F+2) if any(inH(n-i) for i in I)}
            T=closed(trace(lambda m:inH(F-m)==False if m<=2*F+2 else True)[0])
            X=None;Yg=[]
            for i in range(len(G)-1):
                t,gm=trace(lambda m,i=i:inH(m-G[i]) and inH(m-G[i+1])); t=closed(t);Yg.append(gm)
                X=t if X is None else X&t
            assert T<=X
            if X!=T: res.append((gens,G,F,Yg,sorted(X-T)))
    return cnt,res
c,r=num(8,22); print('numerical semigroups with interval property, type>=3:',c,'failures',len(r))
r.sort(key=lambda t:sum(t[0]))
for x in r[:8]: print(x)
