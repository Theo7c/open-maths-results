"""tr(omega) for R=k[s^3,t^3,s^5t,s^4t^2], omega=(0,0),(-1,1) as fractional ideal; shows s^3 is a socle element of R/tr(omega)."""
N=12
H={(3*i,3*j) for i in range(N) for j in range(N)}|{(5+3*i,1+3*j) for i in range(N) for j in range(N)}|{(4+3*i,2+3*j) for i in range(N) for j in range(N)}
g=[(3,0),(0,3),(5,1),(4,2)]
assert all((a+c,b+d) in H for a,b in H for c,d in g if a+c<30 and b+d<30)
inv=[u for u in H if (u[0]-1,u[1]+1) in H]; T=set(inv)|{(a-1,b+1) for a,b in inv}
print('gens of tr omega',sorted(t for t in T if max(t)<15 and not any((t[0]-c,t[1]-d) in T for c,d in g)))
assert (3,0) not in T and all((3+c,d) in T for c,d in g); print('s^3 not in tr omega, m*s^3 in tr omega: OK')
