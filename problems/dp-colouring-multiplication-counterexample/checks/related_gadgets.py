"""Bad DP covers for the small gadgets of two November 2026 list-colouring papers (standard library, instant).
Hu-Li arXiv 2611.03151v2: triangular prism. Gu-Xu arXiv 2611.03236v3: an 8-vertex graph and the wheel W_5.
Each gadget is f-choosable (their lemmas). Here: an explicit cover with fibre sizes f and NO colouring, so
these gadgets do not carry over to DP-colouring at a = 3 (prism, 8-vertex) or a >= 4 (wheel)."""
from itertools import product
def bad(name,f,E):
    """E: edge -> partial matching {colour at first end: colour at second end}"""
    for (p,q),m in E.items():
        assert len(set(m.values()))==len(m) and all(0<=i<f[p] and 0<=j<f[q] for i,j in m.items())
    V=list(f); tot=good=0
    for ch in product(*[range(f[v]) for v in V]):
        c=dict(zip(V,ch)); tot+=1; good+=all(m.get(c[p])!=c[q] for (p,q),m in E.items())
    e0=next(iter(E)); E2={**E,e0:{}}            # control: drop one matching, colourings must appear
    g2=sum(all(m.get(dict(zip(V,ch))[p])!=dict(zip(V,ch))[q] for (p,q),m in E2.items()) for ch in product(*[range(f[v]) for v in V]))
    print(f'{name}: {tot} choices, {good} colourings; without matching {e0}: {g2}')
    assert good==0 and g2>0
I={0:0,1:1}
bad('prism',dict(u=2,v=2,w=3,x=3,y=2,z=2),{('u','v'):I,('v','y'):I,('y','z'):I,
    ('u','w'):{0:0,1:1},('v','w'):{1:1,0:0},('z','w'):{1:2,0:0},
    ('u','x'):{1:0,0:1},('y','x'):{1:1,0:0},('z','x'):{0:2,1:0}})
bad('8-vertex graph',dict(x=2,y=2,u1=3,u2=3,v1=3,v2=3,v3=3,v4=3),{('u1','u2'):{0:0,1:1,2:2},
    ('x','u1'):{0:0,1:1},('x','u2'):{0:0,1:1},('y','u1'):{0:0,1:2},('y','u2'):{0:0,1:2},
    ('x','v1'):{0:0},('y','v1'):{0:1},('x','v4'):{0:0},('y','v4'):{0:1},('x','v2'):{0:0},('y','v3'):{0:0},
    ('v1','v2'):{2:1},('v2','v3'):{2:1},('v3','v4'):{2:2}})
bad('wheel W5',dict(u=4,v0=2,v1=2,v2=2,v3=3,v4=3),{('v0','v1'):I,('v1','v2'):I,('u','v0'):I,('u','v1'):I,
    ('u','v2'):{2:0,3:1},('u','v3'):{2:0,3:1},('u','v4'):{2:0,3:1},('v2','v3'):I,('v0','v4'):I,('v3','v4'):{2:2}})
