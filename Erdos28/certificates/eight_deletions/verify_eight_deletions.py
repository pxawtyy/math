from fractions import Fraction as Q
from itertools import product,combinations,permutations
from pathlib import Path
import ast
import runpy
if not __debug__:
    raise RuntimeError("assertions required")
def audit(path):
    for node in ast.walk(ast.parse(path.read_text(encoding='utf-8'))):
        assert not isinstance(node,ast.Constant) or type(node.value).__name__!='float'
        for field in ('id','name','module','attr','asname'):
            assert not set(str(getattr(node,field,'')).split('.')) & {'float','float64','numpy','scipy'}
source=Path(__file__).resolve()
prior=source.parents[1]/'stable_pair'/'verify_stable_pair.py'
audit(source)
audit(prior)
print("AST PASS")
d=runpy.run_path(str(prior))
a,b,c,w=[Q(k,500000000000) for k in (35801867033,103310074671,60439076300,172230490380)]
P=d['kernel'](d['data'])
assert {k:v for k,v in P.items() if v}=={
 (0,0):1,(2,0):a,(0,2):-a,(4,0):b,(0,4):-b,(6,0):-c,(0,6):c,
 (4,2):w,(2,4):-w}
assert a>0 and c>0 and a+2*b-3*c>0 and w>0
assert a+b-c+w/16<Q(1,5)
gamma=Q(2151,2000)
assert 1+a/2+3*b/8-5*c/16>gamma and gamma<8
assert (8-gamma)**2<48
print("kernel PASS, quadratic minimum",12-(8-gamma)**2/4)
for r in (2,4,6,8):
    assert r*r==8*r-12+12*(r==8)-4*(r==4)
pairs=[(0,7),(1,6),(2,5),(3,4)]
for x,y in combinations(pairs,2):
    crossing=[frozenset((i,j)) for i in x for j in y]
    tests=[]
    for u,v in ((x,y),(y,x)):
        for (i,k),(j,l) in product(permutations(u),permutations(v)):
            assert i+k==j+l and i-j==l-k and i!=j
            assert abs(i-l)+abs(i-j)<=i+k
            tests.append({frozenset((i,j)),frozenset((l,k))})
    assert len(tests)==8
    for mask in range(1,16):
        forbidden={e for j,e in enumerate(crossing) if mask>>j&1}
        assert sum(bool(s & forbidden) for s in tests)>=4
assert 4*4*Q(4,5)-12==Q(4,5)
print("all forbidden crossing masks PASS")
# Small exact checks of the simultaneous translation of both row indices.
for L in range(1,8):
    for h in range(-L,L+1):
        assert sum(u-v==h for u,v in product(range(L),repeat=2))<=L
    for i,k,j,l in product(range(1,6),repeat=4):
        if i+k==j+l:
            for u,v in product(range(L),repeat=2):
                assert (i+u)-(j+v)==(l+u)-(k+v)
                assert i+u+k+v==j+v+l+u
print("smoothing identities PASS")
