from fractions import Fraction as Q
from math import comb
from pathlib import Path
import ast
if not __debug__:
    raise RuntimeError("assertions required")
for node in ast.walk(ast.parse(Path(__file__).read_text(encoding='utf-8'))):
    assert not isinstance(node,ast.Constant) or type(node.value).__name__!='float'
    for field in ('id','name','module','attr','asname'):
        assert not set(str(getattr(node,field,'')).split('.')) & {'float','float64','numpy','scipy'}

from itertools import product,combinations,permutations
for r in (2,4,6,8):
    assert r*r==10*r-16-8*(r in (4,6))
    if r==4:
        assert r*(r-2)==8
for u in map(Q,range(3)):
    assert 2*u*u-Q(29,20)*(10*u-16)+Q(9,10)*u==2*(u-Q(17,5))**2+Q(2,25)
    assert 2*u*u-10*u+16==2*(u-Q(5,2))**2+Q(7,2)
# After multiplying by 100*q^3 the color margin is a positive
# polynomial in x=q-2. Verify the identity at degree+1 points.
for x in range(3):
    q=x+2
    assert 100*q*(q-1)-(3*(q-1)+8)-50*q==100*x*x+247*x+89
for q in (2,3,4):
    def color(u,v):
        return (0,8,6,2)[len({0,u,v})]
    for a,b,c,d in product(range(q),repeat=4):
        v=[a,b,c,d]
        both=a==b==c==d==0
        bad=sum(v[i]==v[j]==0 and not both for i in range(2) for j in (2,3))
        err=color(a,b)!=color(c,d)
        assert (a==b==0)<=both+err
        assert ((a==0)!=(b==0))<=bad+err+(c==d!=0)
print("color and moment inequalities PASS")
# Compare the two difference pairings and direct six-pair survival.
for mask in range(1,1<<8):
    S=[i for i in range(8) if mask>>i&1]
    solutions=[v for v in product(S,repeat=4) if v[0]+v[1]==v[2]+v[3]]
    for shift in range(4):
        def ok(i,j):
            return i!=j and (i*j+i+j+shift)%5!=0
        P=[(i,j) for i,j in product(S,repeat=2) if ok(i,j)]
        from collections import Counter
        dif=Counter(i-j for i,j in P)
        for h in range(2):
            total=sum(ok(a,c) and ok(d,b) for a,b,c,d in solutions)
            assert total==sum(z*z for z in dif.values())
            solutions=[(a,b,d,c) for a,b,c,d in solutions]
        for a,b,c,d in solutions:
            if a in (c,d):
                continue
            assert (ok(a,c) and ok(d,b) and ok(a,d) and ok(c,b) and ok(a,b) and ok(c,d))==all(ok(i,j) for i,j in combinations((a,b,c,d),2))
print("difference pairings, all 255 prefixes PASS")
