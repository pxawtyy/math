"""Finite checks accompanying Erdos28-Finite-Moments.tex.
Python 3.10+, standard library. Run with assertions enabled.
These are finite regression checks, not a formal proof of the limits.
"""
import ast
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod
from pathlib import Path


def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))
    bad = {"float", "float64", "numpy", "scipy"}
    for item in ast.walk(tree):
        assert not isinstance(item, ast.Div)
        if isinstance(item, ast.Constant):
            assert type(item.value).__name__ not in bad
        if isinstance(item, ast.ImportFrom):
            assert item.module not in bad
        if isinstance(item, (ast.Name, ast.alias, ast.Attribute)):
            word = getattr(item, "id", getattr(item, "name", getattr(item, "attr", "")))
            assert not set(word.split(".")) & bad
    print("[AST] exact arithmetic only")


# F_9 = F_3[i], i^2 = -1. Encode x+y*i by x+3*y.
field = range(9)
units = range(1,9)


def add(a,b):
    return (a+b)%3+3*((a//3+b//3)%3)


def mul(a,b):
    y,x = divmod(a,3)
    v,u = divmod(b,3)
    return (x*u-y*v)%3+3*((x*v+y*u)%3)


def neg(a):
    return add(a,a)


def sub(a,b):
    return add(a,neg(b))


def inv(a):
    return next(b for b in units if mul(a,b)==1)


def digits(a):
    return tuple((a//3**j)%3 for j in range(4))


def carries(a,b):
    da, db = digits(a),digits(b)
    result = [0]
    for x,y in zip(da,db):
        result.append((x+y+result[-1])//3)
    return tuple(result)


def finite_field():
    for a,b,c in product(field,repeat=3):
        assert mul(a,add(b,c))==add(mul(a,b),mul(a,c))
        assert mul(a,mul(b,c))==mul(mul(a,b),c)
    assert all(mul(a,inv(a))==1 for a in units)
    table = {(x,y):carries(x,y) for x,y in product(range(81),repeat=2)}
    cases = 0
    for a in units:
        outputs = set()
        for u,v,b in product(field,repeat=3):
            f = [add(add(mul(a,mul(x,x)),add(mul(u,x%3),mul(v,x//3))),b)
                 for x in field]
            outputs.add((f[0],f[1],f[3]))
            # Check all affine dependencies given the three basis values.
            for x in field:
                h,k = x%3,x//3
                D = sub(mul(x,x),add(h,mul(k,mul(3,3))))
                predicted = add(add(mul((1-h-k)%3,f[0]),mul(h,f[1])),mul(k,f[3]))
                assert f[x]==add(predicted,mul(a,D))
            # Check the difference formula and the same-carry multiplicity.
            graph = [9*x+f[x] for x in field]
            dist = set()
            count = Counter()
            for x,z in product(field,repeat=2):
                i,j = graph[x],graph[z]
                count[i+j,table[i,j]] += 1
                if x!=z:
                    du,dv = sub(z,x),sub(f[z],f[x])
                    Lud = add(mul(u,du%3),mul(v,du//3))
                    assert sub(dv,Lud)==mul(mul(a,du),add(add(x,x),du))
                    dist.add((du,dv))
            assert len(dist)==72 and max(count.values())<=2
            assert sum(m*m for m in count.values())==2*9*9-9
            cases+=1
        assert len(outputs)==9**3
    # For every integer quadruple of equal sums compare the internal
    # carry offset with the digit-space offset of the two differences.
    count = 0
    for n in range(161):
        pairs = [(i,n-i) for i in range(81) if 0<=n-i<81]
        for (i,j),(k,l) in product(pairs,repeat=2):
            a,b = table[i,j],table[k,l]
            assert a[-1]==b[-1]
            offset = tuple((x-y)%3 for x,y in zip(a[:4],b[:4]))
            derived = tuple((u-v-w+z)%3 for u,v,w,z in
                            zip(digits(l),digits(j),digits(i),digits(k)))
            assert offset==derived
            assert any(offset)==(a!=b)
            count+=1
    print("[Graph] affine maps",cases,"integer lift quadruples",count)


def coverage():
    squares = {mul(a,a) for a in field}
    valid = [z for z in field if z not in (0,1,2) and
             sub(1,mul(z,z)) not in squares]
    assert valid
    seen = 0
    for z in valid:
        u,v = inv(add(1,z)),inv(sub(1,z))
        assert all(add(i,j)!=0 for i,j in product((1,u,v),repeat=2))
        for a in units:
            f = lambda i,x: mul(a,mul(i,mul(x,x)))
            possible = set()
            for i,j in [(1,1),(u,v)]:
                for x,y in product(field,repeat=2):
                    lo,hi = f(i,x),f(j,y)
                    target = 9*add(x,y)+add(lo,hi)
                    s,t = 9*x+lo,9*y+hi
                    e = [(l+r)//3 for l,r in zip(digits(s),digits(t))]
                    assert s+t==target+sum(b*3**(k+1) for k,b in enumerate(e))
                    possible.add(target)
            assert possible==set(range(81))
            seen+=1
    print("[Coverage] complete finite planes",seen)


def patterns(edges):
    h=len(edges)
    used={i for a,b in edges for i in (a,b) if i}
    budget=h-len(used)
    # First- and second-moment eliminations.
    for v in used:
        es=[e for e in edges if v in e]
        if len(es)==1:
            return "zero"
        if len(es)==2 and all(i!=j for i,j in es):
            if es[0]!=es[1]:
                return "zero"
            reduced=[e for e in edges if e!=es[0]]
            assert len(reduced)==h-2
            assert len(reduced)-len({i for e in reduced for i in e}-{0})<=budget
            return patterns(reduced)
    # Check the terminal identity and compare every survivor to pairings.
    loops=sum(i==j!=0 for i,j in edges)
    cover=sum((i==0)+(j==0) for i,j in edges)
    excess=sum(sum(v in e for e in edges)-2 for v in used)
    assert loops+cover+excess==2*budget and len(used)<=2*budget
    assert h in (0,2)
    return "paired" if h==0 or edges[0]==edges[1] else "zero"


def diagrams():
    totals=Counter()
    for h in range(1,7):
        # Larger vertex counts have a singleton. Smaller counts already
        # fit the allowed error power of m.
        for n in ([h] if h%2 else [h-1,h]):
            E=list(combinations_with_replacement(range(n+1),2))
            for seq in combinations_with_replacement(E,h):
                counts=[0]*(n+1)
                for i,j in seq:
                    counts[i]+=1
                    if j!=i:
                        counts[j]+=1
                if min(counts[1:])<2:
                    continue
                outcome=patterns(seq)
                assert (outcome=="paired")==all(v%2==0 for v in Counter(seq).values())
                totals[outcome]+=1
    print("[Leading patterns without singleton]",dict(totals))


def exponents():
    for K in range(3,33):
        R=8*K
        d=8*R*R
        assert 4*(2*K-1)<=R
        assert max((s-1)*(2*R-s) for s in range(1,2*R))<=R*R
        assert 4*R*R<=d
        assert 5*771*8*5<2*10**6
        # Multiply the four bounds by the common positive clearing factor.
        # The block saving is (1/4) * 2^(1-2d) * (1/2) * (1/16).
        scale = 1 << (2*d+12)
        retained = scale >> (2*d+8)
        block = scale >> (2*d-1)
        assert block > 4*2*16*retained
        assert retained == 16*(scale >> (2*d+12))
    poly=[1]
    for s in range(1,65):
        nxt=[0]*(s+1)
        for i,a in enumerate(poly):
            nxt[i]-=(s-1)*a
            nxt[i+1]+=a
        poly=nxt
        for x in (0,1,2,s,s+1,2*s+3):
            assert sum(a*x**i for i,a in enumerate(poly))==prod(x-j for j in range(s))
        if s>=2:
            assert poly[-1]==1 and poly[-2]==-comb(s,2)
            for j in range(3,s+1):
                assert 2*(s-j)+j-(j%2)<=2*s-4
        assert prod(range(1,2*s,2))*2**s*factorial(s)==factorial(2*s)
    print("[Exponents and factorials] through K=32")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    audit()
    finite_field()
    coverage()
    diagrams()
    exponents()
    print("PASS")
