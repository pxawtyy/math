"""Exact finite checks for short_rank.tex. Run with python -B."""
import ast
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

def audit():
    banned = {"float", "float64", "numpy", "scipy"}
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for n in ast.walk(tree):
        if isinstance(n, ast.Constant):
            assert type(n.value).__name__ not in banned
        if isinstance(n, (ast.Name, ast.Attribute)):
            assert getattr(n, "id", getattr(n, "attr", "")) not in banned
        if isinstance(n, ast.alias):
            assert n.name.split(".")[0] not in banned
        if isinstance(n, ast.ImportFrom):
            assert n.module.split(".")[0] not in banned

def constants():
    assert F(15,16)**2/2 == F(225,512)
    assert F(225,2048)*36 < 4 < F(225,2048)*37
    assert sum(F(1,16)**j for j in range(1,6)) < F(1,15)
    values = [(i-F(11,2))**2-i for i in (2,4,6,8)]
    assert values[0] == F(41,4) and max(values[1:]) == -F(7,4)
    assert F(7,48)*values[0]+F(41,48)*max(values[1:]) == 0
    assert F(7,48) > F(1,16)
    assert sum(int((i^1)==j) for i,j in product(range(4),repeat=2)) == 4
    assert (1-F(1,8192)) > F(99,100)**2
    for x, bound in ((F(2),F(69,100)),(F(199,100),F(68,100))):
        z=(x-1)/(x+1)
        assert 2*(z+z**3/3)>bound
    assert F(4,11)*(13*F(69,100)+1+2*F(68,100))==F(103,25)
    assert (F(103,25)-4)*F(2,3)/8192==F(1,102400)
    # Integrate x^4(1-x)^4/(1+x^2) by division to certify pi < 22/7.
    poly = [0]*4+[1,-4,6,-4,1]
    integral = F(0)
    for i in reversed(range(2,9)):
        integral += F(poly[i],i-1)
        poly[i-2] -= poly[i]
    assert poly[:2]==[-4,0] and integral==F(22,7)

def rank(rows):
    pivots = {}
    for row in rows:
        v = list(map(F,row))
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in pivots:
                pivots[i] = [x/v[i] for x in v]
                break
            v = [x-v[i]*y for x,y in zip(v,pivots[i])]
    return len(pivots)

def check(A,B):
    r = Counter(a+b for a,b in product(A,repeat=2))
    U = {(a,b):int(r[a+b]==2) for a,b in product(B,repeat=2)}
    groups = {}
    for a,b in combinations(B,2):
        if U[a,b]:
            groups.setdefault(b-a,[]).append((a,b))
    hits = Counter()
    sizes = []
    for h,pairs in groups.items():
        sizes.append(len(pairs))
        for i,(a,y) in enumerate(pairs):
            for j,(x,b) in enumerate(pairs):
                assert U[a,b] == int(i==j)
                if i!=j:
                    assert (b-h,a+h)==(x,y)
                    assert sorted((x,y))!=sorted((a,b))
                hits[a,b]+=1
    for (a,b),v in hits.items():
        if r[a+b]<=8:
            assert v<=6
        if not U[a,b]:
            assert v <= (r[a+b]-2 if a!=b else (r[a+b]-1)//2)
    tail = sum(v*v for n,v in r.items() if v>8)
    for a,b in combinations(B,2):
        count = sum(1 for x,y in ((a,b),(b,a)) for c in A
                    if c<y and c not in (a,b) and a+b-c in A)
        assert count==r[a+b]-2
    assert sum(v for (a,b),v in hits.items() if r[a+b]>8)<=tail
    assert max(sizes,default=0)<=rank([[U[a,b] for b in B] for a in B])
    for k in range(1,4):
        # The mean of each row class is a rational approximation of rank <= k.
        err = F(0)
        for j in range(k):
            row = [a for a in B if a%k==j]
            if not row:
                continue
            for b in B:
                s=sum(U[a,b] for a in row)
                err+=F(s*(len(row)-s),len(row))
        assert sum(max(0,v-k) for v in sizes)<=6*err+tail
    return max(sizes,default=0)

if __name__=="__main__":
    audit()
    constants()
    print("AST and rational margins PASS")
    count=0
    for size in range(11):
        for A in combinations(range(10),size):
            for B in (A,A[1:-1]):
                check(A,B)
                count+=1
    # Widely separated blocks with two adjacent entries in each.
    for m in range(1,13):
        A=tuple(v for i in range(m) for v in (4*3**i,4*3**i+1))
        assert check(A,A)>=m
    print(count,"finite tests and 12 identity submatrices PASS")
