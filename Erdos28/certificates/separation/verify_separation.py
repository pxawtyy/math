"""Exact finite checks for separation.tex. Run without -O."""
import ast
from collections import Counter
from fractions import Fraction as F
from itertools import product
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

def rectangle():
    cases = 0
    # 0 absent, 1 X, 2 Y, 3 outside both in A.
    for labels in product(range(4),repeat=7):
        A = [j for j,c in enumerate(labels) if c]
        X = [j for j,c in enumerate(labels) if c==1]
        Y = [j for j,c in enumerate(labels) if c==2]
        if not X or not Y:
            continue
        r = Counter(a+b for a,b in product(A,repeat=2))
        d = Counter(b-a for a,b in product(X,Y))
        e = sum(r[a+b]>2 for a,b in product(X,Y))
        k = max(r.values())
        assert sum(v*(v-1) for v in d.values()) <= (k-2)*e
        # Multiplied by R, the cap at 1/R is integral for these R after
        # additionally multiplying by lcm(1,...,6).
        for R in (1,2,4,6):
            actual = sum(v*min(60,60*R//abs(h)) for h,v in d.items())
            single = 2*sum(min(60,60*R//h) for h in range(1,7))
            assert actual <= single+60*(k-2)*e
        cases += 1
    return cases

def harmonic():
    # Integral comparison via 1/h <= log(h/(h-1)).
    # 2(x-1)/(x+1) is a lower bound for log(x), x>=1.
    for h in range(2,4097):
        assert F(1,h)<F(2,2*h-1)
    for R in range(1,65):
        for T in range(R,65):
            total=sum((min(F(1,R),F(1,h)) for h in range(1,T+1)),F(0))
            assert total<=1+sum((F(1,h) for h in range(R+1,T+1)),F(0))

def region():
    possible = []
    for a,b,c,d in product(range(2),repeat=4):
        if a*b or c*d or not a+c or not b+d:
            continue
        possible.append((a,b,c,d))
    assert possible==[(0,1,1,0),(1,0,0,1)]
    # Degree at most two in each variable, checked on a 3-by-3 grid.
    for p,z in product((F(0),F(1,3),F(1)),repeat=2):
        a,b,c,d=p*z,(1-p)*(1-z),p*(1-z),(1-p)*z
        assert a+c==p and b+d==1-p
        assert (a+b+c+d)**2+6*(a*b+c*d)==1+12*p*(1-p)*z*(1-z)

if __name__=="__main__":
    audit()
    print("rectangles",rectangle(),"PASS")
    harmonic()
    region()
    print("AST, harmonic bounds and two-region identity PASS")
