"""Exact algebra and finite tests for row_types.tex. Run without -O."""
import ast
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    banned = {"float", "float64", "numpy", "scipy"}
    for n in ast.walk(tree):
        if isinstance(n, ast.Constant):
            assert type(n.value).__name__ not in banned
        if isinstance(n, ast.Name):
            assert n.id not in banned
        if isinstance(n, ast.Attribute):
            assert n.attr not in banned
        if isinstance(n, ast.alias):
            assert n.name.split(".")[0] not in banned
        if isinstance(n, ast.ImportFrom):
            assert n.module.split(".")[0] not in banned

def margins():
    for r in (2, 4, 6, 8):
        assert (r-4)**2 <= 4*(r-4*int(r in (4, 8)))
        assert (r*(1+2*int(r == 2))-6)**2 == 4*int(r in (4, 8))
    assert (1-F(2,15))**2 > F(3,4)
    assert F(1,15)**2/8 == F(1,1800)
    m = 3600
    assert (F(1,1800)-F(1,m+1))/(3*m) > F(1,40000000)
    # 5/2 < e < 11/4 by the factorial series through degree three
    # and a geometric bound on the remaining terms.
    assert F(5,2) < F(8,3) < F(8,3)+F(1,24)*F(5,4) < F(11,4)
    assert F(11,4)**2 < 8 and F(5,2)**4 > 32
    assert F(1,4)-F(8,128)-F(2,32) == F(1,8)
    assert 2**17 > 4*16384 and F(4096,1280) > 3
    assert F(1,8)**2/10 == F(1,640)

def squares():
    # Degree at most two per free variable, so the grid certifies identity.
    for bits in product(range(2), repeat=3):
        m = sum(bits)
        z = [F(1+m,3)-b for b in bits]
        for a,b in product((-1,0,1),repeat=2):
            y = [a,b,1-a-b]
            lhs = 1+3*sum(x*t for x,t in zip(y,bits))
            rhs = F(3,2)*(1-sum(x*x for x in y))
            rhs += F(3,2)*sum((x-t)**2 for x,t in zip(y,z))+F(m*(m-1),2)
            assert lhs == rhs
    assert (F(2,3)-F(4,9))/(1-F(1,3)) == F(1,3)
    types = list(product(range(3),repeat=2))
    count = 0
    for bits in product(range(2),repeat=9):
        s = [(i,j) for (i,j),b in zip(types,bits) if b]
        if len({i for i,j in s}) < 3 or len({j for i,j in s}) < 3:
            continue
        if all((i == l) == (j == k) for i,j in s for k,l in s):
            assert len(s) == 3 and any(i == j for i,j in s)
            assert all((j,i) in s for i,j in s)
            count += 1
    assert count == 4

def energy():
    for size in range(11):
        for s in combinations(range(10),size):
            d = Counter(b-a for a,b in combinations(s,2))
            r = Counter(a+b for a,b in product(s,repeat=2))
            assert 2*sum(x*(x-1) for x in d.values()) == (
                sum(x*x for x in r.values())-2*size**2+size)

def four():
    inds = range(4)
    pairs = list(product(inds,repeat=2))
    u = {(i,j):int(i^1 == j) for i,j in pairs}
    q = {e:1-F(28,9)*(u[e]-F(1,4)) for e in pairs}
    for i,j in pairs:
        assert sum(q[i,k] for k in inds) == 4
        assert sum(q[i,k]*q[k,j] for k in inds)/16 == (
            F(1,4)+F(49,81)*(int(i==j)-F(1,4)))
    assert sum((1+3*u[e])*q[e] for e in pairs) == 0
    assert sum(u[e]*q[e] for e in pairs)/16 == -F(1,3)
    assert sum(q[e]**2/(8-6*u[e]) for e in pairs)/16 == F(14,27)
    assert F(4,7)*2+F(3,7)*8 == F(32,7)
    assert F(4,7)*2/F(32,7) == F(1,4)

if __name__ == "__main__":
    for check in (audit,margins,squares,energy,four):
        check()
        print(check.__name__, "PASS")
