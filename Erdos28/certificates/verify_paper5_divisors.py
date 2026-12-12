"""Exact checks over F_5 and exhaustive orbit checks for the Paper 5 note."""
from itertools import product
from collections import Counter
from math import comb

def require(test):
    if not test:
        raise AssertionError("failed identity")

p = 5
# Projective lines are normalized by their first nonzero coefficient.
def line(row):
    scale = pow(next(a for a in row if a % p), -1, p)
    return tuple(a * scale % p for a in row)

def act(g, row):
    x,y,z = row
    return line(((-1)**(g&1)*x, (-1)**(g>>1)*y, z))

L = (1,1,1)
orbit = {act(g,L) for g in range(4)}
axes = {(0,1,0),(0,0,1)}
U = orbit | axes
require(len(orbit)==4 and len(U)==6)
for g in range(4):
    require({act(g,r) for r in U} == U)
    for h in range(4):
        for r in U:
            require(act(g,act(h,r)) == act(g^h,r))
for r in axes:
    require(all(act(g,r)==r for g in range(4)))
    point = (1,1-r[1],1-r[2])
    require(sum(a*b for a,b in zip(r,point))==0 and act(1,point)!=point)

# mu inverse has rows X=x, Y=x+y+z, Z=x-y+z.
A = ((1,0,0),L,act(2,L))
def det(M):
    (a,b,c),(d,e,f),(g,h,i)=M
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
require(det(A)%p != 0)
Q = ((1,-1,-1),(-1,1,-1),(-1,-1,1))
require(det(Q)%p != 0)
# Coefficientwise pullback of the quotient conic equals the product of lines.
def multiply(a,b):
    out=Counter()
    for u,v in product(a,b):
        out[tuple(i+j for i,j in zip(u,v))]+=a[u]*b[v]
    return out
poly={(0,0,0):1}
for s,t in product((1,-1), repeat=2):
    poly=multiply(poly,{(1,0,0):s,(0,1,0):t,(0,0,1):1})
target=Counter()
for i,j in product(range(3),repeat=2):
    target[tuple(2*((i==k)+(j==k)) for k in range(3))]+=Q[i][j]
require(dict(target)=={e:c for e,c in poly.items() if c})
V=U-set(A[1:])
require(len(V)==4 and all(act(1,r) not in V for r in V-axes))
print("PASS P2: D=4, b=1, pointwise fixed orbits=0, intact=0")

# All multisets of orbit sizes with sum <= 12 for elementary abelian groups.
def sizes(budget, cap, lower=1):
    yield ()
    n=lower
    while n<=min(cap,budget):
        for tail in sizes(budget-n,cap,n):
            yield (n,)+tail
        n*=2
count=0
for D in (4,8,16,32,64):
    for ns in sizes(12,D):
        if not ns:
            continue
        q=len(ns)
        # Choose any set of <=q removed divisors by counts in each orbit.
        for removed in product(*(range(n+1) for n in ns)):
            if sum(removed)>q:
                continue
            left=[n-r for n,r in zip(ns,removed)]
            total=sum((D//n)*comb(k,2) for n,k in zip(ns,left))
            require(total>=sum((D//n)*max(0,n-2*r)//2 for n,r in zip(ns,removed) if n>1))
            require((total>0)==any(k>=2 for k in left))
            if sum(ns)>2*q:
                require(total>0)
            count+=1
print("PASS orbit counts:",count)

