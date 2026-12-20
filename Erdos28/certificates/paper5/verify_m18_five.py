"""M18: exact coefficient checks in F5[g]/(g^4-3), g^4=1/2."""
from itertools import product
from sympy import Poly, symbols
X=symbols('X')
if not __debug__: raise RuntimeError('Assertions required')
assert Poly(X**4-3,X,modulus=5).is_irreducible
def mon(a,e):
    q,r=divmod(e,4)
    return tuple(a*pow(3,q,5)%5 if i==r else 0 for i in range(4))
def add(x,y):return tuple((a+b)%5 for a,b in zip(x,y))
def inv(x):return pow(x,-1,5)
def data(t):
    for s,j in product((1,3),range(1,5)):
        b=s*j*inv(8)%5
        a=-16*b*b*inv(s*s)%5
        assert 16*a*a%5==1
        yield b,a,s
seen={}
for a0,(b0,a1,s0),(b1,a2,s1) in product((1,4),data(0),data(1)):
    c0=add(mon(-a1*inv(32*a0),2),mon(b0*b1*inv(2*a1),1))
    key=(a0,b0,c0)
    assert seen.setdefault(key,(a1,b1,s0))==(a1,b1,s0)
for i,r in product((2,3),(0,1)):
    u=[(-1)**(r*j)*inv(1-i**j)%5 for j in (1,2,3)]
    du=[-(-1)**(r*j)*i**j*inv((1-i**j)**2)%5 for j in (1,2,3)]
    m=[(sum(u)-2*x)%5 for x in u]
    assert len(set(m))==3-r
    assert all(du[j]!=du[k] for j,k in product(range(3),repeat=2) if j!=k and m[j]==m[k])
    for a,b,h,k in product(range(1,5),repeat=4):
        dc=mon(b*(h-k)*inv(2*a),2+3-4)
        assert all(dc!=mon(x-y,0) or (x==y and h==k) for x,y in product(m,repeat=2))
space={mon(x,7) for x in range(1,5)}
for t in range(5,0,-1):
    def shift(z,b,a):
        e=next(j for j,c in enumerate(z) if c)
        return mon(z[e]*b*inv(2*a),e-(t+1))
    space={shift(z,b,a) for z in space for b,a,s in data(t) if s==1}
assert space=={mon(x,3) for x in range(1,5)}
assert space.isdisjoint({mon(x,0) for x in range(1,5)})
print("PASS: C0 fibers",len(seen),"C1, moments, derivative and five transfers")
