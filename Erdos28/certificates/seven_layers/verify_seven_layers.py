"""Exact checks for the seven-layer bound."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import ast

for node in ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8"))):
    if isinstance(node, ast.Constant):
        assert isinstance(node.value, (int, str, bytes, type(None)))
    if isinstance(node, (ast.Name, ast.Attribute, ast.alias, ast.ImportFrom)):
        for key in ("name", "id", "attr", "module", "asname"):
            assert not (set((getattr(node, key, "") or "").split("."))
                        & {"flo"+"at", "flo"+"at64", "num"+"py", "sci"+"py"})

# The two distinct bands of primitive power correlations.
def trees(level):
    if not level:
        yield ((0,),)
        return
    q = 3**(level-1)
    for tree in trees(level-1):
        for omit in product(range(3), repeat=len(tree[-1])):
            yield tree+(tuple(r+q*k for r,b in zip(tree[-1],omit)
                             for k in range(3) if k != b),)

def signature(tree):
    counts = [0]*27
    for a,b in product(tree[3],repeat=2):
        counts[(a-b)%27] += 1
    return tuple(sum(1<<a for a in s) for s in tree[1:]), counts

def check_pairs():
    data = [signature(t) for t in trees(3)]
    assert len(data)==2187
    # Translation sends the first missing digit to zero, then independently
    # sends one selected child's missing digit to zero.
    left = [(m,p) for m,p in data if m[0]==6 and not m[1]&2]
    assert len(left)==243
    for m,p in left:
        # 2 times the normalized Ramanujan convolution
        w = [2*p[j]-p[j-9]-p[j-18] for j in range(27)]
        for n,q in data:
            h2=4-(m[1]&n[1]).bit_count()
            h3=8-(m[2]&n[2]).bit_count()
            dot=sum(x*y for x,y in zip(w,q))
            assert dot-32 >= 16+20*h2-18*h3
    print("tree pairs:",len(left)*len(data))

def dyadic():
    # Bracket exp(-v) and its successive squares by outward rounding.
    m=10**12
    size=10**6
    for j in range(940000,970000):
        l=j*(m//size)
        u=l+m//size
        value=0
        for k in range(11):
            value += 4**k*((10*u*m*m+(m+u)**2-1)//(m+u)**2-7*l)
            l=l*l//m
            u=(u*u+m-1)//m
        assert 8*u<m
        assert value + 6*4**11*u < 0
    print("dyadic kernel: PASS")

def high():
    # Constant coefficient of the negative second power
    w=[Q(n,100) for n in (100,40,25,18,13,10,8,7)]
    l=Q(78,1000)
    assert sum(x/k for k,x in enumerate(w,1)) >= Q(139,100)
    r=l*sum(w)
    assert r<Q(1,5)
    a={0:Q(1)}
    val=Q(1)
    for j in range(1,13):
        b={}
        for m,x in a.items():
            for k,y in enumerate(w,1):
                for h in (m-k,m+k):
                    b[h]=b.get(h,0)+x*y*l/2
        a=b
        val+=(j+1)*a.get(0,0)
    val+=r**13*(14-13*r)/(1-r)**2
    assert val < 1+Q(224,100)*l**2

def dual():
    a=[Q(i,1000) for i in (10254,15381,19674,14765,11074,8305,11074)]
    b=[Q(i,100) for i in (1406,2729,4082,3069,2302,1726,2302)]
    z=Q(139,100)*Q(78,1000)*sum(b[3:])
    k=(Q(135,1000)*b[1]-Q(5,6)*z/Q(63,10))/(Q(10,21)+Q(5,2)/Q(63,10))
    p=(3*k+z)/Q(63,10)
    l=[(k-Q(5,8)*p)*Q(2,3)/b[0],Q(4,3)*k/b[1],k/Q(31,40)/b[2]]
    print("lambda x 1000000:",[int(x*10**6) for x in l])
    assert all(0<x<Q(1,5) for x in l)
    assert Q(72,1000)*b[2] >= p
    assert Q(135,1000)*b[1]==Q(5,6)*p+Q(10,21)*k
    g=[Q(10027,10000),Q(10263,10000),Q(10110,10000)]
    for x,y in zip(l,g):
        assert y**2*(1-x*x)**3>=1
    g += [1+Q(224,100)*Q(78,1000)**2]*4
    c=[Q(1,8)*Q(3,4)**i for i in range(7)]
    c[-1]*=Q(16,9)
    for i in range(7):
        assert sum(a[:i])-(2 if i<6 else Q(3,2))*a[i]>=-2*a[0]
    M=Q(41056019,10**7)
    assert M**2*2187<192**2
    val=(sum(a)+2*a[0])*M-sum(b)+Q(11,12)*p+Q(5,21)*k
    val-=sum(x**4*h/(64*y*y*w) for x,y,w,h in zip(a,b,c,g))
    print("constant x 10000:",int(val*10000))
    def gap(u):
        return val-2*a[0]*u-u**2*((10-Q(2187,2000))*u-16-u*u)
    # Bernstein lower bound on each subinterval
    from math import comb
    for n in range(40,80):
        u=Q(n,10)
        z=Q(17813,2000)
        co=[gap(u),(-2*a[0]+4*u**3-3*z*u**2+32*u)/10,
            (6*u**2-3*z*u+16)/100,(4*u-z)/1000,Q(1,10000)]
        for i in range(5):
            assert sum(co[j]*comb(i,j)/comb(4,j) for j in range(i+1))>Q(1,10)
    print("dual: PASS")

if __name__=="__main__":
    dual()
    high()
    dyadic()
    check_pairs()
