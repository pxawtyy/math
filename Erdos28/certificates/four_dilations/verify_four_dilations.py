import ast
from pathlib import Path
from itertools import product
from math import comb
if not __debug__:
    raise RuntimeError("assertions required")
for node in ast.walk(ast.parse(Path(__file__).read_text(encoding='utf-8'))):
    assert not isinstance(node,ast.Constant) or type(node.value).__name__!='float'
    for field in ('id','name','module','attr','asname'):
        assert not set(str(getattr(node,field,'')).split('.')) & {'float','float64','numpy','scipy'}
from fractions import Fraction as Q

D=81
U=5
offset={0:0,1:1,3:0,4:2,9:1,10:1,12:0,13:0}

def residue(d):
    m=(d+1)//2
    if d==81:
        small=residue(27)
        return [2*small[i%27]*(1+i//27+offset.get(i%27,0))%3 for i in range(d)]
    return [2**m*comb(i+m-1,m-1)%3 for i in range(d)]

def taylor(d):
    m=(d+1)//2
    B=residue(d)
    a=[sum(B[i]*comb(i,j)*(-1)**j for i in range(j,d))%3 for j in range(d)]
    assert not any(a[:m-1])
    return a[m-1:]

def power(v,m):
    p=[1]+[0]*(m-1)
    for _ in range(m):
        p=[sum(p[j-i]*v[i] for i in range(j+1))%3 for j in range(m)]
    return p

V=[2]+[0]*40
B=taylor(D)
for i in range(1,41):
    V[i]=(B[i]-power(V,41)[i])*pow(41*2**40,-1,3)%3
assert not any(V[1:14])
for d in [3,9,27,81]:
    assert power(V,(d+1)//2)==taylor(d)
print("common polar data PASS",V)

P=[]
for i,c in enumerate(residue(81)):
    if c:
        P.append(Q(c,9))
    elif residue(27)[i%27]==2:
        P.append(Q(79,1500))
    else:
        P.append(Q(796,22875))
assert sum(P)==U and min(P)>0
R=[D*sum(P[i]*P[(j-i)%D] for i in range(D))/U for j in range(D)]
assert sum(R)==D*U and min(R)>4 and max(R)<8
X=sum(x*x for x in R)/D-U**2
assert Q(1,2)<X<Q(3,5)
budget=10*U-16-U**2-X
assert budget>8 and budget>Q(2187,2000)*U
print("ordered means PASS",min(R),max(R),"excess",X)

def root(d):
    return {3:(Q(173205,100000),Q(173206,100000)),9:(Q(3),Q(3)),
            27:(Q(519615,100000),Q(519616,100000)),81:(Q(9),Q(9))}[d]

for d in [3,9,27,81]:
    a,b=root(d)
    assert a*a<=d<=b*b
    cost=Q(0)
    means=Q(0)
    for i,res in enumerate(residue(d)):
        mass=sum(P[i::d])
        lo,hi=a*mass,b*mass
        assert lo>=res
        k=(lo-res)//3
        left=res+3*k
        assert left<=lo<=hi<left+3
        cost+=(hi-left)*(left+3-lo)
        means+=hi*hi
        if hi==lo==res:
            assert d==81
    assert cost/a<7
    assert (means+cost)/a<10*U-16
    print("dilation",d,"variance and second moment PASS")
# Coefficients of L(z)=(V(1-z)-2)/(1-z) over F_3.
L=[sum(V[j+1]*comb(j,i)*(-1)**i for j in range(i,40))%3 for i in range(40)]
N=810
A=[0]
for i,v in enumerate(L):
    amount=2*(v-int(i==0))%3
    A.extend(486+i+81*k for k in range(amount))
assert len(A)==len(set(A)) and max(A)<N and min(A[1:])>=N//2
err=[-2]*N
for i in A:
    for j in A:
        if i+j<N:
            err[i+j]+=1
for k in range(40):
    assert (sum(x*comb(i,k) for i,x in enumerate(err))-sum(x*comb(i,k) for i,x in enumerate(L)))%3==0
print("Boolean prefix jet PASS")
