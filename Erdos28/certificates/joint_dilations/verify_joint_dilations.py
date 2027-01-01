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

D=81
U=5
offset={1:1,4:2,9:1,10:1}
def residue(d):
    m=(d+1)//2
    if d==81:
        small=residue(27)
        return [2*small[i%27]*(1+i//27+offset.get(i%27,0))%3 for i in range(d)]
    return [2**m*comb(i+m-1,m-1)%3 for i in range(d)]
P=[]
for i,c in enumerate(residue(81)):
    if c:
        P.append(Q(c,9))
    elif residue(27)[i%27]==2:
        P.append(Q(79,1500))
    else:
        P.append(Q(796,22875))
assert sum(P)==U and min(P)>0

# Every square root arising here is an integer or an integer times sqrt(3).
def root(i):
    w=3**(i//2)
    if not i%2:
        return Q(w),Q(w)
    l,h=1732050807568877,1732050807568878
    assert l*l<3*10**30<h*h
    return Q(l*w,10**15),Q(h*w,10**15)

C=[(Q(34),Q(34))]
for i in range(1,5):
    d=3**i
    a,b=root(i)
    low=high=Q(0)
    for j,c in enumerate(residue(d)):
        p=sum(P[j::d])
        l,r=a*p,b*p
        k=(l-c)//3
        u=c+3*k
        assert 0<=c<=u<=l<=r<u+3
        low+=(2*u+3)*l-u*(u+3)
        high+=(2*u+3)*r-u*(u+3)
    C.append((low/b,high/a))

def autocor(i):
    w=[Q(0)]*D
    for j in range(D):
        w[(j*3**i)%D]+=P[j]/U
    return [sum(w[j]*w[(j-h)%D] for j in range(D)) for h in range(D)]
A=list(map(autocor,range(5)))
v=[34,32,5,-24,-30]
lags=[(2 if i else 1)*sum(v[j]*v[j+i] for j in range(5-i)) for i in range(5)]
assert lags[1]>0 and max(lags[2:])<0
upper=sum(m*(r if m>=0 else l) for m,(l,r) in zip(lags,C))
lower=Q(U*sum(v)**2)
for i in range(5):
    for j in range(5):
        a,b=root(i+j)
        num=D*U**2*v[i]*v[j]*sum(x*y for x,y in zip(A[i],A[j]))
        lower+=num/(b if num>=0 else a)
gap=lower-upper
print("lags",lags,"gap times 1000",gap*1000//1,"lag one gain times 1000000",gap*10**6//lags[1])
assert gap>Q(395,1000)*lags[1]
assert C[1][0]+Q(395,1000)>Q(19493,1000)
print("joint dilation bound PASS")
