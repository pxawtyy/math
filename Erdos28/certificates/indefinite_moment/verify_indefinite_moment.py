"""Exact finite certificate for four shared summands. Run with python -B."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import ast

for node in ast.walk(ast.parse(Path(__file__).read_text(encoding='utf-8'))):
    if isinstance(node, ast.Constant):
        assert isinstance(node.value, (int, str, bytes, type(None)))
    for field in ('name','id','attr','asname','module'):
        name = getattr(node,field,None)
        if isinstance(name,str):
            assert not set(name.split('.')) & {'flo'+'at','flo'+'at64','num'+'py','sci'+'py'}

# The mass law is given directly, in the coordinates of four_shared.
law = [(28491,0,0,4), (3306,0,4,0), (27865,0,8,0),
       (28928,2,0,0), (2571,4,0,2), (1034,4,2,0), (7805,6,0,0)]
assert sum(row[0] for row in law)==100000

def mean(f):
    return sum(Q(t,100000)*f(p,h,q) for t,p,h,q in law)

U=mean(lambda p,h,q:p+h+q)
assert U==Q(59553,12500)
assert mean(lambda p,h,q:p+q-h)==0
k=Q(71,50)
alpha=(1+k)/2
M=mean(lambda p,h,q:p*p+q*q+2*k*k*p*q+2*k*(p+q)*h+(1+k*k)*h*h/2)
D=M-U-alpha**2*U*U
K=Q(13,16)*M+Q(3,8)*(k*k-1)*mean(lambda p,h,q:h*h)
assert 38<M<39
assert 0<D<Q(31,1000)
assert K<38
assert U**2/16>Q(7,5)
assert D*K<U**2/16
print("U, M, D, K:",U,M,D,K)
print("strict shortfall:",U**2/16-D*K)

# K(u,v) via the two spectral factors of the log Laplacian.
from math import factorial
from itertools import product

def kernel(u,v):
    def factor(x,y):
        return (Q(1,4),-1-(x+y)/2,(1+x)*(1+y)/4)
    P,R=factor(u,v),factor(-u,-v)
    return sum(p*r*factorial(i+j) for i,p in enumerate(P) for j,r in enumerate(R))

for u,v in product(map(Q,(-1,0,1)), repeat=2):
    assert kernel(u,v)==Q(5,16)-(u*u+v*v)/2-3*u*v/4+3*u*u*v*v/2
    assert Q(5,16)-(u*u+v*v)/2+3*u*u*v*v/2<=Q(13,16)

# Check the exchange of the two ends of each representation.
for i,j in product((0,1), repeat=2):
    pairs=[[(0,0)],[(0,1),(1,0)]][i]
    other=[[(1,1)],[(0,1),(1,0)]][j]
    def mat(a,b):
        return 1 if a==b else k
    z=sum((-1)**(a+c)*mat(a,c)*mat(b,d)
          for a,b in pairs for c,d in other if a!=b and c!=d)
    assert abs(z)<=2*(k*k-1)*i*j
print("PASS")

# A separating functional for all balanced profiles without a full pair.
k=Q(1431,1000)
alpha=(1+k)/2
lam=5*k*k-1
tau=Q(37,1000)
r0=Q(479,100)
B=[[251113507,109232362,-89054473,-454725576],
   [109232362,47515202,-38737981,-197801981],
   [-89054473,-38737981,31582130,161263114],
   [-454725576,-197801981,161263114,823433806]]
B=[[Q(v+200*(i==j),10**8) for j,v in enumerate(row)] for i,row in enumerate(B)]
def pd(M):
    while M:
        assert M[0][0]>0
        M=[[r[j]-r[0]*M[0][j]/M[0][0] for j in range(1,len(M))] for r in M[1:]]
pd(B)
assert lam>3*k*k and lam>4*k
scores=[]
for p,h,q in product(range(0,9,2),repeat=3):
    r=p+h+q
    if not ((p,h,q)==(2,0,0) or r in (4,6) or (r==8 and p==0)):
        continue
    mat=[[p*p,p*h,Q(h*h,4)],[p*h,Q(h*h,2)+2*p*q,h*q],[Q(h*h,4),h*q,q*q]]
    v=[1,k,1]
    M=sum(v[i]*v[j]*mat[i][j] for i,j in product(range(3),repeat=2))
    g=[Q(1,2),0,Q(1,2)]
    d=[Q(1,4),Q(1,2),Q(1,4)]
    Z=[[mat[i][j]-r*g[i]*g[j] for j in range(3)]+[r*d[i]] for i in range(3)]
    Z.append([r*x for x in d]+[1])
    val=(1+5*tau*tau/16)*M+(lam*tau*tau/2-tau/2-1)*r
    val-=alpha**2*(1+tau*tau/16)*(2*r0*r-r0*r0)
    val+=sum(B[i][j]*Z[i][j] for i,j in product(range(4),repeat=2))
    val-=Q(614640899,10**8)*(p-q)
    val+=Q(307203055,10**8)*(h-p-q)
    scores.append(val)
print("profiles:",len(scores),"worst score:",max(scores))
assert len(scores)==22 and max(scores)<-Q(1,500)
print("balanced class exclusion: PASS")
