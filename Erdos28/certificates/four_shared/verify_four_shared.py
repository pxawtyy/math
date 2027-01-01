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

# Rows give the two interval endpoints and weight in hundredths,
# followed by the scalar, six multipliers and the last column of G and the upper triangles of B,K.
DATA = [
    [27,27,0,0,[0,58,35,35367165,7942541,145],[-220892992,-153397813,-147527751,845394335],[70489300,41527419,14155380,38711429,26433323,26433764],[12771740,1446098,-2965553,163757,-335779,688612]],
    [43,43,0,0,[0,60,38969405,17333149,283,2853],[-230899671,-169978698,-125131220,825081321],[68794724,50527280,29680687,37113924,21998171,25798293],[4176807,2958576,-5337407,2095691,-3780687,6820554]],
    [0,27,88,23031814,[0,0,0,29966884,11839329,32],[-219209141,-148047439,-145253344,824081424],[46157687,19361877,-4507370,20727655,10250362,12134266],[10556838,202872,-1607245,3933,-30897,244726]],
    [27,43,94,28680226,[0,1,1,1,0,86476931],[-207738934,-151428893,-127743034,777961533],[36197716,16978485,-5436455,9840980,-1099756,1937446],[8591070,3411392,-5274828,1354638,-2094564,3238718]],
    [43,100,72,60790079,[0,0,33141108,0,0,624],[-228880465,-157099837,-112329813,792948944],[5416761,1949182,-2280828,1972660,-2151308,2353643],[133863,378124,-609205,1068264,-1721078,2772895]],
    [0,100,80,55318598,[2570455,0,0,0,0,0],[-235137028,-166731788,-135953869,814609367],[12602748,4036251,-2186396,3697620,-1660423,763138],[20,0,0,20,0,20]]
]
T = [[0,0,-2],[0,1,0],[-2,0,0]]

def unpack(row,n):
    it = iter(row)
    out = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i,n):
            out[i][j] = out[j][i] = Q(next(it))
    assert next(it,None) is None
    return out

def check_pd(A):
    while A:
        assert A[0][0]>0, A
        A = [[r[j]-r[0]*A[0][j]/A[0][0] for j in range(1,len(A))] for r in A[1:]]

def matrix(f):
    return [[f(i,j) for j in range(3)] for i in range(3)]

def H(A):
    return matrix(lambda i,j:A[i][j]+(A[0][2]-A[1][1])*T[i][j]/2)

def form(A,x):
    return sum(x[i]*v*x[j] for i,row in enumerate(A) for j,v in enumerate(row))

def profiles(extra):
    for p,h,q in product(range(5),repeat=3):
        if ((p,h,q)==(1,0,0) or p+h+q in (2,3)
                or (p+h+q==4 and (q>=2 if extra else 2*p+h<=3))):
            yield 2*p,2*h,2*q

assert [d[:3] for d in DATA]==[[27,27,0],[43,43,0],[0,27,88],[27,43,94],[43,100,72],[0,100,80]]
assert 2*Q(8,5)*Q(3,5)/(Q(8,5)-Q(3,5))<2
bounds = iter([447000,425000,6162000,543000,1514000,425000])
for a,b,x,w,u,gg,bb,kk in DATA:
    a,b,x = Q(a,100),Q(b,100),Q(x,100)
    assert min(u)>=0 and w>=0 and (x or w==0)
    B,K = unpack(bb,3),unpack(kk,3)
    HB,HK=H(B),H(K)
    v=[1,x,x*x]
    G0=matrix(lambda i,j:HB[i][j]-HK[i][j]+w*v[i]*v[j])
    G=[r+[Q(g)] for r,g in zip(G0,gg)]+[list(map(Q,gg))]
    for A in [G,B,K,matrix(lambda i,j:G[i][j]-Q(w,5)*v[i]*v[j])]:
        check_pd(A)
    scores=[]
    for p,h,q in profiles(a==0 and b==1):
        z=p+x*h+x*x*q
        if w:
            assert 2<=z<=8
        d=[h*h-4*p*q,2*p*(1-a)-h*a,h*(1-a)-2*q*a,
           h*b-2*p*(1-b),2*q*b-h*(1-b),
           -(1-a)*(1-b)*p+(a+b-2*a*b)*h/2-a*b*q]
        lhs=form(G,[p,h,q,1])+form(HK,[p,h,q])+sum(i*j for i,j in zip(u,d))
        lhs-=B[0][0]*p+B[0][2]*h+B[2][2]*q
        lhs-=w*(Q(2187,2000)*(p+x*x*h+x**4*q)-h*x*(1-x)**2)
        scores.append(lhs)
    print(a,b,x,len(scores),'margin >',int(-max(scores))-1)
    assert len(scores)==23 and max(scores)<-next(bounds)
print("PASS")

# Exact profile obstruction to strengthening the two-class tests.
from math import comb
A,E,F,G=28491,2571,1034,7805
C=5*A+E-3*F//2-2*G-100000
B=2*A+E-2*C-F//2
D=2*A-E-2*F-3*G
d=[A,B,C,D,E,F,G]
L=[(0,0,4),(0,4,0),(0,8,0),(2,0,0),(4,0,2),(4,2,0),(6,0,0)]
assert sum(d)==100000 and min(d)>0
def avg(fn):return Q(sum(w*fn(*l) for w,l in zip(d,L)),100000)
z=[avg(lambda *l:l[i]) for i in range(3)]
mu=sum(z)
assert z==[mu/4,mu/2,mu/4]
S=[[avg(lambda *l:l[i]*l[j])-z[i]*z[j] for j in range(3)] for i in range(3)]
def pd(M):
 while M:
  assert M[0][0]>0
  M=[[r[j]-r[0]*M[0][j]/M[0][0] for j in range(1,len(M))] for r in M[1:]]
a,b,c=S[0]
_,e,f=S[1]
g=S[2][2]
pd(S)
assert e>4*c and c<0
R=[[a-mu/4,b,(e-mu)/4],[b,e/2+2*c,f],[(e-mu)/4,f,g-mu/4]]
pd(R)
gamma=Q(547,500)
poly=[a-gamma*mu/4,2*b,e+2*c-gamma*mu/2,2*f,g-gamma*mu/4]
for sign in [1,-1]:
 for i in range(100):
  # homogeneous form evaluated at (1-u,u) on this interval
  left,right=Q(i,100),Q(i+1,100)
  for j in range(5):
   num=0
   for k,w in enumerate(poly):
    for h in range(k+1):
     if 0<=j-h<=4-k:
      num+=w*sign**k*comb(k,h)*left**(k-h)*right**h*comb(4-k,j-h)*(1-left)**(4-k-j+h)*(1-right)**(j-h)
   assert num>0,(sign,i,j,num)
print("Profile obstruction: PASS")
