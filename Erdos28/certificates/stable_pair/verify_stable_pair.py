from fractions import Fraction as Q
from math import comb,factorial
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


def sym(n,L):
    it=iter(L)
    A=[[Q(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(i,n):
            A[i][j]=A[j][i]=Q(next(it))
    assert next(it,None) is None
    return A

def pd(A):
    while A:
        assert A[0][0]>0, A[0][0]
        A=[[r[j]-r[0]*A[0][j]/A[0][0] for j in range(1,len(A))] for r in A[1:]]

def kernel(data):
    P={(i,j):0 for i in range(7) for j in range(7-i)}
    for e,A in enumerate([sym(10,data[:55]),sym(6,data[55:])]):
        ph=[]
        for p in range(4-e):
            for q in range(p+1):
                d=p-q
                ph.append([(i,j,Q((-1)**i*comb(p+d+e,q-i)*comb(i,j),factorial(i)),d)
                           for i in range(q+1) for j in range(i+1)])
        for k,pk in enumerate(ph):
            for l,pl in enumerate(ph):
                if not A[k][l]:
                    continue
                for i,j,a,d in pk:
                    for r,s,b,f in pl:
                        P[j+s,d+f+e]+=A[k][l]*a*b*(-1)**s*factorial(i+r+d+f+e)/2**e
    return P

def residual(P):
    return [p for (i,j),p in P.items() if i%2 or j%2]+[
        p+P[j,i]-(2 if i+j==0 else 0) for (i,j),p in P.items()
        if not i%2 and not j%2 and i<=j]

DEN=72000000000000
DATA=[
    66928026061800, 1948211695683, -10775131741008, -3206008178064, -580673833272,
    10098409807440, -198311206824, 316689637392, 303111533637, -1936681998912,
    4489022546640, 2007940408992, 86412717576, -1184459659992, -414378652752,
    -229953696465, -187900751376, 465277651812, 1216552545648, 2995675965360,
    598807741320, -516733702128, -2010502832904, -83422728936, -156470436648,
    189879883128, 1003126183632, 163885082832, -19872886392, -508954522104,
    -125146044, -22592554704, 4094856576, 138089993328, 312706655784,
    98567690760, 60836814648, 49110494904, -122883464448, -317779973523,
    1641136623480, 5271693912, 79967723328, -27087971688, -503146491192,
    12087815260, 8928667584, -24004268556, -57507719904, 10441829520,
    -18845399736, -67001140944, 48449537712, 122096696328, 435161349360,
    4415881439160, 837605356632, -913397703984, -399511438056, -98143102728,
    574917807816, 159079997952, -173239120008, -75807726264, -18638416224,
    109055728656, 189000929376, 82634295816, 20297633544, -118919716056,
    36215254512, 8883763560, -52015163256, 2249879112, -12778255800,
    74916599544,
]
ERR=[67838310499,-92296942747,2018561154,132076918044,-9837602780,7796739304]
data=[Q(z,DEN) for z in DATA]
pd(sym(10,data[:55]))
pd(sym(6,data[55:]))
P=kernel(data)
assert not any(residual(P))

def odd(k,l):
    out=Q(0)
    for (i,j),p in P.items():
        if i+j!=2*(k+l+1):
            continue
        out+=p*sum(comb(i,r)*comb(j,2*l+1-r)*(-1)**(2*l+1-r)
                   for r in range(i+1) if 0<=2*l+1-r<=j)/2**(i+j)
    return out
D=sym(3,[Q(x,10**12) for x in ERR])
pd(D)
pd([[D[i][j]+odd(i,j) for i in range(3)] for j in range(3)])
def positive(coeff,n):
    m=len(coeff)-1
    for i in range(n):
        # coefficients after z = i/n + x/n
        w=[sum(coeff[j]*comb(j,k)*Q(i**(j-k),n**j) for j in range(k,m+1)) for k in range(m+1)]
        for t in range(m+1):
            assert sum(w[k]*comb(t,k)/comb(m,k) for k in range(t+1))>0
g=[Q(3,400)]+[Q(0)]*5
for i,j in product(range(3),repeat=2):
    g[i+j+1]-=D[i][j]
positive(g,1024)
f=[Q(-2151,2000),Q(3,5),Q(0),Q(0)]
z=[Q(1)]
for l in range(4):
    if l:
        a=2*l-1
        z=[(x*a*a+4*y)/(a*(a+1)) for x,y in zip(z+[Q(0)],[Q(0)]+z)]
    for j in range(l,4):
        for i,v in enumerate(z):
            f[i]+=P[2*j,0]*(-1)**l*comb(j,l)*v
print(f)
assert min(f[:2])>0 and f[3]>0 and (f[2]>=0 or f[2]**2<4*f[1]*f[3])
print("polynomial checks PASS")
# Partition interval endpoints in ten-thousandths. The remaining entries
# are the upper triangles of G,C and the two multipliers scaled by 10^10.
ROWS=[
    [0,2500,[713808869,420835271,225299468,-1733413023,359646413,283128149,-1725955306,273644612,-1495775655,8652900046],[303102687,39228392,-92271062,5077049,-11941975,28089323],[-2370459599,151736592]],
    [2500,3750,[711223264,462195073,89954943,-1665585929,490799901,278968404,-2021470083,266708724,-1298025282,8531256252],[343458267,39293479,-169506514,4495406,-19392446,83656338],[-2293126566,196154871]],
    [3750,4375,[709637367,461812031,69862867,-1839946439,510051855,278519548,-2083018842,266114012,-1166265741,8514193611],[246526763,-23164658,-179952408,2176653,16909067,131356409],[-2285242201,198488586]],
    [4375,4531,[709591463,470270857,67347348,-1922348098,510018862,271599310,-2083853803,266096799,-1109114586,8514289346],[221480268,-27054764,-177892106,3304863,21730288,142882264],[-2295035439,188534685]],
    [4531,4687,[709610750,477454358,64920988,-1951437011,510032667,265299287,-2083866492,266104023,-1083473753,8514161351],[221495160,-20564502,-178829338,1909443,16603361,144382171],[-2304724087,178913582]],
    [4687,5000,[710145567,491036820,55738721,-2005580755,510417112,250106370,-2084525697,266304585,-1021267472,8513130527],[224289320,-6846452,-182878388,209063,5582425,149113248],[-2343175128,142334368]],
    [5000,7500,[722442681,545848881,119868004,-2326384485,490782628,194230661,-2056398548,157023823,-781110000,8629750793],[94901240,-8668517,-90577631,791807,8273590,86451004],[-2244888546,739229569]],
    [7500,10000,[748199755,459645888,21370866,-2590454593,282380929,13128047,-1591409041,614229,-73991251,8968801364],[6,12,8,1190,437,2144],[-3129567989,608949634]],
]

def bern(f,l,h,n):
    # Reconstruct the Bernstein coefficients from n+1 exact values.
    rows=[]
    for j in range(n+1):
        u=Q(j,n)
        rows.append([comb(n,i)*u**i*(1-u)**(n-i) for i in range(n+1)]+[f(l+(h-l)*u)])
    for i in range(n+1):
        assert rows[i][i]
        rows[i]=[x/rows[i][i] for x in rows[i]]
        for j in range(n+1):
            if j!=i:
                rows[j]=[x-rows[j][i]*y for x,y in zip(rows[j],rows[i])]
    return [r[-1] for r in rows]

def form(M,v):
    return sum(v[i]*M[i][j]*v[j] for i,j in product(range(3),repeat=2))

last=0
for lo,hi,ag,ac,u in ROWS:
    assert last==lo<hi
    last=hi
    l,h=Q(lo,10000),Q(hi,10000)
    G=sym(4,ag)
    C=sym(3,ac)
    for i in range(4):
        G[i][i]+=200
        if i<3:
            C[i][i]+=70
    B=[r[:3] for r in G[:3]]
    I=[[B[i][j]-C[i][j] for j in range(3)] for i in range(3)]
    for X in (G,C,I):
        pd(X)
    R=I[1][1]-I[0][2]
    assert R>0
    def gates(t):
        return [t*t,2*t*(1-t),(1-t)**2],[t,0,1-t]
    def slope(t):
        d,g=gates(t)
        return (2*sum(G[3][i]*d[i] for i in range(3))-form(C,g)
                -Q(2151,2000)*form(I,g)-u[0]*d[0]-u[1]*d[2])
    def derivative(t):
        d,g=gates(t)
        return form(B,d)-Q(3,40)*form(I,g)
    assert min(bern(derivative,l,h,4))>0
    L=max(bern(slope,l,h,2))
    scores=[]
    for p,m,q in product(range(0,9,2),repeat=3):
        r=p+m+q
        if not ((p,m,q)==(2,0,0) or r in (4,6) or (r==8 and p==0)):
            continue
        N=[[p*p,p*m,Q(m*m,4)],[p*m,Q(m*m,2)+2*p*q,m*q],[Q(m*m,4),m*q,q*q]]
        scores.append(sum(B[i][j]*N[i][j] for i,j in product(range(3),repeat=2))
                      +r*L+Q(3,800)*R*m*m+G[3][3]+u[0]*p+u[1]*q)
    print(l,h,"margin >",int(-max(scores))-1)
    assert len(scores)==22 and max(scores)<-50000
assert last==10000
print("All intervals: PASS")
