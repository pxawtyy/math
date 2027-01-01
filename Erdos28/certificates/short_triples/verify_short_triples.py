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

from collections import Counter
from itertools import combinations
for mask in range(1<<11):
    A=[i for i in range(11) if mask>>i&1]
    N=23
    r=Counter(x+y for x in A for y in A)
    E=[(r[n]-2)%3 for n in range(N)]
    e=1+sum(x!=0 for x in E)
    F=[int(i in A) for i in range(N)]
    pref=[sum(F[:i+1]) for i in range(N)]
    for n in range(N):
        assert (2*pref[n]+sum(E[n-a] for a in A if a<=n)-int(n%3==0 and n//3 in A))%3==0
    S=[len(A)]
    B=F
    for k in range(1,10):
        C=[]
        a=0
        for x in B:
            a=(a+x)%3
            C.append(a)
        B=C
        S.append(sum(x!=0 for x in B))
        if k==1:
            assert S[k]<=e*len(A)
        else:
            l=(k+1)//3
            assert 0<=3*l-k+1<=2 and 0<l<k
            assert S[k]<=3*S[l]+(e-1)*S[k-1]
        if k in (1,3,9):
            assert B==[sum(F[n::-k])%3 for n in range(N)]
            diam=0
            for u in range(k):
                L=[a for a in A if a%k==u]
                diam+=sum(L[j+2]-L[j] for j in range(0,len(L)-2,3))
            assert diam<=k*S[k]
    triples=[A[j:j+3] for j in range(0,len(A)-2,3)]
    witnesses=Counter()
    for U,V in combinations(triples,2):
        for x,z in combinations(U,2):
            for y,w in combinations(V,2):
                if z-x!=w-y:
                    continue
                n=x+w
                assert n==z+y and r[n]>=4
                if r[n]!=8:
                    assert r[n]>9 or E[n] or (r[n]==5 and n%2==0 and n//2 in A)
                    witnesses[n]+=1
    assert all(v<=r[n]**2 for n,v in witnesses.items())
print("2048 sets, cubic identity, prefix recurrences, gap and cross charges PASS")
