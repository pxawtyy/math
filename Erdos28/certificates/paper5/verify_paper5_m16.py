"""Exact checks for M16. No floating-point arithmetic."""
from itertools import product
from math import comb

def det(a,p):
    a=[row[:] for row in a]
    d=1
    for j in range(len(a)):
        i=next((i for i in range(j,len(a)) if a[i][j]%p),None)
        if i is None: return 0
        if i!=j:
            d=-d
            a[i],a[j]=a[j],a[i]
        d=d*a[j][j]%p
        for i in range(j+1,len(a)):
            t=a[i][j]*pow(a[j][j],-1,p)%p
            a[i]=[(x-t*y)%p for x,y in zip(a[i],a[j])]
    return d%p

def audit():
    count=good=0
    for m,p in [(3,7),(5,11),(7,29),(9,19),(11,23)]:
        M=2*m
        xi=next(x for x in range(2,p) if pow(x,M,p)==1 and
                all(pow(x,i,p)!=1 for i in range(1,M)))
        valid=[]
        for b in range(1,p):
            c=[sum((1+b if r==0 else 1)*pow(xi,-r*t,p)
                   for r in range(M))*pow(M,-1,p)%p for t in range(M)]
            assert all(c[1::2])
            histogram=[0]*(m+1)
            for signs in product([-1,1],repeat=m):
                mat=[[(c[(2*j-2*s)%M]+signs[j]*c[(2*j+m-2*s)%M])%p
                       for j in range(m)] for s in range(m)]
                h=signs.count(1)
                histogram[h]+=1
                assert det(mat,p)==(1+b*h*pow(m,-1,p))%p
                count+=1
            assert histogram==[comb(m,h) for h in range(m+1)]
            if all((m+b*h)%p for h in range(1,m+1)):
                valid.append(b)
                good+=1
        assert len(valid)==p-1-m and 1 in valid
        print(m,p,valid)
    print('PASS',count,'determinants,',good,'admissible masks')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    audit()
