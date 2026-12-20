#!/usr/bin/env python3
"""Exact finite part of the composite support criterion, Paper 5.
No floating point. Python standard library only.
"""
from itertools import combinations, product
from math import gcd, isqrt
from collections import Counter


def require(test, data):
    if not test:
        raise ArithmeticError(data)


def norm15(mask):
    # Phi_15 = X^8-X^7+X^5-X^4+X^3-X+1. Columns are shifted words.
    a = [[] for _ in range(8)]
    for j in range(8):
        v = [(mask >> ((i-j) % 15)) & 1 for i in range(15)]
        for k in range(14, 7, -1):
            for t, c in enumerate((1, -1, 0, 1, -1, 1, 0, -1)):
                v[k-8+t] -= c*v[k]
        for i in range(8):
            a[i].append(v[i])
    sign = prev = 1
    for k in range(7):
        i = next((i for i in range(k, 8) if a[i][k]), None)
        if i is None:
            return 0
        if i != k:
            a[k], a[i] = a[i], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, 8):
            for j in range(k+1, 8):
                q, r = divmod(pivot*a[i][j]-a[i][k]*a[k][j], prev)
                require(r == 0, (mask, i, j))
                a[i][j] = q
        prev = pivot
    return sign*a[7][7]


def period(mask, m):
    return next(d for d in range(1, m+1) if m % d == 0 and
                all(((mask >> i) ^ (mask >> (i % d))) & 1 == 0 for i in range(m)))


def coverage(m, s):
    require({0} | s | {(2*i+j) % m for i in s for j in s} == set(range(m)), s)


def projections(m, s):
    for d in range(2, m):
        if m % d == 0:
            require({0} | {i % d for i in s} == set(range(d)), (s,d))


def main():
    norms = Counter()
    for w in range(1 << 15):
        n = norm15(w)
        require((n == 0) == (period(w, 15) < 15), w)
        norms[n] += 1
    for n in norms:
        if not n:
            continue
        x = n
        for p in (2,3,5):
            while x % p == 0:
                x //= p
        require(x > 0, n)
        p = 7
        while p**3 <= x:
            require(x % (p**3) != 0, (n,p))
            p += 2
    print('[C1] PASS',sum(norms.values()),norms[0],sorted(norms))
    for m, lost in ((9,1),(15,2)):
        units = {i for i in range(m) if gcd(i,m) == 1}
        for deletion in combinations(units,lost):
            coverage(m,units-set(deletion))
    coverage(15,{3,6,9,12,5,10})
    projections(15,{3,6,9,12,5,10})
    # Projection uses all frequencies. A length-d slice of a binary
    # word that is not constant has unit norm at order d for d=3,5.
    for d in (3,5,7):
        from itertools import permutations
        for mask in range(1,(1<<d)-1):
            c = [(mask >> i) & 1 for i in range(d)]
            n = 0
            for a in permutations(range(d-1)):
                term = 1
                for i,j in enumerate(a):
                    term *= c[(i-j)%d]-c[(d-1-j)%d]
                    for v in a[:i]:
                        if v > j:
                            term *= -1
                n += term
            require(n in ({1,8} if d==7 else {1}),(d,mask))
    print('[C3] PASS: odd-characteristic units for all 162 nonconstant slices')
    print('[C2] PASS: 6 + 28 unit deletions and mixed periods 3,5')


def covers(m,s):
    return len({0} | s | {(2*i+j) % m for i in s for j in s}) == m


def max_independent(m, target, units):
    # The forbidden pairs j=target-2i give disjoint paths and cycles.
    ok = {i for i in units if i != target and (3*i-target) % m}
    adj = {i:set() for i in ok}
    for i in ok:
        j = (target-2*i) % m
        if j in ok:
            adj[i].add(j)
            adj[j].add(i)
    total = 0
    while ok:
        stack = [ok.pop()]
        component = set(stack)
        while stack:
            i = stack.pop()
            require(len(adj[i]) <= 2,(m,i))
            for j in adj[i] & ok:
                ok.remove(j)
                component.add(j)
                stack.append(j)
        path = any(len(adj[i]) < 2 for i in component)
        total += (len(component)+int(path))//2
    return total


def orbits(indices, h, m):
    return {frozenset(i*j % m for j in h) for i in indices}


def sieve():
    exceptional = set()
    for m in (21,25,35,49):
        units = {i for i in range(m) if gcd(i,m)==1}
        f = len(units)
        n = f//2
        loss = f-max(max_independent(m,z,units) for z in range(1,m))
        limit = 1
        while (limit+1)**loss*(4*f)**n <= (m*m-1)**n:
            limit += 1
        print('[C4]',m,'loss',loss,'prime bound',limit)
        if m in (21,35):
            coverage(m,set(range(1,m))-units)
        for p in range(3,limit+1,2):
            if m%p == 0 or any(p%i==0 for i in range(2,isqrt(p)+1)):
                continue
            h = {pow(p,i,m) for i in range(f)}
            r = len(h)
            b = 0
            while (b+1)*r < f and p**((b+1)*r)*(4*f)**n <= (m*m-1)**n:
                b += 1
            if b*r < loss:
                continue
            print('[C5]',m,p,r,b)
            # Check every deletion size: smaller deletions may change projections.
            for size in range(1,b+1):
                for deleted in combinations(orbits(units,h,m),size):
                    s = units-set().union(*deleted)
                    if covers(m,s):
                        continue
                    extras = orbits(set(range(1,m))-units,h,m)
                    for k in range(len(extras)+1):
                        for add in combinations(extras,k):
                            t = s.union(*add)
                            if covers(m,t) or any(len({0}|{i%d for i in t}) < d
                                                   for d in range(2,m) if m%d==0):
                                continue
                            require((m,p)==(35,11),(m,p,size,t))
                            exceptional.add(frozenset(t))
    maximal = [a for a in exceptional if not any(a < b for b in exceptional)]
    reps = {min(tuple(sorted(i*u % 35 for i in a)) for u in range(35) if gcd(u,35)==1)
            for a in maximal}
    print('[C6] residual, maximal, representatives',len(exceptional),len(maximal),len(reps))
    for s in sorted(reps):
        recurrence(s)


def mul(a,b):
    # F_11[X]/(X^3-4X^2-5X-1)
    c = [0]*5
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    for k in (4,3):
        for j,t in enumerate((1,5,4)):
            c[k-3+j] += t*c[k]
    return tuple(x%11 for x in c[:3])


def recurrence(s):
    one = (1,0,0)
    require(all((i**3-4*i*i-5*i-1)%11 for i in range(11)), 'irreducible')
    powers = [one]
    for _ in range(35):
        powers.append(mul(powers[-1],(0,3,0)))
    require(powers[-1]==one and len(set(powers))==35, 'order')
    q = [one]
    for i in (0,)+s:
        root = powers[-i % 35]
        q = [q[0]]+[tuple((x-y)%11 for x,y in zip(a,mul(root,b)))
                     for a,b in zip(q[1:]+[(0,0,0)],q)]
    require(all(x[1:]==(0,0) for x in q),q)
    coef = [-x[0] for x in q[1:]]
    d = len(coef)
    require(d==17,d)
    count = 0
    for word in product((0,1),repeat=d):
        a = list(word)
        for _ in range(d,35):
            v = sum(x*y for x,y in zip(coef,reversed(a)))%11
            if v>1:
                break
            a.append(v)
        else:
            require(len(set(a))==1, a)
            count += 1
    require(count==2,count)
    print('[C7] PASS',s,'binary words:',count)


if __name__ == '__main__':
    main()
    sieve()
