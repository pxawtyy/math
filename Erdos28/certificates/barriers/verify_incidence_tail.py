"""Checks for aggregate incidence, the 1153 model and the frequency cutoff.
Run python -B verify_incidence_tail.py. No optimization flag, no binary floats.
"""
from fractions import Fraction as Q
from math import isqrt

import sympy as sp
from mpmath import iv
import verify_mixed_phase as old

iv.dps = 50
I = old.enclose


def algebra():
    a, h, j, r, t = sp.symbols("a h j r t", real=True)
    # h+ij is the removed part, r+it is s.
    def mixed(r, t):
        return a**2*((a-h)*(a-r)+j*t+h*(r-a+h)+j*(t+j))

    assert sp.expand(mixed(1, 0)-a*a*((a-1)+(a-1-h)**2+j*j)) == 0
    assert sp.expand(mixed(1, 0)-mixed(r, t)-a*a*((a-2*h)*(r-1)-2*j*t)) == 0
    assert sp.expand(a*a*(a-1)-(1-a)-a*(a-1)**2-(a*a-1)) == 0
    assert sp.expand((a*a-1)**2-(a-1)**2*(1+2*a+a*a)) == 0
    assert iv.sqrt(iv.sqrt(7))*(iv.sqrt(14)+iv.sqrt(7-4*iv.sqrt(3))) < 8
    mu = Q(7, 2)
    low = mu/(mu+(6-mu)**2)
    high = (mu-2)**2/(mu+(mu-2)**2)
    assert (low, high) == (Q(14, 39), Q(9, 23))
    assert Q(5, 2) < 7*low < 7*high < 3
    theta = (3-7*high)/7
    assert theta == Q(6, 161) and theta/(1+theta/2) == Q(3, 82)
    assert I(theta)/(1+I(theta)/2+iv.sqrt(12*I(theta))) > iv.mpf("0.022")
    # Monotonicity of u^2/(1+B u+C u^2) in u=sqrt(theta).
    u, b, c = sp.symbols("u b c", positive=True)
    den = 1+b*u+c*u*u
    assert sp.cancel(sp.diff(u*u/den, u)*den**2-u*(2+b*u)) == 0
    assert 2*iv.pi/48 < iv.mpf(1)/4 and 32 < 6**2
    # Integral weights n*w_j. Check the triangular convolution for each j.
    for n in range(1, 81):
        for k in range(n):
            lhs = sum((n-abs(i))*max(0, n-abs(k-i)) for i in range(1-n, n))
            assert 8*lhs >= n*n*(n-k)
    print("PASS mixed identities, arithmetic band, Fejer coefficients")


def quartic():
    m, k, g = 1153, 64, 5
    assert all(m % d for d in range(2, isqrt(m)+1))
    assert 7*(m-1) == 2*k*(k-1)
    power = [pow(g, j, m) for j in range(m-1)]
    assert len(set(power)) == m-1
    cls = {v: j % 4 for j, v in enumerate(power)}
    psi = {v: (1, 1, -1, -1)[cls[v]] for v in power}
    chi = {v: (-1)**cls[v] for v in power}
    assert all(psi[g*v % m] == chi[v]*psi[v] for v in power)
    # Phase as i**phase[v]. A class has 144 pairs, 72 of each sign.
    phase = {}
    for j, v in enumerate(power[:(m-1)//2]):
        phase[v] = (int(psi[v] == -1)+2*((j//4) % 2)) % 4
        phase[m-v] = -phase[v] % 4
    assert all((-1)**phase[v] == psi[v] for v in power)
    # Each coefficient of the folding sum vanishes before taking square roots.
    for sign in (-1, 1):
        for parity in (0, 1):
            assert sum(psi[v]*(-1)**(phase[2*v % m]//2) for v in power
                       if chi[v] == sign and phase[2*v % m] % 2 == parity) == 0
    cos = [iv.cos(2*iv.pi*x/m) for x in range(m)]
    h = [sum(psi[v]*cos[(v*power[i]) % m] for v in power)/iv.sqrt(m)
         for i in range(4)]
    assert sum(psi.values()) == 0
    for v, ref in zip(h, ("-0.87430", "-1.11158", "0.87430", "1.11158")):
        assert abs(v-iv.mpf(ref)) < iv.mpf("0.00001")
    loss = (1+288*sum((abs(v)-1)**2 for v in h))/m
    assert loss < iv.mpf("0.01498")
    mu = I(Q(k*k, m))
    L = Q(k*(m-k), m-1)
    assert (k*k-L)/m == Q(7, 2)
    for i, tau in enumerate([1/iv.sqrt(14), iv.sqrt(m)/(2*I(L))]):
        assert 0 < tau < 1
        vals = [mu+I(L)*(h[j]+tau*h[j-1])/iv.sqrt(m) for j in range(4)]
        assert all(1 < x < 7 for x in vals+[mu])
        assert k*k in mu+288*sum(vals)
        def q2(v):
            return (v-2)*(v-6)
        assert all(0 not in q2(v) for v in vals+[mu])
        error = q2(mu)**2+288*sum(q2(v)**2 for v in vals)
        assert error > 73*k-48
        if i == 1:
            for j in range(4):
                delta = mu+I(L)*sum((1+tau*chi[v])*cos[v*power[j] % m] for v in power)/m
                assert (3+int(chi[power[j]] == 1)) in delta
        print("PASS torus", i+1, "Q2 squared", error)
    print("PASS two-centre upper bound", loss)


def nearest(v, bound):
    # Permit ties and uncertain ties. Return every possible nearest integer.
    half = iv.mpf(1)/2
    targets = [i for i in range(-bound, bound+1) if abs(v-i).a <= half.b]
    assert targets and max(map(abs, targets)) < bound
    return targets


def witness(m, A, name):
    k = len(A)
    mu = Q(k*k, m)
    f = Q(m-1, m)
    L = Q(k*(m-k), m-1)
    B, N = f*L, f*L*L
    delta = old.counts(m, A, A, -1)
    ed = sum((v-3)*(v-4) for v in delta[1:])
    h1, h2, peaks = old.signals(m, A)
    order = sorted(range(m), key=lambda i: h1[i].a, reverse=True)
    assert h1[order[k-1]].a > h1[order[k]].b
    S = set(order[:k])
    # Verify all oriented cardinalities, enclosing order ties by endpoints.
    for t, top in enumerate(list(old.top_sums(h2))[:-1], 1):
        P = Q(t*(m-t), m*m)
        corr = top/iv.sqrt(t*(m-t))
        D = I(f)-corr**2
        b = corr*iv.sqrt(m*I(P))/I(f)
        alpha = I(Q(k*t, m))-b*k/m
        assert corr.a > 0
        for v0 in nearest(alpha, 2*k):
            rem = (m*v0) % k
            theta = I(Q(min(rem, k-rem), k))
            cost = 1+I(max(0, 4-mu))*theta+iv.sqrt(I(Q(ed, k))*theta)
            assert m*D > I(f)*theta/(4*I(P)*cost)
            for v1 in nearest(alpha+b, 2*k):
                energy = (m-k)*(alpha-v0)**2+k*(alpha+b-v1)**2
                assert D > I(f)*energy/(m*I(P)*max(v.b for v in peaks))
    # Phase tests include a disjointness calculation even when S=A.
    for T in (S, set(order[-k:])):
        U, V, W = A & T, A-T, T-A
        l = len(V)
        def pair(X, Y):
            return sum((delta[(i-j) % m]-mu for i in X for j in Y), Q(0))
        raw = pair(U, V)-pair(U, W)+pair(V, W)
        excess = max(0, raw-k*l+(mu-3)*l*l)
        assert excess**4 <= 81*ed**2*sum(v*v for v in delta)*k**3
        # Replace the signed mixed counts by the corresponding convolution.
        au, av, aw = [old.counts(m, A, part) for part in (U, V, W)]
        assert raw == sum(i*(j-h)+j*h for i,j,h in zip(au,av,aw))-mu*l*l
    z = [v/I(L) for v in peaks]
    a = [iv.sqrt(v) for v in z]
    p1 = sum(y*(y-1)**2 for y in a)/len(a)
    w = sum((v-1)**2 for v in z)/len(z)
    for cap in (1, 2, 4, 8):
        tail = sum((v**2 for v in z if v.b > cap), iv.mpf(0))/len(z)
        assert w < 2*iv.sqrt(p1)+(2+iv.sqrt(cap))*p1+tail
    # Check the Fourier decomposition of the integer autocorrelation.
    x = 2-2*sum(h1[i] for i in S)/iv.sqrt(m*I(B*f))
    s_abs = a if S == A else [iv.sqrt(v/I(L)) for v in old.signals(m,S)[2]]
    if S == A:
        assert 0 in sum((y-1)**2 for y in a)/len(z)-x
    else:
        assert sum((y-1)**2 for y in s_abs)/len(z) < x
    cos = [iv.cos(2*iv.pi*j/m) for j in range(m)]
    ds = old.counts(m, S, S, -1)
    for n in range(m):
        weights = [cos[(i+1)*n % m] for i in range(len(s_abs))]
        linear = 4*I(L)*sum((y-1)*c for y,c in zip(s_abs,weights))/m
        signal = I((k*k-L)/m)+2*I(L)*sum((y-1)**2*c for y,c in zip(s_abs,weights))/m
        assert ds[n] in signal+linear+I(L)*int(n==0)
    print("PASS aggregate, signed counts and cutoff", name)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    algebra()
    quartic()
    old.adversaries()
    data = old.table("verify_barriers_conservation.py", "WIT_5")
    data.update(old.table("verify_barriers_r11_r18.py", "WITNESSES"))
    for m, values in data.items():
        witness(m, set(values), str(m))
    for m in (103, 133):
        witness(m, set(old.table("verify_barriers_closure.py", "A"+str(m))), str(m)+"-extra")
    print("ALL INCIDENCE AND TAIL CHECKS PASS")
