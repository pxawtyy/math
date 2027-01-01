"""Exact checks for petersen_window.tex. Standard library only."""
from fractions import Fraction as Q
from itertools import combinations, product


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


p = Q(1, 10)
eps = Q(2, 10**9)
sigma = Q(1, 10**12)
unit = sigma / eps
I = Q(3, 100) + eps
T = Q(1, 50) - sigma
half = Q(1, 2)


def incidence():
    types = set(map(frozenset, combinations(range(5), 2)))
    stars = [{i for i in types if a in i} for a in range(5)]
    N = {i: {j for j in types if not i & j} for i in types}
    edges = [(i, j) for i, j in combinations(types, 2) if not i & j]
    H = [types - star - {j} for star in stars for j in types - star]
    check(len(H) == len(set(map(frozenset, H))) == 30, "law size")
    for h in H:
        check(sorted(len(h & N[i]) for i in h) == [0, 1, 1, 1, 1], "inside")
        check(min(len(h & N[i]) for i in types-h) == 1, "outside")
    for i in types:
        check(sum(i in h and not h & N[i] for h in H) == 3, "isolation")
        check(sum(not h & N[i] for h in H) == 3, "zero price count")
        for j in N[i]:
            check(sum(h & N[i] == {j} for h in H) == 5, "singleton price count")
    for i, j in edges:
        check(sum(i in h and j in h for h in H) == 4, "edge probability")
    for i, j in combinations(types, 2):
        check(len(N[i] | N[j]) >= 5, "unique types")
        check(j in N[i] or N[i] & N[j], "common neighbour")
    for bits in product((0, 1), repeat=10):
        S = {i for i, bit in zip(sorted(types, key=sorted), bits) if bit}
        if any(N[i] & S for i in S):
            continue
        if len(S) <= 2:
            check(sum(not h & S for h in H) >= 8, "small supports")
        else:
            L = next(A for A in stars + list(N.values()) if S <= A)
            check(all(N[i] & S for i in types-L), "outside large contacts")
            check(len(L) != 4 or sum(not h & L for h in H) == 6, "star price")
    check(min(sum(i in S and j in S for i, j in edges)
              for S in map(set, combinations(types, 5))) == 2, "endpoint")
    for sign in (-1, 1):
        W = [w for w in product((-1, 1), repeat=3) if w[0]*w[1]*w[2] == sign]
        pairs = [{k for k, w in enumerate(W) if w[i] != bit}
                 for i in range(3) for bit in (-1, 1)]
        check(len(set(map(frozenset, pairs))) == 6, "six labels")
        check(all((not pairs[i] & pairs[j]) == (i//2 == j//2)
                  for i, j in combinations(range(6), 2)), "partners")
    print("PASS: Petersen supports, 30 choices, 252 halves, both parities")


def identities():
    # Polynomial identities after clearing denominators. The tensor grid
    # has more points per axis than the respective degrees (at most six).
    for x in (Q(i, 100) for i in range(38, 48)):
        y, h = 1-x, half-x
        H = (p*(1+x)-x*x)/2
        S, B = T*y/x, 8*T*h*h/x**2
        check(x*(I+x*h/2-T/x) == (x-4*p)*H+x*eps+sigma, "cut identity")
        check(x*(I-S) == (x-4*p)/20+x*eps+y*sigma, "cost identity")
        check(S+B*(h-y/2) == T*(1+4*h), "tangent at h")
        for a in (Q(i, 31) for i in range(1, 11)):
            n, s = y-a, half-a
            G = y+h+h*h/s
            check(a*s+n*n == G*s and a+n == y, "trace combination")
            check(2*T*G == S+B*(a-y/2)+B*(a-y/2)**2/s, "tangent remainder")
            check(T*n/s == S+T*h*(a-y/2)/(s*x/2), "J identity")
            check((I-T)*a/h-I == (I-S)*(a/h-1)+2*T*(a-y/2)/x,
                  "withdrawal identity")
            for v in (Q(i, 113) for i in range(8)):
                z = half-3*p-a+v
                check(z-x/2 == v-a+(y-6*p)/2, "word quota")
    # On the triangle 0 <= b <= a <= 1 the decoder gap is affine in a.
    # Its endpoint values are a square and a nonnegative coordinate.
    for b in (Q(i, 10) for i in range(11)):
        for a, expected in ((b, (1-2*b)**2), (Q(1), b)):
            check(2*(a*b+(1-a)*(1-b))-(1-a+b) == expected, "decoder")
    print("PASS: cleared cut, trace, quota and decoder identities")


def local():
    d0, m0, r = Q(".000003"), Q(".00075"), Q(".0027")
    tau, cut = Q(".048"), Q(".006")
    check(p-r >= Q(".097") > 2*tau and cut**2 > d0, "assignment")
    floor = min(Q(8, 30)*(p-5*cut), p/5-d0/cut,
                p/10+(tau-r/2)/6-d0/cut)-m0
    check(floor >= Q(".0165"), "unassigned price")
    check(r < p-r, "retain half a class")
    w = Q(".795")
    c = (1-w)*p/18
    check(c-Q(3, 8)*r >= Q(1, 10000), "class deviations")
    check(w*Q(".0165")-p/10-c-Q(5, 8)*r >= Q(1, 10000), "unassigned mass")
    check(w*Q(2, 15)/2 >= Q(1, 20), "missing links")
    print("PASS: local stability and price margins")


def cut_parameters():
    r = Q(".4")
    low = Q(".387")
    check(4*T*(1-low)**2 > I and 2*T > I, "initial size")
    check(low**3 > 8*T*(half-low), "hx>B")
    check((half+unit)/Q(".01") <= 51 and
          (r+51*eps+unit)/Q(".01") <= 41, "upper side")
    B = 8*T*(half-low)**2/low**2
    check(B <= Q(".014") and r*(half-r) >= Q(".04"), "left B,hx")
    check(B*(1-low)/(Q(".04")-B) <= Q(".34"), "left ratio")
    check(1+unit/low <= Q("1.002") and Q(".01")/low <= Q(".026"), "left e")
    check((1+unit*(1-low)/low+Q(".34")*Q("1.002")) /
          (Q(".05")/r-Q(".34")*Q(".026")) <= 12, "lower side")
    check(Q("1.002")+12*Q(".026") <= Q("1.32"), "e")
    x0, x1 = r-12*eps, r+41*eps
    y0, y1 = 1-x1, 1-x0
    h0, h1 = half-x1, half-x0
    check(Q(".399") < x0 <= x1 < Q(".401"), "x bounds")
    check(Q(".00999") <= 8*T*h0**2/x1**2 <= 8*T*h1**2/x0**2
          <= Q(".01001"), "refined B")
    check(h0*x0-Q(".01001") >= Q(".02998"), "refined hx-B")
    check(y1*Q("1.32")/Q(".02998") <= 27 and
          Q("1.32")/Q(".00999") <= 133, "d, maximum")
    check((Q(".05")*41+y1*unit)/x0+Q(".01001")*27 <= 7, "j, q")
    check((Q("1.32")+Q(".01001")*27)/(x0*h0) <= 41, "p prime")
    amax = y1/2+133*eps
    nmin = y0/2-133*eps
    check(2*133+27 <= 293 and y0/2+133*eps-Q(".2") > p
          and (133+27)/p <= 1600, "trace tails")
    check(amax < Q(".301") and
          (y1/2+27*eps)/h0 <= Q("3.01") and
          T*h1/((half-amax)*(x0/2)) <= Q(".051"), "J factors")
    check(Q("3.01")*(Q("1.32")+Q(".051")*27) <= 9, "mean J")
    check(h1/(x0*nmin) <= Q(".85"), "complement")
    check(y1*41/2+Q(".5")*133+Q(".85")*9 <= 100 and
          133+y1*41 <= 158, "column variance")
    check(h1/(Q(".2")-h1) <= Q("1.01"), "quantile")
    check(Q("3.02")*(158+Q(".85")*9)+41*Q(".301")+160 <= 680 and
          2*680+2*100 <= 1600, "column absolute deviation")
    check((I-T)/h0 <= p+61*eps and amax/h0-1 <= Q("2.01") and
          2*T/x0 <= Q(".101"), "withdrawal")
    check(Q("1.32")*Q("2.01")+Q(".101")*133 <= 17, "trace degree")
    check(I < Q(".031") and Q("1.01")*(17+9)+1600*Q(".031") <= 76,
          "weighted degree")
    check(61*y1+76*x1/p <= 350 and 350+14+50*p <= 370,
          "one-sided degrees")
    print("PASS: tangent, sizes, columns, degrees")

def reconstruction():
    x, y0, y1 = Q(".401"), Q(".599"), Q(".601")
    check(293+x*1600/y0 <= 1400, "cut mass")
    # 2T - 700*eps <= (8+9)*eps + xy*(1-Gamma)/4 + x*(133+293)*eps/2
    check(2*T-700*eps > (8+9)*eps+(Q(".24")+50*eps)*(1-Q(".334"))/4
          + x*(133+293)*eps/2, "Gamma")
    bad = Q(".0016")
    check((370/Q(".005")+18/Q(".000025"))*eps <= 794000*eps < bad, "bad")
    check(Q(".095")-Q(".000025")/Q(".005") >= Q(".09"), "balls")
    check(2*Q(".09")-bad >= Q(".178") and 8*Q(".09") > y1, "packing")
    within = Q(".92")**2*(1-bad/y0)**2
    inner = 4*Q(".92")*Q(".02")*(Q(".178")/y1)*(1-bad/y0)
    check(within/2 > Q(".334") and
          within/3+inner+2*(Q(".178")/y1)**2*Q(".48")**2 > Q(".334"), "centres")
    check(Q(".22")-2*Q(".06") >= p and Q(".06")-Q(".02") >= Q(".04"),
          "ball separations")
    check(18/Q(".04") <= 450 and (370+450)/(p-bad) <= 8400
          and 450+8400*bad <= 465 and 18/p <= 180, "lost contacts")
    check((370+180+465)/Q(".09") <= 11400 and
          11450*eps < Q(".001"), "class errors")
    check(5+7+465+90+23000**2*eps/4 <= 568, "partner defects")
    check(2*x*Q(".101")/Q(".099")**2*(9+Q(".12")*568) <= 650,
          "majority decoder")
    check((650+x*1600)/(2*Q(".099")) <= 6600, "word marginals")
    check(x/2+11500*eps < Q(".201") and Q(".399")/2 > 11500*eps, "quota")
    check(max(Q(".3")*(11400+25), Q(".201")*11450) <= 3450, "size cost")
    check(Q("2.5")+p*6600+3450+650+8+90+unit <= 4900, "minority bound")
    check(4*49000 <= 196000 and Q(".399")-(392000+13200)*eps > 13200*eps,
          "common parity")
    check(50+392000+13200+23000 <= 429000 and
          196000+8400 <= 205000 and 568+650 <= 1220, "initial labels")
    check(205000+2*1220/Q(".048") <= 256000 and
          429000+205000+2*256000 <= 1146000, "reassignment")
    check(1220*eps <= Q(".000003") and 256000*eps <= Q(".00075")
          and 1146000*eps <= Q(".0027"), "local hypotheses")
    print("PASS: three pairs, four words, recovery of local hypotheses")


def paired():
    t = Q(2, 10**10)
    a = Q(".4")-60*t
    b = Q(".4")+7*t
    target = Q(".02")-t
    check(a*(1-a)/12 < target and b*(half-b)/2 < target, "pair mass")
    check(8*target >= (Q(".4")-11*t)**2, "large side")
    check(t+(p+11*t)*(Q(".3")+30*t) < I, "paired budget")
    print("PASS: imperfect-pair corollary")


if __name__ == "__main__":
    incidence()
    identities()
    local()
    cut_parameters()
    reconstruction()
    paired()
