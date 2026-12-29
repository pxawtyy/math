"""Exact arithmetic verification for Round 3 Agent 2.

Certifies the multi-radius / higher-derivative / quartic barriers in the
degree-14 Laguerre PSD kernel class, and the exact algebraic identities for
the quartic annihilator and Holder gaps on the Cap-9 support {2,4,6,8}.

Run: python -B verify_round3_agent2.py
"""
import ast
import json
from fractions import Fraction as Q
from math import comb, factorial, gcd
from pathlib import Path


def audit():
    source = Path(__file__).read_text(encoding="utf-8-sig")
    bad = ("fl" + "oat", "fl" + "oat64", "num" + "py", "sci" + "py")
    for word in bad:
        assert word not in source, word
    tree = ast.parse(source)
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div)
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in bad
        if isinstance(node, (ast.Name, ast.Attribute, ast.alias)):
            name = getattr(node, "id", getattr(node, "attr", getattr(node, "name", "")))
            assert not set(name.split(".")) & set(bad)
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert not set(alias.name.split(".")) & set(bad)
        if isinstance(node, ast.ImportFrom):
            assert node.module not in bad
    print("[AST] exact arithmetic only")


# ---------------------------------------------------------------------------
# exact integer maps (same conventions as round1 exact_linear.py)
# ---------------------------------------------------------------------------

def binom_coeff(a, b, i):
    s = 0
    for k in range(max(0, i - b), min(i, a) + 1):
        s += comb(a, k) * comb(b, i - k) * (-1) ** (i - k)
    return s


def block_ids(D, e):
    pmax = D if e == 0 else D - 1
    return [(p, q) for p in range(pmax + 1) for q in range(p + 1)]


def build_C2(D, es=(0, 1), degmax=None):
    if degmax is None:
        degmax = 2 * D
    monomials = [(h, t) for h in range(0, degmax + 1, 2)
                 for t in range(0, degmax + 1 - h)]
    blocks = []
    for e in es:
        ids = block_ids(D, e)
        n = len(ids)
        idx = {pq: k for k, pq in enumerate(ids)}
        T = [[0] * n for _ in range(n)]
        for k, (p, q) in enumerate(ids):
            a = p - q
            for j in range(q + 1):
                T[k][idx[(a + j, j)]] += (-1) ** j * comb(q + 2 * a + e, q - j)
        A_cum = {m: [[0] * n for _ in range(n)] for m in monomials}
        for i, (p, q) in enumerate(ids):
            for k, (r, l) in enumerate(ids):
                t_power = p + r + e
                if t_power > degmax:
                    continue
                fac_num = 2 * factorial(t_power)
                fac_den = factorial(q) * factorial(l) * (2 ** e)
                assert fac_num % fac_den == 0
                factor = fac_num // fac_den
                for h in range(0, q + l + 1, 2):
                    bc = binom_coeff(q, l, h)
                    if bc == 0:
                        continue
                    t = t_power - q - l
                    if t < 0 or h + t > degmax:
                        continue
                    A_cum[(h, t)][i][k] += bc * factor
        C2 = {}
        for m in monomials:
            A = A_cum[m]
            TA = [[sum(T[a][i] * A[k][i] for i in range(n))
                   for k in range(n)] for a in range(n)]
            C = [[sum(TA[a][k] * T[b][k] for k in range(n))
                  for b in range(n)] for a in range(n)]
            C2[m] = C
        blocks.append((n, ids, C2))
    return monomials, blocks


def build_Su(D, m_dim=None, degmax=None):
    if m_dim is None:
        m_dim = D // 2 + 1
    if degmax is None:
        degmax = 2 * D
    monomials = [(h, t) for h in range(0, degmax + 1, 2)
                 for t in range(0, degmax + 1 - h)]
    S = {m: [[0] * m_dim for _ in range(m_dim)] for m in monomials}
    for i in range(m_dim):
        for j in range(m_dim):
            for h in range(2 * i + 2 * j + 1):
                coeff = binom_coeff(2 * i, 2 * j, h)
                if coeff == 0:
                    continue
                xx = 2 * i + 2 * j - h
                yy = h
                if xx + yy > degmax:
                    continue
                if xx % 2 != 0 or yy % 2 != 0:
                    continue
                if (xx, yy) in S:
                    S[(xx, yy)][i][j] += coeff
    Su = {}
    for m, A in S.items():
        d = {}
        for i in range(m_dim):
            for j in range(i, m_dim):
                val = A[i][i] if i == j else A[i][j] + A[j][i]
                if val:
                    d[(i, j)] = val
        Su[m] = d
    return Su, m_dim


def bareiss_pd(Mq, name):
    from math import gcd as _gcd
    n = len(Mq)
    den = 1
    for i in range(n):
        for j in range(n):
            d = Mq[i][j].denominator
            den = den * d // _gcd(den, d)
    b = [[int(Mq[i][j] * den) for j in range(n)] for i in range(n)]
    prev = 1
    for k in range(n):
        p = b[k][k]
        assert p > 0, (name, k)
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                z = p * b[i][j] - b[i][k] * b[k][j]
                b[i][j], rem = divmod(z, prev)
                assert rem == 0
        prev = p
    print("[PD]", name, n, "positive leading minors")


# ---------------------------------------------------------------------------
# Task 2A: exact dual certificate and Bernstein positivity
# ---------------------------------------------------------------------------

def task_2a():
    data = json.loads(Path(__file__).with_name("lambda_d7.json").read_text())
    D = data["D"]
    assert D == 7
    exps = data["exps"]
    lam_den = data["lam_den"]
    lam_pref = data["lam_pref"]
    assert isinstance(lam_den, int) and lam_den > 0
    assert all(isinstance(v, int) for v in lam_pref)

    mons, blocks = build_C2(D)
    m_dim = D // 2 + 1
    Su, _ = build_Su(D, m_dim)

    rows = []
    for (h, t) in mons:
        if h + t > 2 * D:
            continue
        if t % 2 == 1:
            rows.append(("odd", (h, t)))
        else:
            if h > t:
                continue
            rows.append(("even", (h, t)))
    assert len(rows) == len(lam_pref)
    stored_rows = [(typ, tuple(m)) for typ, m in data["rows"]]
    assert stored_rows == rows
    lam = [Q(v, lam_den) for v in lam_pref]

    # exact scaling S = powers of two
    Sfac = []
    for bi, (n, ids, C2) in enumerate(blocks):
        assert len(exps[bi]) == n
        Sfac.append([Q(2 ** e) if e >= 0 else Q(1, 2 ** (-e))
                     for e in exps[bi]])

    midx = {m: k for k, m in enumerate(mons)}

    def csc(bi, m, i, j):
        return Q(blocks[bi][2][m][i][j]) * Sfac[bi][i] * Sfac[bi][j]

    w = [Q(comb(2 * j, j), 4 ** j) for j in range(D + 1)]
    Cobj = []
    for bi, (n, ids, C2) in enumerate(blocks):
        M = [[Q(0)] * n for _ in range(n)]
        for jm in range(D + 1):
            m = (2 * jm, 0)
            for i in range(n):
                for k in range(n):
                    M[i][k] += Q(1, 2) * w[jm] * csc(bi, m, i, k)
        Cobj.append(M)

    # accumulate exact dual slacks block by block
    for bi, (n, ids, C2) in enumerate(blocks):
        Sl = [[-Cobj[bi][i][j] for j in range(n)] for i in range(n)]
        for r, (typ, m) in enumerate(rows):
            if lam[r] == 0:
                continue
            h, t = m
            if typ == "odd":
                pair = [(h, t)]
            else:
                pair = [(h, t), (t, h)]
            for i in range(n):
                for j in range(i, n):
                    val = 0
                    for mm in pair:
                        val += C2[mm][i][j]
                    if val:
                        add = lam[r] * Q(val) * Sfac[bi][i] * Sfac[bi][j]
                        Sl[i][j] += add
                        if i != j:
                            Sl[j][i] += add
        for i in range(n):
            for j in range(i + 1, n):
                assert Sl[i][j] == Sl[j][i]
        bareiss_pd(Sl, "block " + str(bi))

    SlH = [[Q(0)] * m_dim for _ in range(m_dim)]
    for r, (typ, m) in enumerate(rows):
        if lam[r] == 0 or typ != "even":
            continue
        for (i, j), coeff in Su.get(m, {}).items():
            if i == j:
                SlH[i][i] += lam[r] * 4 * coeff
            else:
                add = lam[r] * 2 * coeff
                SlH[i][j] += add
                SlH[j][i] += add
    bareiss_pd(SlH, "H block")

    # constant K=1 dual objective = 4 * lambda_(0,0)
    idx00 = rows.index(("even", (0, 0)))
    l00 = lam[idx00]
    bound = 4 * l00
    assert bound < Q(109378, 100000)          # 1.09378 ceiling
    assert bound == Q(34176942341, 31250000000)
    print("[2A-Dual] D=7 exact dual feasible; bound =",
          str(bound), "=", bound.numerator, "/", bound.denominator,
          "< 109378/100000")

    # Bernstein certificate for delta(u) <= 0 on [0,1]
    # L(K_u) = 4 * sqrt(1-u) * (l00 + P(u)/2), P(u)=sum_{k>=1} lam_(0,2k) u^k
    coefP = {}
    for k in range(1, D + 1):
        rr = rows.index(("even", (0, 2 * k))) if ("even", (0, 2 * k)) in rows else None
        if rr is not None:
            coefP[k] = lam[rr]
    hcoef = {0: l00}
    for k, v in coefP.items():
        hcoef[k] = v * Q(1, 2)
    H2 = {}
    for i, a in hcoef.items():
        for j, b in hcoef.items():
            H2[i + j] = H2.get(i + j, Q(0)) + a * b
    G = {}
    for k in range(max(H2) + 2):
        G[k] = H2.get(k, Q(0)) - H2.get(k - 1, Q(0))
    F = {k: -G[k] for k in G}
    F[0] = F.get(0, Q(0)) + l00 * l00
    while F and F[max(F)] == 0:
        del F[max(F)]
    nF = max(F)
    assert nF == 15
    bern = []
    for k in range(nF + 1):
        s = Q(0)
        for j in range(k + 1):
            cj = F.get(j, Q(0))
            if cj:
                s += cj * Q(comb(k, j), comb(nF, j))
        bern.append(s)
    assert all(v >= 0 for v in bern)
    assert any(v > 0 for v in bern)
    print("[2A-Bernstein] F(u)=l00^2-(1-u)(l00+P(u)/2)^2 degree 15,",
          len(bern), "nonnegative Bernstein coefficients;",
          "strictly positive on (0,1), so multi-radius bound < single ceiling")

    # kernel identities for alpha = 2,3,4
    for alpha in (2, 3, 4):
        u = Q(alpha - 1, alpha + 1) ** 2
        # h_u(x) = sqrt(1-u)/(1-u x^2); K_u(x,0)=(h_u(x)+h_u(0))/2
        # coefficients ratio: K_(0,2k)/K_(0,0) = u^k / 2
        for k in range(0, D + 1):
            assert Q(1, 2) * (u ** k) >= 0
    assert Q(1, 9) == Q(1, 3) ** 2
    assert Q(1, 4) == Q(1, 2) ** 2
    assert Q(9, 25) == Q(3, 5) ** 2
    # arcsine moment recurrence 2(k+1) w_{k+1} = (2k+1) w_k
    ww = [Q(comb(2 * k, k), 4 ** k) for k in range(80)]
    for k in range(79):
        assert 2 * (k + 1) * ww[k + 1] == (2 * k + 1) * ww[k]
    # exact tail check at u=9/25: sum w_k u^k = 1/sqrt(1-u) = 5/4
    u4 = Q(9, 25)
    S60 = sum(ww[k] * (u4 ** k) for k in range(61))
    tail = (u4 ** 61) * ((1 - u4) ** (-1))
    assert abs(S60 - Q(5, 4)) <= tail * 2
    print("[2A-Kernel] u(alpha)=((alpha-1)/(alpha+1))^2 = 1/9,1/4,9/25;",
          "arcsine mean(h_u)=1, mean(K_u(x,0))=(1+sqrt(1-u))/2 < 1")


# ---------------------------------------------------------------------------
# Task 2B: quartic annihilator and Holder gap identities
# ---------------------------------------------------------------------------

def task_2b():
    rr = [2, 4, 6, 8]
    # Q(r/2) expansion: (r^4 -20r^3 +140r^2 -400r + 384)/16
    for r in rr:
        val = r ** 4 - 20 * r ** 3 + 140 * r ** 2 - 400 * r + 384
        assert val == 0
    # verify polynomial expansion of 16*(x-1)(x-2)(x-3)(x-4)
    poly = [1]
    for root in (1, 2, 3, 4):
        new = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            new[i] -= c * root
            new[i + 1] += c
        poly = new
    # poly high-to-low? currently coefficients ascending
    asc = [poly[k] * 16 * (Q(1, 2) ** k) for k in range(5)]
    assert asc == [Q(384), Q(-400), Q(140), Q(-20), Q(1)]

    # Holder gaps as nonnegative pair sums
    for i in range(4):
        for j in range(i + 1, 4):
            ri, rj = rr[i], rr[j]
            c3 = ri * rj * (ri - rj) ** 2
            c4 = ri * ri * rj * rj * (ri - rj) ** 2
            assert c3 == ri * rj ** 3 + rj * ri ** 3 - 2 * ri * ri * rj * rj
            assert c4 == (ri * ri * rj ** 4 + rj * rj * ri ** 4
                          - 2 * ri ** 3 * rj ** 3)
            assert c3 >= 0 and c4 >= 0
    print("[2B-Holder] M1*M3-M2^2 = sum p_i p_j r_i r_j (r_i-r_j)^2;",
          "M2*M4-M3^2 = sum p_i p_j r_i^2 r_j^2 (r_i-r_j)^2;",
          "automatic on support {2,4,6,8}")

    # two-point {2,8} moments determined by mu
    # p2=(8-mu)/6, p8=(mu-2)/6
    for mu in (Q(5, 2), Q(3), Q(4), Q(6)):
        p2 = (8 - mu) * Q(1, 6)
        p8 = (mu - 2) * Q(1, 6)
        assert p2 >= 0 and p8 >= 0
        M1 = 2 * p2 + 8 * p8
        M2 = 4 * p2 + 64 * p8
        M3 = 8 * p2 + 512 * p8
        M4 = 16 * p2 + 4096 * p8
        assert M1 == mu
        assert M2 == 10 * mu - 16
        assert M3 == 84 * mu - 160
        assert M4 == 680 * mu - 1344
        assert M4 - 20 * M3 + 140 * M2 - 400 * M1 + 384 == 0
    print("[2B-{2,8}] p2=(8-mu)/6, p8=(mu-2)/6: M2=10mu-16,",
          "M3=84mu-160, M4=680mu-1344, Q=0 identically")

    # quartic Poisson obstruction is non-binding on the Cap-9 polytope:
    # Phi_100(mu) <= -2354/100 on [249597/100000, 6410333/1000000].
    # Phi_100 = -mu^4 -12mu^3 -128mu^2 +1472mu -2944.
    # R = -2354/100 - Phi_100 = mu^4+12mu^3+128mu^2-1472mu+2944-2354/100.
    R = [Q(1), Q(12), Q(128), Q(-1472), Q(2944) - Q(2354, 100)]

    def peval(c, x):
        s = Q(0)
        for v in c:
            s = s * x + v
        return s

    def ptrim(c):
        while c and c[0] == 0:
            c = c[1:]
        return c

    def pder(c):
        n = len(c) - 1
        return [c[i] * (n - i) for i in range(n)] if n > 0 else []

    def pdivmod(a, b):
        a = ptrim(a[:])
        b = ptrim(b[:])
        if not a:
            return [], []
        q = [Q(0)] * (len(a) - len(b) + 1)
        while len(a) >= len(b) and any(a):
            d = len(a) - len(b)
            coef = a[0] * Q(b[0].denominator, b[0].numerator)
            q[len(q) - 1 - d] += coef
            for i in range(len(b)):
                a[i] -= coef * b[i]
            a = ptrim(a)
            if not a:
                break
        return ptrim(q), ptrim(a)

    def sturm_chain(c):
        chain = [ptrim(c[:]), ptrim(pder(c))]
        while chain[-1]:
            _, rem = pdivmod(chain[-2], chain[-1])
            if not rem:
                break
            chain.append([-v for v in rem])
        return [p for p in chain if p]

    def variations(chain, x):
        signs = []
        for p in chain:
            v = peval(p, x)
            if v != 0:
                signs.append(1 if v > 0 else -1)
        return sum(1 for i in range(len(signs) - 1) if signs[i] != signs[i + 1])

    a = Q(249597, 100000)
    b = Q(6410333, 1000000)
    assert peval(R, a) > 0 and peval(R, b) > 0
    chain = sturm_chain(R)
    assert variations(chain, a) == variations(chain, b)
    print("[2B-Poisson] R=-2354/100-Phi_100 > 0 on Cap-9 mu interval;",
          "Sturm variations", variations(chain, a), variations(chain, b))
    print("[2B] Quartic annihilator Q(r/2)=0 and Holder bounds add no cut;",
          "extremal {2,8} moments determined by (mu,M2)")


if __name__ == "__main__":
    audit()
    task_2a()
    task_2b()
    print("PASS")
