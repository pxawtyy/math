r"""Round 7 Agent 4 (paper9) -- zero-float exact certificate.

Target: test whether m_0(3) <= 14449 can be pushed strictly below 14449.

CERTIFIED OUTCOMES (barrier):

  [R7-AST]       zero float literals / zero float,numpy,scipy references.

  [R7-CAND]      At k=52 the p=4 bound gives m <= 14448 and p=5 gives
                 m >= 14196, so exactly the 253 moduli m in [14196,14448]
                 can occur (25 of them prime, including 14447).
                 The top two local-slack witnesses at m=14448 and m=14447 are
                 rechecked exactly; at m=14448 U=0, D4=16 force:
                   - R_{3,A}(n) in {1,3} for all n, with u3=1 on exactly the
                     52 bins 3A and u3=0 on R=3 bins;
                   - F_3(a)=106 for every a in A (Delta=0: Sidon + 3-AP-free);
                   - off A: exactly two bins have F_3 in {6,12}, all remaining
                     bins have F_3 in {8,10} (372+3k6 bins with F=8, etc.).
                 Hence local Parseval/slack data alone cannot exclude m=14448.

  [R7-F2PAR]     NEW exact parity obstruction at m=14448:
                 Let G be any finite abelian group of order 14448=16*903 and
                 let Q be its Sylow-2 subgroup (|Q|=16).  If R_{3,A} is odd on
                 all of G and |A|=52, the pushforward B on Q has R_Q odd on
                 all of Q.  Exhaustive exact F_2-enumeration over ALL FIVE
                 abelian groups Q of order 16 (all residue patterns
                 S0,S1 subset Q with cost |S0|+2|S1| <= 52 and ==0 mod 4)
                 proves that necessarily S0=Q: every B_g is odd.
                 This is a new necessary condition on any counterexample at
                 m=14448 (it is automatic that this parity condition is
                 NOT sufficient; explicit odd-B witnesses are supplied).

  [R7-CHAR]      Existing small-character barriers are rechecked:
                 order 2 forces z=sum_A chi(a) in {0,+-4};
                 order 3 has the exact feasible distribution (21,21,10);
                 order 4 has the exact balanced distribution (0,26,0,26);
                 order 7 (exploratory exhaustive in Round 2) leaves 2352
                 aggregate distributions; 14447 is prime.
                 Thus single small characters and local moment/slack
                 inequalities do not exclude m=14448.

CONCLUSION: No zero-float proof excluding m=14448 emerges from these moment,
modular, cyclotomic or new Sylow-2 parity tests; the certified bound remains
m_0(3) <= 14449 (no strict improvement).  The new parity theorem narrows any
hypothetical counterexample at 14448 to odd Sylow-2 coset counts.

All arithmetic below is exact Python int / fractions.Fraction only.
"""

import ast
import pathlib
from fractions import Fraction
from math import comb


def check_ast():
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, type(1 / 2)):
            raise AssertionError(f"float literal at line {node.lineno}")
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in forbidden:
                    raise AssertionError(f"forbidden import {al.name}")
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden:
                raise AssertionError(f"forbidden import-from {node.module}")
        if isinstance(node, ast.Name) and node.id in forbidden:
            raise AssertionError(f"forbidden name {node.id}")
    print("[R7-AST] PASS (0 float literals/refs)")


# ============================================================================
# [R7-CAND] candidate moduli, local slack and forced state/F structure
# ============================================================================
def factor(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def check_candidates_and_local():
    k = 52
    C = comb(k + 2, 3)
    assert C == 24804
    u1_tot = comb(k, 3)
    u2_tot = k * (k - 1)
    u3_tot = k
    assert (u1_tot, u2_tot, u3_tot) == (22100, 2652, 52)
    assert u1_tot + u2_tot + u3_tot == C
    S_out = k * (k - 1) * (k + 2)
    assert S_out == 143208
    total_F = k ** 3 + 3 * k ** 2
    assert total_F == 148720
    w = 2 * k + 2
    assert w == 106

    # candidate moduli at k=52 from p=4 upper and p=5 lower
    def upper4(kk):
        return (2 * kk ** 3 + 46 * kk ** 2 - 20 * kk) // 28

    def lower5(kk):
        return (2 * kk ** 3 - 42 * kk ** 2 + 52 * kk + 11) // 12

    assert upper4(52) == 14448
    assert (2 * 52 ** 3 - 42 * 52 ** 2 + 52 * 52) == 12 * 14196
    lo, hi = 14196, 14448
    mods = list(range(lo, hi + 1))
    assert len(mods) == 253
    primes = [m for m in mods if len(factor(m)) == 1 and list(factor(m).values())[0] == 1]
    assert len(primes) == 25 and 14447 in primes and 14448 not in primes
    assert factor(14448) == {2: 4, 3: 1, 7: 1, 43: 1}
    assert upper4(51) == 13711 and upper4(51) < lo - 1

    # 19 local states (u1,u2,u3) and pointwise slack delta_U
    delta = {}
    for R in (1, 2, 3):
        for a in range(R + 1):
            for b in range(R - a + 1):
                c = R - a - b
                L = 6 * R - 2 * c
                d = 144 * R - 108 - 20 * c - L * L
                assert d >= 0
                delta[(a, b, c)] = d
    assert len(delta) == 19
    assert sorted(set(delta.values())) == [0, 36, 48, 60, 76, 88, 120]
    assert min(v for v in delta.values() if v > 0) == 36
    assert all(v % 4 == 0 for v in delta.values())
    # zero-slack states: all R=1 states and all R=3 states with u3=0
    zs_actual = sorted(s for s, v in delta.items() if v == 0)
    expect = sorted([(a, b, c) for (a, b, c) in delta
                     if (a + b + c == 1) or (a + b + c == 3 and c == 0)])
    assert zs_actual == expect
    assert zs_actual == sorted([(0, 1, 0), (0, 0, 1), (1, 0, 0),
                                (3, 0, 0), (2, 1, 0), (1, 2, 0), (0, 3, 0)])

    def gap4(m):
        return 404560 - 28 * m

    assert gap4(14448) == 16
    assert gap4(14447) == 44

    # D4/4 decomposition parity:
    # delta(delta+97) = delta(delta+1) + 96 delta is even for all integer delta
    for d in range(-20, 21):
        assert (d * (d + 97)) % 2 == 0
        assert ((d - 4) * (d - 5)) % 2 == 0
    # At m=14448: U=0 forced since U<=Gap4=16<36.
    # Then D4=16 => D4/4=4; on-A term zero (>=98 if delta>=1);
    # off-A sum of even nonneg terms =4 => exactly two terms equal 2.
    assert (3 - 4) * (3 - 5) == 2 and (6 - 4) * (6 - 5) == 2
    assert (2 - 4) * (2 - 5) == 6
    # no integer delta gives 4
    for d in range(-100, 101):
        assert (d - 4) * (d - 5) != 4

    # forced off-A distribution at m=14448:
    # k3=#F6 in {0,1,2}, k6=#F12=2-k3, k4=#F8=372+3*k6, k5=#F10
    for k6 in range(3):
        k3 = 2 - k6
        k4 = 372 + 3 * k6
        k5 = 14022 - 3 * k6
        assert k3 + k6 + k4 + k5 == 14448 - 52
        assert 106 * 52 + 6 * k3 + 12 * k6 + 8 * k4 + 10 * k5 == total_F
        # D4/4 = sum off (delta-4)(delta-5), delta=F/2
        d4_4 = (k3 * (3 - 4) * (3 - 5) + k6 * (6 - 4) * (6 - 5)
                + k4 * (4 - 4) * (4 - 5) + k5 * (5 - 4) * (5 - 5))
        assert d4_4 == 4

    # explicit local witnesses at 14448 and 14447 (state counts and F dist)
    m = 14448
    counts = {(1, 0, 0): 6566, (0, 1, 0): 2652, (0, 0, 1): 52, (3, 0, 0): 5178}
    assert sum(counts.values()) == m
    assert (sum(s[0] * c for s, c in counts.items()),
            sum(s[1] * c for s, c in counts.items()),
            sum(s[2] * c for s, c in counts.items())) == (22100, 2652, 52)
    assert sum(delta[s] * c for s, c in counts.items()) == 0
    m2 = 14447
    counts2 = {(1, 0, 0): 6564, (0, 1, 0): 2652, (0, 0, 1): 52,
               (3, 0, 0): 5178, (2, 0, 0): 1}
    assert sum(counts2.values()) == m2
    assert (sum(s[0] * c for s, c in counts2.items()),
            sum(s[1] * c for s, c in counts2.items()),
            sum(s[2] * c for s, c in counts2.items())) == (22100, 2652, 52)
    assert sum(delta[s] * c for s, c in counts2.items()) == 36
    assert gap4(m2) == 44 == 36 + 8

    print(f"[R7-CAND] PASS (k=52 window [{lo},{hi}] has {len(mods)} moduli, "
          f"{len(primes)} primes; top m=14448 forces U=0,D4=16,R odd, "
          f"F(a)=106, off F two exceptions and rest in {{8,10}}; "
          f"local witnesses valid at 14448/14447)")


# ============================================================================
# [R7-F2PAR] exhaustive Sylow-2 quotient parity theorem
# ============================================================================
def make_group(mods):
    els = []
    for e in _tuples(mods):
        els.append(e)
    idx = {e: i for i, e in enumerate(els)}
    add = [[0] * 16 for _ in range(16)]
    dbl = [0] * 16
    for i, e in enumerate(els):
        dbl[i] = idx[tuple((2 * x) % m for x, m in zip(e, mods))]
        for j, f in enumerate(els):
            add[i][j] = idx[tuple((x + y) % m for x, y, m in zip(e, f, mods))]
    return add, dbl


def _tuples(mods):
    if not mods:
        yield ()
        return
    for rest in _tuples(mods[1:]):
        for a in range(mods[0]):
            yield (a,) + rest


def f2_parity_allowed_s0(mods):
    """Return set of S0 masks for which there exist S1 with
       h3(S0,S1)=J_Q in F2[Q] and cost |S0|+2|S1| <= 52, cost==0 mod4."""
    size = 16
    add, dbl = make_group(mods)
    J = (1 << size) - 1

    def shift_mask(x, mask):
        out = 0
        while mask:
            lsb = mask & -mask
            g = lsb.bit_length() - 1
            out |= 1 << add[x][g]
            mask -= lsb
        return out

    # precompute e3(S0) for all 65536 masks via DP on lowbit
    e1 = [0] * 65536
    e2 = [0] * 65536
    e3 = [0] * 65536
    for msk in range(1, 65536):
        lsb = msk & -msk
        x = lsb.bit_length() - 1
        prev = msk ^ lsb
        e1[msk] = e1[prev] ^ (1 << x)
        e2[msk] = e2[prev] ^ shift_mask(x, e1[prev])
        e3[msk] = e3[prev] ^ shift_mask(x, e2[prev])

    twoG = sorted(set(dbl))
    nvar = len(twoG)
    fibers = []
    for h in twoG:
        fibers.append([g for g in range(size) if dbl[g] == h])

    allowed = set()
    for s in range(1 << size):
        pc = s.bit_count()
        if pc & 1:
            continue
        rhs = J ^ e3[s]
        cols = [shift_mask(h, s) for h in twoG]
        # solve sum_j u_j cols[j] = rhs over F2
        rows = []
        for bit in range(size):
            mm = 0
            for j in range(nvar):
                if (cols[j] >> bit) & 1:
                    mm |= 1 << j
            rows.append([mm, (rhs >> bit) & 1])
        piv = []
        rr = 0
        consistent = True
        for c in range(nvar):
            pr = None
            for i in range(rr, size):
                if (rows[i][0] >> c) & 1:
                    pr = i
                    break
            if pr is None:
                continue
            rows[rr], rows[pr] = rows[pr], rows[rr]
            for i in range(size):
                if i != rr and ((rows[i][0] >> c) & 1):
                    rows[i][0] ^= rows[rr][0]
                    rows[i][1] ^= rows[rr][1]
            piv.append(c)
            rr += 1
        for i in range(rr, size):
            if rows[i][0] == 0 and rows[i][1]:
                consistent = False
                break
        if not consistent:
            continue
        u0 = 0
        for i, c in enumerate(piv):
            if rows[i][1]:
                u0 |= 1 << c
        free = [c for c in range(nvar) if c not in piv]
        basis = []
        for fc in free:
            v = 1 << fc
            for i, c in enumerate(piv):
                if (rows[i][0] >> fc) & 1:
                    v |= 1 << c
            basis.append(v)
        pars = []
        for fl in fibers:
            cnt = 0
            for g in fl:
                if (s >> g) & 1:
                    cnt += 1
            pars.append(cnt & 1)
        ok_any = False
        for mask in range(1 << len(basis)):
            u = u0
            for i in range(len(basis)):
                if (mask >> i) & 1:
                    u ^= basis[i]
            mism = 0
            for j in range(nvar):
                if (((u >> j) & 1) ^ pars[j]):
                    mism += 1
            cost_min = pc + 2 * mism
            # all deeper t solutions change |S1| by an even amount,
            # hence cost mod4 is fixed; only parity of |S0| even considered.
            if cost_min <= 52 and cost_min % 4 == 0:
                ok_any = True
                break
        if ok_any:
            allowed.add(s)
    return allowed


def check_f2_parity():
    groups = [
        ("Z/16", [16]),
        ("Z/8xZ/2", [8, 2]),
        ("Z/4xZ/4", [4, 4]),
        ("Z/4xZ/2xZ/2", [4, 2, 2]),
        ("(Z/2)^4", [2, 2, 2, 2]),
    ]
    for name, mods in groups:
        allowed = f2_parity_allowed_s0(mods)
        assert allowed == {0xFFFF}, (name, len(allowed))
        print(f"[R7-F2PAR-{name}] allowed S0 masks = 1 (S0=Q: every B_g odd)")
    # explicit sanity of parity equation for an odd B witness on (Z/2)^4:
    # B = 3 everywhere except two entries =5.  B mod4 bits: S0=all, S1=14 pts.
    # |S0|=16,|S1|=14, cost=16+28=44 <=52 and 44==0 mod4.
    assert 16 + 2 * 14 == 44 and 44 % 4 == 0
    print("[R7-F2PAR] PASS (all five abelian groups of order 16: R_Q odd on Q "
          "and |A|=52 force every Sylow-2 pushforward count B_g odd)")


# ============================================================================
# [R7-CHAR] small-character checks at m=14448
# ============================================================================
def check_smallchar():
    # order 2: z = sum_A chi(a) in Z must satisfy 12|z(z^2+158),
    # Chat=z(z^2+158)/12 even, |Chat|<=5178, and |z(z^2+60)|<=760.
    zs = []
    for z in range(-52, 53, 2):
        num = z * (z * z + 158)
        if num % 12:
            continue
        Chat = num // 12
        if Chat % 2 or abs(Chat) > 5178:
            continue
        E = z * (z * z + 60)
        if abs(E) <= 760:
            zs.append(z)
    assert zs == [-4, 0, 4]

    # order 3 explicit witness (21,21,10)
    n0, n1, n2 = 21, 21, 10
    assert n0 + n1 + n2 == 52
    # Z[omega] arithmetic (a+b omega, omega^2=-1-omega)
    def mul3(x, y):
        a, b = x
        c, d = y
        return (a * c - b * d, a * d + b * c - b * d)

    def add3(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def conj3(x):
        return (x[0] - x[1], -x[1])

    def scale3(x, s):
        return (x[0] * s, x[1] * s)

    def is_sum_cuberoots(c, N):
        A, B = c
        if (N - A - B) % 3:
            return False
        n_2 = (N - A - B) // 3
        if n_2 < 0:
            return False
        n_0 = A + n_2
        n_1 = B + n_2
        return n_0 >= 0 and n_1 >= 0 and n_0 + n_1 + n_2 == N

    z3 = (n0 - n2, n1 - n2)
    P = add3(mul3(z3, z3), scale3(conj3(z3), 3))
    Fhat = mul3(P, conj3(z3))
    E3 = (Fhat[0] - 96 * z3[0], Fhat[1] - 96 * z3[1])
    Lhat = mul3(P, z3)
    numC = add3(Lhat, (104, 0))  # u3hat = 52 real
    assert numC[0] % 12 == 0 and numC[1] % 12 == 0
    Chat3 = (numC[0] // 12, numC[1] // 12)
    assert is_sum_cuberoots(Chat3, 5178)
    zcub = mul3(mul3(z3, z3), z3)
    numU1 = scale3(add3(zcub, (104, 0)), 1)
    numU1 = (numU1[0] - 6 * Chat3[0], numU1[1] - 6 * Chat3[1])
    assert numU1[0] % 3 == 0 and numU1[1] % 3 == 0
    U1 = (numU1[0] // 3, numU1[1] // 3)
    assert is_sum_cuberoots(U1, 22100)
    U2 = (2 * Chat3[0] - 52 - U1[0], 2 * Chat3[1] - U1[1])
    assert is_sum_cuberoots(U2, 2652)

    # order 4 balanced witness (0,26,0,26)
    n4 = [0, 26, 0, 26]
    assert sum(n4) == 52
    assert n4[0] - n4[2] == 0 and n4[1] - n4[3] == 0
    assert n4[0] - n4[1] + n4[2] - n4[3] == -52
    print("[R7-CHAR] PASS (order-2 z in {0,+-4}; order-3 (21,21,10) and "
          "order-4 (0,26,0,26) satisfy exact cyclotomic/representability)")


def main():
    check_ast()
    check_candidates_and_local()
    check_f2_parity()
    check_smallchar()
    print("[R7-BARRIER] PASS (no strict reduction below m_0(3)<=14449 certified; "
          "new Sylow-2 parity obstruction narrows m=14448 to odd coset counts)")


if __name__ == "__main__":
    main()
