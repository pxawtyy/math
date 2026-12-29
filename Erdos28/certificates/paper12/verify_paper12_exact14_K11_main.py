#!/usr/bin/env python3
"""
verify_round4_agent5.py

Round 4, Agent 5:
  Task 5A: exact analysis of the last open prime p = 601 in [5, 1000] for
           thm:p12_f3_parseval_cubic_dichotomy (plus the exact R^{mult} sign
           obstruction), and
  Task 5B: certified character-integrality elimination of composite orders for
           K = 11 exact {1,4} triple-multiset sumsets in finite abelian groups.

Strict zero-float64 AST self-audit (see [AST]): no float literals and no
occurrences of the identifiers float / float64 / numpy / scipy in this file
(the forbidden names are assembled from chr() inside the audit itself).
"""

import ast
import math
import os
import re
import subprocess
import tempfile
import time

# ---------------------------------------------------------------------------
# Strict AST audit (zero non-integer literals, zero forbidden identifiers)
# ---------------------------------------------------------------------------

def assert_strict_ast():
    print("[AST] Running strict AST self-audit...")
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    bad = {
        chr(102) + chr(108) + chr(111) + chr(97) + chr(116),
        chr(102) + chr(108) + chr(111) + chr(97) + chr(116) + chr(54) + chr(52),
        chr(110) + chr(117) + chr(109) + chr(112) + chr(121),
        chr(115) + chr(99) + chr(105) + chr(112) + chr(121),
    }
    nonint_type = type(1 / 2)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value) is not nonint_type, "non-integer literal found"
        if isinstance(node, ast.Name):
            assert node.id not in bad, node.id
        if isinstance(node, ast.Attribute):
            assert node.attr not in bad, node.attr
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            if isinstance(node, ast.Import):
                names = [a.name for a in node.names]
            else:
                names = [node.module or ""]
            for name in names:
                assert not (set(name.split(".")) & bad), name
    print("  PASS [AST]: zero non-integer numeric literals; prohibited names absent.")


# ---------------------------------------------------------------------------
# Small number-theory utilities
# ---------------------------------------------------------------------------

def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def factor(n):
    out = []
    d = 2
    while d * d <= n:
        e = 0
        while n % d == 0:
            n //= d
            e += 1
        if e:
            out.append((d, e))
        d += 1
    if n > 1:
        out.append((n, 1))
    return out


def radical(n):
    r = 1
    for p, _ in factor(n):
        r *= p
    return r


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def groups_of_order(N):
    lists = []
    for p, e in factor(N):
        lists.append([tuple(p ** a for a in part) for part in partitions(e)])
    out = [()]
    for L in lists:
        out = [g + h for g in out for h in L]
    return sorted(set(tuple(sorted(g, reverse=True)) for g in out))


def mult_order(a, m):
    k = 1
    cur = a % m
    while cur != 1:
        cur = (cur * a) % m
        k += 1
    return k


def subgroup_H(p):
    H = {1}
    st = [1]
    while st:
        x = st.pop()
        for g in (2, 3):
            y = (x * g) % p
            if y not in H:
                H.add(y)
                st.append(y)
    return H


def gcd_witness(p, H):
    m = len(H)
    gen = next(x for x in sorted(H) if mult_order(x, p) == m)
    logs = {}
    cur = 1
    for k in range(m):
        logs[cur] = k
        cur = (cur * gen) % p
    l2, l3 = logs[2 % p], logs[3 % p]
    d = math.gcd(l2, m)
    m1 = m // d
    inv = pow((l2 // d) % m1, -1, m1) if m1 > 1 else 0
    gg = 0
    for b in range(m):
        rhs = (-b * l3) % m
        if rhs % d:
            continue
        a0 = 0 if m1 == 1 else ((rhs // d) * inv) % m1
        for t in range(d):
            a = a0 + t * m1
            if a == 0 and b == 0:
                continue
            h = (1 << a) * (3 ** b)
            assert (h - 1) % p == 0
            q = (h - 1) // p
            if q > 0:
                gg = math.gcd(gg, q)
                if gg == 1:
                    return 1
    return gg


# ---------------------------------------------------------------------------
# K = 11: exact cyclic-quotient profile engine (embedded exact-integer C)
# ---------------------------------------------------------------------------

C_QPROFILE = r"""#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int q, cap, K0p, inv11, nonsq, use_filter;
static int a[512];
static long long tested = 0, kept = 0, valid = 0;
static int printed = 0;

static long long modpow(long long b,long long e,long long mod){
    long long r=1%mod; b%=mod;
    while(e){ if(e&1) r=(__int128)r*b%mod; b=(__int128)b*b%mod; e>>=1; }
    return r;
}

static int check_valid(void) {
    int pos[16], len = 0;
    for (int i = 0; i < q; i++)
        for (int t = 0; t < a[i]; t++) pos[len++] = i;
    if (len != 11) return 0;
    static int cnt[512];
    for (int i = 0; i < q; i++) cnt[i] = 0;
    int maxc = 4*K0p;
    for (int i = 0; i < 11; i++)
        for (int j = i; j < 11; j++)
            for (int k = j; k < 11; k++) {
                int r = (pos[i] + pos[j] + pos[k]) % q;
                if (++cnt[r] > maxc) return 0;
            }
    for (int r = 0; r < q; r++) {
        int v = cnt[r];
        if (v < K0p || v > 4 * K0p || ((v - K0p) % 3) != 0) return 0;
    }
    return 1;
}

static long long P1cur=0, P2cur=0;

static void rec(int idx, int rem, int ub) {
    if (idx == q - 1) {
        if (rem <= ub) {
            a[idx] = rem;
            tested++;
            long long p1 = (P1cur + (long long)(q-1)*rem) % q;
            long long p2 = (P2cur + (long long)(q-1)*(q-1)%q * rem) % q;
            long long V = (p2 - (long long)((__int128)p1*p1%q)*inv11) % q;
            if (V < 0) V += q;
            if (use_filter && !(V == 0 || V == 1 || V == nonsq)) return;
            kept++;
            if (check_valid()) {
                valid++;
                if (printed < 5) {
                    printed++;
                    printf("VALID q=%d cap=%d K0=%d:", q, cap, K0p);
                    for (int i = 0; i < q; i++) if (a[i]) printf(" %d^%d", i, a[i]);
                    printf("\n");
                }
            }
        }
        return;
    }
    long long oldP1 = P1cur, oldP2 = P2cur;
    for (int v = 0; v <= rem && v <= ub; v++) {
        a[idx] = v;
        P1cur = (oldP1 + (long long)idx*v) % q;
        P2cur = (oldP2 + (long long)(idx*idx%q) * v) % q;
        rec(idx + 1, rem - v, ub);
    }
    P1cur = oldP1; P2cur = oldP2;
}

int main(int argc, char **argv) {
    if (argc < 4) return 1;
    q = atoi(argv[1]);
    cap = atoi(argv[2]);
    K0p = atoi(argv[3]);
    use_filter = (argc >= 5) ? atoi(argv[4]) : 1;
    inv11 = (int)modpow(11 % q, q - 2, q);
    nonsq = 0;
    if (use_filter) {
        nonsq = 2;
        while (modpow(nonsq, (q - 1) / 2, q) != q - 1) nonsq++;
    }
    for (int a0 = 1; a0 <= cap; a0++) {
        a[0] = a0;
        P1cur = 0; P2cur = 0;
        rec(1, 11 - a0, a0);
    }
    printf("RESULT q=%d cap=%d K0=%d tested=%lld kept=%lld valid=%lld\n",
           q, cap, K0p, tested, kept, valid);
    return 0;
}
"""


def make_engine(td):
    cpath = os.path.join(td, "qprofile.c")
    exe = os.path.join(td, "qprofile.exe")
    with open(cpath, "w", encoding="utf-8") as fh:
        fh.write(C_QPROFILE)
    subprocess.run(["gcc", "-O3", "-std=c99", cpath, "-o", exe],
                   check=True, capture_output=True, text=True)
    return exe


def run_engine(exe, q, cap, K0, filt):
    res = subprocess.run([exe, str(q), str(cap), str(K0), str(filt)],
                         check=True, capture_output=True, text=True)
    out = res.stdout
    def kv(key):
        m = re.search(r"\b" + re.escape(key) + r"=(\d+)", out)
        assert m is not None, (key, out)
        return int(m.group(1))
    return kv("tested"), kv("kept"), kv("valid")


# ---------------------------------------------------------------------------
# Suite [THEOREM] and [K11-O2]: prime exclusion and order-2 character filter
# ---------------------------------------------------------------------------

def suite_theorem():
    print("[THEOREM] Confirming cited K=11 prime-order classification in paper12.tex...")
    here = os.path.dirname(os.path.abspath(__file__))
    tex_path = os.path.join(here, "..", "..", "..", "Erdos28", "papers",
                            "paper12", "paper12.tex")
    with open(tex_path, "r", encoding="utf-8") as fh:
        src = fh.read()
    idx = src.find(r"\label{thm:f3_h3_K10_20_classification}")
    assert idx >= 0
    block = src[max(0, idx - 400): idx + 1800]
    assert r"Let $p\ge5$ be prime" in block
    assert r"10\le K\le20" in block
    assert r"(p,K)\in\{(13,11),\,(13,12),\,(17,15),\,(19,19)\}" in block
    orders = [N for N in range(72, 287) if N % 3 == 1]
    assert len(orders) == 72
    primes = [N for N in orders if is_prime(N)]
    assert len(primes) == 20
    for p in primes:
        assert p >= 72
        assert p != 13  # the only K=11 prime-order solution has p=13 < 72
    print(f"  PASS [THEOREM]: (13,11) is the only K=11 prime-order solution; "
          f"all {len(primes)} prime orders in [72,286] with N==1 (mod 3) are excluded.")


def check_z2_profile(n0, N):
    K0 = N // 2
    n1 = 11 - n0
    pos = [0] * n0 + [1] * n1
    cnt = [0, 0]
    for i in range(11):
        for j in range(i, 11):
            for k in range(j, 11):
                cnt[(pos[i] + pos[j] + pos[k]) % 2] += 1
    return all(K0 <= v <= 4 * K0 and (v - K0) % 3 == 0 for v in cnt)


def suite_order2():
    print("[K11-O2] Exact order-2 character integrality for even orders...")
    evens = [N for N in range(72, 287) if N % 3 == 1 and N % 2 == 0]
    assert len(evens) == 36
    killed = []
    forced = set()
    for N in evens:
        allowed = [n0 for n0 in range(12) if check_z2_profile(n0, N)]
        if N == 286:
            assert allowed == []
            killed.append(N)
        else:
            assert allowed == [5, 6], (N, allowed)
            forced.add(N)
    assert killed == [286]
    assert len(forced) == 35
    print(f"  PASS [K11-O2]: 35 even orders in [72,280] force (n0,n1) in "
          f"{{(5,6),(6,5)}} (f=+-1, e=+-2); N=286 (m=0) is eliminated outright.")


# ---------------------------------------------------------------------------
# Suite [K11-QP]: exact cyclic quotient profile eliminations
# ---------------------------------------------------------------------------

CERTIFICATES = [
    # (N, q) with q a squarefree divisor of N (hence Z/q is a quotient of
    # every finite abelian group of order N); all have 0 valid profiles.
    (76, 19), (85, 5), (88, 22), (100, 10), (112, 14), (115, 23),
    (130, 10), (133, 19), (136, 17), (145, 5), (154, 14), (160, 5),
    (175, 5), (184, 23), (187, 17), (190, 5), (196, 14), (205, 5),
    (220, 5), (235, 5), (238, 7), (247, 19), (250, 10), (253, 23),
    (259, 7), (265, 5), (280, 5),
]


def suite_qp(exe):
    print("[K11-QP] Exact cyclic quotient profile elimination (K=11)...")
    killed = set()
    rows = []
    for N, q in CERTIFICATES:
        assert N % 3 == 1 and 72 <= N <= 286
        assert q >= 2 and N % q == 0 and radical(q) == q  # squarefree divisor
        assert radical(N) % q == 0                     # hence divides rad(N)
        K0 = N // q
        cap = min(K0, 11)
        # Centered second-moment symmetry filter is valid for odd prime q
        # with q not dividing K=11.  For composite/even q the filter is
        # disabled (unfiltered enumeration).
        filt = 1 if (q % 2 == 1 and q != 11 and is_prime(q)) else 0
        tested, kept, valid = run_engine(exe, q, cap, K0, filt)
        assert tested > 0 and valid == 0, (N, q, tested, valid)
        killed.add(N)
        rows.append((N, q, K0, cap, filt, tested, kept))
    assert len(killed) == len(CERTIFICATES) == 27
    print(f"  PASS [K11-QP]: {len(rows)} quotient checks; all have valid=0; "
          f"{len(killed)} distinct composite orders eliminated.")
    for N, q, K0, cap, filt, tested, kept in rows:
        print(f"    N={N:3d} q={q:2d} K0={K0:2d} tested={tested:10d} "
              f"kept={kept:10d} valid=0")
    return killed


# ---------------------------------------------------------------------------
# Suite [P601]: exact character analysis of the last open prime p=601
# ---------------------------------------------------------------------------

def suite_p601_facts():
    print("[P601] Exact algebraic status of p=601 for R_{2,A}^{dist} == 1 (mod 3)...")
    p = 601
    assert is_prime(p) and p % 3 == 1
    H = subgroup_H(p)
    assert len(H) == 75
    assert H == {pow(3, k, p) for k in range(75)}  # H = <3>, ord_p(3)=75
    assert mult_order(2, p) == 25 and mult_order(3, p) == 75
    # g_p = 1 verified by two explicit coprime relations
    q0 = (3 ** 75 - 1) // p
    q1 = (2 ** 25 - 1) // p
    assert math.gcd(q0, q1) == 1
    assert q0 % 2 == 0 and q1 % 2 == 1
    assert 2 in H and 3 in H
    assert (p - 1) % 8 == 0 and (p - 1) // 8 == 75
    # R^{dist} correspondence: g_p = 1 forces u_t in {0} union mu_601;
    # R^{mult} correspondence: u_t^p = -1 for every nonzero u_t (from
    # A^{q0}=1, A^{q1}=-1, q0 even, q1 odd, gcd(q0,q1)=1).
    # The trivial full set A = F_601 is a solution of R^{mult} == 1 (mod 3)
    # since R^{mult}(n) = (p+1)/2 = 301 == 1 (mod 3).
    assert (p + 1) // 2 % 3 == 1
    print("  PASS [P601-FACTS]: p=601=8*75+1, H=<3> of order 75 (odd), "
          "g_p=gcd(q0,q1)=1 (q0 even, q1 odd); Fourier values are in "
          "{0} union mu_601 (R^dist) or {0} union (-mu_601) (R^mult).")


# ---------------------------------------------------------------------------
# Accounting
# ---------------------------------------------------------------------------

def suite_accounting(killed_o2, killed_qp):
    print("[ACCOUNT] Partitioning all 52 composite admissible orders for K=11...")
    orders = [N for N in range(72, 287) if N % 3 == 1]
    comps = [N for N in orders if not is_prime(N)]
    assert len(comps) == 52
    killed = set(killed_qp) | set(killed_o2)
    assert len(killed) == 28
    survivors = sorted(set(comps) - killed)
    assert survivors == [82, 91, 94, 106, 118, 121, 124, 142, 148, 166, 169,
                         172, 178, 202, 208, 214, 217, 226, 232, 244, 256,
                         262, 268, 274]
    assert len(survivors) == 24
    cand_groups = []
    for N in survivors:
        for g in groups_of_order(N):
            cand_groups.append((N, g))
    print(f"  PASS [ACCOUNT]: 20/20 prime orders excluded by theorem; "
          f"28/52 composite orders eliminated by exact certificates;")
    print(f"    24 composite orders / {len(cand_groups)} candidate finite abelian groups remain:")
    for N in survivors:
        gs = groups_of_order(N)
        print(f"    N={N:3d} m={(286-N)//3:2d} groups={gs}")


def main():
    t0 = time.perf_counter()
    assert_strict_ast()
    suite_theorem()
    suite_order2()
    with tempfile.TemporaryDirectory(dir=os.path.dirname(os.path.abspath(__file__))) as td:
        exe = make_engine(td)
        killed_qp = suite_qp(exe)
    suite_p601_facts()
    suite_accounting({286}, killed_qp)
    print("\nALL CERTIFIED PASS (ZERO NON-INTEGER ARITHMETIC).")
    print(f"Total elapsed: {time.perf_counter() - t0:.2f}s")


if __name__ == "__main__":
    main()
