#!/usr/bin/env python3
"""
Self-contained verification script for Paper #10:
  Sparse Free-2A Congruences, de Bruijn Tiling Obstructions,
  Finite-Perturbation Stability, and Sparse 2-Automata.

Suites:
  [S1] Base de Bruijn obstruction (25/25 cases across 5 mixed-radix sequences)
  [S2] Finite-perturbation stability (73/73 cases, adversarial F2 = [0..M0])
  [S3] Hole-density dichotomy (exact finite-window product to 1e-12 & infinite product > 5/6)
  [S4] Exhaustive sparse 2-DFAO scan for s = 2 (48 automata) and s = 3 (10,080 automata), both n = 0 conventions
"""
import itertools
import math
import random
from fractions import Fraction


def extend_periodic(base, n):
    return [base[i % len(base)] for i in range(n)]


def place_values(g, n):
    G = [1]
    for i in range(n):
        G.append(G[-1] * g[i])
    return G


def build_family(g, bound, kind):
    G = [1]
    while G[-1] <= bound:
        G.append(G[-1] * g[len(G) - 1])
    L = len(G) - 1
    out = []

    def rec(i, val):
        if i == L:
            if val <= bound:
                out.append(val)
            return
        if (kind == "S" and i % 2 == 1) or (kind == "T" and i % 2 == 0):
            choices = (0,)
        else:
            choices = range(g[i])
        for d in choices:
            nv = val + d * G[i]
            if nv > bound:
                break
            rec(i + 1, nv)

    rec(0, 0)
    return out


def suite1_base_debruijn():
    sequences = [
        ("(2,2,2,...)", extend_periodic([2], 40)),
        ("(3,3,3,...)", extend_periodic([3], 40)),
        ("(2,3,2,3,...)", extend_periodic([2, 3], 40)),
        ("(4,2,5,3,2,2,...)", extend_periodic([4, 2, 5, 3, 2, 2], 40)),
        ("(2,4,2,5,3,...)", extend_periodic([2, 4, 2, 5, 3], 40)),
    ]
    BOUND = 2_000_000
    total = 0
    for name, g in sequences:
        G = place_values(g, 35)
        ks = []
        for k in range(1, 15):
            mk = 1 + (g[2 * k] - 1) * G[2 * k] + G[2 * k + 1] + (g[2 * k + 3] - 1) * G[2 * k + 3] + G[2 * k + 4]
            if mk > BOUND:
                break
            ks.append((k, mk))
        top = max(mk for _, mk in ks)
        S = set(build_family(g, top, "S"))
        T = set(build_family(g, top, "T"))
        for k, mk in ks:
            total += 1
            assert mk not in S
            rS = sum(1 for s in S if (mk - s) in S)
            rT = sum(1 for t in T if (mk - 1 - t) in T)
            assert rS == 0 and rT == 0
    print(f"[S1 PASS] Base de Bruijn obstruction verified on {total}/{total} cases across 5 mixed-radix sequences.")


def suite2_stability():
    rng = random.Random(20261207)
    sequences = [
        ("(2,2,2,...)", extend_periodic([2], 40)),
        ("(3,3,3,...)", extend_periodic([3], 40)),
        ("(2,3,2,3,...)", extend_periodic([2, 3], 40)),
        ("(4,2,5,3,2,2,...)", extend_periodic([4, 2, 5, 3, 2, 2], 40)),
        ("exotic (4,2,16,2,64,2,...)", [4 ** (i // 2 + 1) if i % 2 == 0 else 2 for i in range(40)]),
    ]
    M0_values = [0, 5, 19, 47]
    BOUND = 2_500_000
    total = 0
    for name, g in sequences:
        G = place_values(g, 35)
        for M0 in M0_values:
            ks = []
            for k in range(1, 15):
                if G[2 * k] <= M0 + 1:
                    continue
                mk = (
                    (M0 + 1)
                    + (g[2 * k] - 1) * G[2 * k]
                    + G[2 * k + 1]
                    + (g[2 * k + 3] - 1) * G[2 * k + 3]
                    + G[2 * k + 4]
                )
                if mk > BOUND:
                    break
                ks.append((k, mk))
            if not ks:
                continue
            top = max(mk for _, mk in ks)
            S = build_family(g, top, "S")
            T = build_family(g, top, "T")
            A = set(2 * s for s in S if 2 * s <= 2 * top) | set(2 * t + 1 for t in T if 2 * t + 1 <= 2 * top)
            F1 = {a for a in A if a <= M0 and rng.random() < 0.5}
            F2 = set(range(M0 + 1))  # worst-case perturbation
            A_prime = (A - F1) | F2
            for k, mk in ks:
                total += 1
                target = 2 * mk
                r_Ap = sum(1 for a in A_prime if (target - a) in A_prime)
                assert r_Ap == 0 and mk not in A_prime
    print(f"[S2 PASS] Finite-perturbation stability verified on {total}/{total} adversarial cases (F2 = [0..M0]).")


def suite3_dichotomy():
    # (a) Bounded g = (2,2,2,...)
    g_bdd = extend_periodic([2], 40)
    G_bdd = place_values(g_bdd, 20)
    for K in (3, 5, 7):
        N = G_bdd[2 * K]
        S = build_family(g_bdd, N - 1, "S")
        sumset = {a + b for a in S for b in S if a + b < N}
        assert Fraction(len(sumset), N) == Fraction(3, 4) ** K

    # (b) Exotic g_{2j} = 4^{j+1}, g_{2j+1} = 2
    g_exo = [4 ** (i // 2 + 1) if i % 2 == 0 else 2 for i in range(20)]
    G_exo = place_values(g_exo, 12)
    for K in (1, 2, 3):
        N = G_exo[2 * K]
        S = build_family(g_exo, N - 1, "S")
        sumset = {a + b for a in S for b in S if a + b < N}
        exact = Fraction(1)
        for j in range(K):
            exact *= Fraction(2 * g_exo[2 * j] - 1, g_exo[2 * j] * g_exo[2 * j + 1])
        assert Fraction(len(sumset), N) == exact

    # Exact rational lower bound on infinite product:
    # prod_{j=0}^{inf} (1 - 1/(2 * 4^{j+1})) >= prod_{j=0}^{3} (...) * (1 - sum_{j>=4} 1/(2*4^{j+1}))
    prod4 = Fraction(1)
    for j in range(4):
        prod4 *= Fraction(2 * (4 ** (j + 1)) - 1, 2 * (4 ** (j + 1)))
    tail_sum = Fraction(1, 2 * (4 ** 5)) * Fraction(4, 3)
    lb = prod4 * (1 - tail_sum)
    assert lb > Fraction(5, 6)
    print(f"[S3 PASS] Hole-density dichotomy exact: bounded (3/4)^K -> 0; exotic prod >= {float(lb):.6f} > 5/6.")


def suite4_2dfao_s2_s3():
    # Enumerate nonnegative integer matrices of size s in {2, 3} with row sums <= 2 and rho(M) = sqrt(2).
    # For s = 2: char poly T^2 - 2 => tr = 0, det = -2.
    # For s = 3: char poly (T^2 - 2)(T - c1) = T^3 - c1 T^2 - 2 T + 2 c1 with |c1| <= 1.
    def has_rho_sqrt2(M):
        s = len(M)
        if s == 2:
            tr = M[0][0] + M[1][1]
            det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
            return tr == 0 and det == -2
        else:
            tr = M[0][0] + M[1][1] + M[2][2]
            c2 = (
                M[0][0] * M[1][1] - M[0][1] * M[1][0]
                + M[0][0] * M[2][2] - M[0][2] * M[2][0]
                + M[1][1] * M[2][2] - M[1][2] * M[2][1]
            )
            det = (
                M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
            )
            return abs(tr) <= 1 and c2 == -2 and det == -2 * tr

    def row_options(s):
        # Rows of length s with nonnegative ints summing to <= 2
        opts = []
        for r in itertools.product(range(3), repeat=s):
            if sum(r) <= 2:
                opts.append(r)
        return opts

    def row_options_tab(counts, s):
        # All transitions (t0, t1) in {0..s}^2 (where state s is dead/sink) matching row counts
        # For each digit d in {0, 1}, target state in {0..s}
        targets = []
        for st, c in enumerate(counts):
            targets.extend([st] * c)
        while len(targets) < 2:
            targets.append(s)  # dead state
        return sorted(set(itertools.permutations(targets)))

    for s, expected_mats in [(2, 2), (3, 69)]:
        opts = row_options(s)
        mats = [M for M in itertools.product(opts, repeat=s) if has_rho_sqrt2(M)]
        assert len(mats) == expected_mats, f"s={s}: got {len(mats)} != {expected_mats}"

        # Exhaustive scan of all compatible 2-DFAOs on these matrices
        # (both LSB and MSB, all nonempty masks, and both n = 0 conventions)
        N_check = 256
        for zero_reads_0 in (True, False):
            n_aut = 0
            odd_survivors = set()
            h1_survivors = 0
            for M in mats:
                ropts = [row_options_tab(M[i], s) for i in range(s)]
                for tab in itertools.product(*ropts):
                    # Add dead state self-loop
                    full_tab = list(tab) + [(s, s)]
                    for init in range(s):
                        for order in ("lsb", "msb"):
                            # Precompute state reached for each n in [0, N_check)
                            states = [0] * N_check
                            for n in range(N_check):
                                st = init
                                if n == 0:
                                    if zero_reads_0:
                                        st = full_tab[st][0]
                                else:
                                    digs = []
                                    x = n
                                    while x:
                                        digs.append(x & 1)
                                        x >>= 1
                                    if order == "msb":
                                        digs.reverse()
                                    for d in digs:
                                        st = full_tab[st][d]
                                states[n] = st
                            for mask in range(1, 1 << s):
                                n_aut += 1
                                seq = [1 if (states[n] < s and ((mask >> states[n]) & 1)) else 0 for n in range(N_check)]
                                # Quick check: odd part r_A(2m+1) = 2 mod 3 for m in [30, 100]
                                odd_ok = True
                                for m in range(30, 100):
                                    n = 2 * m + 1
                                    r = sum(seq[a] * seq[n - a] for a in range(n + 1))
                                    if r % 3 != 2:
                                        odd_ok = False
                                        break
                                if odd_ok:
                                    odd_survivors.add(tuple(seq[:64]))
                                    # Check full H1 on [60, 200]
                                    h1_ok = True
                                    for n in range(60, 200):
                                        if n % 2 == 0 and seq[n // 2] == 1:
                                            continue
                                        r = sum(seq[a] * seq[n - a] for a in range(n + 1))
                                        if r % 3 != 2:
                                            h1_ok = False
                                            break
                                    if h1_ok:
                                        h1_survivors += 1
            assert h1_survivors == 0
            print(
                f"[S4 PASS] s={s} (zero_reads_0={zero_reads_0}): {len(mats)} matrices (exact), "
                f"{n_aut:,d} automata scanned, {len(odd_survivors)} distinct odd-part supports, "
                f"{h1_survivors} full H1 survivors."
            )


if __name__ == "__main__":
    suite1_base_debruijn()
    suite2_stability()
    suite3_dichotomy()
    suite4_2dfao_s2_s3()
    print("\nALL PAPER #10 VERIFICATION SUITES PASSED!")
