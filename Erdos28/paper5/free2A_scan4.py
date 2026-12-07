"""
Empirical data point for the free-2A front at s = 4 active states.

Family ("Cantor type"): the transition matrix is block triangular with two
2x2 blocks of spectral radius sqrt(3) (the unique irreducible class
[[0,1],[3,0]]), plus unidirectional couplings.  This is the smallest shape in
which the odd part  f_0 f_1 = 1/(1-y)  can be solved exactly (f_0, f_1 from
two different SCCs).

For every such automaton (all transition tables, all non-empty masks, all
initial states, LSB and MSB) we test

    (H1)  r_A(n) = 2 (mod 3)  for all n not in 2A,  n >= n0,

and the odd part alone  r_A(2m+1) = 2 (mod 3)  for all m >= n0.
"""

import itertools
import sys
import os

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import free2A_scan3 as S


def structured_matrices():
    """4x4 matrices: two copies of [[0,1],[3,0]] on {0,1} and {2,3},
    plus unidirectional couplings with row sums <= 3."""
    mats = []
    for a in range(3):
        for b in range(3 - a):
            # A -> B coupling from state 0 only (row 0 has slack 2)
            A = [[0, 1, a, b],
                 [3, 0, 0, 0],
                 [0, 0, 0, 1],
                 [0, 0, 3, 0]]
            mats.append(A)
    for c in range(3):
        for d in range(3 - c):
            A = [[0, 1, 0, 0],
                 [3, 0, 0, 0],
                 [c, d, 0, 1],
                 [0, 0, 3, 0]]
            mats.append(A)
    # all relabelings, deduplicated
    out = set()
    for A in mats:
        for perm in itertools.permutations(range(4)):
            B = tuple(tuple(A[perm[i]][perm[j]] for j in range(4)) for i in range(4))
            out.add(B)
    return [list(map(list, A)) for A in out]


def main(N=243, N0=60):
    mats = structured_matrices()
    print("distinct labelled matrices:", len(mats))
    tot = 0
    sur = 0
    oddok = 0
    best = 10 ** 9
    bestodd = 10 ** 9
    hist = {}
    for A in mats:
        if not S.radius_exactly_sqrt3(A):
            continue
        tabs = [S.multinomial_tables(A[i]) for i in range(4)]
        if any(not t for t in tabs):
            continue
        for T0, T1, T2, T3 in itertools.product(*tabs):
            tab = [list(T0), list(T1), list(T2), list(T3), [4, 4, 4, 4]]
            for mask in range(1, 16):
                out = [1 if (mask >> s) & 1 else 0 for s in range(4)] + [0]
                for s0 in range(4):
                    for gen in (S.gen_lsb, S.gen_msb):
                        a = gen(tab, out, s0, N, 1)
                        if a.sum() == 0:
                            continue
                        tot += 1
                        r = np.convolve(a, a)[: N + 1]
                        last = 0
                        for n in range(1, N + 1):
                            if n % 2 == 0 and a[n // 2] == 1:
                                continue
                            if r[n] % 3 != 2:
                                last = n
                        oddlast = 0
                        for n in range(1, N + 1, 2):
                            if r[n] % 3 != 2:
                                oddlast = n
                        hist[last] = hist.get(last, 0) + 1
                        if last <= N0:
                            sur += 1
                            if sur <= 5:
                                print("   H1 survivor:", A, "mask", mask, "s0", s0,
                                      "|A|", int(a.sum()), "last", last)
                        if oddlast <= N0:
                            oddok += 1
                        best = min(best, last)
                        bestodd = min(bestodd, oddlast)
    print("automata tested                        :", tot)
    print("min max-violation of (H1) on [1,%d]    : %d  (n0 = %d)" % (N, best, N0))
    print("H1 survivors (all violations <= n0)    :", sur)
    print("min max odd violation                  :", bestodd)
    print("odd-part survivors                     :", oddok)
    print("histogram (lowest 8):", sorted(hist.items())[:8])


if __name__ == "__main__":
    main()
