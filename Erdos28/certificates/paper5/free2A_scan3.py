"""
Independent re-run of the exhaustive search of Section 6 (free-2A system).

Universe: 3-DFAOs whose transition matrix M (active states, entries = number of
digits sent to that state, row sums <= 3) has spectral radius exactly sqrt(3).
No restriction on the 2x2/3x3 block structure a priori: we enumerate ALL such
matrices, all transition tables compatible with them, all non-empty output
masks, and both digit orders.

Tested condition (the "free 2A" system in F_3[[x]]):

    f(x)^2 - g(x^2) = 2/(1-x) + P(x),   supp(g) subset A = supp(f),  a_n in {0,1}

which is equivalent to

    (H1)  r_A(n) := #{a+b=n : a,b in A}  =  2 (mod 3)   for all n >= n0 with n not in 2A.

We report the maximum index of violation in [1,N] and count automata whose
violations all lie in [1,n0].
"""

import itertools
import sys
import os

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_paper5 import radius_exactly_sqrt3

N = 729          # 3^6
N0 = 60          # allowed transient


def multinomial_tables(row):
    """all assignments of digits 0,1,2 to destinations 0..s-1 such that
    #(digit with dest j) = row[j] for j<s."""
    counts = list(row)
    rest = 3 - sum(counts)
    if rest < 0:
        return []
    dests = []
    for j in range(len(counts)):
        dests += [j] * counts[j]
    dests += [-1] * rest           # -1 = dead state
    return list(set(itertools.permutations(dests)))


def matrices_with_rho_sqrt3():
    rows = [r for r in itertools.product(range(4), repeat=3) if sum(r) <= 3]
    out = []
    for rs in itertools.product(rows, repeat=3):
        A = [list(r) for r in rs]
        if radius_exactly_sqrt3(A):
            out.append(A)
    return out


def gen_lsb(tab, out, s0, N, ndead):
    """a_n, digits LSB -> MSB, no leading zeros (empty word for n = 0)."""
    T = [0] * (N + 1)
    S = len(tab)
    T[0] = sum(s * S ** s for s in range(S))
    for m in range(N + 1):
        if 3 * m > N:
            break
        tm = [(T[m] // S ** s) % S for s in range(S)]
        for d in range(3):
            n = 3 * m + d
            if n > N:
                break
            if m == 0 and d == 0:
                continue  # keep empty-word identity transition at n = 0
            nxt = [tm[tab[s][d]] for s in range(S)]
            T[n] = sum(nxt[s] * S ** s for s in range(S))
    a = np.zeros(N + 1, dtype=np.int64)
    for n in range(N + 1):
        st = (T[n] // S ** s0) % S
        a[n] = out[st]
    return a


def gen_msb(tab, out, s0, N, ndead):
    """a_n, digits MSB -> LSB, standard representation (n = 0 reads '0')."""
    a = np.zeros(N + 1, dtype=np.int64)
    for n in range(N + 1):
        digs = [0] if n == 0 else []
        m = n
        while m:
            digs.append(m % 3)
            m //= 3
        digs.reverse()
        s = s0
        for d in digs:
            s = tab[s][d]
        a[n] = out[s]
    return a


def max_violation(a):
    r = np.convolve(a, a)[: N + 1]
    last = 0
    cnt = 0
    for n in range(1, N + 1):
        if n % 2 == 0 and a[n // 2] == 1:
            continue
        if r[n] % 3 != 2:
            last = n
            cnt += 1
    return last, cnt, r


def main():
    mats = matrices_with_rho_sqrt3()
    sur = []
    hist = {}
    for A in mats:
        tables = [multinomial_tables(A[i]) for i in range(3)]
        if any(not t for t in tables):
            continue
        for T0, T1, T2 in itertools.product(*tables):
            tab = [list(T0), list(T1), list(T2), [3, 3, 3]]
            for mask in range(1, 8):
                out = [1 if (mask >> s) & 1 else 0 for s in range(3)] + [0]
                for s0 in range(3):
                    for gen in (gen_lsb, gen_msb):
                        a = gen(tab, out, s0, N, 1)
                        if a.sum() == 0:
                            continue
                        last, cnt, _ = max_violation(a)
                        key = (tuple(A[0]), tuple(A[1]), tuple(A[2]))
                        hist[last] = hist.get(last, 0) + 1
                        if last <= N0:
                            sur.append((key, mask, s0, int(a.sum()), last,
                                        [i for i in range(N + 1) if a[i]][:12]))
    print("matrices with rho = sqrt(3):", len(mats))
    print("automata tested              :", sum(hist.values()))
    print("min max_violation            :", min(hist) if hist else None)
    print("automata with max_violation <= %d : %d" % (N0, len(sur)))
    for s in sur[:10]:
        print("   survivor:", s)
    print("histogram (lowest 10 values):")
    for k in sorted(hist)[:10]:
        print("   max_viol=%-5d count=%d" % (k, hist[k]))


if __name__ == "__main__":
    main()
