#!/usr/bin/env python3
"""
verify_order3_pds_cyclotomic.py -- Zero-float64 Certification of the Cyclotomic/Galois
Obstruction to the Order-3 PDS/SRG Moment Barrier (paper9, rem:order3_pds_barrier).

Eliminates the three Ma-surviving SRG(m, K=k(k-1), lam, mu_s) parameter sets with s = -k
on 240 <= m <= 142,586:
    (m, k, r, s, lambda, mu_s) =
      (4096,  40, 24, -40, 584, 600),
      (10935, 45, 36, -45, 351, 360),
      (27951, 66, 55, -66, 649, 660).

Exact checks:
  [C1] Reproduces the 22 integral SRG parameter sets with s = -k on [240, 142,586]
       and isolates the 3 Ma survivors above.
  [C2] Cyclic case G = Z/mZ: characters of exact order e > 1 form a single Galois orbit
       of size phi(e), and since r, s are rational integers, chi(D) depends only on e.
       Character orthogonality sum_{ord(chi) | d} chi(D) = d * |{x in D : d | x}|
       (integer in [0, m], divisible by d) eliminates ALL valid assignments for all 3 sets.
  [C3] Elementary universal proof for m = 27951 = 3 * 7 * 11^3 in ANY finite abelian group:
       d = 3, 7, 21 force b_3 = 0, b_7 = 1, b_21 = 0, giving m_r == 2*0 + 6*1 + 12*0 = 6 (mod 10),
       contradicting m_r = 15210 == 0 (mod 10) (since 10 | phi(e) whenever 11 | e).
  [C4] General finite abelian extension via exact integer CP-SAT (zero floats) on the
       Galois-orbit orthogonality system for H = dG:
         - order  4096:  4/77 abelian structures INFEASIBLE (incl. cyclic [12]);
         - order 10935:  4/15 abelian structures INFEASIBLE (incl. cyclic [7] x [1]);
         - order 27951:  3/3  abelian structures INFEASIBLE (eliminated in all abelian groups).

Uses exclusively int, SymPy (divisors, totient), and pure-integer OR-Tools CP-SAT
variables/constraints (ZERO float64).
"""

import time
from collections import Counter
from itertools import product

import sympy as sp
from ortools.sat.python import cp_model


# ---------------------------------------------------------------------------
# [C1] Exact enumeration of SRG survivors + Krein / absolute / Ma filters
# ---------------------------------------------------------------------------
def enumerate_srg_survivors():
    total_all = []
    for k in range(3, 500):
        K = k * (k - 1)
        for d in range(1, 2 * k - 1):
            num = k**3 - d * k
            den = 2 * k - 1 - d
            if num % den != 0:
                continue
            m = num // den
            if not (240 <= m <= 142586):
                continue
            if k * (k - 1) * (k - 2) > 18 * m or m > k**3:
                continue
            S1 = k * (m - k)
            if S1 % d != 0:
                continue
            m_r = S1 // d
            m_s = m - 1 - m_r
            if m_r <= 0 or m_s <= 0:
                continue
            r = d - k
            s = -k
            lam = K + r * s + r + s
            mu_s = K + r * s
            if not (0 <= lam < K and 0 <= mu_s <= K):
                continue
            s2_num = 2 * m * k - m - k * k * k
            if s2_num <= 0:
                continue
            lhs_int = k * k * (k**6 * (m - k) + k * (s2_num**2))
            rhs_int = m * (m - k) * k * k * (
                24 * k * (k - 1) * (k - 2) - 108 * m + 117 * k * (k - 1) + 109 * k
            )
            if lhs_int > rhs_int:
                continue
            k1_ok = (r + 1) * (K + r + 2 * r * s) <= (K + r) * (s + 1) ** 2
            k2_ok = (s + 1) * (K + s + 2 * r * s) <= (K + s) * (r + 1) ** 2
            abs_ok = (2 * m <= m_r * (m_r + 3)) and (2 * m <= m_s * (m_s + 3))
            ma_ok = (m % d == 0) and ((K - s) % d == 0)
            total_all.append({
                "m": m, "k": k, "d": d, "r": r, "s": s, "K": K,
                "m_r": m_r, "m_s": m_s, "lam": lam, "mu_s": mu_s,
                "krein_ok": k1_ok and k2_ok,
                "abs_ok": abs_ok,
                "ma_ok": ma_ok,
            })
    return total_all


def candidate_triples():
    all_srgs = enumerate_srg_survivors()
    nondeg = [x for x in all_srgs if x["r"] > 0]
    assert len(all_srgs) == 22
    assert all(x["krein_ok"] for x in all_srgs)
    assert all(x["abs_ok"] for x in nondeg)
    ma = [x for x in nondeg if x["ma_ok"]]
    assert [(x["m"], x["k"]) for x in ma] == [(4096, 40), (10935, 45), (27951, 66)]
    return ma


# ---------------------------------------------------------------------------
# [C2] Cyclotomic obstruction for cyclic G = Z/mZ
# ---------------------------------------------------------------------------
def cyclic_assignment_check(m, k, r, s):
    K = k * (k - 1)
    mr_num = -K - (m - 1) * s
    assert mr_num % (r - s) == 0
    mr = mr_num // (r - s)
    orders = [d for d in sp.divisors(m) if d > 1]
    phis = [int(sp.totient(d)) for d in orders]

    assignments = []

    def rec(i, rem, cur):
        if rem < 0:
            return
        if i == len(orders):
            if rem == 0:
                assignments.append(tuple(cur))
            return
        rec(i + 1, rem - phis[i], cur + [r])
        rec(i + 1, rem, cur + [s])

    rec(0, mr, [])
    assert assignments

    failures = []
    survivors = []
    for vals in assignments:
        bad = None
        for d in orders:
            total = K + sum(vals[i] * phis[i] for i, e in enumerate(orders) if d % e == 0)
            if total < 0 or total > m:
                bad = (d, total, total % d, "range")
                break
            if total % d != 0:
                bad = (d, total, total % d, "divisibility")
                break
        if bad is None:
            survivors.append(vals)
        else:
            failures.append((vals, bad))

    assert not survivors, (m, k, survivors)
    return {"m": m, "k": k, "m_r": mr, "n_assignments": len(assignments), "first_failures": failures}


# ---------------------------------------------------------------------------
# [C3] Elementary universal proof for m = 27951 = 3 * 7 * 11^3
# ---------------------------------------------------------------------------
def verify_27951_elementary():
    m, k, r, s = 27951, 66, 55, -66
    K = k * (k - 1)
    mr = (-K - (m - 1) * s) // (r - s)
    assert (K, r - s, mr) == (4290, 121, 15210)

    # In ANY abelian group of order 3 * 7 * 11^3, there is a unique Galois orbit
    # of size phi(e) for each e in {3, 7, 21}.
    valid_b3 = [b3 for b3 in (0, 1) if (K + 2 * s + 2 * (r - s) * b3) % 3 == 0]
    valid_b7 = [b7 for b7 in (0, 1) if (K + 6 * s + 6 * (r - s) * b7) % 7 == 0]
    assert valid_b3 == [0] and valid_b7 == [1]
    valid_b21 = [
        b21
        for b21 in (0, 1)
        if (K + 2 * s + 6 * r + 12 * s + 12 * (r - s) * b21) % 21 == 0
    ]
    assert valid_b21 == [0]
    assert 2 * 0 + 6 * 1 + 12 * 0 == 6
    assert mr % 10 == 0
    for e in sp.divisors(m):
        if e % 11 == 0:
            assert int(sp.totient(e)) % 10 == 0


# ---------------------------------------------------------------------------
# [C4] General finite abelian group extension (exact integer CP-SAT)
# ---------------------------------------------------------------------------
def partitions(n, maxpart=None):
    if maxpart is None or maxpart > n:
        maxpart = n
    if n == 0:
        yield []
        return
    for p in range(maxpart, 0, -1):
        for rest in partitions(n - p, min(p, n - p)):
            yield [p] + rest


def group_char_order_counts(prime_parts):
    prime_counts = []
    for p, part in prime_parts:
        maxa = max(part)
        div_counts = {j: p ** sum(min(a, j) for a in part) for j in range(maxa + 1)}
        exact = {1: 1}
        for j in range(1, maxa + 1):
            exact[p**j] = div_counts[j] - div_counts[j - 1]
        prime_counts.append(exact)

    cur = {1: 1}
    for exact in prime_counts:
        nxt = {}
        for o, c in cur.items():
            for pe, ce in exact.items():
                nxt[o * pe] = nxt.get(o * pe, 0) + c * ce
        cur = nxt
    return cur


def abelian_congruence_status(parts_dict, m, k, r, s):
    prime_parts = sorted((p, list(part)) for p, part in parts_dict.items())
    chars = group_char_order_counts(prime_parts)
    K = k * (k - 1)
    mr_num = -K - (m - 1) * s
    assert mr_num % (r - s) == 0
    mr = mr_num // (r - s)

    exp = 1
    for p, part in prime_parts:
        exp *= p ** max(part)
    divs = sp.divisors(exp)

    model = cp_model.CpModel()
    b = {}
    for e in divs:
        if e == 1:
            continue
        Me = chars.get(e, 0)
        if Me == 0:
            continue
        phi = int(sp.totient(e))
        assert Me % phi == 0
        b[e] = model.NewIntVar(0, Me // phi, f"b{e}")

    model.Add(sum(b[e] * int(sp.totient(e)) for e in b) == mr)

    for d in divs:
        if d == 1:
            continue
        size_dG = 1
        for p, part in prime_parts:
            vp = 0
            dd = d
            while dd % p == 0:
                vp += 1
                dd //= p
            size_dG *= p ** sum(max(a - vp, 0) for a in part)
        mod_quot = m // size_dG

        expr = K
        for e in b:
            if d % e == 0:
                phi = int(sp.totient(e))
                Me = chars[e]
                expr += s * Me + (r - s) * b[e] * phi
        q = model.NewIntVar(0, size_dG, f"q{d}")
        model.Add(expr == mod_quot * q)

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 8
    solver.parameters.max_time_in_seconds = 30
    status = solver.Solve(model)
    assert status in (cp_model.INFEASIBLE, cp_model.OPTIMAL, cp_model.FEASIBLE), (
        parts_dict,
        solver.StatusName(status),
    )
    return solver.StatusName(status)


def all_abelian_obstruction(m, k, r, s, prime_partitions):
    keys = list(prime_partitions.keys())
    plist = [prime_partitions[p] for p in keys]
    return [
        ({p: list(part) for p, part in zip(keys, combo)}, abelian_congruence_status({p: list(part) for p, part in zip(keys, combo)}, m, k, r, s))
        for combo in product(*plist)
    ]


def main():
    t0 = time.time()
    cands = candidate_triples()
    print("[C1] PASS: 22 SRG sets with s=-k on [240, 142586]; Krein/absolute/Ma leave 3 survivors:")
    for x in cands:
        print(
            f"     m={x['m']}, k={x['k']}, r={x['r']}, s={x['s']}, "
            f"lambda={x['lam']}, mu_s={x['mu_s']}, m_r={x['m_r']}, m_s={x['m_s']}"
        )

    for x in cands:
        info = cyclic_assignment_check(x["m"], x["k"], x["r"], x["s"])
        print(f"  m={x['m']}: {info['n_assignments']} cyclic assignment(s) (m_r={info['m_r']}), all fail:")
        for _, (d, total, rem, kind) in info["first_failures"]:
            print(f"    d={d:>5}: sum={total:>6}, sum mod d={rem} ({kind})")
    print("[C2] PASS: All 3 Ma-surviving parameter sets eliminated in cyclic Z/mZ.")

    verify_27951_elementary()
    print("[C3] PASS: Elementary mod-10 proof eliminates (27951, 66) in ALL finite abelian groups.")

    specs = [
        (4096, 40, 24, -40, {2: list(partitions(12))}, 4, 77),
        (10935, 45, 36, -45, {3: list(partitions(7)), 5: [[1]]}, 4, 15),
        (27951, 66, 55, -66, {3: [[1]], 7: [[1]], 11: list(partitions(3))}, 3, 3),
    ]
    for m, k, r, s, pp, exp_infeas, exp_total in specs:
        res = all_abelian_obstruction(m, k, r, s, pp)
        assert len(res) == exp_total
        infeas = [d for d, st in res if st == "INFEASIBLE"]
        assert len(infeas) == exp_infeas, (m, len(infeas), exp_infeas)
        cyc = {p: [sum(parts[0])] for p, parts in pp.items()}
        assert cyc in infeas, (m, cyc, infeas)
        print(f"  order {m:>5}: {len(infeas)}/{len(res)} abelian structures INFEASIBLE (incl. cyclic)")
    print("[C4] PASS: General finite abelian CP-SAT congruences verified (order 27951: 3/3 INFEASIBLE).")

    print(f"\nALL [C1]--[C4] CERTIFIED PASS (ZERO float64) in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
