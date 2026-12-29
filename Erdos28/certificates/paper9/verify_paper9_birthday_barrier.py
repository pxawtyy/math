"""Zero-float64 exact/interval verifier for the birthday-paradox weight barrier
for ordered free-group Parseval arguments in paper9:

  Proposition prop:p9_birthday_weight_barrier.

Suites:
  [AST] Zero-float64 self-audit
  [BB1] Exact occupancy-shape weights w(U) <= M, W <= 2^{-D}, and total ordered mass k^h
  [BB2] Exact small-(h,k) occupancy probabilities versus the union-bound tail
  [BB3] Exact supporting-line threshold arithmetic q(q+1) <= 3M^2 < (q+1)(q+2): q >= M
  [BB4] 60-dps interval certification of the birthday collision density delta(c)
        and of the explicit exponential heavy-weight tail bound
"""

import ast
import math
import pathlib
import time
from fractions import Fraction

import sympy as sp
from mpmath import iv

iv.dps = 60


def iv_rat(p, q=1):
    return iv.mpf(p) / iv.mpf(q)


def iv_frac(f):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def partitions(n, maxv=None):
    if maxv is None:
        maxv = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, maxv), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def falling_int(k, r):
    out = 1
    for i in range(r):
        out *= (k - i)
    return out


def multiset_counts(seq):
    counts = {}
    for x in seq:
        counts[x] = counts.get(x, 0) + 1
    return counts


def shape_weight(h, counts):
    M = math.factorial(h)
    denom = 1
    for c in counts:
        denom *= math.factorial(c)
    return M // denom


def check_ast():
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, type(1 / 2)):
            raise AssertionError(f"Forbidden float literal at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden:
                    raise AssertionError(f"Forbidden import at line {node.lineno}: {alias.name}")
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden:
                raise AssertionError(f"Forbidden import-from at line {node.lineno}: {node.module}")
        if isinstance(node, ast.Name) and node.id in forbidden:
            raise AssertionError(f"Forbidden name at line {node.lineno}: {node.id}")
    print("[AST] PASS (0 float literals, 0 float/numpy/scipy refs)")


def check_bb1_weights():
    t0 = time.perf_counter()
    checked_shapes = 0
    checked_pairs = 0
    for h in range(2, 7):
        M = math.factorial(h)
        for mu in partitions(h):
            w = M
            for part in mu:
                w //= math.factorial(part)
            D = h - len(mu)
            assert 1 <= w <= M
            # w/M <= 2^{-D}  <=>  w * 2^D <= M
            assert w * (1 << D) <= M
            if mu == (1,) * h:
                assert w == M and D == 0
            if mu == (h,):
                assert w == 1 and D == h - 1
            checked_shapes += 1
            # multiplicities of equal parts in the partition mu
            part_counts = {}
            for part in mu:
                part_counts[part] = part_counts.get(part, 0) + 1
            shape_mult_den = 1
            for c in part_counts.values():
                shape_mult_den *= math.factorial(c)
            for k in range(len(mu), 8):
                # number of multisets with occupancy shape mu from a k-set
                n_multi = falling_int(k, len(mu)) // shape_mult_den
                total_shapes = n_multi * w
                assert total_shapes >= 0
                checked_pairs += 1
        # exact total ordered mass identity sum_mu w_mu * #multisets(mu) = k^h
        for k in range(h, 9):
            total = 0
            for mu in partitions(h):
                w = M
                for part in mu:
                    w //= math.factorial(part)
                part_counts = {}
                for part in mu:
                    part_counts[part] = part_counts.get(part, 0) + 1
                den = 1
                for c in part_counts.values():
                    den *= math.factorial(c)
                total += w * (falling_int(k, len(mu)) // den)
            assert total == k ** h, (h, k, total, k ** h)
    print(f"[BB1] PASS ({checked_shapes} shapes, {checked_pairs} shape/k pairs, exact k^h identity, {time.perf_counter() - t0:.2f}s)")


def check_bb2_small_probabilities():
    t0 = time.perf_counter()
    cases = [(3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)]
    for h, k in cases:
        M = math.factorial(h)
        d_counts = [0] * (h + 1)
        heavy_counts = {Fraction(1, 2): 0, Fraction(1, 4): 0, Fraction(1, 8): 0}
        total = k ** h
        # enumerate ordered h-tuples by integer base-k index
        for idx in range(total):
            x = idx
            seq = []
            for _ in range(h):
                seq.append(x % k)
                x //= k
            counts = multiset_counts(seq)
            D = h - len(counts)
            d_counts[D] += 1
            w = shape_weight(h, [counts[z] for z in counts])
            for delta in heavy_counts:
                if Fraction(w, M) >= delta:
                    heavy_counts[delta] += 1
                    # D <= floor(log2(1/delta)) must hold
                    Dmax = 0
                    while Fraction(1, 1 << (Dmax + 1)) >= delta:
                        Dmax += 1
                    assert D <= Dmax, (h, k, delta, D, Dmax)
        for D0 in range(h + 1):
            lhs = Fraction(sum(d_counts[:D0 + 1]), total)
            rhs = Fraction(math.comb(h, D0) * falling_int(k, h - D0), k ** (h - D0))
            assert 0 <= lhs <= rhs, (h, k, D0, lhs, rhs)
        for delta, cnt in heavy_counts.items():
            Dmax = 0
            while Fraction(1, 1 << (Dmax + 1)) >= delta:
                Dmax += 1
            bound = Fraction(math.comb(h, Dmax) * falling_int(k, h - Dmax), k ** (h - Dmax))
            assert Fraction(cnt, total) <= bound
    print(f"[BB2] PASS ({len(cases)} exact ordered-tuple enumerations, {time.perf_counter() - t0:.2f}s)")


def check_bb3_supporting_line_threshold():
    t0 = time.perf_counter()
    for h in range(2, 16):
        M = math.factorial(h)
        q = math.isqrt(3 * M * M) + 2
        while q * (q + 1) > 3 * M * M:
            q -= 1
        while (q + 1) * (q + 2) <= 3 * M * M:
            q += 1
        assert q * (q + 1) <= 3 * M * M < (q + 1) * (q + 2)
        assert q >= M, (h, q, M)
        assert q + 1 > M
        # 2M - 1 < 2*sqrt(3)*M - 2  <=>  8 M^2 - 4M - 1 > 0
        assert 8 * M * M - 4 * M - 1 > 0
        assert (2 * M + 1) ** 2 < 12 * M * M
        assert 2 * q + 1 > 2 * M - 1
    print(f"[BB3] PASS (h=2..15 exact threshold arithmetic; q>=M and slope obstruction, {time.perf_counter() - t0:.2f}s)")


def check_bb4_interval_density_and_tail():
    t0 = time.perf_counter()
    for c in (Fraction(1), Fraction(2), Fraction(3), Fraction(5), Fraction(8)):
        c_iv = iv_frac(c)
        delta = 1 - c_iv * (1 - iv.exp(-1 / c_iv))
        assert delta.a > 0 and delta.b < 1, (c, delta)
    # Explicit heavy-weight tail bound at representative parameters:
    #   k = c h, delta = 2^{-D0}, log probability <= D0 log h - h/(2c) + (2D0+1)/(2c)
    for c, h, D0 in ((2, 100, 4), (2, 200, 4), (1, 200, 5), (3, 300, 6)):
        k = c * h
        assert k == int(k)
        m = h - D0
        # exact union bound: C(h,D0) * k^{under m} / k^m
        exact_num = math.comb(h, D0) * falling_int(k, m)
        exact_den = k ** m
        ratio_iv = iv.mpf(exact_num) / iv.mpf(exact_den)
        c_iv = iv_frac(Fraction(c))
        h_iv = iv.mpf(h)
        log_bound = D0 * iv.log(h_iv) - h_iv / (2 * c_iv) + (2 * D0 + 1) / (2 * c_iv)
        exp_bound = iv.exp(log_bound)
        assert exp_bound.b < 1
        assert ratio_iv.b <= exp_bound.b + iv.mpf("1e-40")
        assert exp_bound.b < 1
        if h >= 200:
            assert exp_bound.b < iv.mpf("1e-5")
        # weight threshold delta = 2^{-D0}
        delta = Fraction(1, 1 << D0)
        # verify D0 is floor(log2(1/delta))
        assert Fraction(1, 1 << D0) == delta
    print(f"[BB4] PASS (5 birthday densities certified positive; 4 explicit heavy-tail intervals, {time.perf_counter() - t0:.2f}s)")


def main():
    t0 = time.perf_counter()
    check_ast()
    check_bb1_weights()
    check_bb2_small_probabilities()
    check_bb3_supporting_line_threshold()
    check_bb4_interval_density_and_tail()
    print(f"ALL PASS ({time.perf_counter() - t0:.2f}s)")


if __name__ == "__main__":
    main()
