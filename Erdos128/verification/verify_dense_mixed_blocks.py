"""Exact scalar and graph checks for dense_mixed_blocks.tex."""
from fractions import Fraction as Q
from itertools import product

H = Q(1, 2)
T = Q(1, 50)


def verify_case(k, start, local):
    # Closed boxes (x-, x+, f-, f+, depth). k is an upper bound.
    stack = [(start, Q(2, 5), H, Q(1), 0)]
    leaves = [0] * 3
    while stack:
        x, X, f, F, depth = stack.pop()
        P = X * (1 - X) / 2 - 4 * T
        if 2 * T * (1 - 2 * k * F) >= (1 - k) * P:
            leaves[0] += 1
            continue
        if local and X * X * (1 - (1 - 2 * k) * f) < 4 * T:
            leaves[1] += 1
            continue
        z = x * (1 + f) / 2
        Z = X * (1 + F) / 2
        peak = min(Z, max(z, Q(1, 4)))
        short = k * X * F * (H - z)
        full = (peak * (H - peak) / 2
                + 2 * T * (F * k - (1 + F) / 4) / (1 - k))
        if full <= T and (start >= Q(1, 3) or short <= T):
            leaves[2] += 1
            continue
        if depth >= 80:
            raise ArithmeticError((x, X, f, F, k))
        if depth % 2 == 0:
            mid = (x + X) / 2
            stack.extend(((x, mid, f, F, depth+1), (mid, X, f, F, depth+1)))
        else:
            mid = (f + F) / 2
            stack.extend(((x, X, f, mid, depth+1), (x, X, mid, F, depth+1)))
    print(k, leaves, sum(leaves))
    return leaves


def verify_graph():
    # The twelve Y classes come first, then four pure and six mixed words.
    size = [51]*6 + [30, 60, 60]*2 + [82]*4 + [11]*6
    links = [(i, j) for a in (0, 6) for i in range(a, a+3)
             for j in range(a+3, a+6) if j != i+3 or i == 6]
    words = [(*range(i, i+3), *range(j, j+3)) for i in (0, 3) for j in (6, 9)]
    words.extend((i, i+3, j, j+3) for i in range(3) for j in (7, 8))
    assert len(size) == 22 and sum(size) == 1000
    assert all(not (i in w and j in w) for i, j in links for w in words)
    assert sum(size[12:]) == 394 and T*1000**2 == 20000
    for a, total in ((0, 15606), (6, 15300)):
        assert sum(size[i]*size[j] for i, j in links if a <= i < a+3) == total
        assert Q(total, sum(size[a:a+3])) == 102
        assert any(any(i in w for i in range(a, a+3)) and
                   any(i in w for i in range(a+3, a+6)) for w in words)
    assert 394 * 102 > 40000 and 102*3 == 153*2
    assert all(sum(size[i] for i in w if i >= 6) <= 150 for w in words)
    assert all(max(sum(size[i] for i in w if i < 3),
                   sum(size[i] for i in w if 3 <= i < 6)) == 51
               for w in words[4:])
    best_masks = []
    alpha = 0
    for bits in product((0, 1), repeat=12):
        cost = sum(size[i]*size[j] for i, j in links if bits[i] == bits[j])
        for n, w in zip(size[12:], words):
            cost += n * min(sum(size[i] for i in w if bits[i] == side)
                            for side in (0, 1))
        assert cost >= 30906
        if cost == 30906:
            best_masks.append(bits)
        if not any(bits[i] and bits[j] for i, j in links):
            mass = sum(size[i] for i in range(12) if bits[i])
            mass += sum(n for n, w in zip(size[12:], words) if not any(bits[i] for i in w))
            alpha = max(alpha, mass)
    assert best_masks == [(0,)*12, (1,)*12]
    assert alpha == 394
    # Check the constants for the survival of the two mixed components.
    budget = Q(1000 * (400 - 394), 64)
    assert budget == Q(375, 4)
    assert min(size[:12]) == 30
    for i in range(12):
        adj = [b if i == a else a for a, b in links if i in (a, b)]
        assert len(adj) <= 3 and sum(size[b] for b in adj) >= 90
    assert min(30 * 4, 26**2, 2 * (90 - 3*4), 66 * 26) > budget
    assert 15606 - budget - 2 > 100 * 153
    assert 15300 - budget - 2 > 100 * 150
    assert sum(size[16:]) == 66
    for w in words[4:]:
        assert all(any(i in w for i in range(a, a+3)) for a in (0, 3, 6, 9))
    # Take the left shore of both components, words avoiding the first
    # left shore, and one mixed class for each first coordinate.
    selected = size[:3] + [0]*3 + size[6:9] + [0]*3 + [0, 0, 82, 82] + [11, 0]*3
    assert sum(selected) == 500
    edges = links + [(i, j) for j, w in enumerate(words, 12) for i in w]
    assert sum(selected[i]*selected[j] for i, j in edges) == 15963
    print("Unique maximum cut up to reversal, internal cost 30906, alpha 394, half 15963")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert verify_case(Q(5, 16), Q(0), False) == [13, 0, 37]
    assert verify_case(Q(9, 25), Q(1, 3), False) == [4, 0, 65]
    assert verify_case(Q(7, 20), Q(0), True) == [18, 70, 153]
    assert 2*T / (Q(16, 25) * Q(3, 25)) == Q(25, 48)
    assert 2*T / (Q(11, 16) * Q(1, 9)) == Q(144, 275) > Q(25, 48) > H
    verify_graph()
    print("PASS")
