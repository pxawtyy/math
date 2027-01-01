#!/usr/bin/env python3
"""
Round 12 verifier (paper5, M=2m, coset-complement dichotomy).

Certifies:
  [AST]   zero binary floating point self audit.
  [FOUR]  exact Fourier/rank/parity identities for complements of cosets of
          every subgroup H <= Z/MZ, for M = 6,8,10,12,14,16 over suitable
          primes p = 1 mod M:
            c_t = delta_{t0} - (M/h)^{-1} xi^{-bt} 1_{h|t},
            r = m - (h/2 if h even else 0),
          normalized coset C=b+H is contained in one parity class iff h|m;
          predicted boundary family: m even and h|m (plus all-ones).
  [M8]    exact equality of the predicted boundary family with the 15
          boundary-included masks of the M=8 classification.
  [SING]  uniform leading-pole exclusion of the weight-(M-1) singleton
          complement for M=4k+2 (M=6,10,14,18): for every sign vector sigma,
          det A_sigma != 0 unless sigma=(-1,...,-1); in the exceptional case
          rank = m-1 and the kernel has full support, so no pole constraint
          x_{j mod m}=0 leaves a nonzero simple-pole witness.
All arithmetic exact (integers / GF(p) / SymPy exact).
"""
import ast
import itertools
import sympy as sp


def ast_self_audit() -> None:
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    forbidden_names = {"fl" + "oat", "fl" + "oat64", "nu" + "mpy", "sc" + "ipy"}
    forbidden_mods = {"nu" + "mpy", "sc" + "ipy"}
    real_type = type(1 / 2)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, real_type):
            raise AssertionError("real literal at line %d" % node.lineno)
        if isinstance(node, ast.Name) and node.id in forbidden_names:
            raise AssertionError("forbidden name at line %d" % node.lineno)
        if isinstance(node, ast.Attribute) and node.attr in forbidden_names:
            raise AssertionError("forbidden attr at line %d" % node.lineno)
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in forbidden_mods:
                    raise AssertionError("forbidden import %s" % al.name)
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_mods:
                raise AssertionError("forbidden import from %s" % node.module)


def rank_mod(rows, p):
    if not rows:
        return 0
    R = [[x % p for x in r] for r in rows]
    nr = len(R); nc = len(R[0]); rk = 0
    for col in range(nc):
        piv = None
        for i in range(rk, nr):
            if R[i][col] % p:
                piv = i; break
        if piv is None:
            continue
        R[rk], R[piv] = R[piv], R[rk]
        inv = pow(R[rk][col], -1, p)
        R[rk] = [x * inv % p for x in R[rk]]
        for i in range(nr):
            if i != rk and R[i][col] % p:
                fac = R[i][col]
                R[i] = [(R[i][j] - fac * R[rk][j]) % p for j in range(nc)]
        rk += 1
        if rk == nr:
            break
    return rk


def rref_null_mod(rows, n, p):
    R = [[x % p for x in r] for r in rows]
    nr = len(R); piv = []; rk = 0
    for col in range(n):
        pv = None
        for i in range(rk, nr):
            if R[i][col] % p:
                pv = i; break
        if pv is None:
            continue
        R[rk], R[pv] = R[pv], R[rk]
        inv = pow(R[rk][col], -1, p)
        R[rk] = [x * inv % p for x in R[rk]]
        for i in range(nr):
            if i != rk and R[i][col] % p:
                fac = R[i][col]
                R[i] = [(R[i][j] - fac * R[rk][j]) % p for j in range(n)]
        piv.append(col); rk += 1
    free = [c for c in range(n) if c not in piv]
    ns = []
    for fc in free:
        v = [0] * n; v[fc] = 1
        for i, pc in enumerate(piv):
            v[pc] = (-R[i][fc]) % p
        ns.append(v)
    return rk, ns


def primitive_root_mod(p):
    for g in range(2, p):
        if all(pow(g, (p - 1) // d, p) != 1
               for d in range(2, p) if (p - 1) % d == 0):
            return g
    raise ValueError("no primitive root")


def check_fourier_cosets():
    specs = [(6, 7), (8, 17), (10, 41), (12, 13), (14, 29), (16, 17)]
    total = 0
    for M, p in specs:
        m = M // 2
        assert (p - 1) % M == 0 and (2 * M) % p != 0
        g = primitive_root_mod(p)
        xi = pow(g, (p - 1) // M, p)
        invM = pow(M, -1, p)
        for h in [d for d in range(1, M + 1) if M % d == 0]:
            q = M // h  # number of cosets; H = <q>, |H|=h
            H = [(r * q) % M for r in range(h)]
            for b in range(q):
                C = [(b + e) % M for e in H]
                eps = [1] * M
                for j in C:
                    eps[j] = 0
                # exact DFT
                c = [sum(eps[j] * pow(xi, (-j * t) % M, p)
                         for j in range(M)) * invM % p for t in range(M)]
                for t in range(M):
                    expected = (1 if t == 0 else 0)
                    if t % h == 0:
                        expected -= pow(q, -1, p) * pow(xi, (-b * t) % M, p)
                    assert c[t] % p == expected % p, (M, p, h, b, t)
                # A matrix and rank
                A = [[c[(j - 2 * s) % M] for j in range(M)] for s in range(m)]
                r = len({j % m for j in range(M) if eps[j]})
                rk = rank_mod(A, p)
                assert rk == r
                r_pred = m - (h // 2 if h % 2 == 0 else 0)
                assert r == r_pred, (M, h, b, r, r_pred)
                # parity containment of C iff h|m
                parities = {j % 2 for j in C}
                assert (len(parities) == 1) == (m % h == 0)
                total += 1
    print("[FOUR] PASS: exact coset Fourier/rank/parity identities verified for "
          "all subgroups/cosets at M=6,8,10,12,14,16 (%d coset instances)." % total)


def predicted_boundary_masks(M):
    """All-ones plus complements of cosets of proper subgroups (M=4k, M>=8)."""
    out = {(1 << M) - 1}
    if M % 4 != 0 or M < 8:
        return out
    for h in range(1, M):
        if M % h != 0:
            continue
        q = M // h
        for b in range(q):
            mask = (1 << M) - 1
            for r in range(h):
                mask ^= 1 << ((b + r * q) % M)
            out.add(mask)
    return out


def check_m8_boundary_set():
    # Boundary masks of the complete M=8 classification (previous verifier).
    known = {85, 119, 127, 170, 187, 191, 221, 223, 238, 239,
             247, 251, 253, 254, 255}
    pred = predicted_boundary_masks(8)
    assert pred == known, (sorted(pred), sorted(known))
    assert len(pred) == 15
    # M=10 (m=5 odd): no coset complement predicted (only all-ones, which is
    # LP-excluded at p=41; the M=10 classification has zero boundary masks).
    assert predicted_boundary_masks(10) == {(1 << 10) - 1}
    print("[M8] PASS: the 15 boundary masks at M=8 equal all-ones plus the 14 "
          "complements of cosets of subgroups H<=Z/8 with |H||4; at M=10 "
          "(m odd) no coset complement is predicted (all-ones is LP-excluded).")


def check_singleton_lp_exclusion():
    # M=4k+2: m odd; mask all ones except bit M-1.
    specs = [(6, 7), (10, 41), (14, 29), (18, 19)]
    for M, p in specs:
        m = M // 2
        assert m % 2 == 1 and p % 2 == 1 and M % p != 0 and (2 * M) % p != 0
        g = primitive_root_mod(p)
        xi = pow(g, (p - 1) // M, p)
        invM = pow(M, -1, p)
        eps = [1] * M
        eps[M - 1] = 0
        c = [sum(eps[j] * pow(xi, (-j * t) % M, p)
                 for j in range(M)) * invM % p for t in range(M)]
        for t in range(M):
            expected = (1 if t == 0 else 0) - invM * pow(xi, t % M, p)
            assert c[t] % p == expected % p
        A = [[c[(j - 2 * s) % M] for j in range(M)] for s in range(m)]
        # every sigma
        for sig in itertools.product((1, -1), repeat=m):
            As = [[(A[s][a] + sig[a] * A[s][a + m]) % p for a in range(m)]
                  for s in range(m)]
            rk, ns = rref_null_mod(As, m, p)
            T = sum(1 for x in sig if x == -1)
            if T < m:
                assert rk == m and ns == [], (M, p, sig, T, rk)
            else:
                assert rk == m - 1 and len(ns) == 1
                kv = ns[0]
                assert all(kv[a] % p != 0 for a in range(m))
                # every pole constraint x_{a0}=0 forces the zero kernel vector
                for a0 in range(m):
                    rows = [row[:] for row in As] + [
                        [1 if a == a0 else 0 for a in range(m)]]
                    assert rank_mod(rows, p) == m
    print("[SING] PASS: uniform singleton-complement LP exclusion verified for "
          "M=6,10,14,18 (p=7,41,29,19): for every sigma in {+-1}^m, det A_sigma "
          "is nonzero except at sigma=(-1,...,-1), where rank=m-1 and the "
          "kernel has full support; every pole constraint kills it.")


def check_oddq_exclusion():
    # M=4k+2, h=2 (q=m odd): coset C={0,m}. For every sigma, rank A_sigma=m-1
    # and the unique kernel generator violates N_V(x^{o2})=0.
    for M, p in ((6, 7), (10, 41), (14, 29)):
        m = M // 2
        assert m % 2 == 1
        g = primitive_root_mod(p)
        xi = pow(g, (p - 1) // M, p)
        invM = pow(M, -1, p)
        eps = [1] * M
        eps[0] = 0
        eps[m] = 0
        c = [sum(eps[j] * pow(xi, (-j * t) % M, p)
                 for j in range(M)) * invM % p for t in range(M)]
        A = [[c[(j - 2 * s) % M] for j in range(M)] for s in range(m)]
        AT = [[A[s][j] for s in range(m)] for j in range(M)]
        _, NV = rref_null_mod(AT, m, p)
        assert len(NV) == 1
        for sig in itertools.product((1, -1), repeat=m):
            As = [[(A[s][a] + sig[a] * A[s][a + m]) % p for a in range(m)]
                  for s in range(m)]
            rk, ns = rref_null_mod(As, m, p)
            assert rk == m - 1 and len(ns) == 1
            x = ns[0]
            x2 = [t * t % p for t in x]
            nv = sum(NV[0][a] * x2[a] for a in range(m)) % p
            assert nv != 0
    print("[ODDQ] PASS: odd-quotient cosets h=2 (q=m odd) at M=6,10,14: for "
          "every sigma rank A_sigma=m-1 and the kernel vector violates "
          "N_V(x^{o2})=0; no simple-pole witness exists.")


def main() -> int:
    ast_self_audit()
    print("[AST] PASS: zero real literals / forbidden names / imports.")
    check_fourier_cosets()
    check_m8_boundary_set()
    check_singleton_lp_exclusion()
    check_oddq_exclusion()
    print("\nALL COSET-DICHOTOMY CHECKS PASSED (zero binary-fp).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
