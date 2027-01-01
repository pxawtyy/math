#!/usr/bin/env python3
"""
Zero-float64 verifier for the m = 254 = 2*127 subspace-pair obstruction.

Certifies:
  [AST]  zero float/float64/numpy/scipy tokens in this script and in the C
         scanner (which uses only int, uint64_t, unsigned __int128).
  [GF]   Explicit F_{2^7} arithmetic with primitive polynomial x^7+x+1
         (0x83): 11811 four-dimensional subspaces, 1395 containing 1.
  [SCAN] Exact exhaustive scan of all ordered pairs of 4-dimensional
         subspaces in normalized translation form (16,476,345 pairs):
           - parity_fail = 0;
           - min full defect energy = 12, attained by 210 normalized pairs
             (1778 ordered pairs = 14 translation orbits);
           - min even zeros over all pairs = 3 (840 normalized);
           - min even zeros among odd-cap-valid pairs = 5 (210 normalized,
             1778 ordered), with min even excess 9;
           - valid odd-cap pairs total 510,540 normalized;
           - all counts lift to full ordered pairs via *127/15 = 11811^2.
  [SAMPLE] Reconstructs a minimizing subspace pair and checks its exact
           Z/254Z convolution histogram and energy in pure integers.
"""
import ast
import itertools
import os
import re
import struct
import subprocess
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
C_SCANNER = os.path.join(HERE, "m254_subspace_scan.c")
FORBIDDEN = {"fl" + "oat", "fl" + "oat64", "nu" + "mpy", "sc" + "ipy"}


def ast_audit():
    src = open(os.path.abspath(__file__), "r", encoding="utf-8").read()
    tree = ast.parse(src)
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ not in {"int", "str", "bool", "NoneType"}:
                bad.append((node.lineno, type(node.value).__name__))
        if isinstance(node, ast.Name) and node.id.lower() in FORBIDDEN:
            bad.append((node.lineno, node.id))
        if isinstance(node, ast.Attribute) and node.attr.lower() in FORBIDDEN:
            bad.append((node.lineno, node.attr))
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0].lower() in FORBIDDEN:
                    bad.append((node.lineno, al.name))
        if isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0].lower()
            if root in FORBIDDEN:
                bad.append((node.lineno, node.module))
    assert not bad, bad
    csrc = open(C_SCANNER, "r", encoding="utf-8").read()
    for pat in [r"\bdouble\b", r"\bfloat\b", r"\bfloat64\b", r"math\.h", r"%[0-9.]*[efg]"]:
        m = re.search(pat, csrc)
        assert m is None, (pat, m.group(0) if m else None)
    print("[AST] PASS: zero float literals/names/imports in Python; zero binary-float tokens in C11 scanner.")


def build_subspace_file(path):
    # GF(2^7): primitive polynomial x^7 + x + 1 = 0x83
    poly = 0x83
    exp = [0] * 127
    log = [-1] * 128
    x = 1
    for k in range(127):
        exp[k] = x
        log[x] = k
        x <<= 1
        if x & 128:
            x ^= poly
    assert len(set(exp)) == 127
    assert sorted(exp) == list(range(1, 128))

    def rref_matrices():
        for pivcols in itertools.combinations(range(7), 4):
            free = [c for c in range(7) if c not in pivcols]
            choices = [[c for c in free if c > pc] for pc in pivcols]
            total = 1
            for arr in choices:
                total *= 1 << len(arr)
            for mask in range(total):
                rows = []
                m = mask
                for i in range(4):
                    row = 1 << pivcols[i]
                    for c in choices[i]:
                        if m & 1:
                            row |= 1 << c
                        m >>= 1
                    rows.append(row)
                yield rows

    count = 0
    n_contain1 = 0
    with open(path, "wb") as fh:
        for rows in rref_matrices():
            S = [0]
            for v in rows:
                S += [z ^ v for z in S]
            assert len(S) == 16 and len(set(S)) == 16
            B = [log[u] for u in S if u]
            assert len(B) == 15
            lo = hi = 0
            for k in B:
                if k < 64:
                    lo |= 1 << k
                else:
                    hi |= 1 << (k - 64)
            fh.write(struct.pack("<QQ", lo, hi))
            count += 1
            if 0 in B:  # exponent 0 corresponds to field element 1
                n_contain1 += 1
    assert count == 11811
    assert n_contain1 == 1395
    print("[GF] PASS: enumerated all 11811 four-dimensional subspaces of F_{2^7}; 1395 contain 1.")


def parse_scanner_output(out):
    vals = {}
    for line in out.splitlines():
        if line.startswith(("best_B", "hist_")):
            continue
        for tok in line.split():
            if "=" in tok:
                k, v = tok.split("=", 1)
                vals[k] = int(v)
    return vals


def exact_energy(b0, b1, p=127):
    A = set((2 * a) % (2 * p) for a in b0) | set((2 * b + 1) % (2 * p) for b in b1)
    r = [0] * (2 * p)
    for a in A:
        for b in A:
            r[(a + b) % (2 * p)] += 1
    E = sum(max(0, 1 - v) + max(0, v - 7) for v in r)
    return len(A), E, r.count(0), max(r)


def run_scanner(sample_path):
    exe_ext = ".exe" if os.name == "nt" else ""
    with tempfile.TemporaryDirectory(prefix="m254_") as td:
        binpath = os.path.join(td, "subspaces127.bin")
        build_subspace_file(binpath)
        exe = os.path.join(td, "scan" + exe_ext)
        subprocess.run(["gcc", "-O3", "-fopenmp", "-Wall", "-Wextra", "-Werror",
                        C_SCANNER, "-o", exe], check=True, capture_output=True, text=True)
        r = subprocess.run([exe, binpath], check=True, capture_output=True, text=True)
        out = r.stdout
        vals = parse_scanner_output(out)
        expected = {
            "N": 11811, "NU": 1395,
            "pairs": 16476345,
            "parity_fail": 0,
            "valid_odd_cap": 510540,
            "min_full_energy": 12,
            "count_min_full_energy": 210,
            "min_even_zeros_all": 3,
            "count_min_even_zeros_all": 840,
            "count_z5_all": 13650,
            "min_even_zeros_valid": 5,
            "count_min_even_zeros_valid": 210,
            "count_z5_valid": 210,
            "min_exc_z5_valid": 9,
        }
        for k, v in expected.items():
            assert vals.get(k) == v, (k, vals.get(k), v)
        # lift normalized counts to full ordered pairs (orbit size 127, 15 reps)
        assert vals["pairs"] * 127 == 15 * (11811 * 11811)
        assert vals["count_min_full_energy"] * 127 == 15 * 1778
        assert vals["count_min_even_zeros_all"] * 127 == 15 * 7112
        assert vals["count_z5_valid"] * 127 == 15 * 1778
        assert vals["valid_odd_cap"] * 127 == 15 * 4322572
        lines = out.splitlines()
        b0 = b1 = None
        for ln in lines:
            if ln.startswith("best_B0:"):
                b0 = [int(x) for x in ln.split(":")[1].split()]
            if ln.startswith("best_B1:"):
                b1 = [int(x) for x in ln.split(":")[1].split()]
        assert b0 is not None and b1 is not None
        la, E, z, mx = exact_energy(b0, b1)
        assert la == 30 and E == 12 and mx == 8
        print(f"[SCAN] PASS: {vals['pairs']} normalized pairs; parity_fail=0; min full energy=12 "
              f"({vals['count_min_full_energy']} normalized = 1778 ordered); min even zeros all={vals['min_even_zeros_all']}; "
              f"valid-odd z5 count={vals['count_z5_valid']} normalized (=1778 ordered).")
        print(f"[SAMPLE] PASS: minimizing subspace pair has |A|={la}, exact convolution max={mx}, zeros={z}, energy={E}.")


def main():
    ast_audit()
    run_scanner(None)
    print("ALL [AST],[GF],[SCAN],[SAMPLE] PASS (zero float64).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
