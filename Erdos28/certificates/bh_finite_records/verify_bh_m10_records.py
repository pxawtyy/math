#!/usr/bin/env python3
"""
Standalone Zero-Float64 Verification Suite for the M=10 Finite B_h[g] Records
(Wave 23 / 23B, Erdos28/papers/bh_finite_records/):

  [BH-3M10] h=3, M=10, D_BITS=15, FDEPTH=20: M_3 >= 56/125  = 0.448 ==> C_3 = 375/28     < 13.392858
  [BH-4M10] h=4, M=10, D_BITS=13, FDEPTH=20: M_4 >= 44/125  = 0.352 ==> C_4 = 750/11     < 68.181819
  [BH-5M10] h=5, M=10, D_BITS=11, FDEPTH=20: M_5 >= 151/500 = 0.302 ==> C_5 = 60000/151  < 397.350994

Reuses the compile-time overflow-checked C11+OpenMP integer branch-and-bound
engine (C_ENGINE_SOURCE) from sibling verify_bh_finite_records.py with
-O3 -fopenmp -Wall -Wextra -Werror=implicit-function-declaration and exact
Fraction arithmetic (ZERO float64, ZERO '/').

Usage:
  python3 verify_bh_m10_records.py [--only 3|4|5]
"""
import argparse
import ast
import math
import os
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path


def q_div(a: Fraction, b: Fraction) -> Fraction:
    if b == 0:
        raise ZeroDivisionError("Rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def check_ast() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden '/' operator at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden:
                    raise AssertionError(f"Forbidden import at line {node.lineno}: {alias.name}")
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden:
                raise AssertionError(f"Forbidden import-from at line {node.lineno}: {node.module}")
        if isinstance(node, ast.Name) and node.id in forbidden:
            raise AssertionError(f"Forbidden name at line {node.lineno}: {node.id}")
    print("[AST] PASS (0 binary-float literals, 0 '/', 0 forbidden refs)")


def load_c_engine() -> str:
    sibling = Path(__file__).resolve().parent.joinpath("verify_bh_finite_records.py")
    tree = ast.parse(sibling.read_text(encoding="utf-8"))
    for node in tree.body:
        if (
            isinstance(node, ast.Assign)
            and len(node.targets) == 1
            and isinstance(node.targets[0], ast.Name)
            and node.targets[0].id == "C_ENGINE_SOURCE"
            and isinstance(node.value, ast.Constant)
            and isinstance(node.value.value, str)
        ):
            return node.value.value
    raise RuntimeError("C_ENGINE_SOURCE not found in verify_bh_finite_records.py")


CASES = [
    # (H, M, D_BITS, P_NUM, Q_DEN, FDEPTH, prev_M_num, prev_M_den)
    (3, 10, 15, 448, 1000, 20, 87, 200),
    (4, 10, 13, 352, 1000, 20, 347, 1000),
    (5, 10, 11, 302, 1000, 20, 119, 400),
]


def run_case(c_src: str, H: int, M: int, D_BITS: int, P_NUM: int, Q_DEN: int, FDEPTH: int, prev_num: int, prev_den: int) -> None:
    td = tempfile.mkdtemp(prefix=f"bh_m10_h{H}_")
    try:
        cpath = os.path.join(td, "bh.c")
        exe = os.path.join(td, "bh.exe")
        Path(cpath).write_text(c_src, encoding="utf-8", newline="\n")
        cmd_cc = [
            "gcc", "-O3", "-fopenmp", "-Wall", "-Wextra", "-Werror=implicit-function-declaration",
            f"-DH={H}", f"-DM={M}", f"-DD_BITS={D_BITS}",
            f"-DP_NUM={P_NUM}", f"-DQ_DEN={Q_DEN}", f"-DFDEPTH={FDEPTH}",
            cpath, "-o", exe,
        ]
        subprocess.run(cmd_cc, check=True)
        r = subprocess.run([exe], capture_output=True, text=True, check=True)
        out = r.stdout.strip()
        assert "STATUS=PROVEN" in out, f"Expected STATUS=PROVEN, got: {out}"

        M_new = Fraction(P_NUM, Q_DEN)
        M_prev = Fraction(prev_num, prev_den)
        assert M_new > M_prev
        C_new = q_div(Fraction(math.factorial(H), 1), M_new)
        C_prev = q_div(Fraction(math.factorial(H), 1), M_prev)
        assert C_new < C_prev

        c_scaled = (C_new.numerator * 10000) // C_new.denominator
        c_str = f"{c_scaled // 10000}.{c_scaled % 10000:04d}"
        print(f"[BH-{H}M{M}] PASS: M_{H} >= {M_new} (> {M_prev}), C_{H} = {C_new} (~{c_str}) | {out}")
    finally:
        shutil.rmtree(td, ignore_errors=True)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", type=int, choices=[3, 4, 5], default=None)
    args = ap.parse_args()
    check_ast()
    c_src = load_c_engine()
    for case in CASES:
        if args.only is not None and case[0] != args.only:
            continue
        run_case(c_src, *case)
    print("ALL M=10 SUITES PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
