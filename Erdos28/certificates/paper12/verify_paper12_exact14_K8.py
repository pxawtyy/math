#!/usr/bin/env python3
"""
verify_paper12_exact14_K8.py

Exact zero-float64 certification that no finite abelian group G admits a
subset A with |A| = 8 and R_{3,A}^{mult}(n) in {1,4} for every n in G.

Every admissible order N (C(10,3)=120, so N <= 120 <= 4N and N == 120 mod 3)
and every finite abelian group of order N is scanned with the exact pruning
C engine (same engine certified for K=7 in verify_paper12_exact14_K7.py).
The four worker threads only distribute independent C subprocesses.
"""

import ast
import concurrent.futures
import math
import os
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from verify_paper12_exact14_K7 import C_ENGINE, abelian_invariant_chains

FORBIDDEN = {"float", "float64", "numpy", "scipy"}


def assert_zero_float64_ast():
    print("[AST] Running strict zero-float64 AST self-audit...")
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ != "float"
        if isinstance(node, ast.Name):
            assert node.id not in FORBIDDEN, node.id
        if isinstance(node, ast.Attribute):
            assert node.attr not in FORBIDDEN, node.attr
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            names = ([a.name for a in node.names]
                     if isinstance(node, ast.Import) else [node.module or ""])
            for name in names:
                assert not (set(name.split(".")) & FORBIDDEN), name
    print("  PASS [AST]: zero float literals and zero forbidden references.")


def main():
    t0 = time.time()
    assert_zero_float64_ast()
    print("[E14-K8] Exhaustive parallel scan for K=8 over all finite abelian groups...")
    T = math.comb(10, 3)
    assert T == 120
    Ns = [N for N in range((T + 3) // 4, T + 1) if (T - N) % 3 == 0]
    tasks = []
    for N in Ns:
        for fac in abelian_invariant_chains(N):
            tasks.append((N, fac))

    with tempfile.TemporaryDirectory() as td:
        cpath = os.path.join(td, "scan8.c")
        exe = os.path.join(td, "scan8.exe")
        with open(cpath, "w", encoding="utf-8") as fh:
            fh.write(C_ENGINE)
        subprocess.run(["gcc", "-O3", "-std=c99", cpath, "-o", exe], check=True)

        def run(task):
            N, fac = task
            res = subprocess.run([exe, str(N), "8"] + [str(x) for x in fac],
                                 capture_output=True, text=True)
            assert res.returncode == 0, (N, fac, res.stderr)
            last = res.stdout.strip().splitlines()[-1].split()
            assert last[0] == "COUNT", (N, fac, res.stdout)
            cnt, leaves, nodes = int(last[1]), int(last[3]), int(last[5])
            return N, fac, cnt, leaves, nodes

        total_groups = 0
        total_leaves = 0
        total_nodes = 0
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
            futs = [ex.submit(run, task) for task in tasks]
            for fut in concurrent.futures.as_completed(futs):
                N, fac, cnt, leaves, nodes = fut.result()
                assert cnt == 0, (N, fac, cnt)
                total_groups += 1
                total_leaves += leaves
                total_nodes += nodes
    print(f"  PASS [E14-K8]: K=8 impossible in all {total_groups} admissible "
          f"finite abelian groups ({total_leaves} leaves, {total_nodes} nodes).")
    print(f"\nALL [AST], [E14-K8] CERTIFIED PASS (ZERO float64) in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
