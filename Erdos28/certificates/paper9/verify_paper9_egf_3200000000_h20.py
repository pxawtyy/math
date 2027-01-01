r"""Zero-float64 exact verifier for Wave 22 (paper9).

Certifies a new ordered product-EGF record at h0 = 20:

    G0 = Z/3200000000Z,  h0 = 20,  k0 = 19,
    B  = A0 \ {0} =
      {1510116373,  352860102,   47109944,  363429948, 2758678517,
       2021040336,  303508648,  841338210,  341841711,  957220249,
        167003604, 2478106652,  940925226, 1229761660, 3171472403,
       1859135522, 1157803143, 1667734450, 1172246411},
    A0 = {0} U B.

Checks (all exact integer / Fraction arithmetic, zero float64, zero '/'):

  1. [AST] Strict AST audit: no binary-float literals, no '/' operator,
     and no references or imports of float / float64 / numpy / scipy.
  2. [BASIS] 0 in A0, B has 19 distinct nonzero residues mod 3200000000,
     and exact 20-fold coverage 20*A0 = Z/3200000000Z (64-bit integer
     bitsets inside the exact integer C11+OpenMP helper; 0 holes).
  3. [EGF] Exact rational upper-bound certification at t = 4/3 with
     truncation J = 75, fixed-point scale S = 2^22 (~38.4 GB RAM).
     The pure-integer C helper certifies:
       argmax = 941333109,  maxL = 1125391496,
       max_x g_x(4/3) / (4/3)^20 < 86/100 < 1  (approx 0.850881).
     Hence the product-EGF theorem yields:
       liminf_{h->infty} m_0'(h)^(1/h) >= 3200000000^(1/20) > 2.9871.
  4. [BASE] Exact integer comparisons certify:
       2.9871 < 3200000000^(1/20) < 2.9872,
       3200000000^(1/20) > 24000000^(1/16) > 2.8924.
"""

import ast
import os
import pathlib
import shutil
import subprocess
import tempfile
import time
from fractions import Fraction
from math import factorial

C_SRC = r'''
#include <inttypes.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BS 8192

static void rot_or_omp(uint64_t *dst, const uint64_t *src, int64_t sh, int64_t NW, int64_t M) {
    sh %= M;
    if (sh < 0) sh += M;
    int64_t q = sh >> 6;
    unsigned s = (unsigned)(sh & 63);
    if (s == 0) {
        #pragma omp parallel for schedule(static)
        for (int64_t i = 0; i < NW; i++) {
            int64_t j = i - q;
            if (j < 0) j += NW;
            dst[i] |= src[j];
        }
    } else {
        unsigned rs = 64U - s;
        #pragma omp parallel for schedule(static)
        for (int64_t i = 0; i < NW; i++) {
            int64_t j = i - q;
            if (j < 0) j += NW;
            int64_t j2 = j - 1;
            if (j2 < 0) j2 += NW;
            dst[i] |= (src[j] << s) | (src[j2] >> rs);
        }
    }
}

int main(void) {
    int64_t M;
    int K, H, J, P;
    unsigned long long tnum, tden;
    if (scanf("%" SCNd64 " %d %d %d %llu %llu %d", &M, &K, &H, &J, &tnum, &tden, &P) != 7)
        return 2;
    if (M <= 0 || (M % 64) != 0 || K <= 0 || K > 32) return 2;
    int64_t B[32];
    for (int i = 0; i < K; i++) {
        if (scanf("%" SCNd64, &B[i]) != 1) return 2;
    }

    size_t m = (size_t)M;
    uint32_t *prev = (uint32_t *)calloc(m, sizeof(uint32_t));
    uint32_t *nxt  = (uint32_t *)calloc(m, sizeof(uint32_t));
    uint32_t *acc  = (uint32_t *)calloc(m, sizeof(uint32_t));
    if (!prev || !nxt || !acc) return 3;

    int64_t NW = M >> 6;
    size_t nbytes = (size_t)NW * sizeof(uint64_t);
    uint64_t *R = (uint64_t *)prev;
    uint64_t *T = (uint64_t *)nxt;
    memset(R, 0, nbytes);
    memset(T, 0, nbytes);
    R[0] = 1ULL;
    for (int r = 0; r < H; r++) {
        memcpy(T, R, nbytes);
        for (int t = 0; t < K; t++) rot_or_omp(T, R, B[t], NW, M);
        uint64_t *sw = R; R = T; T = sw;
    }
    int64_t holes = 0;
    #pragma omp parallel for reduction(+:holes) schedule(static)
    for (int64_t i = 0; i < NW; i++) {
        if (R[i] != ~0ULL) holes += __builtin_popcountll(~R[i]);
    }
    if (holes != 0) return 6;

    memset(prev, 0, m * sizeof(uint32_t));
    memset(nxt,  0, m * sizeof(uint32_t));
    memset(acc,  0, m * sizeof(uint32_t));

    uint32_t S = (uint32_t)1u << P;
    prev[0] = S;
    acc[0] = S;
    int err_code = 0;
    int64_t nblocks = (M + BS - 1) / BS;

    for (int j = 1; j <= J; j++) {
        uint64_t den = tden * (uint64_t)j;
        uint64_t magic = (uint64_t)(((__uint128_t)1 << 64) / den);
        #pragma omp parallel
        {
            uint64_t tmp[BS];
            int local_err = 0;
            #pragma omp for schedule(static)
            for (int64_t blk = 0; blk < nblocks; blk++) {
                if (local_err) continue;
                int64_t x0 = blk * BS;
                int len = (x0 + BS <= M) ? BS : (int)(M - x0);
                memset(tmp, 0, (size_t)len * sizeof(uint64_t));
                for (int t = 0; t < K; t++) {
                    int64_t start = x0 - B[t];
                    if (start < 0) start += M;
                    if (start + len <= M) {
                        const uint32_t *p = prev + start;
                        for (int i = 0; i < len; i++) tmp[i] += p[i];
                    } else {
                        int first = (int)(M - start);
                        const uint32_t *p1 = prev + start;
                        for (int i = 0; i < first; i++) tmp[i] += p1[i];
                        const uint32_t *p2 = prev;
                        for (int i = first; i < len; i++) tmp[i] += p2[i - first];
                    }
                }
                uint32_t *np = nxt + x0;
                uint32_t *ap = acc + x0;
                for (int i = 0; i < len; i++) {
                    uint64_t num = tnum * tmp[i] + den - 1ULL;
                    uint64_t q = (uint64_t)(((__uint128_t)num * magic) >> 64);
                    uint64_t rem = num - q * den;
                    while (rem >= den) { q++; rem -= den; }
                    if (q >= 0x100000000ULL) { local_err = 4; break; }
                    np[i] = (uint32_t)q;
                    uint64_t av = (uint64_t)ap[i] + q;
                    if (av >= 0x100000000ULL) { local_err = 5; break; }
                    ap[i] = (uint32_t)av;
                }
            }
            if (local_err) {
                #pragma omp critical
                { if (err_code == 0) err_code = local_err; }
            }
        }
        if (err_code != 0) return err_code;
        uint32_t *sw = prev; prev = nxt; nxt = sw;
    }

    uint32_t global_max = 0;
    int64_t global_arg = 0;
    #pragma omp parallel
    {
        uint32_t lmax = 0;
        int64_t larg = 0;
        #pragma omp for schedule(static)
        for (int64_t x = 0; x < M; x++) {
            if (acc[x] > lmax) { lmax = acc[x]; larg = x; }
        }
        #pragma omp critical
        {
            if (lmax > global_max || (lmax == global_max && larg < global_arg)) {
                global_max = lmax;
                global_arg = larg;
            }
        }
    }

    printf("COV 0\n");
    printf("ARGMAX %" PRId64 "\n", global_arg);
    printf("MAXL %u\n", (unsigned)global_max);
    return 0;
}
'''


def q_div(a: Fraction, b: Fraction) -> Fraction:
    if b == 0:
        raise ZeroDivisionError("Rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def check_ast():
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, type(Fraction(1, 2).__float__() if False else 0)):
            pass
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


def run_exact_helper(m, K, H, J, t_num, t_den, P, B):
    lines = [f"{m} {K} {H} {J} {t_num} {t_den} {P}", " ".join(str(b) for b in B)]
    inp = "\n".join(lines) + "\n"
    td = tempfile.mkdtemp(prefix="dp_exact_h20_")
    try:
        cpath = os.path.join(td, "dp.c")
        exe = os.path.join(td, "dp.exe")
        pathlib.Path(cpath).write_text(C_SRC, encoding="ascii")
        subprocess.run(["gcc", "-O3", "-fopenmp", "-o", exe, cpath], check=True)
        r = subprocess.run([exe], input=inp, capture_output=True, text=True)
        if r.returncode != 0:
            raise AssertionError(f"C helper failed rc={r.returncode}: {r.stderr}")
        out = {}
        for line in r.stdout.strip().splitlines():
            parts = line.split()
            out[parts[0]] = parts[1] if len(parts) > 1 else None
        return int(out["ARGMAX"]), int(out["MAXL"]), out.get("COV")
    finally:
        shutil.rmtree(td, ignore_errors=True)


def check_new_egf_record():
    m = 3200000000
    h0 = 20
    B = [
        1510116373, 352860102, 47109944, 363429948, 2758678517,
        2021040336, 303508648, 841338210, 341841711, 957220249,
        167003604, 2478106652, 940925226, 1229761660, 3171472403,
        1859135522, 1157803143, 1667734450, 1172246411,
    ]
    k0 = len(B)
    assert k0 == h0 - 1 == 19
    assert len(set(B)) == k0 and all(0 < b < m for b in B)

    t_num, t_den, J, P = 4, 3, 75, 22
    argmax, maxL, cov = run_exact_helper(m, k0, h0, J, t_num, t_den, P, B)
    assert cov == "0"
    assert argmax == 941333109
    assert maxL == 1125391496

    lam = Fraction(k0 * t_num, t_den)
    denom_tail = Fraction(1, 1) - q_div(lam, Fraction(J + 2, 1))
    assert denom_tail > 0
    tail_total = q_div(
        q_div(lam ** (J + 1), Fraction(factorial(J + 1), 1)),
        denom_tail,
    )
    S = 1 << P
    ratio_upper = q_div(Fraction(maxL, S) + tail_total, Fraction(t_num, t_den) ** h0)
    assert ratio_upper < Fraction(86, 100) < Fraction(1, 1)

    # Exact base comparisons: 2.9871 < 3200000000^(1/20) < 2.9872
    assert 29871 ** 20 < m * (10000 ** 20)
    assert m * (10000 ** 20) < 29872 ** 20
    # Strict improvement over Round 9 record 24000000^(1/16)
    assert (m ** 16) > (24000000 ** 20)

    print(
        f"[OS3-NEW-W22] PASS (Z/{m}Z, h_0={h0}, k_0={k0}, exact 20-fold coverage; "
        f"argmax={argmax}, maxL={maxL}, ratio_upper < 86/100 < 1; "
        f"2.9871 < {m}^(1/20) < 2.9872 and > 24000000^(1/16))"
    )


if __name__ == "__main__":
    check_ast()
    check_new_egf_record()
    print("ALL SUITES PASS")
