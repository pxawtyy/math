r"""Zero-float64 exact verifier for Round 9 Agent 4 (paper9).

Certifies a new ordered product-EGF record at h0 = 16:

    G0 = Z/24000000Z,  h0 = 16,  k0 = 15,
    B  = A0 \ {0} =
      {16847963, 20969255, 22901157, 10140473, 8185483,
        9675776,  8931834, 12205850, 17090021, 21354261,
       21812620,  1808516, 23159338, 13828995, 10692765},
    A0 = {0} U B.

Checks (all exact integer / Fraction arithmetic, zero float64):

  1. [AST] Strict AST audit: no binary-float literals and no references
     or imports of float / float64 / numpy / scipy.
  2. [BASIS] 0 in A0, B has 15 distinct nonzero residues mod 24000000,
     and exact 16-fold coverage 16*A0 = Z/24000000Z (65-bit/64-bit
     integer bitsets inside the exact integer C helper; all 24000000
     residues reached).
  3. [EGF] Exact rational/upper-bound certification at t = 4/3 with
     truncation J = 55, fixed-point scale S = 2^24.
     The pure-integer C helper (unsigned 32/64-bit and __uint128_t
     integer limbs only; no double/float type anywhere) computes the
     upward-rounded fixed-point DP
       v_0[x] = S if x=0 else 0,
       v_j[x] = ceil( (t_num/(t_den*j)) * sum_{b in B} v_{j-1}[x-b] ),
       L[x]   = sum_{j=0}^{55} v_j[x].
     By induction every v_j[x] >= S * r_{j,B}(x) * t^j / j!, hence
       g_x(t) <= L[x]/S + sum_{j>55} (k0*t)^j / j!
              <= max_x L[x]/S + tail_total
     uniformly in x, where lambda = k0*t = 20 and
       tail_total = (lambda^56 / 56!) / (1 - lambda/57) = 20^56/56! * 57/37.
     The exact rational upper bound on max_x g_x(4/3)/(4/3)^16 is
       < 92/100 < 1
     (in fact about 0.9168387...).
     Hence the product-EGF theorem yields
       liminf_{h->infty} m_0'(h)^(1/h) >= 24000000^(1/16).
  4. [BASE] Exact integer comparisons certify
       24000000^(1/16) > 2.892 > 2.89 > 2.85
       and 24000000^(1/16) > 1850048^(1/14) > 2.803
     (the previous Round 8 record 1850048^(1/14) = 2.8032119...).
     Also 24000000^(1/16) < 2.893.
"""

import ast
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from math import factorial

C_SRC = r'''
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define BS 8192

static void rot_or(uint64_t *dst, const uint64_t *src, int sh, int NW, int M){
    sh %= M; if(sh < 0) sh += M;
    int q = sh >> 6;
    int s = sh & 63;
    if(s == 0){
        for(int i=0;i<NW;i++){
            int j = i - q; if(j < 0) j += NW;
            dst[i] |= src[j];
        }
    } else {
        for(int i=0;i<NW;i++){
            int j = i - q; if(j < 0) j += NW;
            int j2 = j - 1; if(j2 < 0) j2 += NW;
            dst[i] |= (src[j] << s) | (src[j2] >> (64 - s));
        }
    }
}

int main(void){
    int M, K, H, J, P;
    unsigned long long tnum, tden;
    if(scanf("%d %d %d %d %llu %llu %d", &M, &K, &H, &J, &tnum, &tden, &P) != 7)
        return 2;
    if(M % 64 != 0) return 2;
    int B[32];
    for(int i=0;i<K;i++) if(scanf("%d", &B[i]) != 1) return 2;
    size_t m = (size_t)M;
    uint32_t *prev = calloc(m, 4);
    uint32_t *nxt  = calloc(m, 4);
    uint32_t *acc  = calloc(m, 4);
    uint64_t *tmp  = malloc((size_t)BS * 8);
    if(!prev || !nxt || !acc || !tmp) return 3;

    /* Exact H-fold coverage in the integer bitset buffers, reusing the
       first M/8 bytes of prev and nxt (M is a multiple of 64). */
    int NW = M / 64;
    uint64_t *R = (uint64_t *)prev;
    uint64_t *T = (uint64_t *)nxt;
    memset(R, 0, (size_t)NW * 8);
    memset(T, 0, (size_t)NW * 8);
    R[0] = 1ULL;
    for(int r=0; r<H; r++){
        memcpy(T, R, (size_t)NW * 8);
        for(int t=0; t<K; t++) rot_or(T, R, B[t], NW, M);
        uint64_t *sw = R; R = T; T = sw;
    }
    long long holes = 0;
    for(int i=0; i<NW; i++){
        if(R[i] != ~0ULL) holes += __builtin_popcountll(~R[i]);
    }
    if(holes != 0) return 6;

    memset(prev, 0, m * 4);
    memset(nxt,  0, m * 4);
    memset(acc,  0, m * 4);

    uint32_t S = (uint32_t)1u << P;
    prev[0] = S;
    acc[0]  = S;
    for(int j=1; j<=J; j++){
        uint64_t den = tden * (uint64_t)j;
        uint64_t magic = (uint64_t)(((__uint128_t)1 << 64) / den);
        for(int x0=0; x0<M; x0+=BS){
            int len = (x0 + BS <= M) ? BS : (M - x0);
            memset(tmp, 0, (size_t)len * 8);
            for(int t=0; t<K; t++){
                int start = x0 - B[t];
                if(start < 0) start += M;
                if(start + len <= M){
                    const uint32_t *p = prev + start;
                    for(int i=0;i<len;i++) tmp[i] += p[i];
                } else {
                    int first = M - start;
                    const uint32_t *p1 = prev + start;
                    for(int i=0;i<first;i++) tmp[i] += p1[i];
                    const uint32_t *p2 = prev;
                    for(int i=first;i<len;i++) tmp[i] += p2[i-first];
                }
            }
            uint32_t *np = nxt + x0;
            uint32_t *ap = acc + x0;
            for(int i=0;i<len;i++){
                uint64_t num = tnum * tmp[i] + den - 1;
                uint64_t q = (uint64_t)(((__uint128_t)num * magic) >> 64);
                uint64_t rem = num - q * den;
                while(rem >= den){ q++; rem -= den; }
                if(q >= 0x100000000ULL) return 4;
                np[i] = (uint32_t)q;
                uint64_t av = (uint64_t)ap[i] + q;
                if(av >= 0x100000000ULL) return 5;
                ap[i] = (uint32_t)av;
            }
        }
        uint32_t *sw = prev; prev = nxt; nxt = sw;
    }

    uint32_t maxv = 0;
    int argmax = 0;
    for(int x=0; x<M; x++) if(acc[x] > maxv){ maxv = acc[x]; argmax = x; }

    printf("COV 0\n");
    printf("ARGMAX %d\n", argmax);
    printf("MAXL %u\n", (unsigned)maxv);
    return 0;
}
'''


def check_ast():
    t0 = time.perf_counter()
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, type(1 / 2)):
            raise AssertionError(
                f"Forbidden binary-float literal at line {node.lineno}: {node.value!r}"
            )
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
    print(f"[AST] PASS (0 binary-float literals, 0 forbidden refs, {time.perf_counter() - t0:.2f}s)")


def run_exact_helper(m, K, H, J, t_num, t_den, P, B):
    lines = [f"{m} {K} {H} {J} {t_num} {t_den} {P}", " ".join(str(b) for b in B)]
    inp = "\n".join(lines) + "\n"
    td = tempfile.mkdtemp(prefix="dp_exact_")
    try:
        cpath = os.path.join(td, "dp.c")
        exe = os.path.join(td, "dp.exe")
        pathlib.Path(cpath).write_text(C_SRC, encoding="ascii")
        subprocess.run(["gcc", "-O3", "-o", exe, cpath], check=True)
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
    t0 = time.perf_counter()
    m = 24000000
    h0 = 16
    B = [16847963, 20969255, 22901157, 10140473, 8185483,
         9675776, 8931834, 12205850, 17090021, 21354261,
         21812620, 1808516, 23159338, 13828995, 10692765]
    k0 = len(B)
    assert k0 == h0 - 1 == 15
    assert len(set(B)) == k0 and all(0 < b < m for b in B)

    # Exact integer coverage + upward-rounded fixed-point DP in one
    # embedded pure-integer C helper.
    t_num, t_den, J, P = 4, 3, 55, 24
    argmax, maxL, cov = run_exact_helper(m, k0, h0, J, t_num, t_den, P, B)
    assert cov == "0"

    # Exact rational tail bound + rigorous fixed-point error-free upper bound.
    lam = Fraction(k0 * t_num, t_den)
    assert lam == 20
    assert lam / (J + 2) < 1
    tail_total = (lam ** (J + 1)) / factorial(J + 1) / (1 - lam / (J + 2))
    S = 1 << P
    ratio_upper = (Fraction(maxL, S) + tail_total) / (Fraction(t_num, t_den) ** h0)
    assert ratio_upper < Fraction(92, 100) < 1

    # Exact base comparisons.
    # m^(1/16) > 2.892  <=>  2892^16 < m * 1000^16
    assert 2892 ** 16 < m * 1000 ** 16
    # m^(1/16) < 2.893  <=>  m * 1000^16 < 2893^16
    assert m * 1000 ** 16 < 2893 ** 16
    # m^(1/16) > 2.88  <=>  288^16 < m * 100^16
    assert 288 ** 16 < m * 100 ** 16
    # m^(1/16) > 2.85  <=>  285^16 < m * 100^16
    assert 285 ** 16 < m * 100 ** 16
    # Strict improvement over Round 8 record:
    # m^(1/16) > 1850048^(1/14)  <=>  m^14 > 1850048^16
    assert m ** 14 > 1850048 ** 16

    print(
        f"[OS3-NEW-R9A4] PASS (Z/{m}Z, h_0={h0}, k_0={k0}, exact 16-fold coverage; "
        f"exact integer upward-rounded fixed-point DP J={J}, t={t_num}/{t_den}, "
        f"scale=2^{P} + rigorous geometric tail certifies "
        f"max_x g_x(4/3)/(4/3)^16 < {ratio_upper} < 92/100 < 1; "
        f"2.892 < {m}^(1/16) < 2.893 and {m}^(1/16) > 1850048^(1/14); "
        f"argmax residue {argmax}, maxL={maxL}; {time.perf_counter() - t0:.2f}s)"
    )


if __name__ == "__main__":
    t_all = time.perf_counter()
    check_ast()
    check_new_egf_record()
    print(f"ALL SUITES PASS ({time.perf_counter() - t_all:.2f}s)")
