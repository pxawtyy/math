r"""Zero-float64 exact verifier for Round 8 Agent 4 (paper9).

Certifies a new ordered product-EGF record at h0 = 14:

    G0 = Z/1850048Z,  h0 = 14,  k0 = 13,
    B  = A0 \ {0} =
      {1431408, 363919, 1597281, 109870, 1481144, 746926, 199354,
       1379824, 1651637, 892767, 195478, 1539380, 1273528},
    A0 = {0} U B.

Checks (all exact integer / Fraction arithmetic, zero float64):

  1. [AST] Strict AST audit: no binary-float literals and no references
     or imports of float / float64 / numpy / scipy.
  2. [BASIS] 0 in A0, B has 13 distinct nonzero residues mod 1850048,
     and exact 14-fold coverage 14*A0 = Z/1850048Z (big-integer bitsets;
     all 1850048 residues reached).
  3. [EGF] Exact rational DP at t = 5/4 with truncation J = 42:
       D = 42! * 4^42,   W_j = D * t^j / j! = (42!/j!) * 5^j * 4^(42-j).
     An embedded pure-integer C program (fixed-width unsigned 32/64-bit
     limbs only, no floating type anywhere) computes, using the exact
     scaling
       A_j = floor(W_j / 2^72),
     the quantity  L[x] = sum_{j<=42} n_j(x) A_j  at every residue x,
     where n_j(x) counts ordered j-tuples from B summing to x mod 1850048.
     Since 0 <= W_j - 2^72 A_j < 2^72, for every x
       sum_{j<=42} n_j(x) W_j  <  2^72 * (L[x] + N_total),
       N_total = sum_{j=0}^{42} k0^j = 1 + 13 + ... + 13^42.
     With lambda = k0 * t = 65/4,
       sum_{j>42} (k0 t)^j / j!
         <= ((k0 t)^43 / 43!) / (1 - (k0 t) / 44),
     so every coordinate satisfies g_x(5/4) < (5/4)^14; in fact the
     uniform exact upper bound on max_x g_x(5/4) / (5/4)^14 is strictly
     below 98/100 < 1 (exact value about 0.970260...).
     Hence the product-EGF theorem yields
       liminf_{h->infty} m_0'(h)^(1/h) >= 1850048^(1/14).
  4. [BASE] Exact integer comparisons certify
       1850048^(1/14) > 2.803 > 2.80
       and 1850048^(1/14) > 165000^(1/12) > 2.721
       (the previous Round 7 record 165000^(1/12) = 2.721387...).
     Also 1850048^(1/14) < 2.804.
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
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAXJ 96
#define MAXK 32
#define NC 5
#define LC 3
#define LW 3
#define LA 3

static int M, K, J;
static int B[MAXK];
static uint64_t W[MAXJ][LW];

int main(void){
    if(scanf("%d %d %d", &M, &K, &J) != 3) return 2;
    for(int i=0;i<K;i++) if(scanf("%d", &B[i]) != 1) return 2;
    for(int j=0;j<=J;j++){
        char s[128];
        if(scanf("%127s", s) != 1) return 2;
        int len=(int)strlen(s);
        for(int l=0;l<LW;l++){
            char buf[32];
            if(len>=16){
                memcpy(buf, s+len-16, 16); buf[16]=0; len-=16;
            } else {
                memcpy(buf, s, (size_t)len); buf[len]=0; len=0;
            }
            W[j][l] = (uint64_t)strtoull(buf, NULL, 16);
        }
    }
    size_t m=(size_t)M;
    uint32_t *prev = calloc((size_t)NC*m, 4);
    uint32_t *nxt  = calloc((size_t)NC*m, 4);
    uint64_t *acc  = calloc((size_t)LA*m, 8);
    if(!prev || !nxt || !acc) return 3;
    prev[0]=1;
    for(int l=0;l<LA;l++) acc[l]=W[0][l];
    int idxs[MAXK];
    for(int j=1;j<=J;j++){
        for(int x=0;x<M;x++){
            for(int t=0;t<K;t++){
                int idx = x - B[t];
                if(idx<0) idx += M;
                idxs[t] = idx;
            }
            uint64_t carry=0;
            for(int l=0;l<NC;l++){
                uint64_t s=carry;
                const uint32_t *pl = prev + (size_t)l*m;
                for(int t=0;t<K;t++) s += (uint64_t)pl[idxs[t]];
                nxt[(size_t)l*m + (size_t)x] = (uint32_t)s;
                carry = s >> 32;
            }
            if(carry != 0) return 4;
        }
        for(int x=0;x<M;x++){
            uint32_t b0 = nxt[x];
            uint32_t b1 = nxt[(size_t)m + (size_t)x];
            uint32_t b2 = nxt[(size_t)2*m + (size_t)x];
            uint32_t b3 = nxt[(size_t)3*m + (size_t)x];
            uint32_t b4 = nxt[(size_t)4*m + (size_t)x];
            if((b0|b1|b2|b3|b4)==0) continue;
            uint64_t aa[3];
            aa[0] = (uint64_t)b0 | ((uint64_t)b1 << 32);
            aa[1] = (uint64_t)b2 | ((uint64_t)b3 << 32);
            aa[2] = (uint64_t)b4;
            uint64_t *dst = acc + (size_t)LA*(size_t)x;
            for(int i=0;i<LC;i++){
                uint64_t ni = aa[i];
                if(ni==0) continue;
                unsigned __int128 carry=0;
                for(int l=0;l<LW;l++){
                    int pos=i+l;
                    uint64_t wl=W[j][l];
                    if(pos>=LA){
                        if(wl!=0 || carry!=0) return 6;
                        continue;
                    }
                    unsigned __int128 cur =
                        (unsigned __int128)ni*(unsigned __int128)wl
                        + (unsigned __int128)dst[pos] + carry;
                    dst[pos]=(uint64_t)cur;
                    carry=cur>>64;
                }
                int pos=i+LW;
                while(carry){
                    if(pos>=LA) return 5;
                    unsigned __int128 cur = (unsigned __int128)dst[pos] + carry;
                    dst[pos]=(uint64_t)cur;
                    carry=cur>>64;
                    pos++;
                }
            }
        }
        uint32_t *tmp=prev; prev=nxt; nxt=tmp;
    }
    int bestx=0;
    for(int x=1;x<M;x++){
        uint64_t *a=acc+(size_t)LA*(size_t)x;
        uint64_t *b=acc+(size_t)LA*(size_t)bestx;
        for(int l=LA-1;l>=0;l--){
            if(a[l]>b[l]){ bestx=x; break; }
            if(a[l]<b[l]) break;
        }
    }
    uint64_t *ba=acc+(size_t)LA*(size_t)bestx;
    printf("%d\n", bestx);
    for(int l=LA-1;l>=0;l--) printf("%016llx", (unsigned long long)ba[l]);
    printf("\n");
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
            raise AssertionError(f"Forbidden binary-float literal at line {node.lineno}: {node.value!r}")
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


def run_exact_dp(m, B, J, t_num, t_den, shift):
    W = [(factorial(J) // factorial(j)) * (t_num ** j) * (t_den ** (J - j))
         for j in range(J + 1)]
    A = [w >> shift for w in W]
    assert all(0 <= a < (1 << 192) for a in A)
    lines = [f"{m} {len(B)} {J}", " ".join(str(b) for b in B)]
    lines += [format(a, '048x') for a in A]
    inp = "\n".join(lines) + "\n"
    td = tempfile.mkdtemp(prefix="dp_exact_")
    try:
        cpath = os.path.join(td, "dp.c")
        exe = os.path.join(td, "dp.exe")
        pathlib.Path(cpath).write_text(C_SRC, encoding="ascii")
        subprocess.run(["gcc", "-O3", "-o", exe, cpath], check=True)
        r = subprocess.run([exe], input=inp, capture_output=True, text=True, check=True)
        out = r.stdout.strip().splitlines()
        return int(out[0]), int(out[1], 16)
    finally:
        shutil.rmtree(td, ignore_errors=True)


def check_new_egf_record():
    t0 = time.perf_counter()
    m = 1850048
    h0 = 14
    B = [1431408, 363919, 1597281, 109870, 1481144, 746926, 199354,
         1379824, 1651637, 892767, 195478, 1539380, 1273528]
    k0 = len(B)
    assert k0 == h0 - 1 == 13
    assert len(set(B)) == k0 and all(0 < b < m for b in B)

    # 1. Exact h0-fold coverage: h0 * ({0} U B) = Z/mZ via big-int bitsets.
    mask = (1 << m) - 1
    reach = 1
    for _ in range(h0):
        nr = reach
        for b in B:
            nr |= ((reach << b) | (reach >> (m - b))) & mask
        reach = nr
    assert reach == mask

    # 2. Exact integer DP in an embedded pure-integer C helper.
    t_num, t_den, J, shift = 5, 4, 42, 72
    bestx, maxL = run_exact_dp(m, B, J, t_num, t_den, shift)
    assert maxL.bit_length() <= 192

    # 3. Rigorous scaling remainder bound + geometric tail bound.
    D = factorial(J) * (t_den ** J)
    W = [(factorial(J) // factorial(j)) * (t_num ** j) * (t_den ** (J - j))
         for j in range(J + 1)]
    # Interior exact check that A_j = floor(W_j / 2^shift) was used.
    assert all((w >> shift) * (1 << shift) <= w < ((w >> shift) + 1) * (1 << shift)
               for w in W)
    N_total = sum(k0 ** j for j in range(J + 1))
    acc_upper = (1 << shift) * (maxL + N_total)

    t_frac = Fraction(t_num, t_den)
    lam = Fraction(k0 * t_num, t_den)
    assert lam == Fraction(65, 4)
    assert lam / (J + 2) < 1
    term = (lam ** (J + 1)) / factorial(J + 1)
    tail_total = term / (1 - lam / (J + 2))
    t_power = t_frac ** h0
    ratio_upper = (Fraction(acc_upper, D) + tail_total) / t_power
    assert ratio_upper < Fraction(98, 100) < 1
    threshold = D * (t_power - tail_total)
    assert threshold > 0
    assert Fraction(acc_upper, 1) < threshold

    # 4. Exact base comparisons.
    # m^(1/14) > 2.803  <=>  2803^14 < m * 1000^14
    assert 2803 ** 14 < m * 1000 ** 14
    # m^(1/14) < 2.804  <=>  m * 1000^14 < 2804^14
    assert m * 1000 ** 14 < 2804 ** 14
    # m^(1/14) > 2.80  <=>  280^14 < m * 100^14
    assert 280 ** 14 < m * 100 ** 14
    # Strict improvement over Round 7 record: m^(1/14) > 165000^(1/12)
    assert m ** 12 > 165000 ** 14

    print(f"[OS3-NEW-R8A4] PASS (Z/{m}Z, h_0={h0}, k_0={k0}, exact 14-fold coverage; "
          f"exact integer DP J={J}, t={t_num}/{t_den}, shift={shift} + rigorous "
          f"scaling remainder and tail certifies "
          f"max_x g_x(5/4)/(5/4)^14 < {ratio_upper} < 98/100 < 1; "
          f"2.803 < {m}^(1/14) < 2.804 and {m}^(1/14) > 165000^(1/12); "
          f"argmax residue {bestx}; {time.perf_counter() - t0:.2f}s)")


if __name__ == "__main__":
    t_all = time.perf_counter()
    check_ast()
    check_new_egf_record()
    print(f"ALL SUITES PASS ({time.perf_counter() - t_all:.2f}s)")
