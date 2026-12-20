# Erdős Problem #41: Infinite $B_3$ and Odd $B_{2k-1}$ Sets

This directory contains the self-contained manuscript and independent
high-precision verifier for our results on **Erdős Problem #41** (density and
forced oscillation of infinite $B_3$ and odd $B_{2k-1}$ sets).

## Main Results (100% Analytic, Zero $C_+$ Input, Zero Computer)

1. **Riesz Self-Cluster Energy Theorem for $B_3$ (Theorem VIII)**:
   For every infinite $B_3$ (or $B_3^-[g]$) set $A \subseteq \mathbb{N}$,
   $$\liminf_{N \to \infty} \frac{|A \cap [0, N]|}{(g N)^{1/3}} \le \left(\frac{3}{I_3}\right)^{1/3} = 1.1998559643\ldots < \frac{6}{5},$$
   where $I_3 := \int_0^1 \int_0^1 \frac{dx\,dy}{1 + y^3 - x^3} = 1.7367364161\ldots$
   and $3/I_3 = 1.7273778404\ldots$ — cutting Ben Green's (2001) 25-year record
   ($3.500$) by **$-50.65\%$** inside the cube root without using any upper
   bound $C_+$.
2. **Odd $B_{2k-1}$ Extension (Theorem IX)**:
   For every odd $h = 2k - 1 \ge 3$ and every infinite $B_{2k-1}^-[g]$ set,
   $$\liminf_{N \to \infty} \frac{|A \cap [0, N]|}{(g N)^{1/h}} \le \left(\frac{\kappa_k}{(c_{k-1}\beta)^2\,h\,I_h}\right)^{1/h} \sim \left(\frac{\pi e^\gamma}{2 k^2}(k!)^2\right)^{1/h},$$
   improving Ben Green (2001) by a growing factor $\Theta(k^{3/2})$ ($2.03\times$
   at $h=3$, $3.02\times$ at $h=5$, $4.82\times$ at $h=7$, $6.85\times$ at
   $h=9$, $9.08\times$ at $h=11$).
3. **Monotone-Cap Master Theorem (Forced Oscillation)**:
   No infinite $B_{2k-1}^-[g]$ set ($h = 3, 5, 7, \dots$) can have a positive
   limit $\lim_{N\to\infty} A(N)/N^{1/h} = C > 0$.

## Files

- `verification/verify_riesz_b3.py` — Independent 30-digit `mpmath` audit of
  $I_h$, all bounds $C_-^h$ for $h = 3, 5, 7, 9, 11$, and exact injectivity on
  a concrete $B_3$ set.
- `verification/verify_b2k_even.py` — Exact rational dual-polynomial
  certificates $P_{h,g}(Z), Q_{h,g}(Z) \in \mathbb{Q}[Z]$ for even $B_{2k}[g]$
  bounds.
- `paper/main.tex` / `paper/main.pdf` — Self-contained manuscript
  (*Michael Kuwahara*, December 2026).

## Verification

From the repository root:

```powershell
python Erdos41/verification/verify_riesz_b3.py
python Erdos41/verification/verify_b2k_even.py
```
