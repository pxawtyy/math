---
name: adversarial-math-audit
description: >-
  Five-stage adversarial audit runbook for mathematical papers and Python
  verification scripts in this repository. Use when reviewing proofs, checking
  verify_*.py scripts for zero-float64 compliance, running regressions, or
  acting as a read-only verifier before approving mathematical changes.
---

# Adversarial Mathematical Audit

Act as a skeptical, read-only reviewer trying to break every new claim, proof,
and certification script before approving it. Never edit repository files while
auditing; return surgical, line-referenced bug reports to the author.

## Stage 1 — Scope & Hygiene
1. Run `git status` and `git diff --stat`.
2. Confirm edits stay strictly within authorized folders and no temporary files
   (`*.log`, `*.aux`, `*.out`, `__pycache__/`, scratch search scripts) remain.

## Stage 2 — Line-by-Line Proof Audit (High-Yield Bug Checklist)
Inspect the full `git diff` of each modified `.tex` file plus surrounding theorem
definitions, actively hunting for these recurring failure modes:
- **Domain & boundary omissions:** missing $k \ge 1$ (empty set / division by
  $k$), missing $D \ge 2$ (empty $\min/\max$ index set), $p \in \{2,3\}$, $n=0$,
  or finite-group torsion of order $2$ or $3$.
- **Strictness & limit gaps:** choosing $\theta \le \sup$ and then requiring
  $\varepsilon > 0$ at equality (must take strict $<$ and pass to the limit by
  continuity); boundary terms at $t \to 0^+$ for $L^2$ monotone functions.
- **Logical polarity / overclaiming:** phrasing *"even if non-dominant"* when
  the claim fails in the dominant case; promoting a partial lemma as discharging
  an entire cited reduction that still has unproved pre-periodic, pole, or
  non-emptiness hypotheses; claiming an unconditional bound in docstrings/prose
  when it only holds under a contradiction assumption.
- **Contradiction & certification alignment:** in a contradiction
  $X > X_0 \implies X \le \mathrm{rhs}(X_0) < X_0$, the proved bound is $X_0$
  (never $\mathrm{rhs}(X_0)$); percentages must be computed from $X_0$; every
  multi-step gain factor must explicitly assert `gain_factor * B_old >= X_ub`
  (or use a certified safe threshold such as $\frac{9}{10} B_{\mathrm{old}}$).
- **Local algebra & combinatorics:** dropping sums that are not pointwise
  nonnegative (e.g., $u=0 \implies 2(u-j) < 0$); rescaling exponents; disjoint
  vs. non-disjoint binomial counts ($\binom{k}{a}\binom{k-a}{b}$ vs.
  $\binom{k}{a}\binom{k}{b}$); pseudoexpectation moment matrix $M_{2h}$ vs.
  localizers $L_i$ (the base distribution itself has $M_{2h} \succeq 0$).

## Stage 3 — Zero-`float64` (AST + Runtime) & Script Alignment
1. Run an independent AST check on every new/edited `verify_*.py` confirming:
   - zero `ast.Constant` nodes of type `float`;
   - zero imports/names matching `float`, `float64`, `numpy`, or `scipy`.
2. Check that `mpmath.iv` bisection/bracketing asserts endpoint signs strictly
   in `mp.iv` (not uncertified `mp.log` guesses) and that docstrings, printed
   thresholds, and `.tex` statements match verbatim.
3. Run all new verifiers with `PYTHONDONTWRITEBYTECODE=1` sequentially (to stay
   within ~8 GB RAM), recording timings and `PASS`.

## Stage 4 — Regression Suite
Re-run existing `verify_*.py` scripts in every modified paper/certificate folder
(sequentially) with `PYTHONDONTWRITEBYTECODE=1` and confirm `0` regressions.

## Stage 5 — Clean Read-Only Tectonic Compilation
Compile each modified `.tex` into `$env:TEMP` (`tectonic ... --outdir $env:TEMP\...`)
so no artifacts pollute the workspace. Confirm:
- exit code `0`,
- zero undefined reference/citation warnings,
- zero occurrences of `??` or `[?]` in text extracted from the compiled PDF.

## Rejection & Sign-Off Protocol
- If any bug is found, reject with exact file/line references, concrete
  counterexample or failing inequality, and required fix; re-verify all touched
  artifacts after the author patches them.
- Approve only when all 5 stages pass with zero open defects.
