---
name: math-swarm-orchestration
description: >-
  Runbook for coordinating parallel mathematical research swarms in this
  repository with disjoint folder ownership, a read-only adversarial verifier,
  and non-destructive quota fallback. Use when the user launches a multi-agent
  math swarm across papers or certificate folders.
---

# Math Swarm Orchestration

## 1. Pre-Flight & Model Resolution
1. Read `swarm_pane` instructions if present, and call
   `swarm(action="models", all=true)` before adding workers. Never guess model
   slugs (e.g., verify whether the account exposes `gemini-helium-xhigh` vs.
   `gemini-4-helium-xhigh` and check remaining quota).
2. Set a concise swarm title (`swarm(action="title", ...)`).

## 2. Role Separation & Workspace Isolation
- The coordinator does **not** do math or edit repository files directly.
- Assign each explorer worker **strictly disjoint folder ownership** (paper +
  certificate directories) using `workspace: "inherit"` so verified edits land
  directly without merge overhead.
- Instruct every worker explicitly:
  - read existing `.tex` and `verify_*.py` before proposing;
  - never run `git commit/add/checkout/reset` or local Lean/Lake builds;
  - avoid heavy Python multiprocessing pools (~8 GB RAM shared across workers);
  - close in Outcome (A) certified discovery or Outcome (B) certified barrier;
  - report completion to `@coordinator` with exact file list and verification
    commands, then remain in `waiting` for verifier feedback.
- Write `plan.json` per `swarm_pane` immediately after adding workers.

## 3. Staged Verification (Avoid Races & RAM Contention)
- Park silently with `swarm_wait(mentions_only=true, since=<last_seq>)` until
  all parallel explorers have reported completion.
- Only after all explorers are in `waiting`, spawn the read-only `@verifier`
  (instructing it to follow the `adversarial-math-audit` skill) and update
  `plan.json`. This prevents `git status` races on half-finished edits and
  avoids simultaneous SymPy/Tectonic RAM spikes.
- Let `@verifier` bounce defects directly to the owning `@worker-*` on the
  board; stay parked with `swarm_wait(mentions_only=true)` until `@verifier`
  posts the final approved executive report to `@coordinator`.

## 4. Non-Destructive Quota Fallback (429 `RESOURCE_EXHAUSTED`)
If a worker or verifier (or any helper it spawned) fails with HTTP 429 / quota
exhausted:
1. Check `swarm(action="status")` and `read_board` to identify every affected
   member (including helpers spawned by `@verifier`).
2. **Never** `kill` and `add` a replacement. Use `swarm(action="model", ...)`
   on each `waiting`/`stopped` affected member to switch to the fallback model
   (e.g., `gemini-4-neon-xhigh`), preserving full conversation history and
   automatically resuming unfinished work.
3. Post a short board note telling `@verifier` to use the fallback model for any
   subsequent helpers, update `plan.json` if helpers were added, and resume
   `swarm_wait`.
