# Agent Instructions

## Lean compilation: remote VM only

Do **not** run `lake build`, `lake env lean`, or any other Lean elaboration on the
local Windows machine. It has only ~8 GB RAM and the Mathlib import graph can
exhaust memory; local builds are not a valid baseline.

All Lean builds and checks must run on the GCP VM `leancompiler`
(`us-central1-f`) in `~/math`.

### Workflow

```powershell
# 1. Start the VM (it is kept TERMINATED between batches)
gcloud compute instances start leancompiler --zone=us-central1-f

# 2. Refresh the SSH alias IP and upload the working tree
#    (exclude .git, .lake, and ignored scratch directories; keep .lake/packages on the VM)
$ip = gcloud compute instances list --filter="name=leancompiler" --format="value(networkInterfaces[0].accessConfigs[0].natIP)"
(Get-Content -Raw "$env:USERPROFILE\.ssh\config") -replace 'HostName .*', "HostName $ip" | Set-Content "$env:USERPROFILE\.ssh\config" -Encoding ascii

# 3. Build on the VM
ssh leancompiler 'export PATH=$HOME/.elan/bin:$PATH; cd ~/math; lake build'

# 4. Always stop the VM when the compilation batch is finished
gcloud compute instances stop leancompiler --zone=us-central1-f
```

Keep the VM's persistent `.lake/packages` (Mathlib cache). A clean rebuild only
needs `rm -rf ~/math/.lake/build` on the VM.

## Repository hygiene

- The git-ignored scratch workspace must never be committed.
- Build logs (`*.log`, `__pycache__/`) are ignored local artifacts; remove them
  rather than leaving clutter in the tree.
- Do not move Lean source files casually: module paths are coupled to the
  `lean_lib` roots in `lakefile.toml`.

## Mathematical certification & zero-`float64` invariant

- Keep numerical exploration/optimization (`numpy`, `scipy`, CP-SAT, simulated
  annealing, heuristics) strictly separate from final certification scripts, and
  do not leave temporary search scripts in the tree.
- Every final verifier (`verify_*.py`) must pass an AST zero-`float64` audit:
  zero `float` literals (`ast.Constant` of type `float`), zero imports or
  references to `float`, `float64`, `numpy`, or `scipy`.
- Use only exact or certified interval arithmetic (`int`, `fractions.Fraction`,
  exact `sympy` `ZZ`/`QQ`, or `mpmath.iv` at 50–65 dps constructed from strings,
  integers, or rationals). When bisecting or bounding with `mpmath.iv`, assert
  endpoint signs directly in `mp.iv`.
- Never present heuristics as proofs. Every mathematical attack must close in
  either: (A) a proved, zero-`float64`-certified theorem/record with clean LaTeX,
  or (B) an explicit, certified counterexample/barrier identifying the missing
  hypothesis.

## LaTeX & local resource discipline

- Compile modified `.tex` files with `tectonic` and confirm exit code `0`, zero
  undefined references/citations, and zero `??` or `[?]` in extracted PDF text.
- Remove generated `.log`, `.aux`, `.out`, and `__pycache__/` clutter (or use
  `PYTHONDONTWRITEBYTECODE=1` during verification).
- Because this machine has ~8 GB RAM, avoid heavy Python multiprocessing pools,
  especially when multiple agents run in parallel.
