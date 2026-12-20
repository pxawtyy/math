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
#    (exclude .git, .lake, .local; keep .lake/packages on the VM)
$ip = gcloud compute instances list --filter="name=leancompiler" --format="value(networkInterfaces[0].accessConfigs[0].natIP)"
(Get-Content -Raw "$env:USERPROFILE\.ssh\config") -replace 'HostName .*', "HostName $ip" | Set-Content "$env:USERPROFILE\.ssh\config" -Encoding ascii

# 3. Build on the VM
ssh leancompiler 'export PATH=$HOME/.elan/bin:$PATH; cd ~/math; lake build'

# 4. Always stop the VM when the compilation batch is finished
gcloud compute instances stop leancompiler --zone=us-central1-f
```

Keep the VM's persistent `.lake/packages` (Mathlib cache). A clean rebuild only
needs `rm -rf ~/math/.lake/build` on the VM. The existing local `mutagen` recipe
is in `.local/Erdos159/notes/05-vm-workflow.md`, but note that its old session
ignores `Cerny/`, `Erdos28/`, `Erdos41/`, and `Erdos128/`; those directories
must be synced when compiling the full monorepo.

## Repository hygiene

- `.local/` is a git-ignored scratch workspace. Do not commit it.
- Build logs (`*.log`, `__pycache__/`) are ignored local artifacts; keep them
  under `.local/` or remove them rather than leaving clutter in the tree.
- Do not move Lean source files casually: module paths are coupled to the
  `lean_lib` roots in `lakefile.toml`.
