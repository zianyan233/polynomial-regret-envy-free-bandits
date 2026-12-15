#!/usr/bin/env bash
# Run in the repository or inside lean/. Keep dependency retrieval separate.
set -euo pipefail
cd "$(dirname "$0")"
./locked.sh bash -euo pipefail -c '
  lean --version
  sha256sum Envy.lean lake-manifest.json
  lake build Envy
  echo "Checking declarations with warnings as errors"
  lake env lean -DwarningAsError=true Envy.lean
' 2>&1 | sed -E 's@/(home|Users)/[^/ ]+/[^ ]*@<local-file>@g' | tee build.log
python3 - <<'PY' | tee -a build.log
import pathlib, re
src = pathlib.Path("Envy.lean").read_text()
log = pathlib.Path("build.log").read_text()
if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", src):
    raise SystemExit("Unexpected declaration or proof shortcut")
expected = set(re.findall(r"^#print axioms (\S+)", src, re.M))
seen = set()
for name, axioms in re.findall(r"'(Envy\.\w+)' depends on axioms: \[([^\]]*)\]", log):
    if not set(axioms.split(", ")).issubset({"propext", "Classical.choice", "Quot.sound"}):
        raise SystemExit(f"Unexpected axioms for {name}")
    seen.add(name)
if seen != expected or 'Envy.two_phase' not in seen:
    raise SystemExit("Missing axiom report")
print(f"PASS  {len(seen)} axiom reports, standard axioms only")
PY
