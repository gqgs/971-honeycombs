#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -ne 1 ]; then
  echo "Usage: bash proof/replay.sh /path/to/new-build" >&2
  exit 2
fi
build=$(realpath -m -- "$1")
if [ -e "$build" ]; then
  echo "Refusing an existing output directory: $build" >&2
  exit 2
fi
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"
python3 -B tools/check-package.py
lake env lean --version
python3 - <<'PY'
from pathlib import Path
import json, subprocess
lock=json.loads(Path('lake-manifest.json').read_text())
for package in lock['packages']:
    name=package['name']
    folder=Path(lock['packagesDir'])/name
    sha=subprocess.check_output(['git','-C',str(folder),'rev-parse','HEAD'],text=True).strip()
    if sha!=package['rev']:
        raise SystemExit(f'Wrong revision for {name}: {sha}')
PY
mapfile -t modules < proof/upstream-imports.txt
lake exe cache get "${modules[@]}"
upstream=()
for p in .lake/packages/*/.lake/build/lib/lean; do
  test ! -d "$p" || upstream+=(--upstream "$p")
done
exec python3 -B proof/replay-source.py "$build" "${upstream[@]}"

