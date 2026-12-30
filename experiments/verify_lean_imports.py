#!/usr/bin/env python3
"""Verify every ErdosTuran/*.lean import resolves to an existing olean and no `import Mathlib` remains."""
from pathlib import Path
import sys

ROOT = Path("/workspace/REPORT/lean")
MATHLIB_OL = ROOT / ".lake/packages/mathlib/.lake/build/lib/lean"
PROJ_OL = ROOT / ".lake/build/lib/lean"
bad = []
n_files = n_imports = 0
for f in sorted((ROOT / "ErdosTuran").glob("*.lean")):
    n_files += 1
    for line in f.read_text().splitlines():
        if not line.startswith("import "):
            continue
        n_imports += 1
        mod = line.split()[-1]
        if mod == "Mathlib":
            bad.append(f"{f.name}: full `import Mathlib` still present")
        elif mod.startswith("ErdosTuran."):
            olean = PROJ_OL / (mod.replace(".", "/") + ".olean")
            if not olean.exists():
                bad.append(f"{f.name}: missing project olean {mod}")
        elif mod.startswith("Mathlib."):
            olean = MATHLIB_OL / (mod.replace(".", "/") + ".olean")
            if not olean.exists():
                bad.append(f"{f.name}: missing mathlib olean {mod}")
print(f"checked {n_files} files, {n_imports} imports, {len(bad)} problems")
for b in bad:
    print("  ", b)
sys.exit(1 if bad else 0)
