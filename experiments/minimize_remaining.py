#!/usr/bin/env python3
"""Fast single-pass minimization for the remaining full-Mathlib files.

Why a separate pass: each file still importing `import Mathlib` produces an
olean that transitively loads ~8731 modules, stalling every downstream compile.
Replacing those imports with a small explicit candidate set (10-15 modules)
and rebuilding the official olean in topological order removes the stall.
"""
import os, subprocess, time
from pathlib import Path

ROOT = Path("/workspace/REPORT/lean")
MOD = ROOT / "ErdosTuran"
LEAN = "/workspace/.cache/lean4/lean-4.36.0-linux/bin/lean"
ENV = os.environ.copy()
ENV["PATH"] = str(Path(LEAN).parent) + ":" + ENV["PATH"]
ENV["LEAN_PATH"] = (ROOT / ".lean_path").read_text().strip()
ENV["LEAN_NUM_THREADS"] = "1"

BASE = [
    "Mathlib.Data.ENat.Lattice",
    "Mathlib.Data.Finset.Card",
    "Mathlib.Data.Finset.Lattice.Basic",
    "Mathlib.Data.Finset.Lattice.Lemmas",
    "Mathlib.Data.Finset.Max",
    "Mathlib.Data.Finset.Sort",
    "Mathlib.Tactic.Ring",
    "Mathlib.Tactic.Positivity",
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.NormNum",
    "Mathlib.Tactic.Ext",
    "Mathlib.Tactic.Push",
    "Mathlib.Tactic.IntervalCases",
    "Mathlib.Tactic.FinCases",
    "Mathlib.Tactic.Cases",
    "Mathlib.Tactic.CongrExclamation",
]
EXTRA = [
    "Mathlib.Data.Finset.Powerset",
    "Mathlib.Data.Finset.Basic",
    "Mathlib.Data.Finset.Image",
    "Mathlib.Data.Set.Basic",
    "Mathlib.Data.Set.Card",
    "Mathlib.Data.Nat.Basic",
    "Mathlib.Data.List.Basic",
    "Mathlib.Data.Bool.Basic",
    "Mathlib.Logic.Function.Basic",
    "Mathlib.Order.KonigLemma",
    "Mathlib.Order.CompleteLattice.Basic",
    "Mathlib.Analysis.Real.Sqrt",
    "Mathlib.Combinatorics.Pigeonhole",
]

def compile(src, tag, final=False):
    tmp = ROOT / f".mr_{tag}.lean"
    stem = tag if final else f"_mr_{tag}"
    out = ROOT / ".lake/build/lib/lean/ErdosTuran" / f"{stem}.olean"
    inp = ROOT / ".lake/build/lib/lean/ErdosTuran" / f"{stem}.ilean"
    tmp.write_text(src)
    try:
        r = subprocess.run([LEAN, str(tmp), "-o", str(out), "-i", str(inp)],
                           env=ENV, capture_output=True, text=True, timeout=180)
        return r.returncode == 0, (r.stderr or r.stdout)[:1500]
    except subprocess.TimeoutExpired:
        return False, "TIMEOUT"
    finally:
        for p in (tmp,) if final else (tmp, out, inp):
            try: p.unlink()
            except OSError: pass

def main():
    files = sorted(MOD.glob("*.lean"))
    remaining = [f for f in files if any(l == "import Mathlib" for l in f.read_text().splitlines())]
    # topological order among remaining
    ordered = []
    pool = list(remaining)
    while pool:
        progressed = False
        names = {o.stem for o in ordered} | {o.stem for o in files if o not in remaining}
        for f in list(pool):
            deps = [l.strip().split()[-1].split(".")[-1] for l in f.read_text().splitlines()
                    if l.startswith("import ErdosTuran.")]
            if all(d in names for d in deps):
                ordered.append(f); pool.remove(f); progressed = True
        if not progressed:
            ordered.extend(pool); break
    t0 = time.time()
    for idx, f in enumerate(ordered):
        name = f.stem
        orig = f.read_text()
        proj = [l for l in orig.splitlines() if l.startswith("import ErdosTuran.")]
        body = "\n".join(l for l in orig.splitlines() if not l.startswith("import "))
        chosen = list(BASE)
        def hdr(cs): return "\n".join(proj + [f"import {m}" for m in cs]) + "\n" + body
        ok, err = compile(hdr(chosen), name)
        rounds = 0
        while not ok and rounds < len(EXTRA):
            m = EXTRA[rounds]
            if m not in chosen:
                chosen.append(m)
            rounds += 1
            ok, err = compile(hdr(chosen), name)
        if not ok:
            print(f"[{idx+1}/{len(ordered)}] FAIL {name}: {err[:400]}", flush=True)
            continue
        text = hdr(chosen)
        f.write_text(text)
        ok2, err2 = compile(text, name, final=True)
        status = "OK" if ok2 else "FINAL_FAIL"
        print(f"[{idx+1}/{len(ordered)}] {status} {name}: {len(chosen)} imports "
              f"({time.time()-t0:.0f}s)", flush=True)
        if not ok2:
            print(err2[:300], flush=True)
    print("DONE", f"in {time.time()-t0:.0f}s", flush=True)

if __name__ == "__main__":
    main()
