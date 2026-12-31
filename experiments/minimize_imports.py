#!/usr/bin/env python3
"""Fast, deterministic minimization of `import Mathlib` across ErdosTuran/*.lean.

Key ideas:
  * cached LEAN_PATH (avoids ~29s `lake env printenv` per compile)
  * LEAN_NUM_THREADS=1 (avoids futex stalls in this sandbox)
  * direct `lean file -o ...olean` (avoids lake build replaying 18k targets)
  * one-shot candidate import set inferred from tactic/constant usage, then
    delta-debug deletion of redundant imports (expensive modules first).
"""
import json, os, re, subprocess, time
from pathlib import Path

ROOT = Path("/workspace/REPORT/lean")
MOD = ROOT / "ErdosTuran"
LEAN = "/workspace/.cache/lean4/lean-4.36.0-linux/bin/lean"
ENV = os.environ.copy()
ENV["PATH"] = "/workspace/.cache/lean4/lean-4.36.0-linux/bin:" + ENV["PATH"]
ENV["LEAN_PATH"] = (ROOT / ".lean_path").read_text().strip()
ENV["LEAN_NUM_THREADS"] = "1"

DATA = [
    "Mathlib.Data.Nat.Basic",
    "Mathlib.Data.Finset.Basic",
    "Mathlib.Data.Finset.Card",
    "Mathlib.Data.Set.Basic",
    "Mathlib.Data.List.Basic",
    "Mathlib.Data.Bool.Basic",
    "Mathlib.Order.KonigLemma",
    "Mathlib.Logic.Function.Basic",
    "Mathlib.Data.Finset.Sort",
    "Mathlib.Data.Finset.Image",
    "Mathlib.Data.Set.Card",
    "Mathlib.Analysis.Real.Sqrt",
    "Mathlib.Data.ENat.Basic",
    "Mathlib.Data.Finset.Lattice.Basic",
    "Mathlib.Data.Finset.Lattice.Lemmas",
    "Mathlib.Data.Finset.Max",
    "Mathlib.Data.Finset.Powerset",
    "Mathlib.Order.CompleteLattice.Basic",
]
TACTIC = [
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.Ring",
    "Mathlib.Tactic.Positivity",
    "Mathlib.Tactic.NormNum",
    "Mathlib.Tactic.Ext",
    "Mathlib.Tactic.IntervalCases",
    "Mathlib.Tactic.Push",
    "Mathlib.Tactic.CongrExclamation",
    "Mathlib.Tactic.Cases",
    "Mathlib.Tactic.FinCases",
]
# Ordered by removal priority (most expensive first)
REMOVE_ORDER = TACTIC[::-1] + [
    "Mathlib.Data.Set.Basic",
    "Mathlib.Data.List.Basic", "Mathlib.Data.Bool.Basic",
    "Mathlib.Data.Finset.Card", "Mathlib.Data.Finset.Basic",
    "Mathlib.Data.Nat.Basic",
    "Mathlib.Order.KonigLemma", "Mathlib.Logic.Function.Basic",
    "Mathlib.Data.Finset.Sort", "Mathlib.Data.Finset.Image", "Mathlib.Data.Set.Card",
]

KW_TO_MOD = [
    ("nlinarith", "Mathlib.Tactic.Linarith"),
    ("linarith", "Mathlib.Tactic.Linarith"),
    ("ring", "Mathlib.Tactic.Ring"),
    ("positivity", "Mathlib.Tactic.Positivity"),
    ("norm_num", "Mathlib.Tactic.NormNum"),
    ("exact_mod_cast", "Mathlib.Tactic.NormNum"),
    ("interval_cases", "Mathlib.Tactic.IntervalCases"),
    ("push Not", "Mathlib.Tactic.Push"),
    ("push_neg", "Mathlib.Tactic.Push"),
    ("ext ", "Mathlib.Tactic.Ext"),
    ("congr!", "Mathlib.Tactic.CongrExclamation"),
    ("fin_cases", "Mathlib.Tactic.FinCases"),
]

def compile(src_text, tag, final=False):
    tmp = ROOT / f".mi_{tag}.lean"
    stem = tag if final else f"_mi_{tag}"
    out = ROOT / ".lake/build/lib/lean/ErdosTuran" / f"{stem}.olean"
    inp = ROOT / ".lake/build/lib/lean/ErdosTuran" / f"{stem}.ilean"
    tmp.write_text(src_text)
    try:
        r = subprocess.run([LEAN, str(tmp), "-o", str(out), "-i", str(inp)],
                           env=ENV, capture_output=True, text=True, timeout=600)
        return r.returncode == 0, (r.stderr or r.stdout)[:3000]
    except subprocess.TimeoutExpired:
        return False, "TIMEOUT"
    finally:
        targets = (tmp,) if final else (tmp, out, inp)
        for p in targets:
            try: p.unlink()
            except OSError: pass

def main():
    files = sorted(MOD.glob("*.lean"))
    remaining = list(files)
    ordered = []
    while remaining:
        progressed = False
        for f in list(remaining):
            deps = [l.strip().split()[-1] for l in f.read_text().splitlines()
                    if l.startswith("import ErdosTuran.")]
            if all(x.split(".")[-1] in {o.stem for o in ordered} for x in deps):
                ordered.append(f); remaining.remove(f); progressed = True
        if not progressed:
            ordered.extend(remaining); break

    report = {}
    t0 = time.time()
    for idx, f in enumerate(ordered):
        name = f.stem
        orig = f.read_text()
        proj = [l for l in orig.splitlines() if l.startswith("import ErdosTuran.")]
        body = "\n".join(l for l in orig.splitlines() if not l.startswith("import "))
        # Skip files already minimized
        if not any(l == "import Mathlib" for l in orig.splitlines()):
            report[name] = {"status": "SKIP", "imports": [
                l.split()[-1] for l in orig.splitlines() if l.startswith("import ") and not l.startswith("import ErdosTuran.")]}
            continue
        # Tactic modules transitively provide Nat/Finset/Set basics, so try them first.
        chosen = []
        for kw, mod in KW_TO_MOD:
            if kw in body and mod not in chosen:
                chosen.append(mod)
        if not chosen:
            chosen = ["Mathlib.Tactic.Ring", "Mathlib.Tactic.Positivity"]
        def hdr(cs): return "\n".join(proj + [f"import {m}" for m in cs]) + "\n" + body
        ok, err = compile(hdr(chosen), name)
        if not ok:
            chosen += [m for m in DATA + TACTIC if m not in chosen]
            ok, err = compile(hdr(chosen), name)
        if not ok:
            # Never fall back to full `import Mathlib` (7+ min / 5.2 GB); report and continue.
            print(f"[{idx+1}/{len(ordered)}] NO_MINIMAL_SET {name}: {err[:300]}", flush=True)
            report[name] = {"status": "FAIL", "imports": chosen, "error": err[:500]}
            continue
        if not ok:
            print(f"[{idx+1}/{len(ordered)}] FAIL {name}: {err[:300]}", flush=True)
            report[name] = {"status": "FAIL", "imports": chosen, "error": err[:500]}
            continue
        # delta-debug: try removing each module, most expensive first
        for m in REMOVE_ORDER:
            if m in chosen:
                trial = [x for x in chosen if x != m]
                tok, _ = compile(hdr(trial), name)
                if tok: chosen = trial
        # keep deterministic order
        chosen = [m for m in DATA + TACTIC if m in chosen]
        f.write_text(hdr(chosen))
        # Rebuild the official olean with minimal imports so downstream modules
        # no longer transitively load the whole Mathlib environment.
        ok_final, err_final = compile(hdr(chosen), name, final=True)
        if not ok_final:
            print(f"[{idx+1}/{len(ordered)}] FINAL FAIL {name}: {err_final[:300]}", flush=True)
            report[name] = {"status": "FINAL_FAIL", "imports": chosen, "error": err_final[:500]}
            continue
        report[name] = {"status": "OK", "imports": chosen}
        print(f"[{idx+1}/{len(ordered)}] OK {name}: {len(chosen)} imports {chosen} ({time.time()-t0:.0f}s)", flush=True)
    (ROOT.parent / "experiments/minimize_imports_report.json").write_text(json.dumps(report, indent=2))
    print("DONE", sum(1 for v in report.values() if v["status"] == "OK"), "/", len(report),
          f"in {time.time()-t0:.0f}s", flush=True)

if __name__ == "__main__":
    main()
