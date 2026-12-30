#!/usr/bin/env python3
"""Bisect the exact UNSAT threshold N(3) for GoodFinset 3 N using parallel DFS."""
import argparse, json, os, subprocess, sys, time

ap = argparse.ArgumentParser()
ap.add_argument("--lo", type=int, default=320, help="known SAT")
ap.add_argument("--hi", type=int, default=350, help="known UNSAT")
ap.add_argument("--prefixes", default="/tmp/gf350_prefixes.txt")
ap.add_argument("--workers", type=int, default=5)
ap.add_argument("--timeout", type=int, default=1800)
ap.add_argument("--out", default="bisect_n3_results.jsonl")
a = ap.parse_args()

prefixes = [l.strip() for l in open(a.prefixes) if l.strip()]
lo, hi = a.lo, a.hi
log = open(a.out, "a")

while hi - lo > 1:
    N = (lo + hi) // 2
    logdir = f"logs/bisect_{N}"
    os.makedirs(logdir, exist_ok=True)
    t0 = time.time()
    print(f"=== TEST N={N} (lo={lo} SAT, hi={hi} UNSAT) ===", flush=True)
    cmd = [sys.executable, "run_gf.py", "--N", str(N), "--K", "6",
           "--prefixes", a.prefixes, "--workers", str(a.workers),
           "--timeout", str(a.timeout), "--logdir", logdir,
           "--prefer", "0,1,2,3,5"]
    p = subprocess.run(cmd, capture_output=True, text=True)
    out = p.stdout + p.stderr
    tail = "\n".join(out.splitlines()[-5:])
    sat = "SAT " in out
    unsat = ("NO_SAT_FOUND_IN_COMPLETED_BRANCHES" in out
             and "BRANCHES 17/17" in out)
    dt = time.time() - t0
    rec = {"N": N, "sat": sat, "unsat_complete": unsat,
           "time_sec": round(dt, 1), "lo": lo, "hi": hi}
    if sat:
        lo = N
    elif unsat:
        hi = N
    else:
        print("INCONCLUSIVE:\n" + tail, flush=True)
        break
    rec["new_lo"] = lo
    rec["new_hi"] = hi
    log.write(json.dumps(rec) + "\n"); log.flush()
    print(json.dumps(rec), flush=True)

print(f"RESULT: N(3) in [{lo+1}, {hi}] (lo={lo} SAT, hi={hi} UNSAT)", flush=True)
