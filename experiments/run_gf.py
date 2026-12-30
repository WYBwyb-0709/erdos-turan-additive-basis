#!/usr/bin/env python3
"""Parallel exact GoodFinset DFS driver with early termination on SAT."""
import argparse, os, subprocess, sys, time, signal

ap = argparse.ArgumentParser()
ap.add_argument("--N", type=int, required=True)
ap.add_argument("--K", type=int, default=6)
ap.add_argument("--prefixes", required=True)
ap.add_argument("--workers", type=int, default=5)
ap.add_argument("--timeout", type=int, default=1800)
ap.add_argument("--logdir", required=True)
ap.add_argument("--prefer", default="0,1,2,3,5", help="prefix placed first")
a = ap.parse_args()

os.makedirs(a.logdir, exist_ok=True)
prefixes = [l.strip() for l in open(a.prefixes) if l.strip()]
if a.prefer in prefixes:
    prefixes.remove(a.prefer)
    prefixes.insert(0, a.prefer)

queue = list(prefixes)
running = {}  # proc -> (prefix, tag, out_f, err_f)
t0 = time.time()
sat_result = None
done = []

while queue or running:
    while queue and len(running) < a.workers:
        p = queue.pop(0)
        tag = p.replace(",", "_")
        out = open(f"{a.logdir}/{tag}.out", "w")
        err = open(f"{a.logdir}/{tag}.err", "w")
        proc = subprocess.Popen(
            ["./goodfinset_dfs", str(a.N), str(a.K), p, "0"],
            stdout=out, stderr=err,
        )
        running[proc] = (p, tag, out, err, time.time())
    time.sleep(0.5)
    for proc in list(running):
        p, tag, out, err, st = running[proc]
        rc = proc.poll()
        if rc is not None:
            out.close(); err.close()
            txt = open(f"{a.logdir}/{tag}.out").read()
            res = [l for l in txt.splitlines() if l.startswith("RESULT")]
            done.append((p, res[0] if res else f"TIMEOUT/ERR rc={rc}"))
            print(f"DONE {p}: {done[-1][1]}", flush=True)
            del running[proc]
            if res and "sat=1" in res[0]:
                sat_result = (p, res[0])
                break
        elif time.time() - st > a.timeout:
            proc.kill(); proc.wait()
            out.close(); err.close()
            done.append((p, "TIMEOUT"))
            print(f"TIMEOUT {p}", flush=True)
            del running[proc]
    if sat_result:
        for proc in list(running):
            proc.kill(); proc.wait()
            _, _, out, err, _ = running[proc]
            out.close(); err.close()
        break

print(f"ELAPSED {time.time()-t0:.1f}s BRANCHES {len(done)}/{len(prefixes)}", flush=True)
if sat_result:
    print(f"SAT {sat_result[0]}: {sat_result[1]}", flush=True)
else:
    print("NO_SAT_FOUND_IN_COMPLETED_BRANCHES", flush=True)
