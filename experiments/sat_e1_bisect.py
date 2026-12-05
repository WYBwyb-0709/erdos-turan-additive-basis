#!/usr/bin/env python3
"""Bisection-accelerated SAT search for maximal feasible N at given M.

Uses monotonicity: if N is feasible then all N'<N are feasible. So the
maximal feasible N is found by binary search instead of linear scan.
This is much faster than sat_e1.py for large N(M).

Usage: python3 sat_e1_bisect.py --M 3 --lo 210 --hi 1000 --timeout 120
"""
import argparse
import json
import time
from pathlib import Path

from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

OUT = Path("/workspace/REPORT/experiments")


def solve(N, M):
    vpool = IDPool()
    clauses = []

    def xi(i):
        return vpool.id(("x", i))

    for n in range(0, N + 1):
        reps = []
        a = 0
        while a <= n - a:
            if a == n - a:
                reps.append(xi(a))
            else:
                p = vpool.id(("p", n, a))
                clauses.append([-p, xi(a)])
                clauses.append([-p, xi(n - a)])
                clauses.append([p, -xi(a), -xi(n - a)])
                reps.append(p)
            a += 1
        clauses.append(reps)
        if len(reps) > M:
            cnf = CardEnc.atmost(lits=reps, bound=M, vpool=vpool, encoding=EncType.seqcounter)
            clauses.extend(cnf.clauses)

    solver = Cadical195(bootstrap_with=clauses)
    t0 = time.time()
    sat = solver.solve_limited(expect_interrupt=True)
    elapsed = time.time() - t0
    A = None
    if sat:
        model = set(l for l in solver.get_model() if l > 0)
        A = sorted(i for i in range(N + 1) if xi(i) in model)
    solver.delete()
    return sat, elapsed, A


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--M", type=int, default=3)
    ap.add_argument("--lo", type=int, default=210, help="known feasible lower bound")
    ap.add_argument("--hi", type=int, default=1000, help="upper bound to test")
    ap.add_argument("--timeout", type=float, default=120)
    ap.add_argument("--out", default=str(OUT / "sat_bisect_results.jsonl"))
    args = ap.parse_args()

    cache = {}
    def feasible(N):
        if N in cache:
            return cache[N]
        sat, t, A = solve(N, args.M)
        cache[N] = (sat, t, A)
        print(f"  query N={N}: sat={sat} t={t:.2f}s", flush=True)
        return cache[N]

    # Verify lo is feasible
    sat, _, _ = feasible(args.lo)
    if not sat:
        print(f"ERROR: lo={args.lo} is not feasible; lower the --lo bound")
        return

    # If hi feasible, expand until infeasible
    while feasible(args.hi)[0]:
        args.hi *= 2
        if args.hi > 10000:
            print("hi exploded; stopping")
            break

    # Binary search for maximal feasible N in [lo, hi]
    lo, hi = args.lo, args.hi  # lo feasible, hi infeasible
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if feasible(mid)[0]:
            lo = mid
        else:
            hi = mid

    summary = {
        "experiment": "E1_SAT_bisect",
        "M": args.M,
        "max_feasible_N": lo,
        "first_unsat_N": hi,
        "complete": True,
        "num_queries": len(cache),
        "total_time_sec": round(sum(v[1] for v in cache.values()), 3),
        "queries": [{"N": n, "sat": v[0], "t": round(v[1], 3)} for n, v in sorted(cache.items())],
        "note": "bisection using monotonicity; exact maximal feasible N",
    }
    with open(args.out, "a") as f:
        f.write(json.dumps(summary) + "\n")
    print(json.dumps(summary, indent=2)[:2000])


if __name__ == "__main__":
    main()
