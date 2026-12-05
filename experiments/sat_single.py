#!/usr/bin/env python3
"""Single-query SAT feasibility check for (N, M), with immediate disk logging.

Avoids losing all data when a batch/bisection run times out: each query is
appended to sat_single_results.jsonl as soon as it finishes.

Usage: python3 sat_single.py --M 3 --N 250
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
    def xi(i): return vpool.id(("x", i))
    for n in range(0, N + 1):
        reps = []
        a = 0
        while a <= n - a:
            if a == n - a:
                reps.append(xi(a))
            else:
                p = vpool.id(("p", n, a))
                clauses += [[-p, xi(a)], [-p, xi(n - a)], [p, -xi(a), -xi(n - a)]]
                reps.append(p)
            a += 1
        clauses.append(reps)
        if len(reps) > M:
            clauses.extend(CardEnc.atmost(lits=reps, bound=M, vpool=vpool,
                                          encoding=EncType.seqcounter).clauses)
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
    ap.add_argument("--N", type=int, default=250)
    ap.add_argument("--out", default=str(OUT / "sat_single_results.jsonl"))
    args = ap.parse_args()

    sat, elapsed, A = solve(args.N, args.M)
    rec = {"experiment": "E1_SAT_single", "M": args.M, "N": args.N,
           "sat": sat, "time_sec": round(elapsed, 3),
           "witness_A": A, "|A|": (len(A) if A else None)}
    with open(args.out, "a") as f:
        f.write(json.dumps(rec) + "\n")
    print(json.dumps(rec)[:500])


if __name__ == "__main__":
    main()
