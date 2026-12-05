#!/usr/bin/env python3
"""SAT-based exact search for E1 (independent cross-check and extension).

For A ⊆ [0,N], encode "1 ≤ r_A(n) ≤ M for all n ∈ [0,N]" as SAT:
  x_i  : i ∈ A
  p_{n,a} = x_a ∧ x_{n-a} for each unordered pair a ≤ n-a, a+(n-a)=n
  atleast 1 and atmost M over the p's for each n.

The SAT solver decides feasibility for a given (N, M). We search the
maximal feasible N by scanning N upward (monotonicity: feasible solutions
restrict to smaller N with r not increasing).

Usage: python3 sat_e1.py --M 3 --max-N 400 --timeout 300
"""
import argparse
import json
import time
from pathlib import Path

from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

OUT = Path("/workspace/REPORT/experiments")
OUT.mkdir(parents=True, exist_ok=True)


def solve(N, M, timeout=300):
    vpool = IDPool()
    clauses = []

    def xi(i):
        return vpool.id(("x", i))

    # For each n, collect representation indicator literals
    for n in range(0, N + 1):
        reps = []  # list of literal for each unordered representation
        a = 0
        while a <= n - a:
            # p_{n,a} = x_a AND x_{n-a}
            if a == n - a:
                reps.append(xi(a))
            else:
                p = vpool.id(("p", n, a))
                # p <-> x_a AND x_{n-a}
                clauses.append([-p, xi(a)])
                clauses.append([-p, xi(n - a)])
                clauses.append([p, -xi(a), -xi(n - a)])
                reps.append(p)
            a += 1
        # atleast 1
        clauses.append(reps)
        # atmost M (only if reps > M)
        if len(reps) > M:
            cnf = CardEnc.atmost(lits=reps, bound=M, vpool=vpool, encoding=EncType.seqcounter)
            clauses.extend(cnf.clauses)

    solver = Cadical195(bootstrap_with=clauses)
    t0 = time.time()
    sat = solver.solve_limited(expect_interrupt=True)
    elapsed = time.time() - t0
    result = {"N": N, "M": M, "sat": sat, "time_sec": round(elapsed, 4)}
    if sat:
        model = set(l for l in solver.get_model() if l > 0)
        A = sorted(i for i in range(N + 1) if xi(i) in model)
        result["A"] = A
        result["|A|"] = len(A)
    solver.delete()
    return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--M", type=int, default=3)
    ap.add_argument("--max-N", type=int, default=400)
    ap.add_argument("--timeout", type=float, default=300)
    ap.add_argument("--out", default=str(OUT / "sat_e1_results.jsonl"))
    args = ap.parse_args()

    results = []
    last_feasible = None
    for N in range(0, args.max_N + 1):
        r = solve(N, args.M, args.timeout)
        results.append(r)
        if r["sat"]:
            last_feasible = N
        else:
            # UNSAT at N; by monotonicity no larger N feasible
            print(f"M={args.M}: first UNSAT at N={N} (time {r['time_sec']}s)")
            break
        if r["time_sec"] > args.timeout * 0.9:
            print(f"M={args.M}: timeout risk at N={N} ({r['time_sec']}s)")
            break
        if N % 20 == 0:
            print(f"M={args.M}: N={N} sat={r['sat']} t={r['time_sec']}s")

    summary = {
        "experiment": "E1_SAT",
        "M": args.M,
        "max_feasible_N": last_feasible,
        "first_unsat_N": (results[-1]["N"] if results and not results[-1]["sat"] else None),
        "complete": bool(results and not results[-1]["sat"]),
        "num_N_checked": len(results),
        "total_time_sec": round(sum(r["time_sec"] for r in results), 3),
        "per_N": [{"N": r["N"], "sat": r["sat"], "t": r["time_sec"]} for r in results],
        "note": "SAT encoding of E1; independent cross-check of DFS results",
    }
    with open(args.out, "a") as f:
        f.write(json.dumps(summary) + "\n")
    print(json.dumps(summary, indent=2)[:1500])


if __name__ == "__main__":
    main()
