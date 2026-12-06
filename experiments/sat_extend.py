#!/usr/bin/env python3
"""Incremental extension of a known bounded basis beyond its current range.

Key observation: if A covers [0,N0] with 1<=r<=M, and we add only elements > N0,
then for n<=N0 the representation count is unchanged (a representation of n uses
only elements <= n <= N0). So we can FIX x[0..N0] to the known witness and only
search over positions N0+1 .. Ntarget. This shrinks the search space enormously
compared to a from-scratch solve.

Usage: python3 sat_extend.py --seed-file <jsonl> --M 3 --step 20 --max-N 500
"""
import argparse
import json
import time
from pathlib import Path

from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

OUT = Path("/workspace/REPORT/experiments")


def solve_extension(seed_A, N0, Ntarget, M, solver_cls=Cadical195, timeout=120,
                    margin=0):
    """Fix x[i] for i<=N0-margin to seed; search i in (N0-margin,Ntarget] so that
    1<=r_A(n)<=M for all n in (N0-margin,Ntarget]. Returns (sat, elapsed, new_A or None)."""
    vpool = IDPool()

    def xi(i):
        return vpool.id(("x", i))

    clauses = []
    fixed_upto = max(0, N0 - margin)
    # Fix prefix (only i in seed that are <= fixed_upto are forced; others free)
    seed_set = set(i for i in seed_A if i <= fixed_upto)
    for i in range(fixed_upto + 1):
        clauses.append([xi(i) if i in seed_set else -xi(i)])

    # Constraints for n in (fixed_upto, Ntarget]
    for n in range(fixed_upto + 1, Ntarget + 1):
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
        clauses.append(reps)  # at least one
        if len(reps) > M:
            clauses.extend(CardEnc.atmost(lits=reps, bound=M, vpool=vpool,
                                          encoding=EncType.seqcounter).clauses)

    solver = solver_cls(bootstrap_with=clauses)
    # conflict budget ~ proportional to timeout (roughly 1e6 conflicts/sec)
    solver.conf_budget = timeout * 1_000_000
    t0 = time.time()
    sat = solver.solve_limited(expect_interrupt=True)
    elapsed = time.time() - t0
    A = None
    if sat:
        model = set(l for l in solver.get_model() if l > 0)
        A = sorted({i for i in range(Ntarget + 1) if xi(i) in model})
    solver.delete()
    return sat, elapsed, A


def load_seed(path, M):
    """Find the largest-N sat witness for given M in a jsonl file."""
    best = None
    for line in Path(path).read_text().splitlines():
        try:
            r = json.loads(line)
        except Exception:
            continue
        if r.get("M") == M and r.get("sat") and r.get("witness_A"):
            n = r.get("N", 0)
            if best is None or n > best[0]:
                best = (n, set(r["witness_A"]))
    return best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed-file", default=str(OUT / "sat_single_results.jsonl"))
    ap.add_argument("--M", type=int, default=3)
    ap.add_argument("--step", type=int, default=20)
    ap.add_argument("--max-N", type=int, default=500)
    ap.add_argument("--out", default=str(OUT / "sat_extend_results.jsonl"))
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--margin", type=int, default=0)
    args = ap.parse_args()

    seed = load_seed(args.seed_file, args.M)
    if seed is None:
        print("no seed found")
        return
    N0, A = seed
    print(f"seed: M={args.M} N0={N0} |A|={len(A)}")
    log = []

    while N0 < args.max_N:
        Ntarget = min(N0 + args.step, args.max_N)
        sat, elapsed, newA = solve_extension(A, N0, Ntarget, args.M,
                                             timeout=args.timeout, margin=args.margin)
        rec = {"experiment": "E1_SAT_extend", "M": args.M,
               "from_N": N0, "to_N": Ntarget, "sat": bool(sat),
               "time_sec": round(elapsed, 3),
               "|A|": (len(newA) if newA else None)}
        print(json.dumps(rec))
        with open(args.out, "a") as f:
            f.write(json.dumps(rec) + "\n")
        log.append(rec)
        if sat:
            A = newA
            N0 = Ntarget
            # record the witness for future seeding
            wrec = {"experiment": "E1_SAT_single", "M": args.M, "N": N0,
                    "sat": True, "time_sec": round(elapsed, 3),
                    "witness_A": sorted(A), "|A|": len(A)}
            with open(args.seed_file, "a") as f:
                f.write(json.dumps(wrec) + "\n")
        else:
            print(f"extension to {Ntarget} failed under fixed prefix; stopping")
            break
    print(f"final: N0={N0} |A|={len(A)}")


if __name__ == "__main__":
    main()
