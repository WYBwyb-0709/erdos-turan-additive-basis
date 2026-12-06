#!/usr/bin/env python3
"""From-scratch feasibility decision for (N,M) using a chosen solver."""
import argparse, json, time
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195, Glucose4, Cadical153

SOLVERS = {"cadical195": Cadical195, "glucose4": Glucose4, "cadical153": Cadical153}

def solve(N, M, cls):
    vp = IDPool(); clauses = []
    def xi(i): return vp.id(("x", i))
    for n in range(N + 1):
        reps = []; a = 0
        while a <= n - a:
            if a == n - a:
                reps.append(xi(a))
            else:
                p = vp.id(("p", n, a))
                clauses += [[-p, xi(a)], [-p, xi(n-a)], [p, -xi(a), -xi(n-a)]]
                reps.append(p)
            a += 1
        clauses.append(reps)
        if len(reps) > M:
            clauses.extend(CardEnc.atmost(lits=reps, bound=M, vpool=vp,
                                          encoding=EncType.seqcounter).clauses)
    s = cls(bootstrap_with=clauses)
    t0 = time.time(); res = s.solve(); dt = time.time() - t0
    A = None
    if res:
        model = set(l for l in s.get_model() if l > 0)
        A = sorted(i for i in range(N + 1) if xi(i) in model)
    s.delete()
    return res, dt, A

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--M", type=int, default=3)
    ap.add_argument("--N", type=int, default=260)
    ap.add_argument("--solver", default="cadical195")
    ap.add_argument("--out", default="sat_frontier_results.jsonl")
    a = ap.parse_args()
    res, dt, A = solve(a.N, a.M, SOLVERS[a.solver])
    rec = {"experiment": "E1_SAT_frontier", "M": a.M, "N": a.N,
           "solver": a.solver, "sat": res, "time_sec": round(dt, 3),
           "witness_A": A, "|A|": (len(A) if A else None)}
    with open(a.out, "a") as f: f.write(json.dumps(rec) + "\n")
    print(json.dumps(rec)[:400])
