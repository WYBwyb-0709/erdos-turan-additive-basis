#!/usr/bin/env python3
"""Decide rho(N) with ORDERED representation counts (Grekos et al. 2003 §6.4).

rho(N) = min over bases A of [0,N] of max_{n<=N} R(A,n),
where R(A,n) = #{p in [0,n] : p in A and n-p in A} is the ORDERED count.

We decide: exists A subset [0,N] covering [0,N] with R(A,n) <= K for all n<=N.
  K=5 UNSAT and K=6 SAT  ==>  rho(N)=6.

Independent cross-check with three solvers; direct solve() (no conflict budget,
so a returned False is a genuine UNSAT, not a resource cutoff).
"""
import argparse, json, time
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195, Glucose4, Cadical153

SOLVERS = {"cadical195": Cadical195, "glucose4": Glucose4, "cadical153": Cadical153}


def decide(N, K, cls):
    vp = IDPool()
    clauses = []

    def x(i):
        return vp.id(("x", i))

    for n in range(N + 1):
        reps = []
        for p in range(n + 1):
            q = n - p
            rp = vp.id(("r", n, p))          # rp <==> x_p AND x_q
            clauses += [[-rp, x(p)], [-rp, x(q)], [rp, -x(p), -x(q)]]
            reps.append(rp)
        # coverage: R(A,n) >= 1
        clauses.append(reps)
        # upper bound: R(A,n) <= K
        if len(reps) > K:
            clauses.extend(CardEnc.atmost(lits=reps, bound=K, vpool=vp,
                                          encoding=EncType.seqcounter).clauses)
    s = cls(bootstrap_with=clauses)
    t0 = time.time()
    res = s.solve()
    dt = time.time() - t0
    A = None
    if res:
        model = set(l for l in s.get_model() if l > 0)
        A = sorted(i for i in range(N + 1) if x(i) in model)
    s.delete()
    return res, dt, A


def verify_witness(N, K, A):
    """Independently recompute max ordered count and coverage from a witness."""
    Aset = set(A)
    maxR = 0
    for n in range(N + 1):
        R = sum(1 for p in range(n + 1) if p in Aset and (n - p) in Aset)
        if R < 1:
            return False, None
        maxR = max(maxR, R)
    return maxR <= K, maxR


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", type=int, default=70)
    ap.add_argument("--solver", default="cadical195")
    ap.add_argument("--out", default="sat_rho_ordered_results.jsonl")
    a = ap.parse_args()
    cls = SOLVERS[a.solver]
    for K in (5, 6):
        res, dt, A = decide(a.N, K, cls)
        verified = None
        if res:
            verified, maxR = verify_witness(a.N, K, A)
            A = A if verified else None
        rec = {"experiment": "rho_ordered", "N": a.N, "K": K,
               "solver": a.solver, "sat": res, "time_sec": round(dt, 3),
               "witness_A": A, "|A|": (len(A) if A else None)}
        with open(a.out, "a") as f:
            f.write(json.dumps(rec) + "\n")
        print(json.dumps(rec)[:500])
