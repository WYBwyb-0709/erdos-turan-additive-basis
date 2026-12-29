#!/usr/bin/env python3
"""Decide the KONIG FINITE INTERFACE for unordered representation counts.

Question: does there exist A subset [0,N] with [0,N] subseteq A+A and
          1 <= r_A(n) <= M for all n <= N,
where r_A(n) = #{a <= n-a : a in A, n-a in A} is the UNORDERED count
(the exact object of the Erdos-Turan conjecture)?

Encoding uses unordered pairs only (a <= n-a), so ~half the variables of
the ordered encoding. With M=3 this is EXACTLY equivalent to ordered R <= 6
(since R(n) = 2 r_A(n) - d(n), d(n) in {0,1}: r<=3 <=> R<=6).

UNSAT at some N proves: no basis of [0,N] with unordered max rep <= 3,
hence every order-2 basis has sup r >= 4 (via Koenig finite reduction).
"""
import argparse, json, time
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195, Glucose4, Cadical153

SOLVERS = {"cadical195": Cadical195, "glucose4": Glucose4, "cadical153": Cadical153}


def decide(N, M, cls):
    vp = IDPool()
    clauses = []

    def x(i):
        return vp.id(("x", i))

    # Symmetry breaking: 0 = 0+0 is the unique representation of 0, so 0 in A;
    # 1 = 0+1 is the unique representation of 1 (given 0 in A), so 1 in A.
    clauses.append([x(0)])
    clauses.append([x(1)])

    for n in range(N + 1):
        reps = []
        for a in range(n // 2 + 1):
            b = n - a
            if a == b:
                reps.append(x(a))
            else:
                rp = vp.id(("r", n, a))
                clauses += [[-rp, x(a)], [-rp, x(b)], [rp, -x(a), -x(b)]]
                reps.append(rp)
        # coverage: r_A(n) >= 1
        clauses.append(reps)
        # upper bound: r_A(n) <= M
        if len(reps) > M:
            clauses.extend(CardEnc.atmost(lits=reps, bound=M, vpool=vp,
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


def verify_witness(N, M, A):
    """Independent recomputation of unordered rep counts from a witness."""
    Aset = set(A)
    maxr = 0
    for n in range(N + 1):
        r = sum(1 for a in range(n // 2 + 1) if a in Aset and (n - a) in Aset)
        if r < 1:
            return False, None
        maxr = max(maxr, r)
    return maxr <= M, maxr


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", type=int, required=True)
    ap.add_argument("--M", type=int, default=3)
    ap.add_argument("--solver", default="cadical195")
    ap.add_argument("--out", default="sat_unordered_m3_results.jsonl")
    a = ap.parse_args()
    cls = SOLVERS[a.solver]
    res, dt, A = decide(a.N, a.M, cls)
    verified = None
    maxr = None
    if res:
        verified, maxr = verify_witness(a.N, a.M, A)
        A = A if verified else None
    rec = {"experiment": "unordered_interface", "N": a.N, "M": a.M,
           "solver": a.solver, "sat": res, "verified": verified,
           "max_r": maxr, "time_sec": round(dt, 3), "witness_A": A,
           "|A|": (len(A) if A else None)}
    with open(a.out, "a") as f:
        f.write(json.dumps(rec) + "\n")
    print(json.dumps(rec)[:800])
