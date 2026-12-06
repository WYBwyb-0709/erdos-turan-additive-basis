#!/usr/bin/env python3
"""Local search (simulated annealing) for finite additive bases of [0,N]
with 1 <= r_A(n) <= M (unordered representations).

Incremental penalty update: flipping element e changes r(n) only for n=a+e
(a in A) and n=2e, so each move costs O(|A|) instead of O(N). This lets us
explore N far beyond where from-scratch SAT is practical.

A witness found here is *verifiable* (independent exact check), so a SAT
result is a genuine (if incremental) extension of the computational frontier.
A failure to find one is inconclusive (no UNSAT claim).
"""
import argparse, json, math, random, time
from pathlib import Path

M_BOUND = 20  # r values beyond this are heavily penalized; table covers it


def make_penalty(M):
    tbl = [0] * (M_BOUND + 1)
    for r in range(M_BOUND + 1):
        tbl[r] = max(0, 1 - r) + max(0, r - M)
    def pen(r):
        return tbl[r] if r <= M_BOUND else (r - M)
    return pen


def build_r(A, N, M):
    r = [0] * (N + 1)
    A_list = sorted(A)
    pen = make_penalty(M)
    for i, a in enumerate(A_list):
        for b in A_list[i:]:
            s = a + b
            if s <= N:
                r[s] += 1
    E = sum(pen(x) for x in r)
    return r, E


def greedy_seed(N, M, rng):
    """Greedy: repeatedly add the element that most reduces penalty."""
    A = set()
    r, E = build_r(A, N, M)
    pen = make_penalty(M)
    for _ in range(4 * (N + 1)):
        best_e, best_delta = None, 0
        # sample candidates to keep it fast
        cands = rng.sample(range(N + 1), min(N + 1, 80))
        for e in cands:
            if e in A:
                continue
            delta = 0
            for a in A:
                n = a + e
                if n <= N:
                    delta += pen(r[n] + 1) - pen(r[n])
            n2 = 2 * e
            if n2 <= N:
                delta += pen(r[n2] + 1) - pen(r[n2])
            if delta < best_delta:
                best_delta, best_e = delta, e
        if best_e is None:
            break
        A.add(best_e)
        for a in A:
            if a == best_e:
                continue
            n = a + best_e
            if n <= N:
                r[n] += 1
        n2 = 2 * best_e
        if n2 <= N:
            r[n2] += 1
        E += best_delta
        if E == 0:
            break
    return A, r, E


def anneal(N, M, rng, init_A=None, max_steps=2_000_000,
           T0=1.5, T1=0.02, report_every=200_000):
    pen = make_penalty(M)
    if init_A is not None:
        A = set(init_A)
        r, E = build_r(A, N, M)
    else:
        A, r, E = greedy_seed(N, M, rng)
    best_E, best_A = E, set(A)
    t0 = time.time()
    for step in range(1, max_steps + 1):
        if E == 0:
            break
        # geometric cooling
        T = T0 * (T1 / T0) ** (step / max_steps)
        e = rng.randrange(N + 1)
        if e in A:
            # remove e
            delta = 0
            for a in A:
                n = a + e
                if n <= N:
                    delta += pen(r[n] - 1) - pen(r[n])
            if delta <= 0 or rng.random() < math.exp(-delta / T):
                for a in A:
                    n = a + e
                    if n <= N:
                        r[n] -= 1
                A.discard(e)
                E += delta
        else:
            # add e
            delta = 0
            for a in A:
                n = a + e
                if n <= N:
                    delta += pen(r[n] + 1) - pen(r[n])
            n2 = 2 * e
            if n2 <= N:
                delta += pen(r[n2] + 1) - pen(r[n2])
            if delta <= 0 or rng.random() < math.exp(-delta / T):
                for a in A:
                    n = a + e
                    if n <= N:
                        r[n] += 1
                n2 = 2 * e
                if n2 <= N:
                    r[n2] += 1
                A.add(e)
                E += delta
        if E < best_E:
            best_E, best_A = E, set(A)
        if report_every and step % report_every == 0:
            print(f"  step={step} E={E} best={best_E} T={T:.3f} "
                  f"t={time.time()-t0:.1f}s", flush=True)
    return best_E, best_A, time.time() - t0


def verify(A, N, M):
    r = [0] * (N + 1)
    Al = sorted(A)
    for i, a in enumerate(Al):
        for b in Al[i:]:
            s = a + b
            if s <= N:
                r[s] += 1
    viol = [n for n in range(N + 1) if not (1 <= r[n] <= M)]
    return viol, max(r)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", type=int, required=True)
    ap.add_argument("--M", type=int, default=3)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--steps", type=int, default=2_000_000)
    ap.add_argument("--bootstrap", default=None,
                    help="JSON file with a witness_A to seed from")
    ap.add_argument("--out", default="local_search_results.jsonl")
    a = ap.parse_args()

    rng = random.Random(a.seed)
    init_A = None
    if a.bootstrap:
        best_N = -1
        for line in Path(a.bootstrap).read_text().splitlines():
            rec = json.loads(line)
            if rec.get("sat") and rec.get("witness_A") and rec.get("N", 0) <= a.N:
                if rec["N"] > best_N:
                    best_N = rec["N"]
                    init_A = set(rec["witness_A"])
        # extend seed into the new range randomly
        if init_A is not None:
            init_A = {x for x in init_A if x <= a.N}
            extra = [x for x in range(best_N + 1, a.N + 1)]
            init_A |= set(extra[:min(len(extra), 15)])

    E, A, elapsed = anneal(a.N, a.M, rng, init_A, max_steps=a.steps)
    viol, maxr = verify(A, a.N, a.M)
    sat = len(viol) == 0
    rec = {"experiment": "E1_local_search", "N": a.N, "M": a.M,
           "seed": a.seed, "steps": a.steps, "sat": sat,
           "final_E": E, "violations": len(viol), "max_r": maxr,
           "time_sec": round(elapsed, 2),
           "witness_A": sorted(A) if sat else None}
    with open(a.out, "a") as f:
        f.write(json.dumps(rec) + "\n")
    print(json.dumps(rec)[:500], flush=True)
    if sat:
        print("WITNESS VERIFIED: covers [0,%d], max r=%d" % (a.N, maxr), flush=True)


if __name__ == "__main__":
    main()
