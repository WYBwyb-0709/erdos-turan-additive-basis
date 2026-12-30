#!/usr/bin/env python3
"""Turn an explicit GoodFinset M N witness A into a pure-kernel Lean proof file."""
import argparse, re

ap = argparse.ArgumentParser()
ap.add_argument("--N", type=int, required=True)
ap.add_argument("--M", type=int, default=3)
ap.add_argument("--A", required=True, help="comma-separated elements of A")
ap.add_argument("--out", required=True)
ap.add_argument("--source", default="experiments/goodfinset_dfs.cpp")
ap.add_argument("--detail", default="")
a = ap.parse_args()

N, M = a.N, a.M
A = sorted(set(int(x) for x in a.A.split(",") if x.strip()))
As = set(A)
assert all(0 <= x <= N for x in A)
ru = [sum(1 for t in range(n // 2 + 1) if t in As and n - t in As) for n in range(N + 1)]
ro = [sum(1 for t in range(n + 1) if t in As and n - t in As) for n in range(N + 1)]
assert min(ru) >= 1 and max(ru) <= M, f"bad unordered rep: min={min(ru)} max={max(ru)}"
bits = [i in As for i in range(N + 1)]
name = f"witness{N}"
base = name[0].upper() + name[1:]

L = [
    "import Mathlib",
    "import ErdosTuran.FiniteWitness",
    "import ErdosTuran.Koenig",
    "",
    "set_option maxRecDepth 100000",
    "set_option maxHeartbeats 8000000",
    "",
    "/-!",
    f"# M = {M} 有限接口直到 N = {N} 的显式见证（第三十轮）",
    "",
    f"来源：{a.source}",
    a.detail,
    f"Python 独立复核：{len(A)} 个元素，覆盖 [0,{N}]，∀ n ≤ {N} 有 1 ≤ r_A(n) ≤ {M}",
    f"（有序表示数上界 {max(ro)}）。纯内核 `by decide` 真证，零额外公理。",
    "诚实标注：可行性下界，不是 UNSAT 阈值，不证明/证伪猜想；主定理仍是唯一 sorry。",
    "-/",
    "",
    "namespace ErdosTuran",
    "",
    f"/-- {len(A)} 个元素、长度 {N+1} 的显式特征向量。 -/",
    f"def {name} : List Bool := [",
]
for i in range(0, len(bits), 12):
    chunk = ", ".join("true" if b else "false" for b in bits[i : i + 12])
    L.append("  " + chunk + ("," if i + 12 < len(bits) else ""))
L += [
    "]",
    "",
    "/-- 内核真证：判定器返回 true。 -/",
    f"example : goodBitsBool {M} {N} {name} = true := by decide",
    "",
    f"/-- 内核真证：{name}.length = {N+1}。 -/",
    f"example : {name}.length = {N+1} := by decide",
    "",
    f"/-- **M={M} 有限接口直到 N={N} 可行的 Lean 内核真证**。 -/",
    f"theorem goodFinset_{M}_{N} :",
    f"    ∃ F : Finset ℕ, GoodFinset {M} {N} F := by",
    f"  refine ⟨boolListToFinset {name}, ?_⟩",
    "  exact goodBitsBool_true_imp_GoodFinset (by decide) (by decide)",
    "",
    "/-- 对接 `conjecture_iff_finite_threshold`：有限阈值必须严格大于 " + str(N) + "。 -/",
    f"theorem finite_threshold_{M}_gt_{N} :",
    f"    ¬ (∀ F : Finset ℕ, GoodFinset {M} {N} F → False) := by",
    f"  obtain ⟨F, hF⟩ := goodFinset_{M}_{N}",
    "  intro h",
    "  exact h F hF",
    "",
    "end ErdosTuran",
    "",
]
open(a.out, "w").write("\n".join(L))
print(f"wrote {a.out}: N={N} |A|={len(A)} maxA={max(A)} max_ru={max(ru)} max_ro={max(ro)}")
