# E1 的 SAT 独立交叉验证与扩展

## 方法（`sat_e1.py`）

把"存在 A⊆[0,N] 使 1≤r_A(n)≤M 对所有 n∈[0,N]"编码为 SAT：

- 布尔变量 `x_i`（i∈[0,N]）表示 `i∈A`。
- 对每个 n∈[0,N] 和每个无序对 a≤n−a（a+(n−a)=n），引入 `p_{n,a} ↔ x_a ∧ x_{n−a}`
  （当 a=n−a 时直接用 `x_a`）。`p_{n,a}` 指示一个无序表示。
- 对每个 n：`atleast 1` 约束 `∨_a p_{n,a}`；`atmost M` 用 sequential counter 基数编码。
- 用 CaDiCaL（python-sat 1.9）判定。SAT ⇒ 给出见证 A；UNSAT ⇒ 该 N 不可行。
  由单调性（可行解限制到 [0,N−1] 仍可行且 r 不增），首个 UNSAT 的 N 即最大可行 N+1。

这与 Rust DFS（`src/bin/e1.rs`）是**完全独立的实现**（不同算法、不同代码、不同求解器），
构成对 E1 结果的交叉验证。

## 交叉验证结果（种子无关，SAT 确定性）

| M | Rust DFS 最大可行 N | SAT 最大可行 N | 首个 UNSAT | 一致 |
|---|---|---|---|---|
| 1 | 5 | 5 | 6 | ✓ |
| 2 | 55 | 55 | 56 | ✓ |

SAT 用时：M=1 全部 <0.01s；M=2 扫描 0..56 共 0.124s。

## M=3 扩展

Rust DFS 在 N=210 验证可行、N=211 触及 60s 预算未穷举。
SAT 方法尝试推进（见 `sat_e1_results.jsonl`）；结论以该文件为准。
若 SAT 也触顶，则 N(3)>210 仍只是下界，不作最终结论。

## 复现
```bash
cd /workspace/REPORT/experiments
pip install python-sat
python3 sat_e1.py --M 2 --max-N 120 --timeout 60
python3 sat_e1.py --M 3 --max-N 600 --timeout 300
```
输出追加到 `sat_e1_results.jsonl`。

## 诚实性
- SAT 判定对给定 (N,M) 是**严格的**（在编码正确前提下）；编码已用 M=1,2 与 DFS 交叉验证。
- "首个 UNSAT"依赖单调性，已论证成立。
- 有限 N 的结论不等于对无限基的证明；本实验未证明/证伪 Erdős–Turán 猜想。
