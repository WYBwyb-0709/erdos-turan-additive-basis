# Erdős–Turán 加法基：计算实验

工作目录：`/workspace/REPORT/experiments/`。全部代码零外部依赖（仅 Rust 标准库），固定随机种子 42。
环境实测：5 核 AMD EPYC（AVX-512）、8 GiB 内存、无 GPU、rustc/cargo 1.99.1。
并行度上限 4（保留 1 核），单 worker 内存预算 ≤ 1.2 GiB；本实验程序单线程运行，远低于预算。

## 定义与核心实现

- `r_A(n) = #{(a,a') : a,a' ∈ A, a ≤ a', a+a' = n}`（无序，允许 `a=a'`）
- `R_A(n) = #{(a,a') : a,a' ∈ A, a+a' = n}`（有序）
- 恒等式 `R_A(n) = 2 r_A(n) - 1_{n 偶且 n/2 ∈ A}`，故 `2r-1 ≤ R ≤ 2r`。

`src/lib.rs` 提供：`Bitset`（`u64` 字位集、位运算枚举）、`r_counts`（无序，`O(|A|²)`，每对只计一次）、
`r_counts_ordered`（有序）、`Rng`（SplitMix64，跨平台可复现）、JSON/CSV 输出辅助。
单元测试 4/4 通过，含题目指定的两个小例子：`A={0,1,3,5}` 时 `r(0..5)` 全为 1；`A={0,1,2}` 时 `r(2)=2`。

## 编译与复现

```bash
cd /workspace/REPORT/experiments
cargo build --release
cargo test --release                       # 4 个单元测试

# E1：分别运行 M=1,2,3（种子 42，预算 60 秒，节点上限 2e9）
./target/release/e1 --M 1 --seed 42 --budget-sec 60 --node-cap 2000000000 --dir . 2>&1 | tee logs/e1.log
./target/release/e1 --M 2 --seed 42 --budget-sec 60 --node-cap 2000000000 --dir . 2>&1 | tee logs/e1.log
./target/release/e1 --M 3 --seed 42 --budget-sec 60 --node-cap 2000000000 --dir . 2>&1 | tee logs/e1.log

# E2：贪心 + 模拟退火，迭代放大 5 倍、每个 T 做 3 次重启
./target/release/e2 --seed 42 --iters-scale 5 --restarts 3 --budget-sec 60 --dir . 2>&1 | tee logs/e2.log

# E3：不等式检验
./target/release/e3 --seed 42 --trials 60 --dir . 2>&1 | tee logs/e3.log
```

注意：`results.jsonl` / `summary.csv` 为追加写入。完整复现请先 `rm -f results.jsonl summary.csv`。
`--dir` 默认 `/workspace/REPORT/experiments`。

## 实验设计

**E1（精确）**：按 `n=0,1,…` 递增决定 `n ∈ A`。此时 `r[n]` 已由所有 `<n` 的元素固定，加入 `n`
只使 `r[n]` 增加 1（来自 `0+n`）。因此 `r[n]=0` 强制加入；`r[n]≥M` 禁止加入；`1≤r[n]≤M-1`
分支；`r[n]>M` 回溯。节点/时间受限即停。若对某 N 搜索穷尽且无解，由单调性（可行 N 的可行解
限制到 `[0,N-1]` 仍可行）得到最大可行 N 的严格结论。

**E2（启发式）**：`N∈{100,200,500,1000,2000}`。先贪心覆盖（每步取新覆盖点数最多的元素，`0∈A`
保证终止），再模拟退火；目标上界 `T` 从 2 递增，代价 `cost = 50·#uncovered + Σ_n max(0,r(n)-T)²`。
每个 `T` 做 3 次重启（初始扰动 `N/10` 次翻转），温度 15→0.05 几何退火。每次运行用独立 `r_counts`
复核增量计数一致性。

**E3（不等式）**：(a) 穷举 `[0,10]` 的全部 2048 个子集；(b) 60 个随机大集合（`n=60+20·trial`，
密度随机）。对每个 `n≤2·规模` 检查 `2r-1 ≤ R ≤ 2r` 与恒等式 `R=2r-1_{n/2∈A}`。

## 真实结果（种子 42）

| 实验 | 参数 | 结果 | 用时 | 节点/迭代 | 状态 |
|---|---|---|---|---|---|
| E1 | M=1 | 最大可行 N=5，`A={0,1,3,5}` | 0.000006 s | 34 节点 | 穷举完成，严格结论 |
| E1 | M=2 | 最大可行 N=55，`\|A\|=14` | 0.004 s | 52,549 节点 | 穷举完成，严格结论 |
| E1 | M=3 | 已验证可行 N=210，`\|A\|=33` | 60.0 s | 479,478,028 节点 | **未穷举**：N=211 触及时间预算 |
| E2 | N=100 | max r=3，`\|A\|=23` | 1.20 s | 6.4M | 完整覆盖 |
| E2 | N=200 | max r=4，`\|A\|=31` | 2.84 s | 11.9M | 完整覆盖 |
| E2 | N=500 | max r=5，`\|A\|=54` | 6.44 s | 20M | 完整覆盖 |
| E2 | N=1000 | max r=6，`\|A\|=76` | 13.39 s | 32.5M | 完整覆盖 |
| E2 | N=2000 | max r=6，`\|A\|=131` | 25.31 s | 49M | 完整覆盖 |
| E3 | 种子 42 | 121,068 个检查点，违例 0 | 0.004 s | 2048 子集 + 60 随机 | 全部满足 |

E2 上界趋势：N=100→3、200→4、500→5、1000→6、2000→6（随 N 缓慢增长；仅为启发式找到的上界，
非下界证明；`T` 从 2 递增，首次成功即停，故是各 N 在本搜索中的最小成功 T）。

## 证据等级声明（务必区分）

1. **定理**：无条件恒等式 `R_A(n)=2r_A(n)-1_{n/2∈A}`（由配对定义直接得出），以及
   `2r-1 ≤ R ≤ 2r`。König 引理给出的有限归约也属于理论陈述。
2. **严格计算结论（在定义的搜索空间内）**：E1 中 M=1（N=5）与 M=2（N=55）的最大可行 N —— 搜索
   已穷尽到首个不可行 N，且每个找到的 A 都用独立实现复核。
3. **数值证据（非定理）**：E1 的 M=3（N=210 只是已验证可行下界，N=211 未穷举，真实最大值未知）；
   E2 的所有 max r 上界（启发式结果，不排除存在更小上界）；E3 违例为 0（仅有限检验，不构成对无限
   情况的证明）。
4. **本实验没有证明 Erdős–Turán 猜想，也没有构造出无限反例**。有限区间上 r 有界的可行集合不蕴含
   渐近基反例的存在；任何“已证明/已证伪”的表述都是不准确的。

## 产物

- `src/lib.rs`, `src/bin/{e1,e2,e3}.rs`, `Cargo.toml`, `Cargo.lock`：源码与构建配置
- `results.jsonl`：9 行机器可读结果（每条含种子、参数、计数、时间、 witnesses/说明）
- `summary.csv`：统一表头 `experiment,instance,seed,value,metric,aux1,aux2,aux3,time_sec,note`
- `logs/unit_test.log`, `logs/e1.log`, `logs/e2.log`, `logs/e3.log`：真实运行日志
- `target/release/{e1,e2,e3}`：已编译二进制

未修改 `/workspace/REPORT/lean/` 下任何文件。

---

## 第三十–三十一轮新增计算实验（C++ / Python，非 Rust）

| 脚本 | 作用 | 关键结果 |
|---|---|---|
| `bcc_enum.cpp` + `run_bcc6.sh` | 独立复现 BCC E(k) 前缀树枚举（Lemma 2.6/3.1 剪枝） | k=2..5 精确复现 Table 1；k=6 枚举 11,482,910,369 前缀，maxdeg=264 / maxlen=35 精确一致，与 BCC 表值差 2/1.15e10（`bcc_e6_results.json`） |
| `goodfinset_dfs.cpp` | **精确 GoodFinset 判定器**（BCC Lemma 3.1 + 向前看剪枝，与定义完全等价） | N=280 1.96 s（通用 SAT 1923 s）；N=300 38 s / 1.06e8 节点；N=320 4.81e8 节点得 SAT；N=323 SAT、N=324 UNSAT（17/17 分支） |
| `bisect_n3.py` + `bisect_n3_results.jsonl` | 完整二分确定 M=3 的有限阈值 | **N(3) = 324**（323 SAT / 324 UNSAT 完整），日志 `logs/bisect_{323,324,325,327,335}/` |
| `gen_witness_lean.py` | 由 SAT/DFS 见证自动生成纯内核 `by decide` Lean 文件 | `Witness280/300/320.lean` |
| `minimize_imports.py` + `fastbuild.sh` | 自动最小化 Lean 导入 + 增量编译 | 单文件 1–3 s / 1.6–1.7 GB（对比全量 Mathlib >7 min / 5.2 GB），见 `compile_bench.json` |
| `minimize_remaining.py`（第三十二轮） | 按拓扑序单趟消除尾段 15 个文件的全量导入并重建官方 olean | 47 s 全部完成，全库 67 文件零 `import Mathlib`；消除了 `Theorem69` 下游 0.8 s CPU / 90 s wall 的 olean 递归加载瓶颈 |

**证据等级**：这些是有限区间上的严格计算结论（穷尽搜索 + 独立复核），对应
`GoodFinset 3 324` 无解，从而由 `conjecture_iff_finite_threshold` 给出 M=3 的精确有限阈值。
它们是可行性/不可行性的有限事实，不与无限集合的 Erdős–Turán 猜想等价；
`DIRECTION.md` 给出了为何逐 M 数值前沿不能挣到猜想证明的四条依据。
