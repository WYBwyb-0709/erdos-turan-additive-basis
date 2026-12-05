# Lean 形式化编译日志

## 环境
- Lean 4.36.0（commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9），Lake 5.0.0-src
- mathlib4 v4.36.0（release tag，与 Lean 版本匹配；master 分支要求 4.37.0-rc2 故未采用）
- 二进制：`/workspace/.cache/lean4/lean-4.36.0-linux/bin/`
- 预编译缓存：`lake exe cache get` 下载 9117 个 .olean 文件

## 复现命令
```
export PATH=/workspace/.cache/lean4/lean-4.36.0-linux/bin:$PATH
cd /workspace/REPORT/lean
lake update          # 首次：拉取 mathlib v4.36.0
lake exe cache get   # 首次：下载预编译 olean
lake env lean ErdosTuran/AdditiveBasis.lean
```

## 最终编译结果（`build_final.log`）
```
ErdosTuran/AdditiveBasis.lean:235:8: warning: declaration uses `sorry`
```
- 退出码：0（**编译通过**）
- 唯一 warning 是主定理的 `sorry`（预期，猜想未证明）
- 无 error

## 代码统计（第二轮攻坚后）
- 文件：`ErdosTuran/AdditiveBasis.lean`，共 **271 行**
- `sorry` 数量：**1 处真实 `sorry`**（主定理）；注释文字中的提及不计
- 定义 5 个：`repCount`, `repCountOrdered`, `IsAsymptoticBasis`, `IsBasis`, `IsBounded`
- 真证引理 **8 个**（**无 sorry**）：
  1. `repCount_le_ordered`（无序 ≤ 有序计数）
  2. `repCountOrdered_le_two_mul_repCount`（有序 ≤ 2·无序；单射 a↦(a,false)/(n-a,true)）
  3. `repCount_bounded_iff_ordered`（有界性在两种表示函数间等价）
  4. `repCount_mono`（A⊆B ⇒ r_A ≤ r_B）
  5. `repCount_union_le_add_card`（**新增**：r_{A∪F}(n) ≤ r_A(n) + 2·|F|，
     用 TB⊆TA∪FF∪G 分解 + a↦n−a 单射）
  6. `asymptotic_basis_bounded_to_basis`（核心：渐近基+有界 ⇒ 存在基 B⊇A 且有界，
     构造 F=[0,N]，闭合 D1 的渐近基→基接口）
  7. `repCount_univ`（**新增**：r_{ℕ₀}(n)=⌊n/2⌋+1，验证定义正确性）
  8. `univ_isBasis_and_unbounded`（**新增，真正的无界性定理**：ℕ₀ 是全基且 r 无界）
- 主定理 1 个（**sorry，猜想本身**）：`erdos_turan_additive_basis`

## 编译迭代记录（诚实留痕）
| 轮次 | 结果 | 主要问题 | 修复 |
|---|---|---|---|
| attempt1 | error | 缺 DecidablePred；omega 缺 a≤n 前提；投影误用 | 加 `open Classical`；补 `ha_le_n`；`hab.1`→`hab` |
| attempt2 | error | `local attribute [instance]` 语法；omega 对减法卡住 | 删该行；显式 Nat 引理 |
| attempt3 | error | omega 无法证 `n ≤ a+a` | 用 `Nat.lt_of_not_ge` + `Nat.add_sub_of_le` 显式推导 |
| attempt4 | error | `n-(n-a) ∈ A` 需 hsub 重写；filter 条件细节 | 加 `hsubA`；用 `hna_le` 匹配 filter 条件 |
| attempt5 | error | filter 条件用错变量 | 改用 `hna_le` |
| final | **通过** | 仅主定理 sorry 警告 | — |

## 边界行为的独立数值验证（`check_eval`）
用可计算的 List 版表示函数 `#eval` 验证（`/tmp/check_eval.lean`，与正式定义逻辑相同）：
```
repCount({0,1,3,5}, 0) = 1    repCount({0,1,3,5}, 1) = 1    repCount({0,1,3,5}, 2) = 1
repCount({0,1,2}, 2) = 2      repCountOrdered({0,1,2}, 2) = 3 = 2*2 - 1   (n=2偶, n/2=1∈A) ✓
repCount(∅, 0) = 0            repCount({1}, 0) = 0
```
结论：n=0、n 偶且 n/2∈A（对角元只计 1 次）等边界均正确；
有序=2·无序−1_{对角} 的精确关系得到验证。

## 约定差异在代码中的处理（见文件头部注释）
- 明确声明定义域 ℕ₀，并注明 ℤ 上结论为假（Nathanson）。
- 无序/有序两种表示函数分别定义，证明有界性等价，声明猜想用无序版本。
- 渐近基/基分别定义；有限改动归约思路写入 `proof_attempts.md` D5。
- 与 DeepMind `formal-conjectures` 的 `erdos_28` 是**独立形式化**：对方用 `limsup (sumRep A n : ℕ∞) = ⊤` 陈述，本文件用 `¬ IsBounded A` 陈述，定义方式（Finset filter）亦不同；两者均为 sorry 陈述，无证明。
