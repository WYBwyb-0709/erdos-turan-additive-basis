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
ErdosTuran/AdditiveBasis.lean:431:8: warning: declaration uses `sorry`
```
- 退出码：0（**编译通过**）
- 唯一 warning 是主定理的 `sorry`（预期，猜想未证明）
- 无 error

## 代码统计（第三轮攻坚后）
- 文件：`ErdosTuran/AdditiveBasis.lean`，共 **435 行**
- `sorry` 数量：**1 处真实 `sorry`**（主定理）；注释文字中的提及不计
- 定义 6 个：`repCount`, `repCountOrdered`, `diagCount`, `IsAsymptoticBasis`, `IsBasis`, `IsBounded`
- 真证引理 **13 个**（**无 sorry**）：
  1. `repCount_le_ordered`（无序 ≤ 有序计数）
  2. `repCountOrdered_le_two_mul_repCount`（有序 ≤ 2·无序；单射 a↦(a,false)/(n-a,true)）
  3. `repCount_bounded_iff_ordered`（有界性在两种表示函数间等价）
  4. `repCount_mono`（A⊆B ⇒ r_A ≤ r_B）
  5. `repCount_union_le_add_card`（**新增**：r_{A∪F}(n) ≤ r_A(n) + 2·|F|，
     用 TB⊆TA∪FF∪G 分解 + a↦n−a 单射）
  6. `asymptotic_basis_bounded_to_basis`（核心：渐近基+有界 ⇒ 存在基 B⊇A 且有界，
     构造 F=[0,N]，闭合 D1 的渐近基→基接口）
  7. `repCount_univ`（r_{ℕ₀}(n)=⌊n/2⌋+1，验证定义正确性）
  8. `univ_isBasis_and_unbounded`（真正的无界性定理：ℕ₀ 是全基且 r 无界）
  9. `ordered_add_diag_eq_two_mul`（**第三轮核心**：精确等式 R+diag=2r，
     用有序集 Slo/Seq/Shi 三分 + 对合 a↦n−a 的双射真证；闭合了 adversary 指出的缺口）
  10. `diagCount_le_one`（对角计数 ≤1）
  11. `two_mul_repCount_sub_one_le_ordered`（**新增强不等式**：r≥1 时 2r−1≤R，
      此前只证 r≤R≤2r，此为该缺口的补强）
  12. `diagCount_odd_eq_zero`（奇数 n 无对角元）
  13. `repCountOrdered_odd_even`（**Erdős–Turán 奇偶性定理**：奇数 n 时 R=2r 为偶数）
- 主定理 1 个（**sorry，猜想本身**）：`erdos_turan_additive_basis`

## 第七轮：混合基数 Lemma 5.4 形式化（`ErdosTuran/MixRadix.lean`，436 行，零 sorry）

形式化 Grekos et al. 2003 §5 核心代数恒等式，9 条真证声明：
`repPairsSet`/`repPairs`（有序表示对）、`mem_repPairsSet`、`repCountOrdered_eq_repPairs`、
`mixRadix`/`mem_mixRadix`、`sum_mod_case`（核心分岔）、`mixRadix_decomp(_unique)`、
`branch1_card`/`branch2_card`（两支双射）、**`repPairs_mixRadix`（Lemma 5.4）**。

编译迭代（`lake env lean` 快速路径，约 25 轮）：主要是 Finset membership 展开（Quot.lift 问题，
改用 `mem_repPairsSet`/`mem_mixRadix` 刻画引理）、Nat 乘法交换的 omega 处理（用 `rw [Nat.mul_comm]`
+ `Nat.le_add_left`/`Nat.lt_add_of_pos_left`）、card_bij' 的正逆映射对齐。
`CheckMixRadix.lean` 7 项 `#eval` 全 true。全量 `lake build` 通过，**39 条真证声明 + 1 sorry**（第七轮时点；第八轮后累计 51 条，见文末）。

## 第六轮：ρ 单调性形式化（`Rho.lean` 扩至 182 行，`CheckRho.lean`，零 sorry）

在第五轮 `Rho.lean` 基础上新增 3 条真证声明（Grekos et al. 2003 Lemma 1.2）：

- `repCountOrdered_congr_on`：两集合在 [0,n] 成员资格一致 ⇒ 有序表示数相等。
- `goodFinsetOrd_restrict`：A 覆盖 [0,N₂] 且 r≤K ⇒ A∩[0,N₁] 覆盖 [0,N₁] 且 r≤K（N₁≤N₂）。
- `rhoVal_mono`：N₁≤N₂ ⇒ rhoVal(N₁)≤rhoVal(N₂)。

编译迭代（`build_rho_mono_attempt{1,2}.log`）：第 1 次 3 处错误——Prop 相等需 `propext`、
`rwa` 的 assumption 阶段过早（改 `rw` + 显式 `exact`）；第 2 次通过。
`CheckRho.lean` 3 项 `#eval` 全 true（首次因 `Set` 成员不可计算 / `rhoVal` 为 `Nat.find`
报错，改用可计算 `repCountOrderedFin` 后通过）。全量 `lake build` 通过，**30 条真证声明 + 1 sorry**。

## 第五轮：ρ 函数形式化（`ErdosTuran/Rho.lean`，127 行，零 sorry）

新增文件对接 Grekos–Haddad–Helou–Pihko (2003) 的 ρ 函数（`literature.md` §3.6）。
真证声明 8 条：`exists_goodFinsetOrd`、`rhoVal_spec`、`rhoVal_le`、
`goodFinset_to_ord`、`goodFinsetOrd_to_unord`、`rhoVal_le_two_mul_of_good`、
`good_of_rhoVal_le`、`conjecture_iff_rho_unbounded`（猜想 ⟺ ρ 无界）。

编译迭代留痕（Rho）：
| 轮次 | 结果 | 主要问题 | 修复 |
|---|---|---|---|
| attempt1 | error | `Nat.find_spec`/`find_min'` 参数形态；有序→无序的 `1≤r` 方向 | `simpa [rhoVal]`；用 R≤2r + omega 证 `1≤R⇒1≤r` |
| attempt2-5 | error | `calc`/`change` 的集合强制转换；`card_filter_le` 的 decidable 实例不匹配 | 用 `card_le_card` + `simp only [Finset.mem_filter] at ha` |
| final | **通过** | 仅 import Mathlib 的 module 提示（非错误） | — |

Lean 三文件合计 **27 条真证声明 + 1 个 sorry（主定理）**。

## 第四轮：D1 归约的完整形式化（`ErdosTuran/Koenig.lean`，226 行，零 sorry）

新增 `[[lean_lib]] name = "ErdosTuran"` 到 lakefile 以支持模块互相 import。
核心工具：mathlib `Mathlib/Order/KonigLemma.lean` 的
`exists_seq_forall_proj_of_forall_finite`（逆向系统 Kőnig 引理）。

真证声明（6 条，无 sorry）：
1. `repCount_congr_on`：两集合在 [0,n] 一致 ⇒ r 相等。
2. `setOfBits_of_finset`：Finset ↔ bit 串编码一致。
3. `finiteReduction_to_bounded_basis`：有界有限覆盖族 ⇒ 全局有界基。
4. `erdos_turan_implies_finite_threshold`：猜想 ⇒ 有限阈值（逆否方向）。
5. `bounded_basis_to_finite_hypothesis`：有界渐近基 ⇒ 有界有限覆盖族。
6. `conjecture_iff_finite_threshold`（完整等价，机器检验）。

`CheckKoenig.lean` 的 `#eval`（`GoodFinset` 与实验一致性）：
```
existsGood 1 5 = true    existsGood 1 6 = false
existsGood 2 10 = true   repCountFin({0,1,3,5},5) = 1
```

编译迭代留痕（König）：
| 轮次 | 结果 | 主要问题 | 修复 |
|---|---|---|---|
| attempt1 | error | 模块未 build，import 找不到 | 加 `[[lean_lib]]`，先 `lake build ErdosTuran.AdditiveBasis` |
| attempt2 | error | Prop 相等用 `constructor` 失败；push_neg 多出 ∧True | `apply propext`；手写反证避免 push_neg |
| attempt3 | error | `congrArg` 的 Fin 索引用 a<a+1 应为 a<i+1；B 未展开 | 修 Fin 索引；改 `heq ▸ hval` |
| attempt4 | error | `hf hai` 落在 α a 而非 α i | `congrArg` 域改为 `α a` |
| final | **通过** | 仅 linter 提示（已清理） | — |

## 第三轮：精确等式的独立数值交叉验证（`/tmp/verify_exact.lean`）
用可计算的 List 版表示函数对 6 个不同集合遍历 n 检验 `R+d=2r` 与奇数 `R=2r`，
**8 项检查全部 `true`**：
```
check [0,1,3,5] 12 = true    check [0,1,2] 12 = true
check [0,2,4,6,8] 16 = true  check [0,1,4,9,16] 20 = true
check [] 10 = true           check [3] 10 = true
checkOdd [0,1,3,5] 10 = true checkOdd [0,2,4,6,8] 10 = true
```
意义：定理证明通过且数值独立复核一致，排除"证明成功但定义理解错误"的风险。

## 编译迭代记录（诚实留痕）
| 轮次 | 结果 | 主要问题 | 修复 |
|---|---|---|---|
| attempt1 | error | 缺 DecidablePred；omega 缺 a≤n 前提；投影误用 | 加 `open Classical`；补 `ha_le_n`；`hab.1`→`hab` |
| attempt2 | error | `local attribute [instance]` 语法；omega 对减法卡住 | 删该行；显式 Nat 引理 |
| attempt3 | error | omega 无法证 `n ≤ a+a` | 用 `Nat.lt_of_not_ge` + `Nat.add_sub_of_le` 显式推导 |
| attempt4 | error | `n-(n-a) ∈ A` 需 hsub 重写；filter 条件细节 | 加 `hsubA`；用 `hna_le` 匹配 filter 条件 |
| attempt5 | error | filter 条件用错变量 | 改用 `hna_le` |
| final | **通过** | 仅主定理 sorry 警告 | — |
| 第三轮-1 | error | 嵌套 filter 使 membership 解构层次错乱 | 改用四个独立定义的 finset（Slo/Seq/Shi/S），全部从 range 完整过滤 |
| 第三轮-2 | error | `phi` 未展开致 hmap 化简失败；hdisj1 的 omega 对 n−a 卡住 | `dsimp [phi]`+`Nat.sub_sub_self` 显式重写；hdisj1 用 `lt_irrefl` 反证 |
| 第三轮-3 | error | 空集引理名记错（`Finset.not_mem_empty` / `Finset.mem_empty` 均不存在） | 用完整 `simp [D]` 化简 `a∈∅` |
| 第三轮-final | **通过** | 仅主定理 sorry 警告 | — |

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

## 第八轮：Theorem57.lean（2026-12-06）

文件 `ErdosTuran/Theorem57.lean`（约 250 行，零 sorry，12 条真证声明），
在 MixRadix（Lemma 5.4）之上形式化 Grekos et al. 2003 Theorem 5.7 的 ρ 版本。

编译方式：`lake env lean ErdosTuran/Theorem57.lean`（快速迭代）+ `lake build ErdosTuran.Theorem57`（生成 olean）。
两者均通过；`lake build` 仅警告 AdditiveBasis 主定理的 1 个预期 sorry。

编译迭代（约 4 轮 `lake env lean`）：
| 轮次 | 结果 | 问题 | 修正 |
|---|---|---|---|
| 1 | error | `mem_repPairsSet` 在展开的 filter 上 rw 失败；branch1_card 的 repPairs 未展开对不上；`div_add_mod` 方向反；`alphaOf_spec` 给和式而非单项；`hceq: a+d*b=c` 的乘法 omega 不解；`Nat.add_le_add_left` 缺参 | `rw [mem_repPairsSet]` 前不 unfold；calc 重写 q0 特例；对称式直接用；`le_trans (Nat.le_add_right _ _) h`；`rw [hd] at h1` 后 nlinarith；`le_trans ... (Nat.le_add_right _ _)` |
| 2 | error | 该版本 `Nat.div_add_mod` 已是 `d*(n/d)+n%d=n`；`rw [hd,hz] at h1 ⊢` 在目标找不到 d；hn_lt 的 z 未替换 | 直接用 `.symm`；分开 `rw [hd] at h1` 与 `rw [hz]`（或 nlinarith [hn_le_z, hz]） |
| 3 | error | rhoOf/alphaOf 标 noncomputable 致 native_decide 失败 | 去掉显式 `noncomputable`（改 `def`） |
| final | **通过** | — | — |

数值验证 `CheckTheorem57.lean` 8 项全 true（α({0,1},2)=2、ρ({0,1},5)=2、5 个基判据、3 个链判据）。
因 import 链传递依赖主定理 sorry，rhoOf/alphaOf 的值与链判据用 `#eval!` 强制求值；
基判据用本地可计算 `checkBasisFin`（展开 Finset/Nat 结构，避免 Classical Decidable 传播）普通 `#eval`。

累计：51 条真证声明 + 1 个 sorry（主定理），分布 6 个形式化文件 + 4 个验证文件（第八轮时点；第九轮后累计 59 条，见下一节）。

## 第九轮：Tau.lean（2026-12-06）

文件 `ErdosTuran/Tau.lean`（约 190 行，零 sorry，8 条真证声明），
在 Theorem57（ρ 版本）之上形式化 Grekos et al. 2003 Theorem 5.7 的 τ 版本。

关键设计：论文 τ(x)=min_{P∈B(x)} s(P) 允许无限集 P、s(P)=sup_n r(P,n)∈ℕ∞。
本轮用截断论证证明 τ 极小可由有限集达到（P 覆盖 [0,x] ⇒ P'=P∩[0,x] 仍覆盖且 s 不增），
故在有限集框架内以 `sOf`/`tauVal` 实现 τ，避免引入 ℕ∞。
`sOf_mixRadix_le`（Prop 5.6(3)）中 q=n/d 无上界，用 `repPairs_le_sOf B q` 代替 ρ 版本的 `rhoOf_spec`。

编译方式：`lake env lean ErdosTuran/Tau.lean`（快速迭代）+ `lake build ErdosTuran.Tau`（生成 olean）。

编译迭代（约 4 轮 `lake env lean`）：
| 轮次 | 结果 | 问题 | 修正 |
|---|---|---|---|
| 1 | error | `Finset.eq_empty_iff_forall_not_mem` 不存在 | 用 `Finset.not_nonempty_iff_eq_empty.mp` + `rintro ⟨p,hp⟩` |
| 2 | error | 方向反（`.mpr` 需 s=∅）；`unfold repPairsSet` 致 `mem_repPairsSet` 无法匹配 | 改 `.mp`；只 `unfold repPairs` 保留 `repPairsSet` |
| 3 | error | `Finset.le_sup hp1` 无法推断 f=id | 显式 `Finset.le_sup (f := id) hp1` |
| final | **通过** | — | — |

数值验证 `CheckTau.lean` 9 项全 true（α({0,1},2)=2、4 个 s(P)=rho(P,2x) 一致性、4 个 Prop 5.6(3) 链判据）。
sOf/rhoOf/alphaOf 经传递依赖主定理 sorry，求值用 `#eval!`（底层定义不含 sorry）。

最终全量确认：6 个模块（AdditiveBasis/Koenig/Rho/MixRadix/Theorem57/Tau）`lake build` 全 OK；
5 个 Check 文件（CheckKoenig/CheckRho/CheckMixRadix/CheckTheorem57/CheckTau）全 0 error。
累计：**59 条真证声明 + 1 个 sorry（主定理）**，分布 7 个形式化文件 + 5 个验证文件。

## 第十轮：AlphaBounds.lean（2026-12-06）

文件 `ErdosTuran/AlphaBounds.lean`（约 230 行，零 sorry，22 条真证声明），
在 Theorem57/Tau 之上形式化 Grekos et al. 2003 的 α 上界（Lemma 3.9/5.1）与 §5 全部推论族。

编译方式：`lake env lean ErdosTuran/AlphaBounds.lean`（迭代）+ `lake build ErdosTuran.AlphaBounds`（生成 olean）。
设 `set_option maxHeartbeats 1200000`（omega 在 sOf_le_alphaOf 的分支上需较多心跳）。

编译迭代（约 6 轮 `lake env lean`）：
| 轮次 | 结果 | 问题 | 修正 |
|---|---|---|---|
| 1 | error | `Finset.eq_empty_iff_forall_not_mem` 不存在（沿用 Tau 的旧写法）；`simp only` 无进展；Prod.ext 未闭合；omega 心跳超限 | 改 `not_nonempty_iff_eq_empty.mp` + `rintro ⟨p,hp⟩`；设 maxHeartbeats；`Prod.ext` 改 `ext <;> assumption` |
| 2 | error | `card_le_card_of_injOn` 传 Set 强制转换，`rw [mem_repPairsSet]` 匹配失败；`let t` 使 rw 失配；h0 未证 | `change p ∈ repPairsSet ... at hp`；加 `change ... (t+1) ...` 对齐 let；新增 `repPairsSet_range_zero`/`_two` 引理 |
| 3 | error | Prod.ext 第二分量 omega 缺 p.1=q.1；heq 在 hn0 后失配 | `change p.1 = q.1 at hpq`；调整 rw 顺序先 heq 后 hn0 |
| 4 | error | 推论族算术：omega 不能处理乘法；Nat 饱和减法 ring_nf 不彻底 | succ 替换 + `ring_nf`（sub_one_mul_add）；succ + h2a/hb1 + hsplit + omega（cor_5_11_arg_eq） |
| final | **通过** | — | — |

数值验证 `CheckAlphaBounds.lean` 9 项全 true（4 个 Lemma 3.8 链、5 个 Lemma 5.1 代价），
2 个算术代换恒等式真证。sOf/alphaOf/rhoOf 经传递依赖主定理 sorry，求值用 `#eval!`。

最终全量确认：7 个模块（AdditiveBasis/Koenig/Rho/MixRadix/Theorem57/Tau/AlphaBounds）`lake build` 全 OK；
6 个 Check 文件（CheckKoenig/CheckRho/CheckMixRadix/CheckTheorem57/CheckTau/CheckAlphaBounds）全 0 error。
累计：**81 条真证声明 + 1 个 sorry（主定理）**，分布 8 个形式化文件 + 6 个验证文件。（第十轮时点快照；第十一轮见下。）

## 第十一轮：LimitEquiv.lean + Theorem69.lean（2026-12-06）

`ErdosTuran/LimitEquiv.lean`（零 sorry，9 条真证）：Lemma 3.3/3.2、Cor 3.4。
`ErdosTuran/Theorem69.lean`（零 sorry，4 条真证 + 1 个标注 axiom）：Theorem 6.9 Λ≥6（ℕ∞ 框架）。

外部计算：`experiments/sat_rho_ordered.py`（有序计数 SAT）判定 ρ(70)=6：
K=5 三求解器（cadical195/glucose4/cadical153）全 UNSAT（0.66–0.80s），
K=6 全 SAT（19 元素见证，独立复核 max ordered R=6）。以 axiom `rho_70_ge_six` 接入。

编译迭代：
| 文件 | 轮次 | 问题 | 修正 |
|---|---|---|---|
| LimitEquiv | 1 | sOf_mono 的 le_sup 统一失败；repPairs 投影层级错；截断一致性重写失配；sOf/rhoOf 边界参数混淆（P∈B(2x) 时 sOf=rhoOf(4x) 非 2x）；有界方向写反 | 拆出 repPairs_mono_set/rhoOf_mono_set；投影改 hp.2.1/hp.2.2；用 repCountOrdered_congr_on 后 rw；截断 P'=P∩[0,x] 后 sOf(P')=rhoOf(P',2x)≤rhoOf(P,2x)≤rhoVal(2x)；交换有界方向 |
| Theorem69 | 1 | unfold repCountOrdered 触发 Decidable 实例不匹配；range_nonempty 名错；congr 方向反；ENat.coe_le_coe 弃用 | 先证 repCountOrdered P n≥1 再 congr 转移（不展开设版 filter）；用 ⟨0, mem_range.mpr (succ_pos x)⟩；congr 不取 symm；改 ENat.natCast_le_natCast |
| CheckLimitEquiv | 1 | IsBasisFinset/GoodFinsetOrd 的 decide 依赖设版 Classical 判定，无法 #eval! | 绕开设版，用 Finset 版 repPairs 写纯 Nat 判据 |

最终全量确认：9 个模块（AdditiveBasis/Koenig/Rho/MixRadix/Theorem57/Tau/AlphaBounds/LimitEquiv/Theorem69）`lake build` 全 OK；
7 个 Check 文件（含新增 CheckLimitEquiv）全 0 error，CheckLimitEquiv 6 项 #eval 全 true。
累计：**94 条真证声明 + 1 个 sorry（主定理）+ 1 个外部计算 axiom（ρ(70)≥6，已标注）**，
分布 10 个形式化文件 + 7 个验证文件。

## 第十二轮：CardLowerBound.lean（2026-12-06）

`ErdosTuran/CardLowerBound.lean`（零 sorry、零 axiom，10 条真证）：形式化 Grekos et al. 2003
Lemma 3.15（有限基元素数下界 |P|≥(√(8x+9)−1)/2）。
核心链：无序和集 S(F)⊆对集 T(F)，覆盖 ⇒ range(x+1)⊆S(F)；
对换 (a,b)↦(b,a) 证 2|T|≤|F|²+|F|；合并得 8x+9≤(2|F|+1)²；
用 Real.sqrt_le_iff 取平方根得论文根号原表述。附 GoodFinset 对接（无序版）。

编译迭代：
| 文件 | 轮次 | 问题 | 修正 |
|---|---|---|---|
| CardLowerBound | 1 | 无根号/根号版证明一次通过；仅 GoodFinset 提取覆盖处 `simp only` 未把 `1≤card` 规约为存在 | 改 `rw [Nat.succ_le_iff]; rw [Finset.card_pos]` |
| CardLowerBound | 2 | `Finset.mem_product` 记法为 `×ˢ`，`.product` 不触发 simp；`simp only` 把 filter membership 展开成 Quot，多套 `mem_filter.mp` 报错；对角单射方向写反 | 统一用 `simp [D] at hp` 直接得合取 `((p.1∈F∧p.2∈F)∧p.1=p.2)`；单射第二分量 `rw [←hp.2, ←hq.2]; exact h` |
| CheckCardLowerBound | 1 | covers Prop 的 Decidable 实例 noncomputable；Finset.all 不存在 | 改用 filter.card 计数的纯 Bool 判据 coverBool；`#eval!` 绕过传递 sorry |

最终全量确认：`lake build ErdosTuran.CardLowerBound` OK；
`CheckCardLowerBound.lean` 9 项 `#eval!` 全 true。
累计：**104 条真证声明 + 1 个 sorry（主定理）+ 1 个外部计算 axiom**，
分布 11 个形式化文件 + 8 个验证文件。

## 第十三轮：NativeRho70.lean——ρ(70)≥6 去公理化（2026-12-06）⭐重大突破

`ErdosTuran/NativeRho70.lean`（零 sorry、零 axiom，13 条声明）把原唯一 axiom `rho_70_ge_six`
改为 **Lean 内核 `native_decide` 真证**。关键发现：逐位 DFS 用恒等式 R(A,n)=2·x_n+S_n
（S_n 只依赖已定位低位，S_n≥6 即剪枝），把 2^71 搜索空间压到约 10^5 节点（Python 原型 0.17s）。
`searchSteps k x`（k 剩余位数，x 特征向量前缀）在 `native_decide` 下判定 `noSmallBasis70=false`。

可靠性桥接（真证）：`repCountBool_eq_ordered`（特征向量有序计数）、`isPrefix_append`/
`listToFinset_eq_trunc`/`prefix_mem_eq`（前缀一致性）、`repCountBool_eq_of_prefix`、
`searchSteps_true_of_good`（归纳不变量 k+x.length=71：K=5 基⇒搜索返回 true）、
`no_goodFinsetOrd_of_noSmallBasis`、`rho_70_ge_six_proved : 6≤rhoVal 70`。

Theorem69.lean 删除 axiom，改 `lemma rho_70_ge_six := rho_70_ge_six_proved`；
Theorem 6.9（Λ≥6）现在纯 Lean 内核真证。

编译迭代：
| 文件 | 轮次 | 问题 | 修正 |
|---|---|---|---|
| _probe | 1-3 | `decreasing_by` 的 omega 未处理 Nat 减法/¬k=0 | 改终止度量 k；`decreasing_by all_goals omega` |
| NativeRho70 | 1 | 追加内容落在 `end ErdosTuran` 之后 → 命名空间外 | 删除中间 end |
| NativeRho70 | 2-5 | List.filter.length vs Finset.card 的 congr 失败；Bool&&/Prop 混用；congr 后成员资格展开层级 | repCountBool 改用 Finset.card；`Bool.and_eq_true_iff`；`simp only [mem_filter, mem_range, mem_coe]` |
| NativeRho70 | 6 | `prefix_mem_eq` 的 getD 显示形式不一 | 改证 `listToFinset_eq_trunc`（Finset 截断相等） |
| NativeRho70 | 7 | false 分支 `repCountBool x x.length` 不满足 n<x.length | 对称化 searchSteps（两分支都 append） |
| searchSteps_true_of_good | 1 | OR 左右分支搞反；isPrefix_append 的 Bool 等式方向；k+x.length 归纳不变量 | right/left 对应 true/false 分支；`.symm`；改用 k+x.length=71 避免 Nat 减法 |

最终全量确认：11 个模块 `lake build` 全 OK；9 个 Check 文件 0 error；
`CheckNativeRho70` 中 `#eval! noSmallBasis70=false`，三个定理 #check 全部就位。
累计：**113 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，
分布 12 个形式化文件 + 9 个验证文件。**这是把外部 SAT 计算完全内化的里程碑**。

## 第十四轮：Sigma.lean——Lemma 3.16 / Corollary 3.17（2026-12-06）

`ErdosTuran/Sigma.lean`（零 sorry、零 axiom，25 条真证）：形式化 Grekos et al. 2003
§3.12–3.18 的 σ 函数与 Lemma 3.16（τ(n−1)≤σ(n)≤τ(n(n+1)/2−1)）、
Corollary 3.17（lim σ=lim τ=Λ，即 σ 有界⟺τ 有界⟺(ETσ)）。至此文献地图清单中
**全部可纯组合真证的结果已形式化**，仅剩 Proposition 6.15（ρ 跳变⇒τ>ρ，依赖 Lemma 6.11–6.14）。

核心构造：
- σ(n)=min{s(P):P 恰 n 元素的有限基}（有限基=有限非空且覆盖 [0,P.sup id]），Nat.find 实现。
- 下界：n 元素有限基 P 有 P.card=n≤P.sup id+1 ⇒ sup≥n−1；截断 P∩[0,n−1] 是 [0,n−1] 基，s 不增。
- 上界：τ(x) 最优基 Q（x=n(n+1)/2−1）由 card_lower_sq + 算术恒等式 8x+9=(2n+1)² 得 |Q|≥n；
  用 `iso : Fin Q.card ≃o Q`（orderIsoOfFin）取 Q 的 n 个最小元素 firstMin，
  证其覆盖 [0,max]（m≤max 的表示只用 ≤m 元素，由 orderIso.le_iff_le 顺序反映），s 不增。
- 算术：8(n(n+1)/2−1)+9=(2n+1)² 用 even_iff_two_dvd + Nat.even_mul_succ_self + ring。

编译迭代：
| 文件 | 轮次 | 问题 | 修正 |
|---|---|---|---|
| Sigma | 1 | sup_range_id 不存在；Finset.Nonempty 记法；card_le_card_of_injOn 用 coe 成员 | 自证 sup_range_id_le；range_isBasisCard 显式构造；change 转 Finset 成员 |
| Sigma | 2 | Prod.ext 第二分量 omega 失败（heq 函数形式未识别） | `have heq' : p.1=q.1 := by simpa using heq` 后 exact Prod.ext |
| Sigma | 3/4 | firstMin_isFiniteBasis 需 IsBasisFinset 但 σ 见证是 IsFiniteBasis；重复 end | 改 firstMin_isFiniteBasis 接受 IsFiniteBasis；加 basisFinset_to_finiteBasis 转换；删重复 end |
| Sigma | 5 | 上界 hQfb placeholder；IsBasisFinset→IsFiniteBasis 非空；hm_le_card omega | 写 basisFinset_to_finiteBasis 真证；repPairsSet 非空提取；rw [hPcard.2] |
| CheckSigma | 1 | sigmaVal/tauVal 用 Nat.find 不可 #eval；Finset.all 不存在 | 验证可计算环节（sOf/rhoOf/截断覆盖/算术恒等式）+ #check 定理；filter.card 计数 |

最终全量确认：12 个模块 `lake build` 全 OK；10 个 Check 文件 0 error；
`CheckSigma` 全部检查通过（含 1 项预期阴性测试 {0,2,5,9} 截断到 [0,4] 非覆盖）。
累计：**138 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，
分布 13 个形式化文件 + 10 个验证文件。

## 第十五轮：Prop615.lean + RhoSmall.lean——Lemma 6.11–6.14 / Prop 6.15（2026-12-07）⭐

补齐文献地图清单最后一项。`ErdosTuran/Prop615.lean`（零 sorry、零 axiom，9 条真证）逐字
形式化论文 p.351 的 Lemma 6.11–6.14 与 Proposition 6.15。用全称量词实现论文的 min
（有限集框架下等价），无需 Nat.find。核心：Lemma 6.14 反证构造 C=B∪{x+1}，
证 `repPairsSet C (x+1)={(0,x+1),(x+1,0)}`（card=2）+ ρ(B,x)≥2（覆盖 1）⇒ ρ(C,x+1)=ρ(x) 矛盾。

`ErdosTuran/RhoSmall.lean`（零 sorry、零 axiom，10 条真证）用逐位 DFS + native_decide
真证 ρ(5)=2（见证 {0,1,3,5}）、ρ(6)=3（见证 {0,1,2,4}），具体化 Prop 6.15 得 τ(5)≥3。

编译迭代：
| 文件 | 轮次 | 问题 | 修正 |
|---|---|---|---|
| Prop615 | 1 | Finset.range_succ 不存在；`⟨_,rfl⟩` 模式对 p.2 失败；析取顺序反；max 参数类型错；iff 投影 | ext 证 range insert；Prod.ext h1 h2；or_comm；先 rw hrC 再 max_eq_left；rw [lemma_6_13] |
| Prop615 | 2 | rw [h1,h2] 找不到 p.1（目标是 p∈ 集合） | `Prod.ext h1' h2'` 得 p=(0,1) 后 subst |
| CheckProp615 | 1 | Finset.toList 是 noncomputable | 改用 decide 成员检查 |
| RhoSmall | 1 | decide 实例冲突（Set vs Finset 成员）；native_decide 含自由变量 n；rhoVal_le_rhoOf 方向；omega 反例 | Finset 成员 + simp [hAm]；interval_cases n；删多余 h1；显式 .trans |
| RhoSmall | 2 | repCountOrdered 是 Set 上 noncomputable，native_decide 失败 | 先 rw [repCountOrdered_eq_repPairs] 转 Finset 版 |
| RhoSmall | 3 | 见证 {0,1,3,5,6} 在 n=6 处 repPairs=5>3 | Python 找正确见证 {0,1,2,4}（max=3） |
| CheckRhoSmall | 1 | RhoSmall.olean 未生成（只做了单文件 lean 检查） | 先 lake build ErdosTuran.RhoSmall 再 lean 检查 |

最终全量确认：14 个模块 `lake build` 全 OK；12 个 Check 文件 0 error；
`CheckProp615`（rhoOf 分解/C 构造/基含 0/1 + 7 定理 #check）、
`CheckRhoSmall`（smallBasisExists 1 5=false / 2 6=false，见证 sup=2/3，4 定理 #check）全通过。
累计：**157 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，
分布 14 个形式化文件 + 12 个验证文件。**文献地图清单（论文 §1–§6 全部可形式化结果）100% 形式化完毕。**

## 第十六轮：RhoBreaks.lean——Grekos §6.4 全部断点内核真证（2026-12-12）⭐

`ErdosTuran/RhoBreaks.lean`（零 sorry、零 axiom，10 条真证）补齐 ρ 值表断点
ρ(13)=4、ρ(56)=5，并补 ρ(70)≤6 上界与已有下界合成 ρ(70)=6。
核心是把 NativeRho70 的 `searchSteps` 泛化为带剪枝 `searchStepsG K N k x`
（每步检查当前位 R(x.length)∈[1,K]），避免朴素 DFS 的 2^{N+1} 爆炸。

编译迭代：
| 文件 | 轮次 | 问题 | 修正 |
|---|---|---|---|
| RhoBreaks | 1 | 复用 RhoSmall.searchSmall（无中间剪枝），K=4/N=56 遍历近 2^57 树，7 分钟未完成 | 改用 NativeRho70 带剪枝 searchSteps 模式，参数化为 searchStepsG |
| RhoBreaks | 2 | 2 处 `decide_eq_true_eq.mpr hAm` 的 Decidable 实例不匹配（Finset vs Set coe） | `by_cases hAm : x.length ∈ A`（Finset），true 分支单独建 hpref_true，用 `by simp [hAm]` |

最终：RhoBreaks.lean 单文件 5 秒编译通过（native_decide 断点判定秒级）；
全模块 `lake build` 无 error；13 个 Check 文件全通过，含 `CheckRhoBreaks`
（searchStepsG 3 13 / 4 56 判 false，三见证 sup=4/5/6，4 定理 #check）。
累计：**167 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，
15 个形式化文件 + 13 个 Check 文件。

前沿探测：带 P(m)>K 强剪枝 DFS + 7 个 SAT 求解器探 ρ(N₀)≥7：
K=6 可行到 N≈253（DFS 3200 万节点），N≥260 超 100 亿节点 / kissat 280 秒无果，
确定该断点本机不可行（与 BCC 65 机月一致），如实记录为阴性边界。

## 第十七轮：Sparsity.lean——有界表示集稀疏性 + 正密度推论（2026-12-12）⭐

文献清单之外的新结构定理。`ErdosTuran/Sparsity.lean`（零 sorry、零 axiom，4 条真证）：
`bounded_sparsity`（r_A≤M ⇒ |A∩[0,N]|²≤2M(2N+1)，O(√N) 稀疏）与
`posLowerDensity_not_bounded`（正下密度集表示无界）。

编译迭代：
| 文件 | 轮次 | 问题 | 修正 |
|---|---|---|---|
| Sparsity | 1 | card_eq_sum_card_fiberwise 的 MapsTo 前提里 hp 是 coe 集合成员，`simp only [Finset.mem_product]` 无进展 | 用 `have hp' : p.1∈F ∧ p.2∈F := by simpa using hp` 桥接 |
| Sparsity | 2 | omega 对 coe 目标 `p.1+p.2 ∈ ↑(range(2N+1))` 失败 | 先证 Nat 不等式 hlt，再 `simpa [Finset.mem_range] using hlt` |
| Sparsity | 3 | LEAN_PATH 漏 proofwidgets 导致 `unknown module prefix 'ProofWidgets'` | 补回完整 LEAN_PATH |

最终：Sparsity.lean 单文件编译通过；全模块 `lake build` 无 error；14 个 Check 文件全通过，
含 `CheckSparsity`（求和恒等式 16=16/49=49，稀疏界 true/true，4 定理 #check）。
累计：**171 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，
16 个形式化文件 + 14 个 Check 文件。

诚实标注：经典初等观察（Erdős–Turán/Halberstam–Roth/Nathanson），独立形式化，非新数学。
稀疏性与覆盖下界同为 √N 量级、相容，无法单独推出猜想。

## 第十八轮：BasisLowerBound.lean——主定理对象上首个无序下界（2026-12-12）⭐

`ErdosTuran/BasisLowerBound.lean`（零 sorry、零 axiom，5 条真证）：把 Theorem 6.9
的有序 sup≥6 转成无序完整定理——任意二阶基 A 存在 n≤70 使 3≤repCount A n，
故 M≤2 的基与唯一表示基均不可能。首次一轮编译即通过（无迭代修正）。

核心：isBasis_to_isBasisInf（无序 witness→有序对）；
exists_repCountOrdered_ge_six_le_70（复制 rhoVal_le_sInf_of_basis 的 witness 提取，
取达到 rhoOf F 70 的 n₀≤70 + rho_70_ge_six）；
basis_exists_repCount_ge_three（桥接 R≤2r，6≤2r⇒3≤r）。

最终：BasisLowerBound.lean 单文件与全量 `lake build` 均一次通过；15 个 Check 文件全通过，
含 `CheckBasisLowerBound`（桥接 (3,2,true)/(7,4,true)、ρ(70)=6 见证 sup=6、
8 定理 #check）。累计：**176 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，
17 个形式化文件 + 15 个 Check 文件。

诚实标注：Theorem 6.9 的无序推论，非新数学。首个关于主定理同一对象（无序基/无序表示）
的非平凡下界，但仍远弱于猜想（sup=∞），渐近基版本不可无损传递（补入 [0,N] 放大界）。

## 第十九轮：OddLevels.lean——Li–Zhang 2026 Prop 1 奇层零密度初等骨架（2026-12-12）⭐

外部核查发现未收录的 2026 预印本 Li–Zhang（arXiv:2605.30922）：密度常数改进到 7/32，
核心 Proposition 1（奇表示层 Abel 密度零）的组合内核可用初等 Finset 论证形式化。

`ErdosTuran/OddLevels.lean`（零 sorry、零 axiom，10 条真证）：
diagCount_eq_one_of_repCountOrdered_odd（R 奇⇒diag=1，由 R+diag=2r 与 diag≤1，omega）、
diagCount_eq_one_iff（diag=1⟺∃k,n=2k∧k∈A）、repCountOrdered_odd_exists_diag（Prop 1 内核）、
oddOrderedLevels/oddOrderedLevels_subset（奇层⊆{2k:k∈A∩[0,N]}）、card_oddOrderedLevels_le、
oddOrderedLevels_sparsity（与第 17 轮交叉 |奇层|²≤2M(2N+1)）、orderedLevel、
orderedLevel_odd_sparsity、orderedLevel_odd_zero_density、odd_levels_zero_density。

迭代修正（均在 Check 文件，主模块一次通过）：
| 轮次 | 错误 | 修复 |
|---|---|---|
| Check 1 | mathlib 无 `Finset.all` 字段 | 改 `decide (∀ n ∈ s, …)` |
| Check 2/3 | 无界 `∃k` 不可判定 + `noncomputable section` 与 `Finset.toList` 导致不可编译 | 改有界判据 `n%2=0∧n/2∈A`；移除 noncomputable；最终用 `decide (filter.card=0)` |

最终：OddLevels.lean 单文件零 warning；`lake build ErdosTuran.OddLevels` 成功生成 olean；
16 个 Check 文件与 18 个主模块逐个 `lake env lean` 全通过（零 error）。
含 `CheckOddLevels`（6 项数值全 true、10 定理 #check、#print axioms 仅 propext/choice/Quot.sound）。
累计：**186 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，18 个形式化文件 + 16 个 Check 文件。

诚实标注：Li–Zhang 2026 Prop 1 的初等有限骨架（计数密度替代 Abel 密度，无需解析），
文献 2026 新结果的独立形式化，非新数学，不证明/证伪猜想；主定理仍是唯一 sorry。

## 第二十轮：ETS1941.lean——Erdős–Turán 1941 原始定理 / Dirac 初等奇偶证明（2026-12-12）⭐

本轮目标：形式化猜想史上第一个被证明的结果（1941 ET 原始定理）。
先实测"提升 Λ"计算路线：`searchStepsG 6 234 235 []` 45 秒超时未终止（EXIT 124），
Grekos §6.4 值表 ρ(x)=6 持续到 x=233，ρ=7 需 BCC 65 机月级搜索——确认不可行，转初等证明。

`ErdosTuran/ETS1941.lean`（零 sorry、零 axiom，8 条真证）：
exists_large_mem_of_isAsymptoticBasis（渐近基元素无界：n=N+2M+2 的较大表示分量 > M）、
exists_large_mem_of_isBasis、repCountOrdered_diag_odd（k∈A⇒Odd R(2k)，由 diag(2k)=1 与 R+diag=2r）、
repCountOrdered_at_odd_even（Even R(2k+1)）、exists_odd_and_even_in_tail（每个尾部同时含 R 奇点与偶点）、
not_eventually_constant_ordered（最终恒定 ⟹ c 既奇又偶矛盾）、not_eventually_constant_ordered_basis、
eventually_constant_ordered_not_basis。

迭代修正：两处 `IsBasis→IsAsymptoticBasis` 转换的 `simpa using hA` 失败
（IsBasis defeq 到 ∀n，simp 不处理 n≥0），改为显式 `⟨0, by intro n hn; exact hA n⟩`。
主模块核心证明 omega 一次通过。

最终：ETS1941.lean 单文件零 warning；`lake build ErdosTuran.OddLevels ErdosTuran.ETS1941` 成功；
19 个主模块与 17 个 Check 文件逐个 `lake env lean` 全通过（零 error）。
含 `CheckETS1941`（4 项数值全 true、8 定理 #check、#print axioms 仅 propext/choice/Quot.sound）。
累计：**194 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，19 个形式化文件 + 17 个 Check 文件。

诚实标注：1941 经典结果的独立内核形式化，非新数学；只排除"最终恒定"，≠ sup R=∞，
不证明/证伪猜想；主定理仍是唯一 sorry。

## 第二十一轮：Periodicity.lean——Dirac 奇偶论证的完全推广：不最终周期（2026-12-12）⭐

第20轮"不最终恒定"= 周期 T=1 特例；本轮推广到任意正周期 T≥1。

`ErdosTuran/Periodicity.lean`（零 sorry、零 axiom，10 条真证）：
repCountOrdered_odd_iff_diag（Dirac 完整刻画 R 奇⟺n=2k∧k∈A）、
EventuallyConstant/EventuallyPeriodic 定义、eventuallyPeriodic_bounded（周期⇒最终有界，
R(N+r+qT)=R(N+r)，q 分解用 Nat.div_add_mod）、eventuallyPeriodic_repCount_bounded（r 全局有界）、
no_eventuallyPeriodic_odd_T（T 奇：R(2k) 奇 vs R(2k+T) 偶，矛盾）、
eventuallyPeriodic_even_T_mem_periodic（T=2S：k+S∈A⟺k∈A）、
eventuallyPeriodic_even_T_infinite_chain（等差链 k₀+mS∈A）、
no_eventuallyPeriodic_even_T（正密度 vs bounded_sparsity，Q=4MS+4Mk₀+10，nlinarith）、
not_eventually_periodic_ordered（Nat.even_or_odd 合并）、基版本与逆否推论。

迭代修正（主模块）：Nat.div_add_mod 乘法序、ring 代替 omega 处理变量乘法、Even T 用
Nat.even_or_odd、card_le_card_of_injOn 参数序（f 先 MapsTo 后 InjOn）、
nlinarith 需显式 hQsq（由 hQ ring 展开）与 hQge4M。Check 文件：mathlib 无 Finset.all（同第19轮）。

最终：Periodicity.lean 单文件零 warning；lake build 成功；20 个主模块与 18 个 Check 文件
逐个 lake env lean 全通过（零 error）。含 CheckPeriodicity（2 项 Dirac 刻画全 true、
R_W(16)=9 奇/R_W(17)=0 偶/R_W(14)=8 偶、11 定理 #check、#print axioms 仅标准逻辑公理）。
累计：**204 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，20 个形式化文件 + 18 个 Check 文件。

诚实标注：Dirac 初等论证的独立推广，只排除"最终周期"（≠ sup R=∞），有界非周期未排除，
不证明/证伪猜想；主定理仍是唯一 sorry。

## 第二十二轮：AsymptoticSparsity.lean——渐近基计数下界 Ω(√N) / Θ(√N) 刻画（2026-12-12）⭐

第 17 轮只证上界 |A∩[0,N]|²≤2M(2N+1)；本轮补匹配下界，得有界表示渐近基计数 Θ(√N)。

`ErdosTuran/AsymptoticSparsity.lean`（零 sorry、零 axiom，6 条真证）：
exists_rep_pair（repCount≥1 提取无序对 p=(a,b), a,b∈A, a≤b, a+b=n）、
repPairWitness/repPairWitness_spec（Classical.choose 固定 witness）、
asymptoticBasis_card_lower（阈值 N₀ ⇒ N-N₀+1≤|F|²；S=range(N-N₀+1)，i↦N₀+i↦witness 对
单射到 F×F，card_le_card_of_injOn）、asymptoticBasis_card_lower_of（谓词版）、
basis_card_lower（基特例）、bounded_asymptoticBasis_card_bounds（与 bounded_sparsity 配对 Θ 双界）。

迭代修正（主模块）：Classical.choose 对嵌套 ∃ 只选第一层，改 exists_rep_pair 返回单层 ∃p:ℕ×ℕ；
let 变量 F/S 未展开致成员判定失败，改显式 simp only [F]/[S]；
hw₁.2.2 → hw₁.2.2.2（合取嵌套层级）。Check 文件：Set ℕ 成员 native_decide 不可计算，
改可计算 repCountUnordFin2 给出表示数；∃p∈Finset 无 Decidable，改直接 #eval 表示数。

最终：AsymptoticSparsity.lean 单文件零 warning；lake build 成功；21 个主模块与 19 个 Check 文件
逐个 lake env lean 全通过（零 error，MAIN_FAIL=0）。含 CheckAsymptoticSparsity
（7 项数值全 true/预期、7 定理 #check、#print axioms 仅 propext/choice/Quot.sound）。
累计：**210 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，21 个形式化文件 + 19 个 Check 文件。

诚实标注：ET 经典初等计数独立形式化，非新数学；Θ(√N) 刻画"稀疏"非表示上确界，
不触及 sup r=∞，不证明/证伪猜想；主定理仍是唯一 sorry。

## 第二十三轮：NoLongAP.lean——有界表示禁止长等差数列 / 局部结构刻画（2026-12-12）⭐

此前刻画：取值结构（第20/21轮不恒定/不周期）、全局稀疏（第17/22轮 Θ(√N)）；
本轮补局部结构：repCount 有界 by M ⟹ A 不含长度 2M+1、公差 d≥1 的等差数列。

`ErdosTuran/NoLongAP.lean`（零 sorry、零 axiom，7 条真证）：
ap_ordered_repCount_lower（等差链 ⟹ R(2a+2Md)≥2M+1）、
ap_repCount_lower（⟹ r(2a+2Md)≥M+1；锚点 i↦a+id i=0..M 满足 a+id≤a+(2M-i)d，
  card_image_of_injective 因 d≥1 单射）、bounded_repCount_no_long_ap（主结果，r≤M⟹无长链）、
bounded_repCount_no_long_run（d=1 特例）、isBounded_no_long_ap（统一链长上界 L=2M）、
arbitrarily_long_ap_not_bounded（逆否）、long_ap_forces_large_repCount（定量提取）。

迭代修正：主模块首轮 rcases 量词作用域错误（∃a d 被包进 ∀n），改 IsBounded 版本为
「∃L 使 ∀a d 无长度 L 链」；Check 文件示例集合不完整（等差链须含到 a+2Md 共 2M+1 项，
n=2a+2Md），修正三组集合与 n 值（16/14/14）。主模块算术用 Nat.sub_add_cancel + nlinarith
处理 a+(2M-i)d 配对。

最终：NoLongAP.lean 单文件零 warning；lake build 成功；22 个主模块与 20 个 Check 文件
逐个 lake env lean 全通过（零 error，MAIN_FAIL=0）。含 CheckNoLongAP
（偶数链/奇数链/公差3链三组锚点验证全 true，r=M+1、R=2M+1 精确为 5/9、4/7、3/5，
7 定理 #check、#print axioms 仅 propext/choice/Quot.sound）。
累计：**217 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，22 个形式化文件 + 20 个 Check 文件。

诚实标注：经典初等计数独立形式化，非新数学；给"有界表示"局部必要条件（等差链长度≤2M），
不含长等差数列的集合仍可表示数无界，不触及 sup r=∞，不证明/证伪猜想；主定理仍是唯一 sorry。

---

## 第二十四轮：LocalSparsity.lean——稀疏性的局部化加强（2026-12-12）

第 17 轮 `Sparsity.lean` 给全局界 |A∩[0,N]|² ≤ 2M(2N+1)；本轮把它加强到
**任意区间窗口** [lo, lo+L]（lo 任意），并推出模算术类的稀疏性。

`ErdosTuran/LocalSparsity.lean`（零 sorry、零 axiom，5 条真证）：
sum_repPairs_eq_card_sq_window（窗口求和恒等式：F⊆[lo,lo+L] ⟹
  ∑_{n∈Icc(2lo,2lo+2L)} repPairs F n = |F|²，card_eq_sum_card_fiberwise 纤维 p↦p.1+p.2）、
local_bounded_sparsity（核心：∀n r_A(n)≤M ⟹ |A∩[lo,lo+L]|²≤2M(2L+1)）、
bounded_sparsity_of_local（lo=0 恢复第 17 轮全局界，Icc 0 N = range(N+1) 一致性检查）、
strictMono_mul_add（q≥1 ⟹ k↦r+qk 严格单调/单射）、
bounded_sparsity_modClass（模 q 算术类：#{k≤L: r+qk∈A}²≤2M(2qL+1)）。

迭代修正：窗口 fiber 成员证明 `⟨lo≤p.1, lo≤p.2⟩` 用 change T + simp + omega；
Nat 区间基数用 Nat.card_Icc（非 Finset.card_Icc）+ omega 处理饱和减法；
`Finset.sum_const` 后用 simp 而非 nsmul_eq_mul（避免 Nat→Int coercion）；
Icc0N=range(N+1) 的 filter 相等用手动双向构造（omega 不能直接处理 `a∈A`）；
modClass 用 Finset.map + mem_map 的 hk.symm + subst a 替换。
Check 文件首轮一项用前提不成立的集合（全奇数集表示无界）套稀疏不等式得 false，
改为验证单射嵌入的计算环节（modHit=windowHit），全 true。

最终：LocalSparsity.lean 单文件零 error；lake build ErdosTuran.LocalSparsity 成功（生成 olean）；
CheckLocalSparsity 数值全 true（窗口求和 16=16 两组、嵌入判据 4 项）、5 定理 #check、
#print axioms 仅 propext/Classical.choice/Quot.sound。全量 23 主模块 + 21 Check 文件
逐个 lake env lean 全通过（MAIN_FAIL=0，基线全量编译亦 0 error）。
累计：**222 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，23 个形式化文件 + 21 个 Check 文件。

诚实标注：第 17 轮 Erdős–Turán 经典初等稀疏观察的局部化加强，独立形式化，非新数学；
窗口版本严格强于全局版本（全局是 lo=0 特例），但仍与覆盖下界 Ω(√L) 相容，
不触及 sup r=∞，不证明/证伪猜想；主定理仍是唯一 sorry。

---

## 第二十五轮：Syndetic.lean——有界间隙集不可能表示有界（2026-12-12）

第 17 轮给出有界表示 ⟹ 全局 O(√N) 稀疏；第 24 轮局部化到任意窗口。
本轮推进一个全新结构维度：**有界间隙（syndetic）集不可能表示有界**，
等价地，有界表示集有任意长空隙。这与已有的正下密度、不最终周期、
禁止长等差数列刻画互补（syndetic 只保证密度 ≥ 1/(g+1)，不被 c≥1 的正密度覆盖）。

`ErdosTuran/Syndetic.lean`（零 sorry、零 axiom，5 条真证）：
IsSyndeticWith g A（每个窗口 [n,n+g] 遇 A）、
syndetic_mono（超集保持）、isBounded_subset（子集有界保持），
syndetic_card_lower（核心：K+1 ≤ |A∩[0,K(g+1)+g]|，用 K+1 个两两不交窗口
[k(g+1),k(g+1)+g] 的见证构造单射 k↦a_k，Finset.card_image_of_injOn），
syndetic_not_bounded（主定理：取 K=4M(g+1)+1、N=K(g+1)+g，
由 (K+1)²>2M(2N+1) 与 bounded_sparsity 矛盾），
bounded_has_arbitrarily_long_gaps（逆否：有界表示 ⟹ ∀g ∃长度 g+1 空窗）。

迭代修正：窗口单射中 `k<K+1`→`k≤K` 需 omega；`push_neg` 弃用改 `push Not`；
Check 中 gapIneq 用 Prop+let 不可 #eval（failed to synthesize），改为返回 Bool 的 decide。
CheckSyndetic 数值全 true（偶数集 g=1 窗口下界 1/4/8、3 倍数集 g=2 下界 5、
矛盾不等式 5 组 (M,g)）、6 定理 #check、#print axioms 仅 propext/Classical.choice/Quot.sound。

最终：Syndetic.lean 单文件零 error/warning/sorry；lake build ErdosTuran.Syndetic 成功；
全量 24 主模块 + 22 Check 文件逐个 lake env lean 全通过。
累计：**227 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，24 个形式化文件 + 22 个 Check 文件。

诚实标注：Erdős–Turán 稀疏观察与 syndetic 线性密度的直接初等结合，独立形式化，非新数学；
syndetic 与 sup r=∞ 相容的稀疏集（如随机稀疏集可无界），本结果只说明"有界间隙"这一类
结构子集不行，不触及一般有界表示集，不证明/证伪猜想；主定理仍是唯一 sorry。

---

## 第二十六轮：PeriodicSet.lean——最终周期集的结构刻画（2026-12-20）

第 21 轮 `Periodicity.lean` 刻画的是**表示函数** repCountOrdered 不可能最终周期。
本轮刻画**集合本身**最终周期：∃N, T>0 使 ∀n≥N, (n∈A ↔ n+T∈A)，
证明最终周期集要么有限、要么 syndetic（从而表示无界）。与第 21 轮互补。

`ErdosTuran/PeriodicSet.lean`（零 sorry、零 axiom，7 条真证）：
EventuallyPeriodicSet A T（集合特征函数最终周期）、
eventuallyPeriodicSet_tail_nonempty_or_empty（二分：周期块 [N,N+T) 有 A 元素 或 尾部全空；
后者用 Nat.strong_induction_on：若最小 n≥N 在 A，则 n≥N+T，周期性给 n-T∈A 且 ≥N，矛盾）、
eventuallyPeriodicSet_syndetic_of_tail（周期块有 r∈A ⟹ ∀k r+kT∈A，算术级数 ⊆ A 是 syndetic，
由 syndetic_mono 得 A syndetic，间隙 N+T；动点用 Nat.find 取最小 k 使 n≤r+kT）、
eventuallyPeriodicSet_finite_or_syndetic（合并二分）、
eventuallyPeriodicSet_not_bounded_of_infinite（无限 + syndetic ⟹ ¬IsBounded，接第25轮）、
eventuallyPeriodicSet_not_bounded_of_asymptoticBasis / _of_basis（渐近基/基必无限，用
exists_large_mem_of_isAsymptoticBasis / exists_large_mem_of_isBasis 证无限）。

迭代修正：首轮 nlinarith 在缺 hT 时试图证 T=0 假命题导致 4.6GB 内存爆炸（14 分钟终止进程），
补 hT:0<T 参数并用 Nat.le_mul_of_pos_right n hT + omega 快速构造替代；
Nat.strong_induction_on 分支名是 ind 非 h；Nat.le_mul_of_pos_right 首参是 n 显式；
hk=0 处 subst 后 simp 无进展改 rw+simpa；IsBasis 无法直接转 IsAsymptoticBasis，
改用 exists_large_mem_of_isBasis 独立证无限；Check 中 Finset.all 不存在（第19轮同坑），
改 Finset.filter card 计数。

最终：PeriodicSet.lean 单文件零 error/warning/sorry；lake build ErdosTuran.PeriodicSet 成功；
CheckPeriodicSet 数值全 true（偶数集周期块非空 2 项、apOddExceptions=0、witnessWindow 5 项）、
7 条定理 #check、#print axioms 仅 propext/Classical.choice/Quot.sound。
累计：**234 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，25 个形式化文件 + 23 个 Check 文件。

诚实标注：周期性与 syndetic 稀疏性的初等结合，独立形式化，非新数学；
最终周期集若无限则 syndetic 从而表示无界，但一般无界表示集（如随机稀疏集）非周期也不 syndetic，
本结果只刻画"最终周期"这一结构子类，不触及一般有界表示集与 sup r=∞，不证明/证伪猜想。
主定理仍是唯一 sorry。

---

## 第二十七轮：GapLocation.lean——空隙的定量定位（2026-12-20）

第 25 轮 `bounded_has_arbitrarily_long_gaps` 只证明有界表示集对每个 g 存在长度 g+1 的空窗，
但没给出空窗位置。本轮定量定位：空窗起点 x ≤ (4M(g+1)+1)(g+1)。

`ErdosTuran/GapLocation.lean`（零 sorry、零 axiom，3 条真证）：
window_witness_card_lower（局部窗口见证计数下界：若对每个 k=0..K 窗口 [k(g+1),k(g+1)+g]
命中 A，则 K+1 ≤ |A∩[0,K(g+1)+g]|，syndetic_card_lower 的局部化，
用 if hk:k≤K then choose(hw k hk) else 0 的 pick + Finset.card_image_of_injOn）、
bounded_has_gap_in_range（主定理：反证假设所有起点 ≤Bound=K(g+1) 的窗口命中 A，
由局部计数下界 + bounded_sparsity + (K+1)²>2M(2N+1) 矛盾，得空窗起点 x≤Bound）、
bounded_has_gap_in_interval（推论：N≥(4M(g+1)+1)(g+1)+g ⟹ [0,N] 内有长度 g+1 空窗）。

迭代修正：rw[←heq] 方向错改 simpa[heq]；omega 缺 hkg 中间式补上；dif_pos 弃用改 simp[hk,dite_true]；
dsimp[Bound] 无进展改 change；Check 中 Finset.all 不存在（老坑）改 filter card 计数；
gapBound 5 10 注释 2211 算错，实为 2431。

最终：GapLocation.lean 单文件零 error/warning/sorry；lake build ErdosTuran.GapLocation 成功；
CheckGapLocation 数值全 true（gapBound 18/132/2431、矛盾不等式 4 组、窗口计数 10、命中窗口 10）、
3 定理 #check、#print axioms 仅 propext/Classical.choice/Quot.sound。
累计：**237 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，26 个形式化文件 + 24 个 Check 文件。

诚实标注：第 25 轮存在性结果的定量加强（给出空窗位置显式上界 O(M(g+1)²)），初等、独立形式化，
非新数学；界是上界而非紧界，不触及 sup r=∞，不证明/证伪猜想；主定理仍是唯一 sorry。

---

## 第二十八轮：EnumGrowth.lean——有界表示集的枚举增长下界（2026-12-20）

第 17 轮给出稀疏性 |A∩[0,N]| ≤ √(2M(2N+1))，但停留在"计数"视角。
本轮把它翻译成**枚举视角**：若 A 无限且表示数有界 M，则 A 的第 k 个元素 aₖ 满足
(k+1)² ≤ 2M(2aₖ+1)，即 aₖ = Ω(k²)——有界表示集的元素必须平方稀疏。

`ErdosTuran/EnumGrowth.lean`（零 sorry、零 axiom，9 条真证 + 1 个 def）：
exists_nthMem_bound（A 无限 ⟹ ∃n, |A∩[0,n]|>k，取有限子集 t 的元素和作 n）、
nthMem（第 k 个元素 = Nat.find 使计数 > k 的最小 n）、
nthMem_spec / nthMem_le_of_count_gt（Nat.find 基本性质）、
nthMem_mem（aₖ∈A，反证：若 aₖ∉A 则计数在 aₖ−1 已 > k，与最小性矛盾）、
nthMem_count（|A∩[0,aₖ]|=k+1，k=0 与 k>0 分支）、
nthMem_strictMono（枚举严格递增，由计数单调 + 子集基数）、
nthMem_lower（核心：接 bounded_sparsity 得 (k+1)² ≤ 2M(2aₖ+1)）、
nthMem_lower_mul（(k+1)² ≤ 4M·aₖ + 2M）、
nthMem_lower_div（aₖ ≥ ((k+1)²−2M)/(4M)）。

迭代修正：`let n` 被 simpa[n] 保留为 n 而非 nthMem，subst n 不再影响假设，改用显式 hn0 重写；
Nat 饱和减法 (n−1)+1=n 需 Nat.sub_add_cancel hnpos；mem_filter 展开后 ha 是合取需 ha.1；
Finset.not_mem_empty / Finset.mem_empty 均不存在，改 range 1={0} by decide + simp；
相等证明用 Nat.le_antisymm；除法形式先证无减法乘法形式再 omega，并统一乘法交换序。

CheckEnumGrowth：用 2 的幂集 A={2^k}（二进制表示唯一 ⟹ repCount≤1，M=1 的无限集），
第 k 个元素 2^k，验证核心不等式 5 组、乘法 3 组、除法 3 组、严格单调 3 组、
pow2Count 恰 k+1（1/4/6）全 true，10 定理 #check，#print axioms 仅 propext/Classical.choice/Quot.sound。

累计：**246 条真证声明 + 1 个 sorry（仅主定理）、零 axiom**，27 个形式化文件 + 25 个 Check 文件。

诚实标注：第 17 轮稀疏性的枚举视角重述，初等、独立形式化，非新数学；
平方增长下界与 syndetic 不可能性相容，只说明有界表示集元素必须稀疏，
不触及 sup r=∞，不证明/证伪猜想；主定理仍是唯一 sorry。

---

## 第二十九轮：FiniteWitness.lean——König 有限接口的显式大见证与纯内核真证（2026-12-29）

本轮不再堆砌结构必要条件，而是直接瞄准 `Koenig.lean` 中已形式化的**核心等价**
`conjecture_iff_finite_threshold`：猜想成立 ⟺ ∀M ∃N, ∀F, GoodFinset M N F → False。
因此每个满足 `GoodFinset 3 N F` 的显式 F 都给出有限阈值 N(3) 的严格下界 N(3) > N。

**计算尝试（未突破）**：新增 `experiments/sat_unordered_m3.py`（无序表示计数 SAT 编码，
变量数约为有序版一半，加入对称性破缺 x₀=x₁=true），用 CaDiCaL195/Glucose4/Cadical153
扫描 M=3 前沿 N=270/280/300。N=270 在 420s 预算内未判定，前沿在 N≈270 触顶，
与文献记载 BCC 的 ρ=7 断点需 65 机月级搜索一致；本轮**未找到 UNSAT 断点**，
故无法把主定理对象的无条件下界从 sup≥3 推进到 sup≥4。

**形式化成果**：`ErdosTuran/FiniteWitness.lean`（纯内核 `decide` 真证，零额外公理，
4 条真证 + 2 个 def + 2 个内核判定 example）：
boolListToFinset、repCountBoolUnord（可计算无序表示数，枚举 a≤n/2）、
repCountBoolUnord_eq_repCount（可靠性）、goodBitsBool（可计算 GoodFinset 判据）、
goodBitsBool_true_imp_GoodFinset（布尔真 ⇒ GoodFinset）、
witness265（35 个元素、长度 266 的显式特征向量）、
goodFinset_three_265（内核真证 GoodFinset 3 265）、
finite_threshold_three_gt_265（对接 D1：有限阈值 N(3) > 265）。

迭代修正：List 字面量手工抄写多出 12 位导致长度 278、判据 false，改由脚本精确生成；
`a ≤ n` 需 `Nat.lt_succ_of_le` 转 `a < n+1`；`decide (∀ n ≤ N, ...)` 无 Decidable 实例，
改用 List.range + List.all；`repCount` 为 noncomputable，Check 改用独立可计算实现 repCountAlt
（range(n+1)+a≤n−a）交叉验证；发现 `native_decide` 引入 `._native.native_decide.ax_1_1/2`
（与第13轮 `rho_70_ge_six_proved` 同类原生编译信任公理），改用纯内核 `by decide`
（set_option maxRecDepth 100000 / maxHeartbeats 8000000，14 秒通过），
`#print axioms` 仅 propext/Classical.choice/Quot.sound。

CheckFiniteWitness：length=266、|A|=35、goodBitsBool 3 265=true、goodBitsBool 2 265=false、
独立实现 repCountAlt 的 coverAndBoundOk 3 265=true / 2 265=false、implAgree 265=true、
r(0)=1、r(265)=2、r(530)=0（有限接口只约束 [0,265]）。

累计：**250 条真证声明 + 1 个 sorry（仅主定理）、零自定义数学 axiom**，
28 个形式化文件 + 26 个 Check 文件。

诚实标注：本轮把 M=3 有限接口前沿（N=265）从外部 SAT 结果提升为 Lean 纯内核真证，
直接对接 D1 核心等价；但这是**可行性下界**（N(3)>265），不是 UNSAT 阈值，
未推进 sup r≥4，不证明/证伪猜想；主定理仍是唯一 sorry。

## 第三十轮：BCC 前缀剪枝引理 + 独立复现 E(6) + 精确 DFS 把有限接口前沿推到 N=320（2026-12-30）

**形式化成果（4 个新文件，零 sorry / 零自定义 axiom）**：

- `ErdosTuran/BCCPrefix.lean`（9 条真证）：把 Borwein–Choi–Chu 2006 Lemma 2.6 (p. 479)
  与 Lemma 3.1 (p. 480) 的纯逻辑骨架形式化——`repCountOrdered_insert_of_gt` /
  `repCountOrdered_eq_zero_of_forall_le` / `bcc_first_zero_prunes` /
  `bcc_extension_le_two_mul_max`（有序版本，对应论文 `B_i`）；
  `repCount_insert_of_gt` / `repCount_eq_zero_of_forall_le` / `bcc_first_zero_prunes_unord` /
  `goodFinset_no_extension_beyond_two_mul_max` / `goodFinset_first_zero_prunes`（无序版本，
  直接对接 `GoodFinset`）。核心：若 `r_F(φ)=0` 且 `φ<γ`，则 `insert γ F` 在 `φ` 处仍无表示，
  故任何覆盖到 `γ` 的扩展必满足 `γ ≤ φ`；取 `φ=2·max F+1` 得 Lemma 2.6 的扩展上界。
- `ErdosTuran/CheckBCCPrefix.lean`：可计算有序表示数 `ordRepBool` 及可靠性
  `ordRepBool_eq_repCountOrdered`，对 `witness265` 前缀 `{0,1,3,5,6,8}` 验证 φ=15 的
  增量剪枝实例；`#print axioms` 仅 propext/Classical.choice/Quot.sound。
- `ErdosTuran/Witness280.lean` / `Witness300.lean` / `Witness320.lean`：
  纯内核 `by decide` 真证 `GoodFinset 3 280`（38 元素）、`GoodFinset 3 300`（38 元素）、
  `GoodFinset 3 320`（40 元素），并分别对接 `conjecture_iff_finite_threshold` 得
  `N(3) > 280/300/320`。把内核已证前沿由第 29 轮的 265 推进到 320。

**计算成果**：

1. `experiments/bcc_enum.cpp`：独立实现 BCC DFS + Lemma 2.6/3.1 剪枝，完整枚举 `E(k)`。
   k=2..5 精确复现 Table 1（|E| 3/9/404/6355，maxdeg 3/8/40/52，maxlen 3/5/12/14）；
   k=6 五分支并行枚举 11,482,910,369 个从 {0,1} 出发的前缀（约 40 分钟，5 核），
   加上 E₀/E₁ 与 BCC 表值 11,482,910,373 差 2（相对差 1.7e-8%），
   **maxdeg=264、maxlen=35 与 Table 1 精确一致**；E(6) 子类内最大连续覆盖 N=272，
   BEST_A（35 元素、max=264）经独立复核 1≤r≤3、R≤6。结果见 `experiments/bcc_e6_results.json`。
2. `experiments/goodfinset_dfs.cpp`：**精确 GoodFinset M N 判定器**（不施加 E(k) 的 `i>N`
   上界约束，只约束 [0,N]，故与 `GoodFinset` 定义完全等价），使用 BCC Lemma 3.1 的
   `γ ≤ min(φ, 2d+1, N)` 剪枝与「覆盖到 N 立即 SAT」提前终止。比通用 SAT 快数个数量级：
   N=265 0.51s（1.46e6 节点）、N=280 1.96s（5.50e6 节点，SAT 需 1923s）、
   N=300 38s（1.06e8 节点，SAT 420s 未判定）、N=320 前缀 0,1,2,3,5 约 4.81e8 节点得 SAT。
   由 `conjecture_iff_finite_threshold` 得有限阈值 `N(3) > 320`。

**环境记录**：本沙箱下 `lean` 并行加载 Mathlib olean 会在 futex 上挂起；
设 `LEAN_NUM_THREADS=1` 后稳定（单文件 4–45 s），且直接 `lean file.lean -o ...olean`
比 `lake build`（每次 replay 18261 个依赖目标）快得多。

**诚实标注**：BCC Lemma 2.6/3.1 是纯逻辑剪枝骨架（非新数学）；E(6) 枚举是独立复现；
N(3)>320 与前述一样是**可行性下界**而非 UNSAT 阈值，未推进 `sup r ≥ 4` 的新下界
（BCC 定理 1.1 已隐含 sup r ≥ 4），不证明/证伪猜想；主定理仍是唯一 sorry。

## 第三十一轮：编译链路加速（20–100×）+ 方向可行性判定 + Moser 结构性定理（2026-12-30）

### 一、编译加速（用户明确要求）

**瓶颈诊断（实测）**：
1. 全部 59 个模块均为 `import Mathlib`，单次加载 ~8731 个 olean / 5.2 GB RSS / 冷启动 7 分钟以上，
   主线程 futex 等待、工作线程 `folio_wait_bit_common`；并非死锁而是全量环境加载开销。
2. 每次 `lake env printenv LEAN_PATH` 自身耗时 ~29 s。
3. `lake build` 每次 replay 18261 个依赖目标；并行加载 Mathlib olean 还会挂起。

**加速方案（已落地）**：
- `lean/.lean_path`：缓存一次 `LEAN_PATH`，后续免去 29 s/次开销。
- `LEAN_NUM_THREADS=1` + 直接 `lean file.lean -o ...olean -i ...ilean`，跳过 lake replay。
- `experiments/minimize_imports.py`：按 tactic 关键字推断候选模块 + delta-debug 逐项消元，
  把每个 `import Mathlib` 替换为精确最小导入，并同步重建正式 `.olean`（关键：旧 olean 用全量
  Mathlib 编译，加载它会沿依赖链递归拉入 8731 个 olean，必须同步重建才能传递加速）。
- `lean/fastbuild.sh`：固化上述配置的增量编译脚本（`--all` 强制全量）。

**实测对比**：
| 情形 | 耗时 | RSS |
|---|---|---|
| `import Mathlib`（`CheckEnumGrowth.lean` 冷启动） | > 7 min（未完） | 5.2 GB |
| `import Mathlib.Data.Finset.Basic` + `Nat.Basic`（热） | 2.68 s | 1.5 GB |
| `AdditiveBasis.lean` 最小导入（2 个模块） | 7.12 s | 1.74 GB |
| `Koenig.lean` 最小导入（2 个模块） | 1.62 s | 1.72 GB |
| `Moser.lean`（4 个模块，11 条真证） | **1.54 s** | 1.67 GB |
| `CheckMoser.lean`（含 `#print axioms`） | **1.02 s** | 1.64 GB |

### 二、方向可行性判定（见 `DIRECTION.md`）

**判定：逐 M 精确计算 GoodFinset 阈值不能挣到底**，停止继续推 N(3)/N(4) 数值前沿。
依据：(1) 猜想需 `∀ M ∃ N` 的统一定理，有限计算无法跨越；(2) 超指数复杂度（M=3 约 5e8 节点，
BCC k=7 需 65 CPU 月）；(3) 本轮推导的矩/能量障碍：Cauchy–Schwarz 给 `E(A_N) ≥ k⁴/(2N+1)`，
`R≤K` 给 `E(A_N) ≤ Kk²`，联立 `k ≤ √(K(2N+1))`，与覆盖下界 `k ≥ √(N+1)` 仅在 `K ≥ 1/2`
相容，故所有一阶/二阶矩方法对任意 `M ≥ 1` 均无矛盾；(4) Ruzsa 数 `R_m = O(1)` 排除纯局部模障碍。

本轮完成了 M=3 的完整二分判定：**`N(3) = 324`**（N=323 SAT，N=324 UNSAT 完整 17/17 分支，
1334 s），对应有序上界 k=6 的独立复现。

### 三、新方向首个成果：Moser 唯一表示基（结构性定理形式化）

- `ErdosTuran/Moser.lean`（11 条真证，零 sorry，零自定义 axiom）：
  `MoserSet n := ∀ i, (n / 4^i) % 4 < 2`（四进制 0/1 数字集），
  证明 `moser_exists`、`moser_unique`、`moser_unique_representation`：
  `∀ n, ∃! (x,y) ∈ A², n = x + 2y`。这是 1962 年 Moser 定理的初等机器检验，
  精确刻画「非对称线性形式允许唯一表示基、对称 `x+y` 不允许」的分界线。
- `ErdosTuran/CheckMoser.lean`：具体成员/表示实例核验与 `#print axioms`
  （仅 `propext/Classical.choice/Quot.sound`）。

- `ErdosTuran/MomentObstruction.lean`（2 条真证，零 sorry / 零自定义 axiom）+ `CheckMomentObstruction.lean`：
  把 `DIRECTION.md` §二.3 的「矩/能量方法常数障碍」形式化为定理 `moment_obstruction`：
  覆盖 `[0,N]` 且 `R_F(n) ≤ K` 的有限前缀必满足 `N+1 ≤ K(2N+1)`；
  推论 `moment_obstruction_vacuous` 表明该不等式对任意 `K ≥ 1` 自动成立，
  故一阶矩/二阶矩/加性能量方法不可能排除任何固定 `M ≥ 1`。两文件均 1.3 s 编译通过。

**诚实标注**：Moser 定理、矩障碍定理与 `N(3)=324` 均非主猜想证明；主定理仍是唯一 `sorry`，分类 `PARTIAL / OPEN`。

---

## 第三十二轮（2027-01-01）：全库零 `import Mathlib` 收尾 + M3 结构性真证

### 一、尾段最小导入瓶颈定位与消除

第三十一轮自动最小化在 `[48/63]` 处停下，剩余 16 个文件仍含 `import Mathlib`。
诊断发现两个叠加原因：

1. `Mathlib.Order.CompleteLattice` 在本版 mathlib 无预编译 olean（实际模块为
   `Mathlib.Order.CompleteLattice.Basic`），导致 `Theorem69` 的候选集失败；
2. `Theorem69.olean` 仍由全量 `import Mathlib` 编译，沿依赖链递归加载约 8731 个 olean，
   使所有下游文件（如 `BasisLowerBound`）出现 **0.8 s CPU / 90 s wall** 的 IO 等待。

修复：`Theorem69` 改用 `Mathlib.Data.ENat.Lattice` 等 10 个最小模块（1.2 s 编译并重建
官方 olean），再以 `experiments/minimize_remaining.py` 按拓扑序单趟处理剩余 15 个文件
（47 s 全部成功，**不做 delta-debug**，每文件 16 个显式小模块）。

结果：**67 个源文件零 `import Mathlib`**，单文件编译稳定在 1–3 s，长阻塞消除。

### 二、M3 结构性真证（零 sorry，公理仅标准三条）

| 模块 | 内容 | 编译耗时 |
|---|---|---|
| `HilbertCube.lean` | `HilbertCube` / `CubeNondegenerate` / 补集封闭 / `hilbertCube_unbounded` | 1.09 s |
| `CheckHilbertCube.lean` | `cubeValues` 具体枚举、`repCount_univ` 交叉核对、`#print axioms` | 1.0 s |
| `FiniteRamsey.lean` | `kSubsets` / `IsHomogeneous` / `FiniteRamsey` / `finiteRamsey_one` / `focused_exists` / `finiteRamsey_two` / `pair_color_eq_col` | 1.20 s |
| `CheckFiniteRamsey.lean` | `kSubsets` 枚举、k=1/k=2 实例、`#print axioms` | 0.9 s |

诊断注记：`CheckHilbertCube` 中 `repCount Set.univ` 含 Prop 成员判断，无计算性 Decidable，
改由 `repCount_univ` 的闭式 `n/2+1` 交叉核对；`#print axioms` 前不得直接接 doc comment
（docstring 只能附着于 declaration，改用普通 `--` 注释）。

**诚实标注**：一般 `k ≥ 3` 超图 Ramsey 与 2-bounded 对接尚未形式化；主定理仍是唯一 `sorry`。

---

## 第三十三轮（2027-01-01）：NS 2004 Theorem 2（d = 2, h = 2）完整形式化（零 sorry）

### 一、成果

新增 11 个 Lean 模块（10 个主体 + 1 个 Check），把

> Nešetřil–Serra, *The Erdős–Turán property for a class of bases*,
> Acta Arith. **115(3)** (2004), 245–254，Theorem 2

在 `d = 2, h = 2` 情形的**定量形式**完整形式化：

```lean
theorem twoBounded_repCount_lower {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ m s : ℕ, N ≤ 2 * s ∧ 2 ^ (s - 1) ≤ repCount A m
```

即：若 `A` 以 `f` 为 2-bounded（`∀ n, n = x + y`，`x, y ∈ A`，且 `|S(x) ∪ S(y)| ≤ f(|S(n)|)`，
`S` 为二进制支撑），则对每个 `N ≥ 2` 存在 `m` 使 `r_A(m) ≥ 2^{⌈N/2⌉-1}`。
推论（`CheckTwoBoundedMain.lean`）：`2`-bounded 渐近基的 `r_A` 无界，即 NS 2004 Theorem 2 的结论形式。

```lean
theorem twoBounded_basis_not_bounded {A : Set ℕ} {f : ℕ → ℕ}
    (h2f : IsBoundedBy A f) (_hA : IsAsymptoticBasis A) : ¬ IsBounded A
```

### 二、模块清单（均零 sorry、公理仅标准三条）

| 模块 | 内容 |
|---|---|
| `BinaryCarry.lean` | `bitAt` / `binSupport` / `carry` / 进位加法恒等式 / `support_hits_interval` / `support_localized` |
| `FiniteRamseyGeneral.lean` | 一般 `k` 的有限超图 Ramsey（`kSubsets` / `finiteRamsey_fintype`） |
| `TwoBoundedSetup.lean` | `IsBoundedBy` / `IsTwoBounded` / `ap` / `apInterval` / `valPattern` / `patternAt` / `binSupport_valPattern` |
| `TwoBoundedColor.lean` | `ColorType` / `twoBoundedColor` / `apFInterval_pairwise_disjoint` / `two_bounded_localization` |
| `TwoBoundedRamsey.lean` | `sum_orderEmb` / `finiteRamsey_fintype` / `card_filter_lt_orderEmbOfFin` / `telescope_gap` |
| `TwoBoundedFill.lean` | `exists_fill_in_Z`（把选中的锚点补全为 `N`-子集） |
| `TwoBoundedRead.lean` | `readVal` / `readVal_twoBoundedColor_mem`（齐次性 ⇒ 读回值属于 `A`） |
| `TwoBoundedExtract.lean` | `hitCount` / `hitCount_ge_half`（`s = |J| ≥ N/2`） |
| `TwoBoundedSupport.lean` | `binSupport_sum_valPattern` / `apInterval_index_unique` |
| `TwoBoundedMain.lean` | 主定理 `twoBounded_repCount_lower` + `card_filter_lt_image` + `pair_min_determines` |
| `CheckTwoBoundedMain.lean` | `Set.univ` 是 2-bounded 基（`f k = k+1`）的独立核验、具体实例、`#print axioms` |

公理核查（`#print axioms`，全部仅 `propext` / `Classical.choice` / `Quot.sound`）：

```
'ErdosTuran.twoBounded_repCount_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.twoBounded_basis_not_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.univ_isBoundedBy_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 三、证明结构（忠实对应 NS 2004 Proof of Theorem 2）

1. 取 `B = f N + 1`，等差指数列间隔 `B + 2`；有限 Ramsey 得齐次集 `Z`（基数 `nRow = (2N+2)(N+1)`）。
2. 公共颜色 `β`；`J = { i : β_i ≠ ∅ }` 为非空模式窗口集，`s = |J| ≥ N/2`（`hitCount_ge_half`）。
3. 每个 `j ∈ J` 放两个锚点 `anch false/true j`（相差 1 行），块内偏移 `≤ N-1`。
4. 每个选取向量 `σ : ℕ → Bool` 构造 `N`-子集 `Uσ`：`i ∈ J` 落在锚点行（由 `σ` 决定真假），`i ∉ J` 落在同块填充行；行号布局保证 `rk σ` 严格递增，故升序枚举按位置 `i` 对齐。
5. 齐次性 ⇒ `readVal β (Uσ σ) = X σ ∈ A`；且 `X σ + X σ̄ = m` 与 `σ` 无关（逐位互补，和恒等）。
6. `σ ↦ X σ` 单射（不同 `σ` 给出落在不同锚点窗口的支撑位）、`X σ ≠ X σ̄`；于是 `{min(X σ, X σ̄)}` 有 `2^{s-1}` 个元素，且每个都给出 `m` 的一个不同无序对 ⇒ `r_A(m) ≥ 2^{s-1}`。

### 四、本轮踩过的 Lean 陷阱（可复用的经验）

1. **`σ` 的索引类型必须从 `Fin s → Bool` 改成 `ℕ → Bool`**：`σ ⟨jx i, _⟩` 中的依赖证明项会让 `rw` 的 motive 失配（`jx (idx j)` 被抽象后证明项不匹配）。改成 `ℕ → Bool` 后 `σ (jx i)` 无依赖证明，`rw` 的 motive 恒类型正确。
2. **`Finset.sum_add_distrib` 的模式 `f x + g x` 不是 Miller 模式**，高阶匹配会失败（`rw` 静默改写错误一侧）。解法：把求和项先 `set` 成具名局部量（`g1 … g4`），再用 `exact (Finset.sum_add_distrib (s := …) (f := g1) (g := g2)).symm`（`set` 产生的定义可展开，`have` 不可展开）。
3. **`by omega` 在 Pi 类型的 statement 内部看不到箭头前提**：Lean 4 在 `∀ x, P → body` 的 `body` 里开 tactic block 时，前提 `P` 不在局部上下文中。必须把前提写成显式参数（`∀ (hj : …), …`）或把证明放进 proof body。
4. **`have h : T := e` 的 `T` 不透明**（局部假设不在 `isDefEq` 中展开）；`set` 才产生可展开定义。因此 `show` 需要穿透 `Xv`、`m` 等绑定时，`set` 与 `have` 行为不同。
5. **`congrFun h x` 对局部 `set` 定义的函数会产生 eta 展开**（`(fun τ => σOf τ) τ`），使后续 `rw` 找不到模式。解法：对假设显式标注类型（`have h1 : σOf τ j = σOf τ' j := congrFun h j`）。
6. **omega 对 `Nat.sub` 截断减法只支持单向**：`1 ≤ s → s - 1 + 1 = s`、`j < s - 1 → j + 1 < s` 均可用，但反方向 `j + 1 < s → j < s - 1` 不可靠；改用 `Fin (s-1)` 的 `j.isLt` 直接给出上界。
7. **`Finset.mem_filter.mpr` 的第一分量是 `a ∈ Finset.range (m+1)`**，omega 无法处理 Finset 成员判定；必须 `refine Finset.mem_range.mpr (by omega)` 先转成线性不等式。
8. **乘积原子**：行号公式里的 `2 * j * (N+1)` 与 `2 * N * (N+1)` 在 omega 眼里是两个无关原子；必须显式给出 `Nat.mul_le_mul_right (N+1) …` 把二者对齐（`hrowA` / `hrowB` / `hblk`）。

### 五、诚实标注

- **Erdős–Turán 猜想本身仍未证明、未证伪**，主定理 `erdos_turan_additive_basis` 仍是全库唯一的 `sorry`，整体分类仍为 `PARTIAL`。
- 本轮证明的是 **NS 2004 的一个充分条件**（2-bounded ⇒ ET 性质），不是猜想本身；猜想要求的是「任意渐近基」，本轮尚未把结构条件弱化到「表示函数有界」。
- NS 2004 原文已下载核对（`/tmp/ns2004.pdf`，Acta Arith. **115(3)** (2004), **245–254**，Zbl 1062.11008）；Theorem 2 与本仓库形式化陈述逐项对应，系数 `2^{N/h-1}` 在 `h = 2` 时即 `2^{N/2-1}`。


---

## 第三十四轮（2027-01-01）：NS 2004 Theorem 3（划分版，`d = 2, h = 2`）完整形式化（零 sorry）

### 一、成果

新增 3 个 Lean 模块（2 个主体 + 1 个 Check），把

> Nešetřil–Serra, *The Erdős–Turán property for a class of bases*,
> Acta Arith. **115(3)** (2004), 245–254，**Theorem 3**

在 `d = 2, h = 2` 情形的**完整形式**搬进 Lean 核：

```lean
theorem twoBounded_partition_some_part_ET {A : Set ℕ} {f : ℕ → ℕ} {r : ℕ} (hr : 0 < r)
    (parts : Fin r → Set ℕ) (hcover : ∀ a ∈ A, ∃ i : Fin r, a ∈ parts i)
    (h2f : IsBoundedBy A f) :
    ∃ (i : Fin r), ¬ IsBounded (parts i)
```

即 **NS 2004 Theorem 3**：若 `A` 是 2-bounded 基且 `A = A₁ ∪ … ∪ A_r` 是有限划分，
则**某个部分** `A_i` 的表示函数无界（具二阶 Erdős–Turán 性质）。

本轮的技术关键是把第三十三轮的证明主体**泛化为带标签版本**：

```lean
theorem twoBounded_tagged_repCount_lower {A : Set ℕ} {f : ℕ → ℕ} {Tag : Type}
    [Fintype Tag] [DecidableEq Tag] (h2f : IsBoundedBy A f) (N : ℕ) (hN : 2 ≤ N)
    (P : Tag → Set ℕ) (tag : ℕ → Tag) (htag : ∀ a ∈ A, a ∈ P (tag a)) :
    ∃ (t : Tag) (m s : ℕ), N ≤ 2 * s ∧ 2 ^ (s - 1) ≤ repCount (P t) m
```

标签坐标正是 NS 原文 Proof of Theorem 3 的 `α(n)`：着色变为 `c₀(S(n)) = (c(S(n)); α(n))`，
齐次性保证**所有**被读回的元素落在同一块 `P (tag ·)` 中，于是 `m` 的 `2^(s-1)` 个表示
其两个加数**同在 `A_α`**。

### 二、模块清单（均零 sorry、公理仅标准三条）

| 模块 | 内容 |
|---|---|
| `TwoBoundedTagged.lean` | `card_filter_lt_image` / `pair_min_determines`（自 `TwoBoundedMain` 迁入）、`taggedColTotal` / `taggedColTotal_eq`（带标签着色）、主定理 `twoBounded_tagged_repCount_lower` |
| `TwoBoundedMain.lean`（改写为薄推论层） | `twoBounded_repCount_lower`（**API 与陈述不变**）、`twoBounded_repCount_ge_two_pow`（论文精确形式 `2^(N/2-1)`）、`IsBoundedBy_isAsymptoticBasis` |
| `TwoBoundedPartition.lean` | `partIndex` / `partIndex_mem`（覆盖 → 块索引 = `α(n)`）、`twoBounded_partition_repCount_lower`、**`twoBounded_partition_some_part_ET`（NS 2004 Theorem 3）**、`twoBounded_partition_repCount_ge_two_pow` |
| `CheckTwoBoundedPartition.lean` | `univ_isBoundedBy_succ`、`univ_cover_even_odd`、`univ_partition_some_part_ET`（偶/奇二分实例）、10 条 `#print axioms` |

公理核查（`#print axioms`，全部仅 `propext` / `Classical.choice` / `Quot.sound`）：

```
'ErdosTuran.twoBounded_tagged_repCount_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.twoBounded_repCount_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.twoBounded_repCount_ge_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.IsBoundedBy_isAsymptoticBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.twoBounded_partition_repCount_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.twoBounded_partition_some_part_ET' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.twoBounded_partition_repCount_ge_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.partIndex_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.univ_partition_some_part_ET' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.twoBounded_basis_not_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 三、证明结构（忠实对应 NS 2004 Proof of Theorem 3）

1. **标签化着色**：`taggedColTotal h2f tag N B R hB U = (twoBoundedColor …, tag (colorA …))`，
   颜色类型从 `ColorType N B` 扩为 `ColorType N B × Tag`。
2. **有限 Ramsey**：`finiteRamsey_fintype N (ColorType N B × Tag) nRow` 给出齐次集，
   齐次性同时锁定窗口模式与标签（`hcolσ`）。
3. **读回值落块**：`readVal_twoBoundedColor` 给出读回值 = `colorA`；齐次性给出
   `tag (colorA …) = β.2`；覆盖假设给出 `colorA … ∈ P β.2` ⇒ `X σ ∈ P β.2`。
4. **计数**：与第三十三轮完全同构（锚点/填充行布局 → `X σ + X σ̄ = m` → `2^(s-1)` 个不同无序对），
   只是无序对落在 `P β.2` 中 ⇒ `2^(s-1) ≤ repCount (P β.2) m`。
5. **抽屉原理（反证形式）**：若每块 `parts i` 都有界，取统一上界
   `M = (univ : Finset (Fin r)).sup Mi`；取 `N = 2*(M+2)` 则 `N/2 - 1 = M+1`，
   于是 `2^(M+1) ≤ repCount (parts i) m ≤ M`，与 `M < 2^(M+1)` 矛盾。

### 四、本轮踩过的 Lean 陷阱（可复用的经验）

1. **`if` 分支在目标里不会自动归约**：把 `if hU : U.card = N then … else …` 放进 `def` 后，
   `rw [taggedColTotal_eq …]` 这类**显式引理**是唯一可靠的化简途径（`rw [partIndex]` 后 `simp only [dif_pos ha]`
   会报「does not change the goal」，因为 `dif` 分支已随 `rw` 展开）。应把化简写成引理再 `rw`。
2. **`congrArg Prod.fst` 拿不到内层坐标**：需要 `p.1.2`（模式）或 `p.2`（标签）时，
   必须 `congrArg (fun p : ColorType N B × Tag => p.1.2) h`，再 `rw` 展开被函子应用的项。
3. **`rw` 的方向要与目标匹配**：`hread : readVal … = colorA …` 要把 `Xv σ` 换成 `readVal …` 需 `rw [← hreadX σ]`；
   把 `P β.2` 换成 `P (tag …)` 需 `rw [← htag']`（`htag'` 方向是 `tag … = β.2`）。
4. **omega 无法比较 `2^x` 的大小关系**：`2^(M+1) ≤ M` 与 `M < 2^(M+1)` 之间的矛盾**不能**交给 omega
   （两个幂是无关原子）；必须显式给出 `Nat.lt_two_pow_self` 与 `Nat.pow_le_pow_right` 再用 `le_trans` 组合。
5. **`Nat.lt_two_pow_self` 的 `n` 是隐式参数**：写 `Nat.lt_two_pow_self (M : ℕ)` 会报「Function expected」；
   应写 `have h1 : M < 2 ^ M := Nat.lt_two_pow_self`（由期望类型推断 `n`）。
6. **`Nat.mul_div_cancel` 需要正确的乘法顺序**：`N / 2 = M + 2`（`N = 2*(M+2)`）用
   `rw [hNdef, ← Nat.mul_comm (M + 2) 2, Nat.mul_div_cancel (M + 2) (by omega)]`；直接 `omega` 对
   `2 * (M+2) / 2` 的归一化不可靠。
7. **`min_le_max` 的参数是隐式的**：`min_le_max x y` 报「Function expected」；应写 `min_le_max`
   （由期望类型推断 `a b`）。
8. **`classical` 是必需的**：涉及 `Set` 成员判定（`a ∈ A`）与 `DecidablePred`（`repCount` 的过滤器）时，
   `classical` 必须放在**定理体首行**（而不是 `def` 内部），否则 `Finset.card_pos.mpr` 找不到判定实例。

### 五、诚实标注

- **Erdős–Turán 猜想本身仍未证明、未证伪**，主定理 `erdos_turan_additive_basis` 仍是全库唯一的 `sorry`，
  整体分类仍为 `PARTIAL`。
- 本轮证明的是 **NS 2004 Theorem 3 的一个充分条件**（2-bounded 基的有限划分 ⇒ 某块具 ET 性质），
  不是猜想本身；且**比原文更弱**——只需覆盖、不需各块互斥。
- NS 2004 原文 Proof of Theorem 3 已逐句核对（`/tmp/ns2004.txt`，Acta Arith. **115(3)** (2004), **245–254**）；
  原文用「无穷多个 `N` 取同一 `α(N)`」的抽屉原理，本仓库用等价的反证形式（统一上界 vs `2^(N/2-1) → ∞`）。
- 计数口径：原文 `r_A` 为有序对计数，本仓库 `repCount` 为无序对计数；原文「different expressions」
  即无序对，故本仓库形式化的是原文结论的无序版本（更细粒度），与原文相容。

---

## 第三十五轮（2027-01-01）：NS 2008 Theorem 4.1 / Corollary 4.2 完整形式化（零 sorry）

### 一、成果

新增 3 个 Lean 模块（2 个主体 + 1 个 Check），把

> Nešetřil–Serra, *On a conjecture of Erdős and Turán for additive basis*,
> J. Number Theory **122** (2008), 891–898，**Theorem 4.1** 与 **Corollary 4.2**

的完整形式搬进 Lean 核：

```lean
theorem twoBounded_hilbertCube {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ (s : ℕ) (h0 : ℕ) (h : Fin s → ℕ),
      N ≤ 2 * s ∧ HilbertCube A s h0 h ∧ CubeNondegenerate h0 h

theorem twoBounded_hilbertCube_unbounded {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f) :
    ¬ IsBounded A
```

前者即 **Theorem 4.1**（任何 2-bounded 基含任意大的 Hilbert 立方），
后者即 **Corollary 4.2**（2-bounded 加法基满足 ET 猜想）。

### 二、本轮的结构性洞见

第三十四轮骨架里的**锚点对** `(anch false j, anch true j)`：

* 携带**同一模式** `β.1.2 (idx j)`（`anch` 只改行号、不改模式）；
* 却落在**两个不同窗口**（`anch false j < anch true j` ⇒ `apF B L (anch false j) < apF B L (anch true j)`）。

这与 NS 2008 §4 的配对 `(a_{2i-1}, a_{2i})`（同模式、异窗口）**完全同构**。
因此 **Theorem 4.1 的结论可由已有骨架廉价推出**，无需重做 NS 2008 那套独立的超图 Ramsey 论证。

### 三、模块清单（均零 sorry、公理仅标准三条）

| 模块 | 行数 | 内容 |
|---|---|---|
| `TwoBoundedPairs.lean`（新） | 676 | 「配对构造」骨架 `twoBounded_pairs_exists`（含新增合取项 `∀ j, u j < v j`）、`card_filter_lt_image`、`pair_min_determines` |
| `TwoBoundedTagged.lean`（**改写为薄层**） | 691 → 137 | `import ErdosTuran.TwoBoundedPairs`；只保留 NS 2004 Proof of Theorem 2 的最后一步「由选取向量族计数」。**对外 API 一字未改** |
| `TwoBoundedCube.lean`（新） | 249 | `selVec` / `selVec_eq_true_iff` / `selVec_inj`、`sum_filter_v` / `sum_filter_u` / `sum_selVec`、**`cubeElem_eq_sum_selVec`**、**`twoBounded_hilbertCube`（Thm 4.1）**、**`twoBounded_hilbertCube_unbounded`（Cor 4.2）** |
| `TwoBoundedSetup.lean`（增补） | +13 | `valPattern_lt`：同一非空模式在更大窗口读出的值严格更大 |
| `CheckTwoBoundedCube.lean`（新） | 121 | 16 条 `#print axioms` 核查 + 具体实例 |

公理核查（`#print axioms`，全部仅 `propext` / `Classical.choice` / `Quot.sound`）：

```
'ErdosTuran.selVec_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.selVec_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.sum_filter_v' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.sum_filter_u' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.sum_selVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.cubeElem_eq_sum_selVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.twoBounded_hilbertCube' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.twoBounded_hilbertCube_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.twoBounded_pairs_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.twoBounded_tagged_repCount_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.twoBounded_repCount_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.twoBounded_partition_some_part_ET' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.valPattern_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.univ_has_large_hilbertCube' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.univ_hilbertCube_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.univ_not_bounded_by_2004' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 四、证明结构

1. **骨架增强**：`twoBounded_pairs_exists` 新增合取项 `∀ j, u j < v j`。
   证明链：`anch false j < anch true j`（`zemb.lt_iff_lt` + `Fin.lt_def`）
   ⇒ `apF B L (anch false j) < apF B L (anch true j)`（`apF_strictMono`）
   ⇒ `valPattern B (apF …(anch false j)) p < valPattern B (apF …(anch true j)) p`（`valPattern_lt`，
   需 `p ≠ ∅`，由 `hmemJ (idx j)` 给）。
2. **选择向量编码**：`selVec s J n = decide (n < s ∧ (∃ j : Fin s, j.val = n ∧ j ∈ J))`；
   `selVec_eq_true_iff` 给出 `selVec s J (j:ℕ) = true ↔ j ∈ J`；`selVec_inj` 给出单射性。
3. **求和拆分**：`sum_filter_v` / `sum_filter_u` 用 `Finset.sum_filter` 处理
   `∑ (if j ∈ J then v j else 0)` 与 `∑ (if j ∈ J then 0 else u j)`；
   `sum_selVec` 合并为 `J.sum v + (univ \ J).sum u`。
4. **核心恒等式** `cubeElem_eq_sum_selVec`：
   `∑_j u j = J.sum u + (univ\J).sum u`（`Finset.sum_union` + `Disjoint`）；
   `J.sum u + J.sum (fun j => v j - u j) = J.sum v`（逐点 `Nat.add_sub_of_le`）。
5. **HilbertCube**：`HilbertCube A s h0 h` 由 `S (selVec s J) ∈ A` 得到（`hmem`）。
6. **CubeNondegenerate**：由骨架单射性 `hinj` + `selVec_inj` 得到。
7. **ET 结论**：`repCount_ge_two_pow_pred_of_hilbertCube` + `hM (cubeCenter h0 h)` + `M < 2^(s-1)` 矛盾。

### 五、本轮踩过的 Lean 陷阱（可复用的经验）

1. **`Bool` 条件下的 `if` 与 Prop 条件下的 `if` 是两套语法**：`if σ (j:ℕ) then v j else u j` 中
   `σ (j:ℕ) : Bool`，展开后的条件是 `if σ ↑j = true then …`，
   故 `simp only [if_true]` **不适用**（报「simp made no progress」）；
   必须 `cases hσ : σ (j:ℕ) with | false => simp [hσ] | true => simp [hσ]`。
2. **`rw` 对 `∀`-形式的引理只重写第一个匹配实例**：`hXv : ∀ σ, Xv σ = …`，
   `rw [hXv]` 只改第一个；要同时改两个必须显式实例化：`rw [hXv σ, hXv (fun j => !(σ j))] at h1`。
3. **`decide_eq_true_eq` 是等式不是等价**：`decide_eq_true_eq : (decide p = true) = p`，
   用 `rw`（而非 `exact`）把 `decide p = true` 化简为 `p`。
4. **`Finset.sum_congr` 的第二个参数形状**：`∀ x ∈ s₂, f x = g x`，
   需写成 `fun j _ => hpoint j`，不能直接传 `∀ j, …`。
5. **`Finset.sum_filter` 的方向**：`∑ a ∈ s with p a, f a = ∑ a ∈ s, if p a then f a else 0`，
   要把左边换成右边需 `rw [← Finset.sum_filter p f]`。
6. **`Finset.sum_union` 的方向与直觉相反**：`∑ x ∈ s₁ ∪ s₂, f x = ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x`。
7. **`Bool.false_toNat` / `Bool.true_toNat` 不存在**：正确名字是 `Bool.toNat_false` / `Bool.toNat_true`。
8. **`Finset.sum_subset` 的前两个参数是隐式的**：`s₁ ⊆ s₂ → (∀ x ∈ s₂, x ∉ s₁ → f x = 0) → s₁.sum f = s₂.sum f`，
   写成 `Finset.sum_subset s₁ s₂ h f` 会报类型不匹配，应写 `Finset.sum_subset h f`。
9. **`Nat.pow_le_pow_right` 的假设是 `n > 0`**（不是 `1 ≤ n`，虽等价）；
   `Nat.pow_le_pow_left` 是**底数**比较（`n ≤ m → n^i ≤ m^i`），与直觉相反，易误用。

### 六、构建与核查

```
FASTBUILD OK: compiled 84 modules in 187s
source files: 84
theorem/lemma: 384
sorry:  lean/ErdosTuran/AdditiveBasis.lean:434  (唯一，仍是主猜想)
axiom: NONE
```

## 第三十六轮（2027-01-01）：NS 2008 Corollary 4.3 完整形式化（零 sorry）——机制、ET 结论与密度等式

### 一、成果

新增 4 个 Lean 模块（3 个主体 + 1 个 Check），把

> Nešetřil–Serra, *On a conjecture of Erdős and Turán for additive basis*,
> J. Number Theory **122** (2008), 891–898，**Corollary 4.3**

从「机制引用」升级为「完整形式化」。NS 原文：

> **Corollary 4.3.** For every `ε > 0` there is a set `X ⊂ ℕ` with `X(n) > n^{1−ε}`
> such that every additive basis `A ⊂ X` is 2–bounded. In particular `A` verifies
> the ET–Conjecture.

三个组成部分全部进核：

1. **机制部分**（`SparseBlock.lean`）：稀疏块集合 `X_l = {x : 位 l·m (m ≥ 1) 全为 0}` 中
   任意两数之和满足 `|S(x) ∪ S(y)| ≤ l·|S(x+y)|`（**精确界，无 `+l` 余项**），
   从而 `X_l` 的每个加法基是 2-bounded（界函数 `f(k) = l·k`）；
2. **结论部分**（`SparseBlockET.lean`）：由第三十五轮的
   `twoBounded_hilbertCube_unbounded`（NS 2008 Cor 4.2）直接得
   `X_l` 的每个加法基满足 ET 猜想结论（表示函数无界）；
3. **密度部分**（`SparseBlockDensity.lean`，整数形式）：
   `|X_l ∩ [0, 2^k)| = 2^{k − ⌊(k−1)/l⌋}`，
   取 `l > ⌈1/ε⌉` 即 NS 原文的 `X(n) > n^{1−ε}`（整数计数形式，
   避免引入实数幂仍完全机器可核验）。

### 二、核心定理（全部零 sorry、公理仅标准三条）

```lean
-- SparseBlock.lean
theorem support_block_le {l x y : ℕ} (hx : SparseBlock l x) (hy : SparseBlock l y)
    (hl : 0 < l) :
    (Finset.equivBitIndices x ∪ Finset.equivBitIndices y).card
      ≤ l * (Finset.equivBitIndices (x + y)).card

theorem sparseBlock_isBoundedBy {l : ℕ} (hl : 0 < l) {A : Set ℕ}
    (hA : ∀ a ∈ A, SparseBlock l a)
    (hBasis : ∀ n : ℕ, ∃ x ∈ A, ∃ y ∈ A, n = x + y) :
    IsBoundedBy A (fun k => l * k)

-- SparseBlockET.lean
theorem sparseBlock_ET {l : ℕ} (hl : 0 < l) {A : Set ℕ}
    (hA : ∀ a ∈ A, SparseBlock l a) (hBasis : ∀ n, ∃ x ∈ A, ∃ y ∈ A, n = x + y) :
    ¬ IsBounded A

-- SparseBlockDensity.lean
theorem sparseBlock_density {l k : ℕ} (hl : 0 < l) :
    ((Finset.range (2 ^ k)).filter (fun x => SparseBlock l x)).card
      = 2 ^ (k - (k - 1) / l)
```

### 三、证明结构

1. **块传递**（`blockIdx` / `blockI` / `carry_one_gives_bit` / `support_block_gives_bit`）：
   位区间按块 `I_m = [l·m+1, l·(m+1)]`（m ≥ 0）划分，每块末端 `l·(m+1)`
   在 `X_l` 成员中强制为零；和数进位链的最大元论证给出
   「`S(x) ∪ S(y)` 的每个非空块在 `S(x+y)` 中必有元素」。
2. **精确计数**（`card_filter_one_le_of_block` / `support_block_le`）：
   非空块一一对应（`Finset.card_biUnion` + `PairwiseDisjoint`），
   每块至多 `l−1` 个自由位，故 `|S(x)∪S(y)| ≤ 1 + (l−1)·|S(x+y)| ≤ l·|S(x+y)|`。
3. **ET 结论**（`isBasis_exists_repr` + `sparseBlock_ET`）：
   `IsBasis A → ∀ n, ∃ x ∈ A, ∃ y ∈ A, n = x + y`（`Finset.card_pos.mp`），
   接上第三十五轮 `twoBounded_hilbertCube_unbounded`。
4. **密度**（`forbiddenBits` / `freeBits` / `binSupport_sum_two_pow`）：
   禁止位恰 `⌊(k−1)/l⌋` 个（`m ↦ l·m` 在 `[1, ⌊(k−1)/l⌋]` 上单射，
   `Nat.eq_of_mul_eq_mul_left` + `Finset.card_image_of_injOn`）；
   自由位幂集经 `S ↦ ∑_{i∈S} 2^i` 双向单射，两侧基数相等。

### 四、机器核验的具体实例（`CheckSparseBlock.lean`）

* `0 ∈ X_2`、`1 ∈ X_2`、`4 ∉ X_2`（`bitAt 4 2 = 1`，decide 级核验）；
* `|X_2 ∩ [0, 8)| = 4`（`X_2 ∩ [0,8) = {0,1,2,3}`）与 `|X_2 ∩ [0,16)| = 8`；
* 12 条 `#print axioms` 全部仅 `[propext, Classical.choice, Quot.sound]`。

### 五、本轮踩过的 Lean 陷阱（可复用的经验）

1. **`simp only [hFdef, Finset.mem_filter]` 的隐形深度展开**：`hFdef` 是
   `set F := freeBits l k with hFdef` 的局部等式，仅用 `hFdef` 重写后
   `freeBits` 仍不透明，`Finset.mem_filter` 匹配失败，simp 的 dsimp 组件会把
   `t ∈ F` 一路展开到 `List.Mem t (List.filter (fun b => decide (…)) (List.range k))`
   底层形式，后续 `.2` 投影与 `⟨…⟩` 匿名构造器全部失效。
   **修复**：先 `rw [hFdef]`，再 `simp only [freeBits, Finset.mem_filter]`
   （与文件中已验证的 `simp only [freeBits, forbiddenBits, Finset.mem_filter]` 模式一致）。
2. **`Finset.mem_range` 是 iff 不是 defeq**：`x ∈ Finset.range (2^k)` 不能直接喂给
   期望 `x < 2^k` 的参数，需 `Finset.mem_range.mp hxmem.1` 显式转换。
3. **`convert h using 1` 对 Nat 字面量自动 defeq 消解**：`2^3` 与 `8`、
   `2^(3-2/2)` 与 `4` 被 convert 的 defeq 检查直接 unify，不产生侧目标，
   其后的 `decide` 报「No goals to be solved」——多余步骤要删。
4. **悬空 doc comment 的又一形态**：`/-- … -/` 后跟另一个 doc comment（而非声明）
   报 `unexpected token '/--'; expected 'lemma'`；说明性文字应改用 `-- …` 行注释。
5. **`push_neg` 已 deprecated**：新写法是 `push Not at hcon`（本库已换用）。

### 六、构建与核查

```
FASTBUILD OK: compiled 88 modules in 210s
source files: 88
theorem/lemma: 408
sorry:  lean/ErdosTuran/AdditiveBasis.lean:434  (唯一，仍是主猜想)
axiom: NONE
```

公理核查（本轮新增 12 条 `#print axioms`，全部仅标准三条）：

```
'ErdosTuran.carry_one_gives_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.support_block_gives_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.blockI_part_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.card_filter_one_le_of_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.support_block_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.sparseBlock_isBoundedBy' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.isBasis_exists_repr' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.sparseBlock_ET' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.sparseBlock_ET_of_isBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.card_freeBits_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.card_forbiddenBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTuran.sparseBlock_density' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 第三十七轮（2027-01-01）：密度下界的完整整数形式——D‑G 收官（零 sorry）

### 一、成果

新增 2 个 Lean 模块（`SparseBlockCount.lean` 54 行 + `CheckSparseBlockCount.lean` 50 行），
把第三十六轮 `sparseBlock_density`（仅 `n = 2^k` 处的精确计数）扩展到**所有** `n ≥ 1`：

```lean
theorem sparseBlock_count_lower {l : ℕ} (hl : 0 < l) {n : ℕ} (hn : 0 < n) :
    2 ^ (Nat.log2 n - Nat.log2 n / l)
      ≤ ((Finset.range n).filter (fun x => SparseBlock l x)).card
```

即 `|X_l ∩ [0, n)| ≥ 2^{K − ⌊K/l⌋}`（`K = ⌊log₂ n⌋`）——NS 2008 原文结尾
「By choosing `l > ⌈1/ε⌉` we have `X(n) ≥ 2^{x−x/l} > 2^{x(1−ε)} = n^{1−ε}`
where `x = log₂ n`」的**整数版本**，无需实数幂。

### 二、证明结构（13 行主体）

1. `2^K ≤ n`（`Nat.log2_self_le`，Lean 4 core `Init/Data/Nat/Lemmas.lean:1388`）；
2. `[0, 2^K) ⊆ [0, n)`（`Finset.mem_range` 逐点 + omega）；
3. filter 单调 + 基数单调（`Finset.filter_subset_filter` + `Finset.card_le_card`）；
4. `sparseBlock_density (k := K)` 给 `n = 2^K` 处的精确值 `2^{K − (K−1)/l}`；
5. `(K−1)/l ≤ K/l`（`Nat.div_le_div_right` + `Nat.sub_le`）⟹ 幂单调
   （`Nat.pow_le_pow_right`）⟹ omega 组装。

### 三、机器核验的具体实例（`CheckSparseBlockCount.lean`）

* `n = 5, l = 2`：`K = 2`，下界 `2^{2−1} = 2 ≤ |X_2 ∩ [0,5)| = 4`；
* `n = 1, l = 2`：`K = 0`，下界 `2^0 = 1 ≤ |X_2 ∩ [0,1)| = 1`；
* `n = 16, l = 2`：`K = 4`，下界 `2^{4−2} = 4 ≤ |X_2 ∩ [0,16)| = 8`；
* `#print axioms`：仅 `[propext, Classical.choice, Quot.sound]`。

### 四、本轮踩过的 Lean 陷阱（可复用的经验）

1. **`open Classical in` 必须覆盖 statement**：theorem 的 statement 里
   `Finset.filter (fun x => SparseBlock l x)` 需要 `DecidablePred` 实例；
   `classical` tactic 只在 proof body 生效，statement 的 elaboration 在其之前——
   必须 `open Classical in` 放在 doc comment 之前作用于整个声明
   （与第三十六轮 `SparseBlockDensity.lean` 的教训一致，本轮一开始又忘了一次）。
2. **`Nat.log2_spec` 不在 core**：core 提供的是 `Nat.log2_self_le (h : n ≠ 0) :
   2 ^ n.log2 ≤ n` 与 `Nat.lt_log2_self : n < 2 ^ (n.log2 + 1)`
   （`Init/Data/Nat/Lemmas.lean`）；Mathlib 的 `Nat.log2_spec` 名字不可用。
3. **`Nat.log2` 的具体值可 `decide`**：`Nat.log2 5 = 2`、`Nat.log2 16 = 4`
   均可 kernel 归约（WF 递归 4 步以内），`by decide` 直接闭合。
4. **`omega` 对 `x / y`（y 非字面量）整项抽象为原子**：`(K−1)/l ≤ K/l` 作为
   原子不等式参与线性推理，无需展开除法——这正是能 omega 组装
   `K − K/l ≤ K − (K−1)/l` 的原因。

### 五、构建与核查

```
FASTBUILD OK: compiled 90 modules in 191s
source files: 90
theorem/lemma: 409
sorry:  lean/ErdosTuran/AdditiveBasis.lean:434  (唯一，仍是主猜想)
axiom: NONE
```

---

## 第三十八轮：NS 2008 Cor 4.3 的 `d`-进推广（`SparseBlockD.lean` + `CheckSparseBlockD.lean`，零 sorry）

### 一、目标与成果

NS 2008 综述 §4 在 Corollary 4.3 证明结尾注明：

> The proof of Theorem 4.1 easily extends to `d`-adic expansions with `d ≥ 2`.

本轮把第三十六轮的二进制机制**逐字平移**到任意底数 `d ≥ 2`：

* **基础层**：`dDigit d x i = x / d^i % d`（`d`-进位系数）、
  `dSupp`（`d`-进支撑）、`carryD`（`d`-进加法进位，`d ≥ 2` 时仍 0/1）、
  截断恒等式 `div_add_div_add_carryD`（`x/d^m + y/d^m + carryD m = (x+y)/d^m`）
  与逐位加法恒等式 `carryD_add_eq`（`dx + dy + c = dDigit(x+y) + d·carryD(m+1)`）；
* **机制层**：`SparseBlockD d l x`（位置 `l·m`（`m ≥ 1`）系数全零）、
  块传递 `carry_one_gives_bit_d` / `support_block_gives_bit_d`、
  **精确界** `support_block_le_d : |S_d(x) ∪ S_d(y)| ≤ l·|S_d(x+y)|`；
* **`d`-进 2-bounded**：`IsBoundedByD`（以 `dSupp` 表述）与
  `sparseBlockD_isBoundedBy : IsBoundedByD d A (fun k => l * k)`；
* **具体实例**（`CheckSparseBlockD.lean`）：`d = 3, l = 2` 时 `4 = 11₃`、`5 = 12₃`
  是成员而 `9 = 100₃` 不是；`S₃(4) = {0,1}`、`S₃(9) = {2}`（decide 数值决定）；
  计数实例 `|S₃(4) ∪ S₃(5)| = 2 ≤ 2·1`。

### 二、诚实边界（重要）

* `IsBoundedByD`（`d`-进支撑）与 `IsBoundedBy`（二进制支撑 `binSupport`）
  是**不同谓词**：同一集合可在一种进制下 2-bounded 而在另一种进制下没有
  相应已证界。NS 2008 原文的 `d`-进推广即按 `d`-进支撑解释 2-bounded。
* 把 `IsBoundedByD` 连接到 Erdős–Turán 结论需要将 `TwoBounded*` 模块链
  （`twoBounded_pairs_exists` → `twoBounded_hilbertCube` →
  `twoBounded_hilbertCube_unbounded`）的支撑概念参数化——**后续工作**；
  二进制情形的完整连接已由第三十六轮 `SparseBlockET.lean` 机器核验。
* `dSupp` 非空性（`hKpos`）直接由 `dSupp_nonempty` 给出，**无需**二进制版的
  支撑求和恒等式 `Σ 2^i = x`；`d`-进的支撑求和恒等式
  `x = Σ_{i∈S_d(x)} d^i`（`d`-进密度精确计数的核心引理）留作后续（D-H 方向）。

### 三、证明结构

* **块分解复用**：`blockIdx` / `blockI` / `blockI_part_card_le` /
  `card_filter_one_le_of_block` / `aux_split` 进制无关，从 `SparseBlock.lean`
  直接复用；`dSupp` 替代 `equivBitIndices`、`mem_dSupp_iff` 替代
  `mem_binSupport_iff`。
* **进位链逐字同构**：末端情形（`s₁ = l·(m+1)` 两位系数皆 0、进位 1
  迫使结果系数为 1）与非末端情形（结果系数为 0 时进位传到 `s₁+1`，
  与块内「进位 = 1」最大性矛盾）与二进制版完全同构。
* **变量乘积的显式桥接**：二进制版中「位和与进位的整除推理」由 omega 内建
  （`2` 是 numeral，可除）；`d` 是变量时 omega 把 `d·c` 当不透明原子，
  无法除法消去——新增两条显式代数引理：
  * `dcarry_terminal : r + d·c' = 1 → d ≥ 2 → c' ≤ 1 → r = 1 ∧ c' = 0`；
  * `dcarry_no_bit : dx+dy+c = d·c' → 1 ≤ dx+dy+c → c' ≤ 1 → c' = 1 ∧ dx+dy+c = d`。
* **截断恒等式归纳步的原子化**（本轮最重的战术工程）：
  1. `hmod`（模引理）：`mod_add_mod2` 显式引理处理 `% d`（变量模，omega 不支持）；
  2. `hdm`（除法桥）：`hSdef`（`carryD(m+1) = S/d`，rfl）+ `Nat.div_add_mod`
     + `hmod` 组装 `d·carryD(m+1) + 位(x+y) = 位和`；
  3. `rw [hx, hy, hxy] at ih` 展开 `div_d_pow_succ`；
  4. **8 个 `generalize` 把全部原子化为纯 fvar**（`A B Z C DX DY BXY CM`），
     `clear` 全部泛化假设——omega 只见线性原子；
  5. `key : d·A + d·B + d·C = d·Z`（由 ih 与 hdm 的**原子线性组合**，
     omega 胜任——`h1 + hdm` 相加即得）；`refine Nat.eq_of_mul_eq_mul_left
     hpos ?_` + `rw [Nat.mul_add, Nat.mul_add]` 显式消去变量因子 `d`。

### 四、本轮踩过的 Lean 陷阱（可复用的经验）

1. **omega 将「变量 × 变量」乘积整项抽象为原子**（`d * P` 是一个原子）：
   * 可行：纯原子线性推理（`d·A + d·B + d·C = d·Z` 型组合）omega 胜任；
   * 不可行：从 `d·C = S` 推 `C = 1` 型**除法消去**——omega 不知原子
     `d·C` 与 `d`、`C` 的多项式语义，必须用 `Nat.eq_of_mul_eq_mul_left`
     显式消去（先把目标改写为 `d·LHS = d·RHS` 形状，注意 `rw [Nat.mul_add]`
     两次分配三层和）。
2. **`refine Nat.eq_of_mul_eq_mul_left (by omega) ?_` 会失败**：
   `by omega` 面对目标 `0 < ?a`（metavariable 未定）无法证——必须先
   `have hpos : 0 < d := by omega` 再 `refine ... hpos ?_`。
3. **结合括号不是 defeq**：`d*A + (d*B + d*C)` 与 `d*A + d*B + d*C`
   （左结合） syntactic 不同，`Nat.add_assoc` 非 rfl——`have` 注解必须
   与目标结合形状完全一致，或统一交给 omega。
4. **omega 不深入 application 内部化简**：`dDigit 3 9 (2 * 1)` 与
   `dDigit 3 9 2` 是**不同原子**（尽管 `2*1` defeq `2`）——需要显式
   `have h1 : dDigit 3 9 2 = 0 := h 1 (by omega)`（defeq 注解归一）。
5. **`generalize` 必须用纯 fvar**：`set` 引入带 body 的 fvar 会被 omega
   展开 body 污染（第三十六轮已踩过，本轮再次确认）；
   `generalize h : e = x at h1 h2 ⊢` 的多位置语法可靠，泛化后 `clear`
   全部 `h` 假设让 omega 只见纯线性原子。
6. **`% d`（变量模）omega 不支持**：须显式引理（`mod_add_mod2`）；
   `/ d`（变量除数）同理——除法语义必须通过显式 rfl 桥
   （`hSdef : carryD(m+1) = S/d := rfl`）与 `Nat.div_add_mod` 组装。
7. **`Nat.pow_le_pow_right (hn : 1 ≤ n) (hij : i ≤ j)`**：core 签名
   第一个参数是底数非零；具体数值 `3 ^ 2 = 9` omega 可 eval（literal pow），
   但 `3 ^ (2 * m)` 是原子。
8. **`have hle := carryD_le_one hd t` 的隐参合成失败**（第三十六轮已踩过，
   本轮又忘了一次）：递归 def 的隐参 `x y` 从 hd 推不出——必须显式类型注解
   `have hle : carryD d x y t ≤ 1 := carryD_le_one hd t`。
9. **`intro` 数量要数清**：`Set.mem_ofPred_eq` 展开后 `SparseBlockD d l 0`
   的 `∀ m, 1 ≤ m → ...` 只有 `intro m _` 两个 binder。

### 五、构建与核查

```
FASTBUILD OK: compiled 92 modules in 190s
source files: 92
theorem/lemma: 433
sorry:  lean/ErdosTuran/AdditiveBasis.lean:434  (唯一，仍是主猜想)
axiom: NONE
```

`CheckSparseBlockD.lean` 的 11 条 `#print axioms` 全部仅
`[propext, Classical.choice, Quot.sound]`。

---

## 第三十九轮：`d`-进密度精确计数（`SparseBlockDensityD.lean` + `CheckSparseBlockDensityD.lean`，零 sorry）——D‑H 收官

### 一、目标与成果

把第三十六轮二进制密度引擎 `sparseBlock_density`
（`|X_l ∩ [0,2^k)| = 2^{k−⌊(k−1)/l⌋}`）平移到任意底数 `d ≥ 2`：

* **主定理** `sparseBlockD_density`：`|X_{d,l} ∩ [0,d^k)| = d^{k−⌊(k−1)/l⌋}`
  （`d ≥ 2`、`l ≥ 1`、任意 `k ≥ 0`）——NS 2008 原文密度论证
  `X(n) ≥ 2^{x−x/l}` 的 `d`-进精确整数形式；
* **辅助引理 5 条**：`div_mul_cancel`（`a·e/e = a`，夹逼自证，零 axiom）、
  `div_mul_add_lt`（`(a·e+u)/e = a`）、`dDigit_add_d_pow_of_ne`（平移引理：
  加 `c·d^j` 不改变第 `i ≠ j` 位系数）、`sparseBlockD_of_lt`
  （`x < d^l ⟹ 成员`）、`div_eq_of_eq_mul`（`j = l·m ⟹ j/l = m`）；
* **证明结构（递归乘积双射，比二进制版的双集合单射省力）**：
  * `k = 0`：`range 1` filter 恰 `{0}`，card `1 = d^0`；
  * 强制零位步（`k−1 = l·m`）：`[d^j, d^{j+1}) ∩ X_{d,l} = ∅`
    （位 `j` 系数非零），filter 集合相等，card 不变；
  * 自由位步（`j` 非 `l·m` 型）：`X_{d,l} ∩ [0,d·d^j)` 恰是
    `(c, u) ↦ c·d^j + u` 在 `range d ×ˢ X_j` 上的像——平移引理双向、
    除法引理单射、`Finset.card_product` 给 `card(k) = d·card(k−1)`；
  * 指数递归：强制位步 `⌊(k−1)/l⌋ = m`、`⌊(k−2)/l⌋ = m−1`（指数不变）；
    自由位步 `j/l = (j−1)/l`（指数加一）。
* **与二进制版的结构差异**：二进制用支撑求和恒等式
  `Σ_{i∈S(x)} 2^i = x` 与支撑提取构造双射；`d`-进系数非二元，
  支撑求和不还原原数——改用递归计数，**完全避开系数唯一性引理**。

### 二、证明要点

* **平移引理** `dDigit_add_d_pow_of_ne`：`i < j` 时
  `c·d^j = d^i·(c·d^{j−i})`（`pow_add` 重排），
  `(d^i·w + u)/d^i = w + u/d^i`（`Nat.mul_add_div`，除数在前），
  `% d` 吸收 `d` 的倍数（`add_mul_mod_self_right`，先 `add_comm`）；
  `i > j` 时两侧截断系数皆 0（`c·d^j + u < d^{j+1} ≤ d^i`，
  其中 `(c+1)·d^j ≤ d·d^j` 由 `succ_mul` 展开 + `mul_le_mul`）。
* **乘积单射**：`c·d^j + u = c'·d^j + u'`（`u,u' < d^j`）两边除以 `d^j`
  得 `c = c'`（`div_mul_add_lt`），再 omega 线性得 `u = u'`；
* **hinq**：`j` 非 `l·m` 型 ⟹ `j % l ≠ 0`（否则 `j = l·(j/l)` 且
  `j/l ≥ 1` 反证）⟹ `(j−1)/l = j/l`（`j%l ≥ 1` 由 `Nat.pos_of_ne_zero`）；
* **Check 数值实例**（`d=3, l=2`）：`k=0..4` 时 card `1, 3, 9, 9, 27`
  （= `3^{1,2,2,3}`，指数 `k−⌊(k−1)/2⌋`）；`4 = 11₃`、`5 = 12₃` 成员而
  `9 = 100₃` 不是（位 2 = 2·1 系数 1）。

### 三、本轮踩过的 Lean 陷阱（可复用）

1. **`Nat.pow_succ` 的声明形状是 `a ^ b.succ`**：`rw [Nat.pow_succ]` 的
   keyed matching 对目标中的 `a ^ (b + 1)` **失败**（head 是 HAdd）——
   必须 `have hps : d ^ (q + 1) = d ^ q * d := Nat.pow_succ d q`
   （defeq 赋值，`q+1` defeq `q.succ`）后再 `rw [hps]`；
   对偶地 `Nat.mul_succ` 同形。
2. **`rw [h]` 的重复替换灾难**：`rw [← hms]` 把目标中**所有**模式实例
   （包括 RHS 内嵌套的）替换——`m → m−1+1` 会把 `l*(m−1)` 变成
   `l*(m−1+1−1)`——用 `conv_lhs => rw [...]` 限定重写范围，或改用
   `calc` 显式推导。
3. **omega 对变量除法/取模 atom 不施加非负约束**（纯黑盒可取"负"）：
   `j / l = 0` 从 `j / l < 1` 推不出（反例 `j/l = −5`）——须显式
   `have hnn : 0 ≤ j / l := Nat.zero_le _`；`j % l ≠ 0 → 0 < j % l`
   须 `Nat.pos_of_ne_zero`；乘积 `l * m ≥ 1`（`l,m ≥ 1`）omega 不知，
   需 `Nat.mul_pos`。
4. **数学方向要在纸上验一遍**：`h1 : j−1 ≤ l*(m−1)` 在 `l ≥ 2` 时
   **为假**（正确方向是 `(j−1)/l < m ⟺ j−1 < m*l`）——omega 报反例
   时先手算数学真假再修 tactic。
5. **`rw [hmj]` 方向**：`hmj : j = l*m`，目标 `dDigit d x j = 0` 要变
   `dDigit d x (l*m)` 用 `rw [hmj]`（正向），`rw [← hmj]` 找 `l*m`
   会失败。
6. **`Finset.mem_filter.mp` 返回的分量是 mem 形状**（`x ∈ range n`），
   omega 与下游引理需要 `<` 形状——显式 `Finset.mem_range.mp` 转换。
7. **`rintro ⟨p, hp, hpx⟩` 对 `x ∈ image` 目标失败**（whnf 到
   Quot.lift 层）——用 `intro hx; obtain ⟨p, hp, hpx⟩ :=
   Finset.mem_image.mp hx`。
8. **rw 链中的递归替换**：`rw [key1, key2, hEq']` 在 key1/key2 的 RHS
   含模式子项时会嵌套展开——改用 `calc c = ... := key1; _ = ... := hEq2;
   _ = c' := key2.symm` 全显式。
9. **`have` 的 statement 里 `DecidablePred` 实例**：`SparseBlockD` 的
   filter 需要 `open Classical in`（statement 层面固定实例），
   Check 文件的目标 statement 同理。

### 四、构建与核查

```
FASTBUILD OK: compiled 94 modules in 190s
source files: 94
theorem/lemma: 439
sorry:  lean/ErdosTuran/AdditiveBasis.lean:434  (唯一，仍是主猜想)
axiom: NONE
```

`CheckSparseBlockDensityD.lean` 的 5 条 `#print axioms` 全部仅
`[propext, Classical.choice, Quot.sound]`
（`div_mul_cancel` 零 axiom 依赖——纯构造证明）。
