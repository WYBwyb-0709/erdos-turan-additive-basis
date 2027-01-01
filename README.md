# Erdős–Turán 加法基猜想：形式化、证明尝试与计算实验

> 自主数学研究 Agent 的攻坚记录。**结论归类：`PARTIAL`**——猜想仍未证明、未证伪。
> 红色底线：没有 Lean 编译通过的定理，一律不声称"已证明"。

## 猜想

设 $A\subseteq\mathbb N_0$，$r_A(n)=\#\{(a,a'):a,a'\in A,\ a\le a',\ a+a'=n\}$（无序、允许 $a=a'$）。
若存在 $N_0$ 使所有 $n\ge N_0$ 有 $r_A(n)\ge1$，称 $A$ 为二阶渐近加法基。
**猜想（Erdős–Turán, 1941）**：此时 $r_A$ 必无界，即 $\limsup_{n\to\infty}r_A(n)=\infty$。

状态核查结论：**OPEN**（erdosproblems.com 条目 **#28**，`status="open"`）。详见 [`status.md`](status.md)。

## 目录

| 路径 | 内容 |
|---|---|
| [`FINAL.md`](FINAL.md) | 最终报告与结论归类 |
| [`DIRECTION.md`](DIRECTION.md) | 第三十一轮方向可行性判定（为何停止逐 M 数值前沿、转向结构性定理）+ 第三十二轮 M3 进展 + 第三十三轮 NS 2004 定理 2（2-bounded ⇒ ET 性质）完整形式化 + 第三十四轮 NS 2004 定理 3（划分版）完整形式化 + 第三十五轮 NS 2008 定理 4.1（2-bounded ⇒ 任意大 Hilbert 立方）与到 ET 结论的第二条独立路线完整形式化 |
| [`env.md`](env.md) | 阶段 0 环境与权限探测、资源决策 |
| [`status.md`](status.md) | 状态核查（OPEN + 依据） |
| [`literature.md`](literature.md) | 已知结果地图与障碍清单（逐条带 DOI） |
| [`proof_attempts.md`](proof_attempts.md) | 五条主攻方向的尝试、失败点与精确障碍 |
| [`adversary.md`](adversary.md) | 独立对抗复核（0 致命 / 2 中等 / 3 轻微，均已修正） |
| [`lean/`](lean/) | Lean 4 形式化代码 + 编译日志（56 个形式化模块 + 38 个验证文件，共 94 个源文件）。**439 条 `theorem`/`lemma` 真证声明 + 1 个 sorry（仅主定理）+ 零自定义数学 axiom**；全库已消除 `import Mathlib`（均改为精确最小导入）。文献地图清单 100% 形式化，新增 BCC Lemma 2.6/3.1 前缀剪枝骨架、GoodFinset 3 280/300/320 纯内核真证、精确阈值 N(3)=324、Moser 唯一表示基（`Moser.lean`：`∀ n, ∃! (x,y) ∈ A², n = x + 2y`），第三十二轮结构性定理 `HilbertCube.lean`（非退化 Hilbert 立方 ⇒ ET 性质）与 `FiniteRamsey.lean`（有限 k-子集超图 Ramsey 的 k=1、k=2 完整真证），第三十三轮 **Nešetřil–Serra 2004 Theorem 2（d=2, h=2）的完整定量形式化**（`TwoBoundedMain.lean`：`twoBounded_repCount_lower`：2-bounded 渐近基 ⇒ `r_A(m) ≥ 2^{N/2-1}` 无界），第三十四轮 **NS 2004 Theorem 3（划分版，`d=2,h=2`）的完整形式化**（`TwoBoundedPartition.lean`：`twoBounded_partition_some_part_ET`：有限划分的某一块必具二阶 ET 性质），第三十五轮 **Nešetřil–Serra 2008 Theorem 4.1 与 Corollary 4.2 的完整形式化**（`TwoBoundedCube.lean`：`twoBounded_hilbertCube`：2-bounded 基含任意大的非退化 Hilbert 立方；`twoBounded_hilbertCube_unbounded`：**不经无序对计数**的第二条 ET 路线），第三十六轮 **Nešetřil–Serra 2008 Corollary 4.3 的完整形式化**（`SparseBlock.lean`：稀疏块集合 `X_l = {x : 位 l·m (m≥1) 全零}` 的每个加法基都是 2-bounded，精确界 `support_block_le`：`|S(x)∪S(y)| ≤ l·|S(x+y)|`；`SparseBlockET.lean`：`X_l` 的每个基满足 ET 结论；`SparseBlockDensity.lean`：`|X_l ∩ [0,2^k)| = 2^{k−⌊(k−1)/l⌋}`——NS 2008 §4 全部三个可形式化陈述至此均为机器核验真证）；第三十八轮 **NS 2008 Corollary 4.3 的 `d`-进推广**（`SparseBlockD.lean`：NS 原文「The proof of Theorem 4.1 easily extends to `d`-adic expansions with `d ≥ 2`」——`dDigit`/`carryD`/`dSupp` 基础层、精确界 `support_block_le_d : |S_d(x)∪S_d(y)| ≤ l·|S_d(x+y)|`、`IsBoundedByD`（`d`-进 2-bounded）与 `sparseBlockD_isBoundedBy`，块分解计数框架进制无关直接复用；`CheckSparseBlockD.lean`：`d = 3, l = 2` 数值实例）；第三十九轮 **`d`-进密度精确计数**（`SparseBlockDensityD.lean`：`sparseBlockD_density : |X_{d,l} ∩ [0,d^k)| = d^{k−⌊(k−1)/l⌋}`——递归乘积双射（强制零位步计数不变、自由位步计数乘 `d`），平移引理 `dDigit_add_d_pow_of_ne`，完全避开系数唯一性；`CheckSparseBlockDensityD.lean`：`d = 3, l = 2` 时 `|X_{3,2} ∩ [0,d^k)|` 在 `k=0..4` 为 `1,3,9,9,27`）。加速方案见 [`lean/fastbuild.sh`](lean/fastbuild.sh) 与 `lean/BUILD_LOG.md` 第三十一/三十二/三十三/三十四/三十五/三十六/三十七/三十八/三十九轮 |
| [`experiments/`](experiments/) | Rust 计算实验（代码、参数、日志、结果、复现命令） |

## 形式化（`lean/`）

Lean 4.36.0 + mathlib4 v4.36.0。`AdditiveBasis.lean` **编译通过**，唯一 warning 是主定理的 `sorry`：

- 定义：`repCount`（无序）、`repCountOrdered`（有序）、`diagCount`（对角）、
  `IsAsymptoticBasis`、`IsBasis`、`IsBounded`。
- **真证引理（无 sorry）13 条**，包括：
  - 无序/有序不等式：`repCount_le_ordered`、`repCountOrdered_le_two_mul_repCount`；
  - **精确恒等式** `ordered_add_diag_eq_two_mul`（R+diag=2r，Slo/Seq/Shi 三分 + 对合双射）；
  - `diagCount_le_one`、强不等式 `two_mul_repCount_sub_one_le_ordered`（2r−1≤R）；
  - **Erdős–Turán 奇偶性定理** `repCountOrdered_odd_even`（奇数 n 时 R=2r）；
  - 有界性等价、单调性、有限改动 `repCount_union_le_add_card`、
    `asymptotic_basis_bounded_to_basis`（闭合渐近基→基接口）；
  - 具体基无界性 `repCount_univ`、`univ_isBasis_and_unbounded`。
- 精确等式与奇偶性另经 8 项 `#eval` 数值交叉验证（全 true）。
- 主定理 `erdos_turan_additive_basis` 以 `sorry` 陈述——**猜想未证明**。

**第四轮新增 `Koenig.lean`（226 行，零 sorry）——D1 归约完整机器检验：**
- `conjecture_iff_finite_threshold`：**猜想成立 ⟺ (∀M)(∃N)(∀F⊆[0,N]) `GoodFinset M N F → False`**，
  即精确归约为有限可判定命题（用 mathlib 现成 Kőnig 引理真证，非新数学）。
- `finiteReduction_to_bounded_basis`、`bounded_basis_to_finite_hypothesis`（等价的两个方向）。
- `CheckKoenig.lean` 的 `#eval` 确认有限判据与 Rust/SAT 实验一致。
**第五轮新增 `Rho.lean`——ρ 函数与经典文献对接：**
- `rhoVal(N)`（文献 Grekos et al. 2003 的 ρ 函数）、`rhoVal_spec`、`rhoVal_le`；
- `goodFinset_to_ord` / `goodFinsetOrd_to_unord`（无序/有序表示数桥接）；
- **`conjecture_iff_rho_unbounded`**：猜想 ⟺ ρ 无界（文献 (ETρ) 的精确形式化）。

**第六轮扩充 `Rho.lean`（182 行）——ρ 单调性（Grekos Lemma 1.2）：**
- `repCountOrdered_congr_on`、`goodFinsetOrd_restrict`、**`rhoVal_mono`**（N₁≤N₂ ⇒ ρ(N₁)≤ρ(N₂)）。
- `CheckRho.lean` 3 项 `#eval` 全 true（截断封闭的具体实例）。
**第七轮新增 `MixRadix.lean`（436 行，零 sorry）——Grekos Lemma 5.4 混合基数恒等式：**
- `mixRadix A B d = A + d*B` 的唯一分解；`sum_mod_case` 核心分岔；
- **`repPairs_mixRadix`**：r(A+d*B, dq+e)=r(A,e)·r(B,q)+r(A,d+e)·r(B,q−1)（有序表示数）；
- `CheckMixRadix.lean` 7 项 `#eval` 全 true。这是 Theorem 5.7 递归上界的基石（已知结果的独立形式化）。

**第八轮新增 `Theorem57.lean`（~250 行，零 sorry）——Theorem 5.7 递归上界（ρ 版本）：**
- `alphaOf P x = max_{n≤x}(r(P,n)+r(P,n+x+1))`、`alphaVal x = min_{P∈B(x)} alphaOf P x`；
- `rhoOf_mixRadix_le`（= Lemma 5.5(1)）、`isBasis_mixRadix`（= Lemma 5.6(1)，覆盖性）；
- **`theorem_5_7`**：`rhoVal(xy+x+y) ≤ alphaVal x · rhoVal y`；
- **`rho_three_mul_two`**：`rhoVal(3x+2) ≤ 2·rhoVal x`（论文 Remark 5.10 的 a=3 特例，α(2)=2）；
- `CheckTheorem57.lean` 8 项 `#eval` 全 true。

**第九轮新增 `Tau.lean`（~190 行，零 sorry）——Theorem 5.7 递归上界（τ 版本）：**
- 截断论证化解 ℕ∞ 障碍：P 覆盖 [0,x] ⇒ P∩[0,x] 仍覆盖且 s 不增 ⇒ τ 极小可由有限集达到；
- `sOf P = sup_{n≤2·sup P} r(P,n)`（有限集上确界）、`sOf_eq_rhoOf_two_mul`（s(P)=rho(P,2x)）；
- `sOf_mixRadix_le`（= Prop 5.6(3)/Lemma 5.5(2)）：`s(A+d*B) ≤ alphaOf A (d−1)·s(B)`；
- **`theorem_5_7_tau`**：`tauVal(xy+x+y) ≤ alphaVal x · tauVal y`；
- **`tau_three_mul_two`**：`tauVal(3x+2) ≤ 2·tauVal x`（Remark 5.10 τ 版本）；
- `CheckTau.lean` 9 项 `#eval` 全 true。Theorem 5.7 的 ρ 与 τ 两版本至此全部形式化。

**第十轮新增 `AlphaBounds.lean`（~230 行，零 sorry）——α 上界与 §5 推论族：**
- **Lemma 3.9**：τ(x)≤α(x)≤2τ(x)（逐点 s(P)≤α(P,x)≤ρ(P,x)+s(P)≤2s(P) 取 min）；
- **Lemma 5.1**：α(x)≤⌊(x+1)/2⌋+1（取 P=[0,⌊(x+1)/2⌋]，帐篷函数唯一分解）；
- **Cor 5.8/5.9**：ρ/τ(xy+x+y) ≤ 2τ(x)· 与 (⌊(x+1)/2⌋+1)· 两个上界；
- **Remark 5.10 一般形式**：a≥1 ⇒ (ρ/τ)(ax+a−1) ≤ (⌊a/2⌋+1)·(ρ/τ)(x)；
- **Cor 5.11**：a,b≥1 ⇒ (ρ/τ)(2ab−b−1) ≤ a·(ρ/τ)(b−1)；
- `CheckAlphaBounds.lean` 9 项 `#eval` 全 true。论文 §5 的 Theorem 5.7 及全部 5 类推论均形式化完毕。

**第十一轮新增 `LimitEquiv.lean`（~170 行，零 sorry）+ `Theorem69.lean`（~130 行，零 sorry、零 axiom）——§3/§6 极限链：**
- **Lemma 3.3**：ρ(x)≤τ(x)≤ρ(2x)（截断保持基 `isBasisFinset_restrict` + 上确界单调）；
- **Lemma 3.2**：τ 单调；**Cor 3.4**：ρ 有界⟺τ 有界⟺猜想为假（(ETτ)）；
- **Theorem 6.9**：在 ℕ∞ 框架定义 `IsBasisInf`/`sInf`/`lambdaUB`，以 Lemma 1.3 截断骨架
  `rhoVal_le_sInf_of_basis` 真证 Λ≥6；
- ρ(70)=6 原由 `experiments/sat_rho_ordered.py` 三求解器复现（K=5 UNSAT、K=6 SAT）并以 axiom 接入；
  **第十三轮起 `NativeRho70.lean` 用逐位 DFS + `native_decide` 在 Lean 内核真证，axiom 已消除**；
- `CheckLimitEquiv.lean` 6 项 `#eval` 全 true。

**第十二/十三轮新增 `CardLowerBound.lean`（~200 行，Lemma 3.15 元素数下界，零 sorry 零 axiom）
+ `NativeRho70.lean`（~200 行，ρ(70)≥6 去公理化，零 sorry 零 axiom）
+ `CheckCardLowerBound.lean`/`CheckNativeRho70.lean`。**

**第十四轮新增 `Sigma.lean`（~410 行，σ 函数 + Lemma 3.16/Cor 3.17，零 sorry 零 axiom）
+ `CheckSigma.lean`。**

**第十五轮新增 `Prop615.lean`（Lemma 6.11–6.14 + Proposition 6.15，零 sorry 零 axiom，9 条真证）
+ `RhoSmall.lean`（ρ(5)=2/ρ(6)=3 + τ(5)≥3 具体化，零 sorry 零 axiom，10 条真证）
+ `CheckProp615.lean`/`CheckRhoSmall.lean`。**

**第十六轮新增 `RhoBreaks.lean`（Grekos §6.4 值表全部断点 ρ(5)=2/ρ(6)=3/ρ(13)=4/ρ(56)=5/ρ(70)=6
的内核真证，带剪枝 DFS + native_decide，零 sorry 零 axiom，10 条真证）
+ `CheckRhoBreaks.lean`。** 至此文献地图清单 **100% 形式化完毕**。

**第十七轮新增 `Sparsity.lean`（有界表示集稀疏性 |A∩[0,N]|²≤2M(2N+1) + 正下密度集表示无界，
零 sorry 零 axiom，4 条真证，文献清单之外的经典结构定理）+ `CheckSparsity.lean`。**

**第十八轮新增 `BasisLowerBound.lean`（主定理同一对象上的首个非平凡无条件下界：任意二阶基存在
n≤70 使 repCount≥3，故 M≤2 的基与唯一表示基不可能，零 sorry 零 axiom，5 条真证）
+ `CheckBasisLowerBound.lean`。** 把 Theorem 6.9 的有序 sup≥6 转成无序完整定理。

**第十九轮新增 `OddLevels.lean`（Li–Zhang 2026 Prop 1 的初等有限骨架：R 奇⇒diag=1⇒n=2k∧k∈A，
奇层⊆{2k}，|奇层|²≤2M(2N+1)，固定奇层 N_j 计数密度零，零 sorry 零 axiom，10 条真证）
+ `CheckOddLevels.lean`。** 把 2026 密度常数改进论文的核心组合内核用初等 Finset 论证形式化。

**第二十轮新增 `ETS1941.lean`（Erdős–Turán 1941 原始定理 / Dirac 初等奇偶证明：
渐近基的有序表示数不可能最终恒定；每个尾部同时含 R 奇点与 R 偶点，零 sorry 零 axiom，8 条真证）
+ `CheckETS1941.lean`。** 这是猜想史上第一个被证明的结果，仓库首次形式化；只排除"最终恒定"，
不等价于 sup=∞，故不证明/证伪猜想。

**第二十一轮新增 `Periodicity.lean`（Dirac 奇偶论证的完全推广：渐近基的有序表示数
不可能最终周期——奇周期用对角奇点/奇点偶性矛盾，偶周期用 A 的等差链正密度 vs 第17轮稀疏性；
零 sorry 零 axiom，10 条真证）+ `CheckPeriodicity.lean`。** 严格强于第20轮（T=1 特例），
仍只排除"最终周期"，有界非周期未排除，不证明/证伪猜想。

**第二十二轮新增 `AsymptoticSparsity.lean`（补上第17轮缺失的 Ω(√N) 下界：任意渐近基
含至少 √(N-N₀) 元素，映射 i↦witness 对到 F×F 的单射论证；与 bounded_sparsity 配对得
有界表示基计数恰好 Θ(√N)；零 sorry 零 axiom，6 条真证）+ `CheckAsymptoticSparsity.lean`。
** 刻画"稀疏"而非表示函数上确界，不证明/证伪猜想。

**第二十三轮新增 `NoLongAP.lean`（局部结构刻画：有界表示 by M ⟹ A 不含长度 2M+1、
公差 ≥1 的等差数列；等差链在 n=2a+2Md 给 M+1 个无序表示，与 r≤M 矛盾；
含连续块特例、IsBounded 统一链长上界、逆否、定量提取；零 sorry 零 axiom，7 条真证）
+ `CheckNoLongAP.lean`。** 补足"取值结构+全局稀疏"之外的局部维度，仍不证明/证伪猜想。

**第二十四轮新增 `LocalSparsity.lean`（稀疏性的局部化加强：任意窗口 |A∩[lo,lo+L]|²≤2M(2L+1)，
常数与 lo 无关；窗口求和恒等式 + 每项 ≤2M + 2L+1 项；推出模 q 算术类
#{k≤L:r+qk∈A}²≤2M(2qL+1)；lo=0 恢复第17轮全局界；零 sorry 零 axiom，5 条真证）
+ `CheckLocalSparsity.lean`。** 严格强于第17轮全局界，仍与覆盖下界 Ω(√L) 相容，不证明/证伪猜想。

**第二十五轮新增 `Syndetic.lean`（有界间隙 syndetic 集不可能表示有界：每个窗口 [n,n+g] 遇 A ⟹ r_A 无界；
核心 `syndetic_card_lower` 用 K+1 个不交窗口见证构造单射得线性下界 K+1≤|A∩[0,K(g+1)+g]|，
取 K=4M(g+1)+1 与 bounded_sparsity 的 √N 上界矛盾；逆否得有界表示集有任意长空隙；
零 sorry 零 axiom，5 条真证）+ `CheckSyndetic.lean`。** 与正下密度/周期/长等差刻画互补，不证明/证伪猜想。

**第二十六轮新增 `PeriodicSet.lean`（最终周期集结构刻画：∃N T>0 使 ∀n≥N (n∈A ↔ n+T∈A) ⟹ A 有限或 syndetic；
周期块 [N,N+T) 有元素则算术级数 r+kT⊆A 是 syndetic，接第25轮得表示无界；
强归纳证二分、Nat.find 取动点；零 sorry 零 axiom，7 条真证）+ `CheckPeriodicSet.lean`。**
与第21轮"表示函数不周期"互补（本轮刻画集合本身），不证明/证伪猜想。

**第二十七轮新增 `GapLocation.lean`（空隙定量定位：把第25轮空窗存在性加强为位置界——
若 ∀n r_A(n)≤M 则对每个 g 存在空窗起点 x≤(4M(g+1)+1)(g+1) 使 [x,x+g]∩A=∅；
反证+局部窗口见证单射计数+bounded_sparsity 矛盾；零 sorry 零 axiom，3 条真证）
+ `CheckGapLocation.lean`。** 是第25轮存在性结果的定量加强，不证明/证伪猜想。

- **第28轮 `EnumGrowth.lean`**（有界表示集的枚举增长下界，零 sorry 零 axiom，9 条真证 +
  `nthMem` def）：把稀疏性翻译成枚举视角——A 无限且 r_A≤M 时第 k 个元素 aₖ 满足
  (k+1)²≤2M(2aₖ+1)，即 aₖ≥((k+1)²−2M)/(4M)=Ω(k²)。`nthMem`（Nat.find 定义第 k 元素）、
  `nthMem_mem`/`nthMem_count`/`nthMem_strictMono`（枚举性质）、`nthMem_lower`/`_mul`/`_div`（增长下界）。
  `CheckEnumGrowth` 用 2 的幂集验证不等式全 true。** 是第17轮稀疏性的枚举视角重述，不证明/证伪猜想。

- **第29轮 `FiniteWitness.lean`**（König 有限接口显式大见证，纯内核 `decide` 真证，4 条真证 +
  `CheckFiniteWitness.lean`）：可计算判据 `goodBitsBool` 与可靠性 `goodBitsBool_true_imp_GoodFinset`，
  对 35 元素显式集内核真证 `GoodFinset 3 265`，对接 `conjecture_iff_finite_threshold` 得有限阈值 N(3)>265。
  计算侧 `sat_unordered_m3.py` 扫描 M=3 前沿 N=270/280/300 在 N≈270 触顶，未找到 UNSAT 断点。
  ** 是可行性下界而非 UNSAT 阈值，不证明/证伪猜想。

- **第30轮 `BCCPrefix.lean` + `Witness280/300/320.lean`**（BCC Lemma 2.6/3.1 前缀剪枝的形式化
  + 有限接口内核前沿推进，9+2+2+2 条真证 + `CheckBCCPrefix.lean`）：
  形式化 `bcc_first_zero_prunes`（首个零点 φ 限制扩展 γ≤φ）、`bcc_extension_le_two_mul_max`（γ≤2·max F+1）
  及无序/`GoodFinset` 对接版本；纯内核 `decide` 真证 `GoodFinset 3 280/300/320`，得 `N(3)>320`。
  计算侧 `experiments/bcc_enum.cpp` 独立复现 BCC Table 1（k=6：maxdeg=264、maxlen=35、
  |E(6)| 差 2/1.15e10）；`experiments/goodfinset_dfs.cpp` 用 Lemma 3.1 剪枝的精确 DFS
  比通用 SAT 快数个数量级（N=280 1.96s vs SAT 1923s），把可行前沿推到 N=320。
  ** 均为可行性下界与剪枝引理，不是 UNSAT 阈值，不证明/证伪猜想。

- **第31轮 `Moser.lean` + `CheckMoser.lean`**（方向转向后的首个结构性定理，11 条真证 +
  核验文件）：定义四进制 0/1 数字集 `MoserSet n := ∀ i, (n / 4^i) % 4 < 2`，证明
  `moser_exists` / `moser_unique` / `moser_unique_representation`：`∀ n, ∃! (x,y) ∈ A², n = x + 2y`
  （Moser 1962 机器检验）。它刻画「非对称 `x+2y` 允许唯一表示基，而对称 `x+y` 不允许」的分界线。
  同时完成精确二分 **`N(3) = 324`** 与编译链路加速（最小导入 + 缓存 LEAN_PATH + `fastbuild.sh`，
  单文件编译从分钟级降至 1–3 s）。`DIRECTION.md` 给出停止逐 M 数值前沿的四条依据。

- **第32轮 `HilbertCube.lean` + `FiniteRamsey.lean`**（M3 结构性路线两块真证落地，零 sorry）：
  `HilbertCube.lean` 把 Nešetřil–Serra §4 后半段与超图 Ramsey 解耦，证明值集合补集封闭
  `|V| ≤ R_A(cubeCenter) ≤ 2 r_A(cubeCenter)`，从而非退化 Hilbert 立方 ⇒ `r_A ≥ 2^(k-1)` 与
  `hilbertCube_unbounded`（含任意维非退化 Hilbert 立方 ⇒ `¬ IsBounded A`）；
  `FiniteRamsey.lean` 按 Erdős–Rado 初等归纳给出 `finiteRamsey_one`（k=1）、`focused_exists`
  与 `finiteRamsey_two`（k=2 图 Ramsey）完整真证。同时完成全库最小导入重构：**67 个源文件
  零 `import Mathlib`**，尾段 olean 全量加载瓶颈消除。尚未形式化一般 `k ≥ 3` Ramsey 与
  2-bounded 到 Ramsey 着色的对接；主定理仍是唯一 `sorry`。

**第三十三轮新增 10 个模块（`BinaryCarry` / `FiniteRamseyGeneral` / `TwoBoundedSetup` / `TwoBoundedColor` / `TwoBoundedRamsey` / `TwoBoundedFill` / `TwoBoundedRead` / `TwoBoundedExtract` / `TwoBoundedSupport` / `TwoBoundedMain`）+ `CheckTwoBoundedMain`，零 sorry——Nešetřil–Serra 2004 Theorem 2（d = 2, h = 2）完整形式化：**

- **主定理**（`TwoBoundedMain.lean`）：

  ```lean
  theorem twoBounded_repCount_lower {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
      (N : ℕ) (hN : 2 ≤ N) :
      ∃ m s : ℕ, N ≤ 2 * s ∧ 2 ^ (s - 1) ≤ repCount A m
  ```

  即：`A` 以 `f` 为 2-bounded（`∀ n, n = x + y`，`x, y ∈ A`，`|S(x) ∪ S(y)| ≤ f(|S(n)|)`，`S` 为二进制支撑）时，对每个 `N ≥ 2` 存在 `m` 使 `r_A(m) ≥ 2^{⌈N/2⌉-1}`。这正是 NS 2004 *Acta Arith.* 115.3 Theorem 2 在 `d = h = 2` 的定量形式（原文系数 `2^{N/h-1}`）。
- **推论**（`CheckTwoBoundedMain.lean`）：`twoBounded_basis_not_bounded`：2-bounded 渐近基的 `r_A` 无界（NS 2004 Theorem 2 的结论形式）。
- 证明忠实对应 NS 2004 Proof of Theorem 2：有限 Ramsey 齐次集 → 非空模式窗口集 `J`（`|J| ≥ N/2`）→ 锚点/填充行布局 → 齐次性读回 `X σ ∈ A` → 逐位互补给出与 `σ` 无关的和 `m` → 单射性给出 `2^{s-1}` 个不同无序对。
- `#print axioms` 核查：`twoBounded_repCount_lower`、`twoBounded_basis_not_bounded` 仅依赖 `propext` / `Classical.choice` / `Quot.sound`，**零 `sorry`、零自定义 axiom**。
- **诚实标注**：这是 NS 2004 的一个**充分条件**（2-bounded ⇒ ET 性质），**不是 Erdős–Turán 猜想本身**；主猜想仍 `OPEN`、分类仍 `PARTIAL`。

**第三十四轮新增 2 个模块（`TwoBoundedTagged` / `TwoBoundedPartition`）+ `CheckTwoBoundedPartition`，零 sorry——Nešetřil–Serra 2004 Theorem 3（划分版，d = 2, h = 2）完整形式化：**

- **技术前提（`TwoBoundedTagged.lean`）**：把第三十三轮的证明主体泛化为**带标签版本**，Ramsey 着色追加一个标签坐标（正是 NS 原文的 `α(n)`）：

  ```lean
  theorem twoBounded_tagged_repCount_lower {A : Set ℕ} {f : ℕ → ℕ} {Tag : Type}
      [Fintype Tag] [DecidableEq Tag] (h2f : IsBoundedBy A f) (N : ℕ) (hN : 2 ≤ N)
      (P : Tag → Set ℕ) (tag : ℕ → Tag) (htag : ∀ a ∈ A, a ∈ P (tag a)) :
      ∃ (t : Tag) (m s : ℕ), N ≤ 2 * s ∧ 2 ^ (s - 1) ≤ repCount (P t) m
  ```

  取 `Tag = Unit`、`P := fun _ => A` 即还原第三十三轮的 `twoBounded_repCount_lower`（API 不变）。
- **划分版主定理（`TwoBoundedPartition.lean`）**：

  ```lean
  theorem twoBounded_partition_some_part_ET {A : Set ℕ} {f : ℕ → ℕ} {r : ℕ} (hr : 0 < r)
      (parts : Fin r → Set ℕ) (hcover : ∀ a ∈ A, ∃ i : Fin r, a ∈ parts i)
      (h2f : IsBoundedBy A f) :
      ∃ (i : Fin r), ¬ IsBounded (parts i)
  ```

  即 **NS 2004 Theorem 3**：若 `A` 是 2-bounded 基且 `A = A₁ ∪ … ∪ A_r` 是有限划分，则**某一部分** `A_i` 的表示函数无界（具二阶 ET 性质）。
  机制忠实对应 NS 原文 Proof of Theorem 3：着色 `c₀(S(n)) = (c(S(n)); α(n))`，`α(n) = i` 当 `a₁ ∈ A_i`；齐次性保证所有被读回的元素落在同一块，于是 `m` 有 `2^{s-1}` 种「两个加数同在 `A_α`」的表示；再由「`A` 分成有限块 ⇒ 存在无穷多个 `N` 取同一 `α(N)`」得出某块无界（Lean 侧实现为反证法：若每块都有界则取统一上界 `M`，与 `2^{N/2-1} → ∞` 矛盾）。
- **论文精确形式**：`twoBounded_repCount_ge_two_pow`（`∃ m, 2^(N/2 - 1) ≤ repCount A m`，对应原文 `2^{N/h-1}`，`h = 2`）与 `twoBounded_partition_repCount_ge_two_pow`（划分版同款）。
- **冗余假设清理**：`IsBoundedBy_isAsymptoticBasis`：2-bounded 分解蕴含二阶渐近基（此前 `twoBounded_basis_not_bounded` 的渐近基假设是冗余的）。
- **具体实例（`CheckTwoBoundedPartition.lean`）**：`univ_partition_some_part_ET`——把 2-bounded 基 `Set.univ` 分成偶数集与奇数集，则至少有一块的表示函数无界。
- `#print axioms` 核查：上述 10 条声明全部仅依赖 `propext` / `Classical.choice` / `Quot.sound`，**零 `sorry`、零自定义 axiom**。

**第三十五轮新增 2 个模块（`TwoBoundedPairs` / `TwoBoundedCube`）+ `CheckTwoBoundedCube`，零 sorry——Nešetřil–Serra 2008 Theorem 4.1 / Corollary 4.2 的完整形式化，以及到 ET 结论的**第二条独立路线**：**

- **本轮的结构性洞见（非新数学）**：NS 2004 骨架里的锚点对 `(anch false j, anch true j)` **携带同一模式** `β.1.2 (idx j)` 却落在**两个不同窗口**——这与 NS 2008 §4 的配对 `(a_{2i-1}, a_{2i})`（同模式、异窗口）**完全同构**。因此 **NS 2008 Theorem 4.1 的结论可由已有的 NS 2004 机器骨架廉价推出**，不必重做 NS 2008 那套独立的超图 Ramsey 论证。
- **骨架增强（`TwoBoundedPairs.lean`，新）**：在 `twoBounded_pairs_exists` 的结论中新增合取项 `∀ j, u j < v j`；`TwoBoundedSetup.lean` 新增 `valPattern_lt`（同一非空模式在更大窗口读出的值严格更大）。

  ```lean
  theorem twoBounded_pairs_exists {A : Set ℕ} {f : ℕ → ℕ} {Tag : Type}
      [Fintype Tag] [DecidableEq Tag] (h2f : IsBoundedBy A f) (N : ℕ) (hN : 2 ≤ N)
      (P : Tag → Set ℕ) (tag : ℕ → Tag) (htag : ∀ a ∈ A, a ∈ P (tag a)) :
      ∃ (t : Tag) (s : ℕ) (u v : Fin s → ℕ) (m : ℕ),
        N ≤ 2 * s ∧
        (∀ σ : ℕ → Bool, (∑ j : Fin s, if σ (j : ℕ) then v j else u j) ∈ P t) ∧
        (∀ σ : ℕ → Bool, (∑ j : Fin s, if σ (j : ℕ) then v j else u j) +
          (∑ j : Fin s, if !(σ (j : ℕ)) then v j else u j) = m) ∧
        (∀ σ σ' : ℕ → Bool,
          (∑ j : Fin s, if σ (j : ℕ) then v j else u j) =
            (∑ j : Fin s, if σ' (j : ℕ) then v j else u j) →
          ∀ j : Fin s, σ (j : ℕ) = σ' (j : ℕ)) ∧
        (∀ j : Fin s, u j < v j)
  ```

- **重构（`TwoBoundedTagged.lean` → 薄层）**：691 行 → 137 行，`import ErdosTuran.TwoBoundedPairs`，只保留 NS 2004 Proof of Theorem 2 的最后一步「由选取向量族计数」。**对外 API 一字未改**，`TwoBoundedMain.lean` / `TwoBoundedPartition.lean` 无需改动即通过编译。
- **主定理（`TwoBoundedCube.lean`，新）**：

  ```lean
  theorem twoBounded_hilbertCube {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
      (N : ℕ) (hN : 2 ≤ N) :
      ∃ (s : ℕ) (h0 : ℕ) (h : Fin s → ℕ),
        N ≤ 2 * s ∧ HilbertCube A s h0 h ∧ CubeNondegenerate h0 h

  theorem twoBounded_hilbertCube_unbounded {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f) :
      ¬ IsBounded A
  ```

  前者即 **NS 2008 Theorem 4.1**（任何 2-bounded 基含任意大的 Hilbert 立方）；
  后者即 **NS 2008 Corollary 4.2**（2-bounded 加法基满足 ET 猜想）。
  构造：`h0 := ∑_j u j`、`h j := v j - u j`；核心恒等式

  ```lean
  lemma cubeElem_eq_sum_selVec {s : ℕ} (u v : Fin s → ℕ) (J : Finset (Fin s))
      (huv : ∀ j : Fin s, u j ≤ v j) :
      cubeElem (∑ j : Fin s, u j) (fun j => v j - u j) J
        = ∑ j : Fin s, if selVec s J (j : ℕ) then v j else u j
  ```

  把子集 `J ⊆ [0,s)` 编码为选择向量 `selVec`，其和恰是骨架的元素族 `S σ`；
  `HilbertCube A s h0 h` 由 `S (selVec s J) ∈ A` 得到，非退化性 `CubeNondegenerate` 由骨架单射性经 `selVec_inj` 得到。
- **第二条独立路线**：R1（第三十三/三十四轮）走「2-bounded ⇒ 锚点对 ⇒ `2^(s-1)` 个无序对 ⇒ `repCount` 无界」（NS 2004 路线）；R2（本轮）走「2-bounded ⇒ 锚点对 ⇒ Hilbert 立方 ⇒ 立方值集合在 `v ↦ n−v` 下封闭 ⇒ `repCount` 无界」（NS 2008 路线），末端直接复用 `HilbertCube.lean` 的 `repCount_ge_two_pow_pred_of_hilbertCube`，**完全不经过无序对计数**。
- **具体实例（`CheckTwoBoundedCube.lean`）**：`univ_has_large_hilbertCube`（`Set.univ` 含维数 ≥ 4 的非退化 Hilbert 立方）、`univ_hilbertCube_unbounded` 与 `univ_not_bounded_by_2004`（两条路线结论一致）、`selVec` 的 4 项具体计算、`cubeElem_eq_sum_selVec` 的具体验证。
- `#print axioms` 核查：16 条声明全部仅依赖 `propext` / `Classical.choice` / `Quot.sound`，**零 `sorry`、零自定义 axiom**。全库 **84 源文件 / 384 条真证声明 / 唯一 `sorry` 仍是主猜想 `AdditiveBasis.lean:434` / 零自定义 axiom**。
- **诚实标注**：这仍是 NS 2004 的**充分条件**（2-bounded + 有限划分 ⇒ 某块 ET），**不是 Erdős–Turán 猜想本身**；主猜想仍 `OPEN`、分类仍 `PARTIAL`。

**第三十六轮（2027-01-01）：NS 2008 Corollary 4.3 的完整形式化（零 sorry）。** 新增 4 个模块（`SparseBlock` / `SparseBlockET` / `SparseBlockDensity` / `CheckSparseBlock`，共 890 行）：

- **机制部分**（`SparseBlock.lean`）：稀疏块集合 `X_l = {x : 二进制位 l·m (m ≥ 1) 全为 0}`；**精确界 `support_block_le`：`x, y ∈ X_l ⇒ |S(x) ∪ S(y)| ≤ l·|S(x+y)|`**（块传递：位块 `I_m = [l·m+1, l·(m+1)]` 两两不交，每块末端强制为零 ⇒ 每块至多 `l−1` 个自由位；非空块经进位链最大元在 `S(x+y)` 中必有元素）；**`sparseBlock_isBoundedBy`：`X_l` 的每个加法基都是 2-bounded（界函数 `f(k) = l·k`）**。
- **结论部分**（`SparseBlockET.lean`）：**`sparseBlock_ET`：`X_l` 的每个加法基满足 Erdős–Turán 猜想的结论（表示函数无界）**——末端直接复用第三十五轮的 `twoBounded_hilbertCube_unbounded`（NS 2008 Corollary 4.2）。
- **密度部分**（`SparseBlockDensity.lean`，整数形式）：**`sparseBlock_density`：`|X_l ∩ [0, 2^k)| = 2^{k − ⌊(k−1)/l⌋}`**（禁止位恰 `⌊(k−1)/l⌋` 个，`m ↦ l·m` 在 `[1, ⌊(k−1)/l⌋]` 上单射；自由位幂集经 `S ↦ ∑_{i∈S} 2^i` 双向单射）。取 `l > ⌈1/ε⌉` 即 NS 原文的 `X(n) > n^{1−ε}`（在 `n = 2^k` 处等价的整数计数形式）。
- **具体实例（`CheckSparseBlock.lean`）**：`0, 1 ∈ X_2`、`4 ∉ X_2`（`bitAt 4 2 = 1`）、`|X_2 ∩ [0,8)| = 4`（`X_2 ∩ [0,8) = {0,1,2,3}`）、`|X_2 ∩ [0,16)| = 8`。
- `#print axioms` 核查：12 条声明全部仅依赖 `propext` / `Classical.choice` / `Quot.sound`，**零 `sorry`、零自定义 axiom**。全库 **88 源文件 / 408 条真证声明 / 唯一 `sorry` 仍是主猜想 `AdditiveBasis.lean:434` / 零自定义 axiom**。
- **诚实标注**：这仍是 NS 2008 的**文献已知结果**的**独立形式化**（对每个 `ε > 0` 存在大密度集合 `X`，其上的每个基都满足 ET 结论——正面构造），**不是新的数学定理，也不是 Erdős–Turán 猜想本身**；主猜想仍 `OPEN`、分类仍 `PARTIAL`。至此 NS 2008 综述 §4 的全部三个可形式化陈述（Theorem 4.1 / Corollary 4.2 / Corollary 4.3）均为机器核验真证。

**第三十七轮（2027-01-01）：密度下界的完整整数形式——D‑G 收官（零 sorry）。** 新增 2 个模块（`SparseBlockCount` / `CheckSparseBlockCount`，共 104 行）：

- **`sparseBlock_count_lower`**：对**所有** `n ≥ 1`（不再限于 `n = 2^k`），`|X_l ∩ [0, n)| ≥ 2^{K − ⌊K/l⌋}`（`K = ⌊log₂ n⌋`）——NS 2008 原文结尾 `X(n) ≥ 2^{x−x/l} > 2^{x(1−ε)} = n^{1−ε}`（`x = log₂ n`）的**整数版本**，无需实数幂。证明 13 行：`2^K ≤ n`（core `Nat.log2_self_le`）⟹ `[0,2^K) ⊆ [0,n)` ⟹ filter 单调 ⟹ 接第三十六轮 `sparseBlock_density (k := K)` 的精确值 ⟹ `(K−1)/l ≤ K/l`（`Nat.div_le_div_right`）⟹ 幂单调。
- **具体实例（`CheckSparseBlockCount.lean`）**：`n = 5, l = 2`：下界 2 ≤ `|X_2 ∩ [0,5)| = 4`；`n = 1`：下界 1 ≤ 1；`n = 16`：下界 4 ≤ 8（`Nat.log2` 的值经 kernel `decide`）。
- `#print axioms` 核查：仅 `propext` / `Classical.choice` / `Quot.sound`，**零 `sorry`、零自定义 axiom**。全库 **90 源文件 / 409 条真证声明 / 唯一 `sorry` 仍是主猜想 `AdditiveBasis.lean:434` / 零自定义 axiom**。
- **诚实标注**：文献已知结果的**整数形式化**，**不是新数学**；NS 2008 §4 至此在本仓库范围内**全部形式化完毕**。主猜想仍 `OPEN`、分类仍 `PARTIAL`。

**第三十九轮（2027-01-01）：`d`-进密度精确计数——D‑H 收官（零 sorry）。** 新增 2 个模块（`SparseBlockDensityD` / `CheckSparseBlockDensityD`，共 492 行）：

- **主定理**：`sparseBlockD_density : |X_{d,l} ∩ [0,d^k)| = d^{k−⌊(k−1)/l⌋}`（`d ≥ 2`、`l ≥ 1`、任意 `k ≥ 0`）——NS 2008 原文密度论证 `X(n) ≥ 2^{x−x/l}` 的 `d`-进精确整数形式，第三十六轮二进制 `sparseBlock_density` 的同构平移。
- **证明结构（递归乘积双射）**：强制零位步（`k−1 = l·m`）`[d^{k−1},d^k) ∩ X_{d,l} = ∅`，计数不变；自由位步 `X_{d,l} ∩ [0,d·d^{k−1})` 恰是 `(c,u) ↦ c·d^{k−1}+u` 在 `range d ×ˢ X_{k−1}` 上的像（平移引理 `dDigit_add_d_pow_of_ne` 双向、除法引理 `div_mul_add_lt` 单射、`Finset.card_product` 计数），`card(k) = d·card(k−1)`——与二进制版的「支撑求和 + 支撑提取」双射相比**完全避开系数唯一性引理**（`d`-进系数非二元，支撑求和不还原原数）。
- **指数递归**：强制位步 `⌊(k−1)/l⌋ = m`、`⌊(k−2)/l⌋ = m−1`（指数不变）；自由位步 `j/l = (j−1)/l`（指数加一）——两条分支与计数递归逐点匹配。
- **数值实例（`d = 3, l = 2`）**：`k = 0..4` 时 `|X_{3,2} ∩ [0,3^k)|` 为 `1, 3, 9, 9, 27`（`k=2` 与 `k=3` 相等——位 2 是强制零位）；`4 = 11₃`、`5 = 12₃` 是成员而 `9 = 100₃` 不是。
- `#print axioms` 核查：5 条声明全部仅依赖 `propext` / `Classical.choice` / `Quot.sound`（`div_mul_cancel` 零 axiom 依赖——纯构造证明），**零 `sorry`、零自定义 axiom**。全库 **94 源文件 / 439 条真证声明 / 唯一 `sorry` 仍是主猜想 `AdditiveBasis.lean:434` / 零自定义 axiom**。
- **诚实边界**：NS 原文密度段只写二进制（`2^{x−x/l}`）；`d`-进精确计数是原文「easily extends to `d`-adic expansions」的自然组成部分（同一计数论证），仍属**文献已知结果的形式化**，**不是新数学**。主猜想仍 `OPEN`、分类仍 `PARTIAL`。

**第三十八轮（2027-01-01）：NS 2008 Corollary 4.3 的 `d`-进推广——D‑E 收官（零 sorry）。** 新增 2 个模块（`SparseBlockD` / `CheckSparseBlockD`，共 677 行）：

- **原文依据**：NS 2008 综述 §4 在 Corollary 4.3 证明结尾注明「The proof of Theorem 4.1 easily extends to `d`-adic expansions with `d ≥ 2`」——本轮把第三十六轮的二进制机制**逐字平移**到任意底数 `d ≥ 2`。
- **基础层**（`SparseBlockD.lean`）：`dDigit d x i = x / d^i % d`（`d`-进位系数）、`dSupp`（`d`-进支撑）、`carryD`（`d`-进加法进位，`d ≥ 2` 时仍 0/1）；截断恒等式 **`div_add_div_add_carryD`：`x/d^m + y/d^m + carryD m = (x+y)/d^m`** 与逐位加法恒等式 **`carryD_add_eq`**——与二进制 `div_add_div_add_carry` / `carry_add_eq` 完全同构。
- **机制层**：`SparseBlockD d l x`（位置 `l·m`（`m ≥ 1`）的 `d`-进系数全为 0）；块传递 `carry_one_gives_bit_d` / `support_block_gives_bit_d`（进位链最大元论证逐字同构）；**精确界 `support_block_le_d`：`x, y ∈ X_{d,l} ⇒ |S_d(x) ∪ S_d(y)| ≤ l·|S_d(x+y)|`**——块分解 `blockI` 与计数框架 `card_filter_one_le_of_block` 进制无关直接复用；`S_d(x+y)` 非空由 `dSupp_nonempty` 直接给出（无需二进制版的支撑求和恒等式）。
- **`d`-进 2-bounded**：`IsBoundedByD`（以 `dSupp` 表述的 2-bounded）与 **`sparseBlockD_isBoundedBy`：`X_{d,l}` 的每个加法基都是 `d`-进 2-bounded（界函数 `f(k) = l·k`）**。
- **具体实例（`CheckSparseBlockD.lean`）**：`d = 3, l = 2` 时 `4 = 11₃`、`5 = 12₃` 是 `X_{3,2}` 成员而 `9 = 100₃` 不是（位 2 = 1）；`S₃(4) = {0,1}`、`S₃(9) = {2}`（decide 数值决定）；计数实例 `|S₃(4) ∪ S₃(5)| = 2 ≤ 2·1`（`4 + 5 = 9`，支撑收缩为强制零位像）。
- **变量乘积的显式桥接**（本轮战术核心）：二进制版「位和与进位的整除推理」由 omega 内建（`2` 是 numeral 可除）；`d` 是变量时 omega 把 `d·c` 当不透明原子、无法除法消去——新增显式代数引理 `dcarry_terminal` / `dcarry_no_bit` 分支处理，归纳步用「8 个 `generalize` 全原子化为纯 fvar + `clear` + 原子线性组合 `d·A + d·B + d·C = d·Z` + `Nat.eq_of_mul_eq_mul_left` 显式消去 `d`」闭合。
- `#print axioms` 核查：11 条声明全部仅依赖 `propext` / `Classical.choice` / `Quot.sound`，**零 `sorry`、零自定义 axiom**。全库 **92 源文件 / 433 条真证声明 / 唯一 `sorry` 仍是主猜想 `AdditiveBasis.lean:434` / 零自定义 axiom**。
- **诚实边界**：`IsBoundedByD`（`d`-进支撑）与 `IsBoundedBy`（二进制支撑）是**不同谓词**；把 `d`-进 2-bounded 连接到 Erdős–Turán 结论需将 `TwoBounded*` 模块链的支撑概念参数化，为后续工作（二进制情形的完整连接已由第三十六轮机器核验）。`d`-进密度精确计数（`|X_{d,l} ∩ [0,d^k)| = d^{k−⌊(k−1)/l⌋}`，需支撑求和恒等式 `x = Σ_{i∈S_d(x)} d^i`）留作后续。主猜想仍 `OPEN`、分类仍 `PARTIAL`。

Lean 合计 **439 条 `theorem`/`lemma` 真证声明 + 1 个 sorry（仅主定理）、零自定义数学 axiom**。

复现（需自行安装 Lean 4.36.0 + mathlib4 v4.36.0）：
```bash
cd lean
lake update && lake exe cache get
./fastbuild.sh --all        # 推荐：最小导入 + 缓存 LEAN_PATH + 单线程直出 olean（20–100× 加速）
cd .. && ./experiments/verify_repo.sh   # 导入解析 + 全量编译 + 唯一 sorry/公理 + token 扫描
# 或等价的标准构建：
lake build ErdosTuran.AdditiveBasis ErdosTuran.Koenig ErdosTuran.Rho ErdosTuran.MixRadix ErdosTuran.Theorem57 ErdosTuran.Tau ErdosTuran.AlphaBounds ErdosTuran.LimitEquiv ErdosTuran.Theorem69 ErdosTuran.CardLowerBound ErdosTuran.NativeRho70 ErdosTuran.Sigma ErdosTuran.Prop615 ErdosTuran.RhoSmall ErdosTuran.RhoBreaks ErdosTuran.Sparsity ErdosTuran.BasisLowerBound ErdosTuran.OddLevels ErdosTuran.ETS1941 ErdosTuran.Periodicity ErdosTuran.AsymptoticSparsity ErdosTuran.NoLongAP ErdosTuran.LocalSparsity ErdosTuran.Syndetic ErdosTuran.PeriodicSet ErdosTuran.GapLocation ErdosTuran.EnumGrowth ErdosTuran.FiniteWitness ErdosTuran.BCCPrefix ErdosTuran.Witness280 ErdosTuran.Witness300 ErdosTuran.Witness320 ErdosTuran.Moser ErdosTuran.HilbertCube ErdosTuran.FiniteRamsey \
  ErdosTuran.BinaryCarry ErdosTuran.FiniteRamseyGeneral ErdosTuran.TwoBoundedSetup \
  ErdosTuran.TwoBoundedColor ErdosTuran.TwoBoundedRamsey ErdosTuran.TwoBoundedFill \
  ErdosTuran.TwoBoundedRead ErdosTuran.TwoBoundedExtract ErdosTuran.TwoBoundedSupport \
  ErdosTuran.TwoBoundedTagged ErdosTuran.TwoBoundedMain ErdosTuran.TwoBoundedPartition
lake env lean ErdosTuran/CheckKoenig.lean   # 数值交叉验证
lake env lean ErdosTuran/CheckRho.lean      # ρ 单调性数值交叉验证
lake env lean ErdosTuran/CheckMixRadix.lean # Lemma 5.4 数值交叉验证
lake env lean ErdosTuran/CheckTheorem57.lean # Theorem 5.7 ρ 版本链数值交叉验证
lake env lean ErdosTuran/CheckTau.lean      # Theorem 5.7 τ 版本数值交叉验证
lake env lean ErdosTuran/CheckAlphaBounds.lean # Lemma 3.8/5.1 与推论族数值交叉验证
lake env lean ErdosTuran/CheckLimitEquiv.lean # Lemma 3.3/Cor 3.4/Theorem 6.9 数值交叉验证
lake env lean ErdosTuran/CheckCardLowerBound.lean # Lemma 3.15 数值交叉验证
lake env lean ErdosTuran/CheckNativeRho70.lean # ρ(70)≥6 去公理化复核
lake env lean ErdosTuran/CheckSigma.lean # Lemma 3.16/Cor 3.17 数值交叉验证
lake env lean ErdosTuran/CheckProp615.lean # Lemma 6.11–6.14/Prop 6.15 数值交叉验证
lake env lean ErdosTuran/CheckRhoSmall.lean # ρ(5)=2/ρ(6)=3/τ(5)≥3 复核
lake env lean ErdosTuran/CheckRhoBreaks.lean # ρ(13/56/70) 全断点复核
lake env lean ErdosTuran/CheckSparsity.lean  # 有界表示稀疏性/正密度推论复核
lake env lean ErdosTuran/CheckBasisLowerBound.lean # 基上无序下界（sup≥3）/桥接复核
lake env lean ErdosTuran/CheckOddLevels.lean # 奇层零密度（Li-Zhang 2026）复核
lake env lean ErdosTuran/CheckETS1941.lean # Erdős–Turán 1941 / Dirac 定理复核
lake env lean ErdosTuran/CheckPeriodicity.lean # 不最终周期定理 / Dirac 刻画复核
lake env lean ErdosTuran/CheckAsymptoticSparsity.lean # 渐近基 Θ(√N) 刻画复核
lake env lean ErdosTuran/CheckNoLongAP.lean # 有界表示禁止长等差数列复核
lake env lean ErdosTuran/CheckSyndetic.lean # 有界间隙 syndetic 不可能有界表示复核
lake env lean ErdosTuran/CheckPeriodicSet.lean # 最终周期集结构刻画复核
lake env lean ErdosTuran/CheckGapLocation.lean # 空隙定量定位复核
lake env lean ErdosTuran/CheckEnumGrowth.lean  # 枚举增长下界复核
lake env lean ErdosTuran/CheckFiniteWitness.lean # König 有限接口见证复核
lake env lean ErdosTuran/CheckBCCPrefix.lean # BCC Lemma 2.6/3.1 剪枝复核
lake env lean ErdosTuran/CheckHilbertCube.lean # Hilbert 立方 ⇒ ET 性质复核
lake env lean ErdosTuran/CheckFiniteRamsey.lean # 有限超图 Ramsey k=1/k=2 复核
lake env lean ErdosTuran/CheckTwoBoundedMain.lean # NS 2004 Theorem 2（d=2,h=2）定量形式化复核
```
编译日志、迭代记录与边界验证见 [`lean/BUILD_LOG.md`](lean/BUILD_LOG.md)。

## 计算实验（`experiments/`）

零依赖 Rust，固定种子 42，4/4 单元测试通过：

- **E1 精确**：M=1 最大可行 N=5、M=2 最大 N=55（穷尽，严格）；M=3 三求解器推进到 **N=280**（ρ(280)≤6，文献前沿 233→280，见证独立复核）。
- **E2 启发式**：N=100→2000 可达 max r 上界 3/4/5/6/6。
- **E3**：121068 检查点，不等式 $2r-1\le R\le 2r$ 违例 0。

```bash
cd experiments
cargo build --release && cargo test --release
./target/release/e1 --M 1 --seed 42 --budget-sec 60 --node-cap 2000000000 --dir .
./target/release/e2 --seed 42 --iters-scale 5 --restarts 3 --budget-sec 60 --dir .
./target/release/e3 --seed 42 --trials 60 --dir .
```

完整说明与诚实性声明见 [`experiments/README.md`](experiments/README.md)。

## 诚实性声明

严格区分四种陈述：**定理（Lean 编译通过）/ 论证草稿（未验证）/ 数值证据 / 猜测**。
"数值上没找到反例"不等于"已证明"；自我发布的证明均标 `UNVERIFIED-CITATION`；
重复已知结果（König 归约、Erdős–Fuchs 准确表述）已明确标注。

## 许可

MIT License，详见 [`LICENSE`](LICENSE)。
