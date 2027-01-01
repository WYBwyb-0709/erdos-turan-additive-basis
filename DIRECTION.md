# 研究方向可行性判定与转向（第三十一轮，2026-12-30）

## 结论先行

**判定：过去若干轮的主攻方向——「对固定 M 精确计算 GoodFinset 有限阈值 N(M)」——不能挣到底（不能通向 Erdős–Turán 猜想的证明）。**

它每推进一个 M 都能产生机器可核验的真增量，但存在不可逾越的逻辑与复杂度缺口。因此本轮**停止继续推进 N(3)/N(4) 的数值前沿**，果断转向**结构性定理的形式化与对照地图**（见第五节）。

主定理仍为 `sorry`，猜想仍为 `OPEN`；本判定不声称证明或证伪猜想。

---

## 一、原方向的精确状态

已形式化的 König 有限接口（`lean/ErdosTuran/Koenig.lean:214`）：

```
(∀ A : Set ℕ, IsAsymptoticBasis A → ¬ IsBounded A)
  ↔ (∀ M : ℕ, ∃ N : ℕ, ∀ F : Finset ℕ, GoodFinset M N F → False)
```

其中 `GoodFinset M N F` 表示 `F ⊆ [0,N]` 且 `∀ n ≤ N, 1 ≤ r_F(n) ≤ M`（无序表示）。

本轮之前用精确 DFS（`experiments/goodfinset_dfs.cpp`，BCC Lemma 3.1 剪枝 + 向前看）完成了对 M=3 的**完整二分判定**：

| N | 判定 | 依据 |
|---|---|---|
| 323 | **SAT** | 显式 40 元素见证 `0,1,2,3,5,6,8,9,17,20,22,28,29,40,47,53,57,69,83,90,99,107,117,131,141,152,162,172,182,193,203,217,227,237,248,258,268,279,289,303,313`，`GoodFinset 3 323` |
| 325 | **UNSAT（完整 17/17 分支）** | 每个前缀分支穷尽 |
| 324 | **UNSAT（完整 17/17 分支）** | 每个前缀分支穷尽（1334 s） |

故 **`N(3) = 324`**（精确阈值，对应有序表示上界 `b_i ≤ 6`）。这等价于「不存在 `∀ n ≤ 324, 1 ≤ r_A(n) ≤ 3` 的集合」，即独立复现了 BCC 定理 1.1 所隐含的 `sup r_ord ≥ 7 / sup r_unord ≥ 4`。

---

## 二、为什么这条路线不能挣到底

### 1. 逻辑缺口：有限计算无法跨越 `∀ M`

猜想右边是 `∀ M ∃ N P(M,N)`。对任意有限个 M 算出精确的 N(M)，只得到有限个例证；它对 `M → ∞` 不提供任何归纳机制。要完成证明，必须给出一个**关于 M 统一的构造或定理**（例如显式函数 `N(M)` 并证明 `∀ M, ¬∃ F, GoodFinset M (N M) F`），而这是猜想本身，不是计算的极限。

### 2. 复杂度缺口：超指数爆炸

- M=3：精确 DFS 约 `5e8` 节点（N=320 前缀），通用 SAT 在 N=300 已 420 s 未判定。
- BCC 的 `E(k)` 枚举：k=6 为 `1.15e10` 前缀（5 核约 40 分钟）；论文估计 k=7 约 **65 CPU 月**；M=4 对应有序上界 k=8，其搜索空间至少再上一个数量级。
- 即使继续投入算力，也只能多覆盖少数几个 M，永远到不了 `∀ M`。

### 3. 矩/能量方法的精确障碍（本轮推导）

设 `A_N = A ∩ [0,N]`，`k = |A_N|`，有序表示函数 `R(n)`。若 `R(n) ≤ K`：

- 加性能量 `E(A_N) = ∑_n R_{A_N}(n)² ≥ k⁴ / (2N+1)`（Cauchy–Schwarz，`|A_N+A_N| ≤ 2N+1`）；
- 又 `E(A_N) ≤ K · ∑_n R_{A_N}(n) = K k²`；
- 联立得 **`k ≤ √(K(2N+1))`**；
- 而覆盖 `[0,N]` 只给 `k ≥ √(N+1)`。

二者相容当且仅当 `K ≥ (N+1)/(2N+1)`（渐近趋于 `1/2`），特别对**所有整数 `K ≥ 1`（任意 `M ≥ 1`）都不产生矛盾**。事实上更简洁的纯求和计数已经给出同一上界：`∑_{n≤2N} R(n) = |A_N|² ≤ K(2N+1)`，与覆盖下界 `N+1 ≤ |A_N|²` 联立仅得 `N+1 ≤ K(2N+1)`，对任意 `K ≥ 1` 恒成立。该障碍已形式化为 `lean/ErdosTuran/MomentObstruction.lean` 的 `moment_obstruction` 与 `moment_obstruction_vacuous`（零 sorry）。这定量解释了为什么一阶矩、二阶矩、加性能量、局部稀疏、无长 AP、枚举增长等我们已形式化的全部结构性质，都只能给出「有界表示集必稀疏」，却无法排除「稀疏且是基」。

### 4. 模类比反例：不存在纯局部代数障碍

Ruzsa 证明 Ruzsa 数 `R_m = O(1)`（Chen 改进为 `R_m ≤ 288`）：存在 `A ⊆ ℤ_m` 使 `A+A = ℤ_m` 且表示数一致有界。因此任何证明都**必须**用到 `ℕ₀` 的序结构与无限增长，不能只靠局部/模约束。这与第 3 点的常数障碍互相印证。

---

## 三、文献方法论地图（本轮复核）

| 方法 | 代表 | 能证明什么 | 局限 |
|---|---|---|---|
| 有限前缀树枚举 | Erdős–Turán 1941, BCC 2006 | `sup b ≥ 8`（`sup r_unord ≥ 4`） | 计算超指数，不能统一处理 M |
| Ramsey + 二进制支撑局部化 | Nešetřil–Serra 2004 | `d`-bounded 基满足 ET 性质；含任意大 Hilbert 立方 | 需超图 Ramsey；`d`-bounded 不等于有界表示 |
| 平均/Erdős–Fuchs | Erdős–Fuchs 1956, Ruzsa | 表示函数不能被平均值良好逼近；存在平方平均有界基 | 逐点有界与平方平均有界差距大 |
| 非对称线性形式 | Moser 1962, Cilleruelo–Rue 2008 | `a=1,b>1` 存在唯一表示基；`a>b>1` 表示函数不能最终恒定 | 反向说明 `a=b=1` 是唯一困难情形 |
| 稀薄渐近基构造 | Raikov–Stöhr, Asaka 2026 | `1 ≤ r ≤ C log n / log log n` | 仍无界；逼近但未达到有界 |

**核心结论**：`a = b = 1` 的对称性是本质困难所在；所有已知的统一定理都依赖额外的结构假设（`d`-bounded）或改变方程（非对称 `a ≠ b`）。

---

## 四、转向决策

不再把算力投入 N(3)/N(4) 的数值推进；改为**结构性定理的形式化与对照地图**，优先选择：

1. **【本轮已完成】Moser 唯一表示基（1962）的 Lean 形式化**：`lean/ErdosTuran/Moser.lean` 定义 `MoserSet n := ∀ i, (n / 4^i) % 4 < 2`（四进制 0/1 数字集），证明 `moser_exists`（∀n, ∃x,y∈A, n=x+2y）、`moser_unique`、`moser_unique_representation`（∃! 唯一表示）；`CheckMoser.lean` 核对具体成员与表示实例。零 sorry，公理仅 `propext/Classical.choice/Quot.sound`。精确刻画「为什么非对称形式允许唯一表示而对称形式不允许」，与 `MixRadix.lean`、`ETS1941.lean` 构成完整对照。
2. **后续候选**：Nešetřil–Serra 的 `d`-bounded 结构性路线（需先在 mathlib 补有限超图 Ramsey），以及 Erdős–Fuchs 定理的离散形式化。

### 新方向的可检验里程碑

| 里程碑 | 内容 | 状态 | 与猜想的关系 |
|---|---|---|---|
| M1 | Moser 唯一表示基（`Moser.lean`） | **已完成** | 确立对称 `x+y` / 非对称 `x+2y` 的分界 |
| M2 | 矩/能量常数障碍（`MomentObstruction.lean`） | **已完成** | 严格排除纯计数/矩方法，避免无效路径 |
| M3 | 有限超图 Ramsey + Nešetřil–Serra `d`-bounded 定理 | **进行中**：`HilbertCube.lean` 已完成「非退化 Hilbert 立方 ⇒ ET 性质」后半段；`FiniteRamsey.lean` 已完成 k=1、k=2 完整真证与 `focused_exists` 归纳模板；一般 k 与 2-bounded 着色对接待办 | 首个不依赖大规模枚举的 ET 子类真证明链条 |
| M4 | Erdős–Fuchs 定理离散形式化 | 待办 | 定量刻画表示函数振动下界 |
| M5 | 把 `d`-bounded 结构条件弱化到「表示函数有界」 | 长期 | 直接攻击主猜想 |

诚实标注：这些是**结构性增量与障碍地图**，不是主猜想的证明；主定理仍是唯一 `sorry`，分类仍为 `PARTIAL / OPEN`。

### 附录：M3 的 mathlib 资源核查

本轮确认 mathlib 4.36 已含 `Mathlib/Combinatorics/HalesJewett.lean`：
- `Line.exists_mono_in_high_dimension` / `Subspace.exists_mono_in_high_dimension_fin`：
  多维 Hales–Jewett 定理（任意有限 α, κ, η 存在 n 使 `(Fin n → α)` 的任意 κ-着色含单色 η 维子空间）；
- `exists_mono_homothetic_copy`：Gallai 型齐次拷贝（对有限色数与有限 `S ⊆ M`）。

由多维 HJ 可推出 Nešetřil–Serra Theorem 4.1 所需的有限 **k-子集超图 Ramsey**，
因此 M3 无需从零建立 Ramsey 理论；这是本轮转向后确认的关键可行性支撑。

**补充路线（更直接）**：有限 k-子集超图 Ramsey 定理本身可用 Erdős–Rado 的初等归纳
（对 k 归纳，k=1 为鸽巢原理，k→k+1 用有穷移位序列）直接证明，无需经由 Hales–Jewett；
该证明只涉及有限集与 Finset 计数，形式化成本可控。mathlib 的 Hales–Jewett 作为备选资源保留。

---

## 第三十二轮更新（2027-01-01）：M3 的两块结构性真证落地

按上节「更直接」的 Erdős–Rado 路线推进，本轮新增两个独立模块（均零 sorry、公理仅标准三条）：

1. **`lean/ErdosTuran/HilbertCube.lean`**：把 Nešetřil–Serra 2008 综述 §4 的纯初等后半段与超图 Ramsey 解耦并形式化。
   - `HilbertCube A k h₀ h`：`∀ J ⊆ Fin k, h₀ + ∑_{i∈J} h_i ∈ A`；
   - `CubeNondegenerate h₀ h`：`J ↦ h₀ + ∑_{i∈J} h_i` 单射；
   - `cubeValues_compl_closed`：值集合 `V` 在 `v ↦ cubeCenter - v` 下封闭（J 与补集配对）；
   - `cubeValues_card_le_ordered`：`|V| ≤ R_A(cubeCenter)`；
   - `repCount_ge_two_pow_pred_of_hilbertCube`：非退化 ⇒ `r_A(cubeCenter) ≥ 2^(k-1)`；
   - **`hilbertCube_unbounded`**：含任意维数非退化 Hilbert 立方 ⇒ `¬ IsBounded A`（即 Corollary 4.2 的 ET 性质核心）；
   - `pow_two_sum_injective`（经 `Finset.equivBitIndices`）+ `univ_has_hilbertCubes`：`Set.univ` 含任意维数非退化立方，给出具体实例并复核 `univ_isBasis_and_unbounded` 的无界性。
2. **`lean/ErdosTuran/FiniteRamsey.lean`**：按 Erdős–Rado 初等归纳模板形式化有限 k-子集超图 Ramsey 的定义与低维情形。
   - `kSubsets` / `IsHomogeneous` / `FiniteRamsey`；
   - `finiteRamsey_one`（鸽巢，k=1 全参数）；
   - `focused_exists`（聚焦序列归纳，任意 c, m）与 `finiteRamsey_two`（图 Ramsey，k=2 全参数）；
   - `pair_color_eq_col`（聚焦序列 + 同色索引集 ⇒ 齐次集）。

对应核验文件 `CheckHilbertCube.lean`、`CheckFiniteRamsey.lean` 独立核对具体实例与公理。

**剩余缺口（诚实标注）**：一般 `k ≥ 3` 的 `FiniteRamsey` 归纳步骤、以及 2-bounded 分解到 Ramsey 着色的对接（Theorem 4.1 前半段）尚未形式化；因此本轮**未**得到「2-bounded 基满足 ET 性质」的完整形式化证明，主定理仍是唯一 `sorry`，分类仍为 `PARTIAL / OPEN`。

---

# 第三十三轮（2027-01-01）：NS 2004 定理 2 的完整形式化——本轮判定与下一步

## 结论先行

**本轮取得本仓库迄今最强的单条数学增量：Nešetřil–Serra 2004 Theorem 2（`d = 2, h = 2`）的完整 Lean 形式化（零 sorry、零自定义 axiom）。**

主猜想本身仍为 `OPEN`，整体分类仍为 `PARTIAL`；本轮**没有**证明或证伪 Erdős–Turán 猜想。

## 一、本轮交付

```lean
theorem twoBounded_repCount_lower {A : Set ℕ} {f : ℕ → ℕ} (h2f : IsBoundedBy A f)
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ m s : ℕ, N ≤ 2 * s ∧ 2 ^ (s - 1) ≤ repCount A m
```

- 形式化对象：NS 2004《The Erdős–Turán property for a class of bases》Acta Arith. 115(3), 245–254，
  Theorem 2 在 `d = h = 2` 的**定量形式**（原文系数 `2^{N/h-1}`，此处 `h = 2`）。
- 推论（`CheckTwoBoundedMain.lean`）：`twoBounded_basis_not_bounded`——2-bounded 渐近基的 `r_A` 无界。
- 新增 10 个模块 + 1 个 Check；全库 78 源文件、358 条真证、唯一 `sorry` 仍是主猜想。
- `#print axioms`：仅 `propext` / `Classical.choice` / `Quot.sound`。

## 二、方向判定：这条路「挣得到底」吗？

**判定：作为「结构条件 ⇒ ET 性质」这条线，它能挣到底（已到底）；作为「任意渐近基 ⇒ ET 性质」，它不能。**

1. **能到底的部分**：NS 2004 Theorem 2 本身已被完整证明（原文明证），本轮把它 100% 搬进 Lean 核。
   这条链（2-bounded ⇒ 支撑模式着色 ⇒ 有限 Ramsey ⇒ 齐次集 ⇒ 锚点对 ⇒ 无序对计数）是**有限、可判定、可机器核验**的，
   不存在「需要跨 `∀ M` 的归纳机制」这类缺口（对比第三十一轮对逐 M 数值前沿的否定判定）。
2. **不能到底的部分**：`IsBoundedBy A f` 是一个**额外的结构假设**。猜想要求的是**任意**渐近基。
   本轮把「有界性」替换成了「2-bounded 性」，这是一次真实的**条件弱化推进**（在特殊类上证明了猜想），
   但离「只用表示函数有界性」还差一层：即需要证明「若 `r_A` 有界则 `A` 必 2-bounded（或落入某个已证类）」，
   或找到另一条能处理**任意**渐近基的路线。

## 三、下一步的三条候选（按「能否挣到底」排序）

| 候选 | 内容 | 挣到底性评估 |
|---|---|---|
| **D‑A（推荐）** | NS 2004 一般 `(d,h)` 参数化：`h ≥ 2` 的一般情形 + Theorem 3（有限划分版本） | **能到底**（原文明证，结构同构，工作量约为本轮的 1.5–2 倍）；同时把 `2-bounded` 推进到 `d`-bounded / `h`-ET 的完整链条，与 NS 2008 §4 对齐 |
| **D‑B** | 把「2-bounded ⇒ ET 性质」与本仓库 `HilbertCube.lean`（Hilbert 立方 ⇒ ET 性质）对接，形成两条独立路线的交叉验证 | **能到底**（两条都已证，交叉陈述可机械核验），但数学新意有限 |
| **D‑C** | 弱化到「表示函数有界 ⇒ 2-bounded 或其它已证类」 | **不能确定**（这实质上等价于猜想的困难部分，属高风险） |

**本轮选择**：先把 D‑A 的地基（`(d,h)` 的一般参数、`h`-ET 性质的定义、`d`-support 的推广）梳理成可编译的 Lean 骨架，
再逐项填充；D‑C 只作为长期方向记录，不投入本轮。

## 四、诚实边界

- **未证明、未证伪** Erdős–Turán 猜想；`erdos_turan_additive_basis` 仍是全库唯一 `sorry`。
- NS 2004 Theorem 2 是**文献已知结果**（原文明证），本仓库工作是**独立形式化**，**不声称新数学**。
- 计数口径：原文 `r_A` 为有序对计数，本仓库 `repCount` 为无序对计数；原文的「different expressions」
  即无序对，故本仓库形式化的是原文结论的无序版本（更细粒度），与原文相容。


---

# 第三十四轮（2027-01-01）：NS 2004 定理 3（划分版）的完整形式化——D‑A 收官

## 结论先行

**D‑A 的第二半（Theorem 3，划分版）已完成形式化（零 sorry、零自定义 axiom）。**
主猜想本身仍为 `OPEN`，整体分类仍为 `PARTIAL`；本轮**没有**证明或证伪 Erdős–Turán 猜想。

## 一、本轮交付

| 模块 | 内容 |
|---|---|
| `TwoBoundedTagged.lean` | 把第三十三轮证明主体泛化为**带标签版本** `twoBounded_tagged_repCount_lower`（Ramsey 着色追加标签坐标 = NS 原文的 `α(n)`）；`twoBounded_repCount_lower` 保持原 API 作为推论 |
| `TwoBoundedPartition.lean` | `partIndex` / `partIndex_mem`（覆盖 → 块索引，即 `α(n)`）、`twoBounded_partition_repCount_lower`、`twoBounded_partition_some_part_ET`（**NS 2004 Theorem 3**）、`twoBounded_partition_repCount_ge_two_pow` |
| `TwoBoundedMain.lean`（改写） | 薄推论层 + `twoBounded_repCount_ge_two_pow`（论文精确形式 `2^(N/2-1)`）+ `IsBoundedBy_isAsymptoticBasis` |
| `CheckTwoBoundedPartition.lean` | 10 条 `#print axioms` 核查 + 具体实例（`Set.univ` 的偶/奇二分 ⇒ 某块无界） |

全库 **81 源文件 / 370 条真证声明 / 唯一 `sorry` 仍是主猜想 / 零自定义 axiom**。

## 二、方向判定：D‑A 的「能到底」部分已全部到底

1. **已到底**：Theorem 2（`d = h = 2`）与 Theorem 3（划分版）都已 100% 进入 Lean 核。
   NS 2004 这条线的**有限、可判定**部分已穷尽。
2. **仍未到底**：NS 2004 的**一般 `(d, h)` 参数化**（`d ≥ 2` 一般、`h ≥ 2` 的一般情形）。
   本仓库目前只做 `d = 2`（二进制支撑）与 `h = 2`（二阶基）。
   NS 原文用 `d`-进位展开 `S_d(n)` 与 `h`-元组分解，两处推广都会牵动
   `binSupport` / `valPattern` / `repCount` 三个核心定义的**参数化改写**，
   工作量约为第三十三轮的 2–3 倍，且仍属「文献已知结果的独立形式化」，数学新意为零。
3. **判断**：D‑A 的一般化**技术上可行**（结构同构、无隐藏缺口），但**边际收益低**——
   它只会把同一份证明抄成 `(d,h)` 版本，不产生新的数学洞见。
   本轮不启动一般化；保留为「有闲时做」的低优先项。

## 三、下一步的三条候选（按「能否挣到底」排序）

| 候选 | 内容 | 挣到底性评估 |
|---|---|---|
| **D‑B（推荐）** | 把「2-bounded ⇒ ET 性质」与本仓库 `HilbertCube.lean`（Hilbert 立方 ⇒ ET 性质）**对接**：NS 2008 §4 Theorem 4.1 / Corollary 4.2 与 Hilbert 立方条件的等价性 | **能到底**（两条都已证，交叉陈述可机械核验）；数学价值中等：它检验两条独立路线是否覆盖同一批集合 |
| **D‑D（推荐）** | NS 2008 §4 的**精确假设**核对：`Theorem 4.1`（Hilbert 立方 ⇒ ET）与 `Corollary 4.2` 的原文表述逐句对齐，补进 `literature.md` | **能到底**（纯文献核对 + 少量 Lean 注释/引理） |
| **D‑C** | 弱化到「表示函数有界 ⇒ 2-bounded 或其它已证类」 | **不能确定**（这实质上等价于猜想的困难部分，属高风险） |
| ~~D‑A 一般化~~ | NS 2004 一般 `(d,h)` | 技术可行但边际收益低，本轮不做 |

## 四、诚实边界

- **未证明、未证伪** Erdős–Turán 猜想；`erdos_turan_additive_basis` 仍是全库唯一 `sorry`。
- NS 2004 Theorem 3 是**文献已知结果**（原文明证），本仓库工作是**独立形式化**，**不声称新数学**。
- 计数口径：原文 `r_A` 为有序对计数，本仓库 `repCount` 为无序对计数；原文的「different expressions」
  即无序对，故本仓库形式化的是原文结论的无序版本（更细粒度），与原文相容。
- 划分版定理的**互不相交性未被使用**（只需覆盖），这比原文假设更弱，属精确性改进而非差异。

# 第三十五轮（2027-01-01）：NS 2008 定理 4.1 的完整形式化——D‑B 收官，并开出第二条独立路线

## 结论先行

**第三十四轮推荐的 D‑B 与 D‑D 已在同一轮内完成（零 sorry、零自定义 axiom）。**
主猜想本身仍为 `OPEN`，整体分类仍为 `PARTIAL`；本轮**没有**证明或证伪 Erdős–Turán 猜想。

## 一、本轮交付

| 模块 | 内容 |
|---|---|
| `TwoBoundedPairs.lean`（新） | 「配对构造」骨架 `twoBounded_pairs_exists`：给出 `s` 对 `(u j, v j)`，满足 `u j < v j`（同模式异窗口）、`S σ ∈ P t`、`S σ + S(¬σ) = m`、`σ ↦ S σ` 单射 |
| `TwoBoundedTagged.lean`（**改写为薄层**） | 691 行 → 137 行，`import ErdosTuran.TwoBoundedPairs`，只保留 NS 2004 Proof of Theorem 2 的最后一步「由选取向量族计数」。**对外 API 一字未改** |
| `TwoBoundedCube.lean`（新） | `selVec` 编码 + `cubeElem_eq_sum_selVec` 核心恒等式 + **`twoBounded_hilbertCube`（NS 2008 Theorem 4.1）** + **`twoBounded_hilbertCube_unbounded`（NS 2008 Corollary 4.2）** |
| `TwoBoundedSetup.lean`（增补） | 新增 `valPattern_lt`：同一非空模式在更大窗口读出的值严格更大（NS 2008 §4「同一模式放两个窗口」的严格单调性） |
| `CheckTwoBoundedCube.lean`（新） | 16 条 `#print axioms` 核查 + 具体实例（`Set.univ` 含大维 Hilbert 立方、两条路线结论一致、`selVec` 具体计算） |

## 二、D‑B 的技术实现：本轮的核心洞见

第三十四轮的骨架里，锚点对 `(anch false j, anch true j)` **携带同一模式** `β.1.2 (idx j)`
却落在**两个不同窗口**。这与 NS 2008 §4 的配对 `(a_{2i-1}, a_{2i})`（同模式、异窗口）
**完全同构**。因此：

> **NS 2008 Theorem 4.1 的结论可以由已有的 NS 2004 机器骨架廉价推出，
> 不必重做 NS 2008 那套独立的超图 Ramsey 论证。**

具体对应关系：

| NS 2008 §4 原文 | 本仓库 Lean |
|---|---|
| `a_i = Σ_j α_{⌈i/2⌉,j} 2^{z_i-l+j}` | `v j = valPattern B (apF B L (anch true j)) (β.1.2 (idx j))` |
| `A' = {a_1,a_2} + {a_3,a_4} + ⋯` | `h0 := ∑_j u j`，`h j := v j - u j` |
| `h_0 = a_1 + a_3 + ⋯ + a_{2k-1}` | `h0 = ∑_j u j` |
| `h_i = a_{2i} - a_{2i-1}` | `h j = v j - u j`（`u j < v j` 由 `valPattern_lt` + `apF_strictMono` 保证） |
| `A' ⊆ A` | `HilbertCube A s h0 h`（`selVec` 把子集 `J` 编码为选择向量，`S (selVec s J) ∈ A`） |
| `\|A'\| = 2^{k/2}`（非退化） | `CubeNondegenerate h0 h`（骨架单射性 `σ ↦ S σ`） |

关键恒等式：

```lean
lemma cubeElem_eq_sum_selVec {s : ℕ} (u v : Fin s → ℕ) (J : Finset (Fin s))
    (huv : ∀ j : Fin s, u j ≤ v j) :
    cubeElem (∑ j : Fin s, u j) (fun j => v j - u j) J
      = ∑ j : Fin s, if selVec s J (j : ℕ) then v j else u j
```

## 三、第二条独立路线（本轮的新增结构价值）

到 ET 结论现在有**两条完全独立**的证明链：

| 路线 | 链条 | 用到的 NS 结果 |
|---|---|---|
| **R1（第三十三/三十四轮）** | 2-bounded ⇒ 锚点对 ⇒ `S σ + S(¬σ) = m` ⇒ `2^(s-1)` 个无序对 ⇒ `repCount` 无界 | NS 2004 Thm 2 / Thm 3 |
| **R2（第三十五轮）** | 2-bounded ⇒ 锚点对 ⇒ Hilbert 立方 ⇒ 立方值集合在 `v ↦ n-v` 下封闭 ⇒ `repCount` 无界 | NS 2008 Thm 4.1 / Cor 4.2 |

R2 的末端直接复用第三十二轮 `HilbertCube.lean` 的
`repCount_ge_two_pow_pred_of_hilbertCube`，**完全不经过无序对计数**。
两条路线共享的是**前半段**（骨架），而非结论推导机制，因此称「独立路线」是准确的。

## 四、文献核对（D‑D 完成）

NS 2008 综述 §4 原文逐句核对结果（详见 `literature.md` 第三十五轮节）：

- **Definition (4.3)**：2-bounded 指存在 `f : ℕ → ℕ` 使**对每个 n** 有 `x, y ∈ A`，
  `n = x+y` 且 `|S(x) ∪ S(y)| ≤ f(|S(n)|)`——与本仓库 `IsBoundedBy A f` **完全一致**。
- **Theorem 4.1**：Any 2-bounded base contains arbitrarily large Hilbert cubes.
- **Corollary 4.2 ([22])**：A 2-bounded additive basis verifies the ET conjecture.
- **Corollary 4.3**：对任意 `ε > 0` 存在 `X ⊂ ℕ` 使 `X(n) > n^{1-ε}` 且 `X` 的每个加法基都 2-bounded。
- **§4 末尾**：「The proof of Theorem 4.1 easily extends to `d`-adic expansions with `d ≥ 2`」。

同时核对了 NS 2004 原文 Acta Arith. 115(3) 的编号结构：
**Theorem 1** 是「bounded asymptotic basis of order 2 ⇒ `lim sup r_A(n) = ∞`」，
Theorem 2/3 是 `(d,h)` 参数化版本（Theorem 3 为划分版）。本仓库形式化的
`TwoBoundedMain` / `TwoBoundedPartition` 对应 Theorem 2/3 的 `d = h = 2` 特例。

## 五、下一步的三条候选（按「能否挣到底」排序）

| 候选 | 内容 | 挣到底性评估 |
|---|---|---|
| **D‑E（推荐）** | **NS 2008 §4 的 `d`-进推广**：「The proof of Theorem 4.1 easily extends to `d`-adic expansions with `d ≥ 2`」——把 `binSupport` 换成 `d`-进支撑 `S_d`，得到「`d`-bounded 基 ⇒ ET 性质」的独立定理 | **能到底**（结构与二进制版完全同构，只需把「位」换成「`d`-进位」，不引入新的组合论难点）；但需要把 `binSupport` / `valPattern` / `apInterval` 参数化改写，工作量约为本轮的 2 倍 |
| **D‑F（推荐）** | **NS 2008 Corollary 4.3 的形式化**：构造 `X = {x : 二进制展开中位置 lm 处为 0}`，证明 `X` 的每个加法基都 2-bounded，且 `X(n) > n^{1-ε}` | **能到底**（构造性 + 计数函数下界）；数学价值高：给出「存在大密度子集，其上的每个基都满足 ET 性质」——这是文献中少见的**正面构造** |
| **D‑C** | 弱化到「表示函数有界 ⇒ 2-bounded 或其它已证类」 | **不能确定**（实质等价于猜想的困难部分，属高风险） |
| ~~D‑A 一般化~~ | NS 2004 一般 `(d,h)` | 技术可行但边际收益低，仍不做 |

## 六、诚实边界

- **未证明、未证伪** Erdős–Turán 猜想；`erdos_turan_additive_basis` 仍是全库唯一 `sorry`。
- NS 2008 Theorem 4.1 / Corollary 4.2 是**文献已知结果**（原文明证），本仓库工作是
  **独立形式化**，**不声称新数学**。
- 本轮的「第二条独立路线」是对**已有文献结果**的形式化组织方式的改进
  （省去 NS 2008 那套独立的超图 Ramsey 论证），**不是新的数学定理**。
- NS 2004 原文的 2-bounded 定义是对 `n ∈ A + A` 成立；NS 2008 Definition (4.3)
  与本仓库 `IsBoundedBy` 都是对**每个 n** 成立。本仓库采用后者（更强假设 ⇒ 更弱结论），
  结论仍然正确。

# 第三十六轮（2027-01-01）：NS 2008 Corollary 4.3 的完整形式化——D‑F 收官

## 结论先行

**第三十五轮推荐的 D‑F 已完成（零 sorry、零自定义 axiom）。**
NS 2008 综述 §4 的全部三个可形式化陈述（Theorem 4.1、Corollary 4.2、**Corollary 4.3**）
在本仓库均为机器核验真证。主猜想本身仍为 `OPEN`，整体分类仍为 `PARTIAL`；
本轮**没有**证明或证伪 Erdős–Turán 猜想。

## 一、本轮交付

| 模块 | 内容 |
|---|---|
| `SparseBlock.lean`（新，494 行） | `SparseBlock l x`（位 `l·m (m≥1)` 全零的谓词形式）与 `SparseBlockSet l`（集合形式）及其等价；块分解 `blockIdx`/`blockI`（两两不交、覆盖 `ℕ≥1`）；进位链最大元论证 `carry_one_gives_bit`/`support_block_gives_bit`；**精确界 `support_block_le`：`|S(x)∪S(y)| ≤ l·|S(x+y)|`**；**`sparseBlock_isBoundedBy`：`X_l` 的每个加法基是 2-bounded（`f(k)=l·k`）** |
| `SparseBlockET.lean`（新，63 行） | `isBasis_exists_repr`（`IsBasis → ∀ n, ∃ x∈A, ∃ y∈A, n=x+y`，`Finset.card_pos.mp`）；**`sparseBlock_ET`/`sparseBlock_ET_of_isBasis`：`X_l` 的每个加法基满足 ET 猜想结论**（末端复用第三十五轮 `twoBounded_hilbertCube_unbounded`） |
| `SparseBlockDensity.lean`（新，230 行） | `forbiddenBits`/`freeBits`（分割 `[0,k)`）；**`card_forbiddenBits`：禁止位恰 `⌊(k−1)/l⌋` 个**（`m ↦ l·m` 单射 + `Finset.card_image_of_injOn`）；`binSupport_sum_self`/`two_pow_le_of_mem_binSupport`/`binSupport_subset_range`；**`sparseBlock_density`：`|X_l ∩ [0,2^k)| = 2^{k−⌊(k−1)/l⌋}`**（自由位幂集经 `S ↦ ∑_{i∈S} 2^i` 双向单射） |
| `CheckSparseBlock.lean`（新，103 行） | 具体实例（`0,1 ∈ X_2`、`4 ∉ X_2`、`|X_2∩[0,8)|=4`、`|X_2∩[0,16)|=8`）+ 12 条 `#print axioms` 全部仅 `[propext, Classical.choice, Quot.sound]` |

## 二、技术要点

1. **块传递（机制部分的核心）**：`S(x) ∪ S(y)` 的每个非空块 `I_m = [l·m+1, l·(m+1)]`
   在 `S(x+y)` 中必有元素——块内进位链的最大元若不进位则 `x+y` 该位为 1，矛盾；
   这给出「每块至多 `l−1` 个自由位」与「块间一一对应」两个计数要素。
2. **精确界无 `+l` 余项**：`1 + (l−1)·c ≤ l·c`（`Nat.add_mul` + `Nat.one_mul`），
   空块不消耗配额，故界恰为 `l·|S(x+y)|` 而非 `l·|S(x+y)| + l`。
3. **密度的双向单射**：下界经自由位幂集 `S ↦ ∑_{i∈S} 2^i`（`binSupport_sum_two_pow` 单射），
   上界经 `x ↦ S(x)`（`binSupport_sum_self` 单射），两者像集恰好互为子集。
4. **整数密度形式**：`X(n) > n^{1−ε}` 的整数版本取 `n = 2^k`：
   `|X_l ∩ [0,2^k)| = 2^{k−⌊(k−1)/l⌋}`，`l > ⌈1/ε⌉` 时即 `2^{k(1−ε)+O(1)}`；
   避免实数幂基础设施，保持全库零 `import Mathlib`。

## 三、路线图更新

| 路线 | 状态 |
|---|---|
| **R1（第三十三/三十四轮）** | 2-bounded ⇒ 锚点对 ⇒ `2^(s-1)` 个无序对 ⇒ `repCount` 无界（NS 2004 Thm 2/Thm 3） |
| **R2（第三十五轮）** | 2-bounded ⇒ 锚点对 ⇒ Hilbert 立方 ⇒ `repCount` 无界（NS 2008 Thm 4.1 / Cor 4.2） |
| **R3（本轮，D‑F 收官）** | **存在具体大密度集合 `X_l`（`|X_l∩[0,2^k)| = 2^{k−⌊(k−1)/l⌋}`），其上的每个基都 2-bounded，从而满足 ET 结论**（NS 2008 Cor 4.3） |

## 四、下一步的三条候选（按「能否挣到底」排序）

| 候选 | 内容 | 挣到底性评估 |
|---|---|---|
| **D‑E（推荐）** | **NS 2008 §4 的 `d`-进推广**：「The proof of Theorem 4.1 easily extends to `d`-adic expansions with `d ≥ 2`」——把 `binSupport` 换成 `d`-进支撑，得到「`d`-bounded 基 ⇒ ET 性质」 | **能到底**（结构与二进制版同构）；需把 `binSupport`/`valPattern` 参数化，工作量约为本轮 2 倍 |
| **D‑G（推荐）** | **密度等式的实数版本**：`X(n) ≥ n^{1−1/l}` 对**所有** `n`（不仅 `n = 2^k`）——需要 `[n/2^{⌊log₂ n⌋}]` 型单调性论证或引入实数幂 | **能到底**（纯计数论证，可整数化）；数学价值中等 |
| **D‑C** | 弱化到「表示函数有界 ⇒ 2-bounded 或其它已证类」 | **不能确定**（实质等价于猜想的困难部分，属高风险） |
| ~~D‑A 一般化~~ | NS 2004 一般 `(d,h)` | 技术可行但边际收益低，仍不做 |
| ~~D‑F~~ | ~~NS 2008 Corollary 4.3~~ | **本轮已完成** |

## 五、诚实边界

- **未证明、未证伪** Erdős–Turán 猜想；`erdos_turan_additive_basis` 仍是全库唯一 `sorry`
  （`AdditiveBasis.lean:434`）。
- NS 2008 Corollary 4.3 是**文献已知结果**（原文明证），本仓库工作是**独立形式化**，
  **不声称新数学**。
- 密度等式给出的是 `n = 2^k` 处的整数形式；对所有 `n` 的实数形式 `X(n) > n^{1−ε}`
  需额外的单调性论证（见 D‑G），本轮**未完成**、如实标注。

# 第三十七轮（2027-01-01）：密度下界的完整整数形式——D‑G 收官

## 结论先行

**第三十六轮推荐的 D‑G 已完成（零 sorry、零自定义 axiom）。**
`sparseBlock_count_lower`：对**所有** `n ≥ 1`（不再限于 `n = 2^k`），
`|X_l ∩ [0, n)| ≥ 2^{K − ⌊K/l⌋}`（`K = ⌊log₂ n⌋`）——NS 2008 原文结尾
`X(n) ≥ 2^{x−x/l} > 2^{x(1−ε)} = n^{1−ε}` 的整数版本，无需实数幂。
主猜想本身仍为 `OPEN`，整体分类仍为 `PARTIAL`。

## 一、本轮交付

| 模块 | 内容 |
|---|---|
| `SparseBlockCount.lean`（新，54 行） | **`sparseBlock_count_lower`**：`2^K ≤ n`（core 的 `Nat.log2_self_le`）⟹ `[0,2^K) ⊆ [0,n)` ⟹ filter 单调 ⟹ 接 `sparseBlock_density (k := K)` ⟹ `(K−1)/l ≤ K/l`（`Nat.div_le_div_right`）⟹ 幂单调 |
| `CheckSparseBlockCount.lean`（新，50 行） | 3 个具体实例（`n=5, l=2`：下界 2 ≤ 4；`n=1`：下界 1 ≤ 1；`n=16`：下界 4 ≤ 8，`Nat.log2` 值 kernel `decide`）+ `#print axioms` 仅标准三条 |

## 二、NS 2008 §4 形式化完成度

| 原文陈述 | 状态 |
|---|---|
| Theorem 4.1（2-bounded 基含任意大 Hilbert 立方） | ✅ 第三十五轮 `twoBounded_hilbertCube` |
| Corollary 4.2（2-bounded 基满足 ET 结论） | ✅ 第三十五轮 `twoBounded_hilbertCube_unbounded` |
| Corollary 4.3（机制 + 结论） | ✅ 第三十六轮 `sparseBlock_isBoundedBy` + `sparseBlock_ET` |
| Corollary 4.3（密度 `X(n) ≥ 2^{x−x/l}`，`x = log₂ n`） | ✅ 本轮 `sparseBlock_count_lower`（整数形式，对所有 `n ≥ 1`） |

**NS 2008 综述 §4 至此全部形式化完毕**（本仓库范围内可机器核验的所有陈述）。

## 三、下一步的三条候选（按「能否挣到底」排序）

| 候选 | 内容 | 挣到底性评估 |
|---|---|---|
| **D‑E（推荐）** | **NS 2008 §4 的 `d`-进推广**：把 `binSupport` 换成 `d`-进支撑，得到「`d`-bounded 基 ⇒ ET 性质」 | **能到底**（结构与二进制版同构）；工作量约为本轮 2 倍，涉及多个既有模块参数化 |
| **D‑H（新）** | **`X_l ∩ [0,n)` 的精确计数公式**（对所有 `n`，不止下界）：按 `n` 的位分解做字典序组合计数 | **能到底**（纯计数，但分支较多）；价值中等（下界已够 NS 用途） |
| **D‑C** | 弱化到「表示函数有界 ⇒ 2-bounded 或其它已证类」 | **不能确定**（高风险） |
| ~~D‑F~~ / ~~D‑G~~ | ~~NS 2008 Cor 4.3~~ / ~~密度下界完整整数形式~~ | **已完成** |

## 四、诚实边界

- **未证明、未证伪** Erdős–Turán 猜想；`erdos_turan_additive_basis` 仍是全库唯一 `sorry`
  （`AdditiveBasis.lean:434`）。
- 本轮是**文献已知结果**（NS 2008 Cor 4.3 结尾一句）的**整数形式化**，
  **不声称新数学**；`2^{K−⌊K/l⌋}` 与原文实数式 `2^{x−x/l}`（`x = log₂ n`）
  在 `K = ⌊x⌋` 处逐点相容（`(K−1)/l ≤ K/l ≤ x/l`）。

---

# 第三十八轮（2027-01-01）：NS 2008 Cor 4.3 的 `d`-进推广——D‑E 收官

## 结论先行

**第三十七轮推荐的 D‑E 已完成（零 sorry、零自定义 axiom）。**
NS 2008 §4 在 Corollary 4.3 证明结尾注明「The proof of Theorem 4.1 easily
extends to `d`-adic expansions with `d ≥ 2`」——本轮把第三十六轮的二进制
机制**逐字平移**到任意底数 `d ≥ 2`：`dDigit` / `carryD` / `dSupp` 基础层、
截断恒等式 `div_add_div_add_carryD` 与逐位加法恒等式 `carryD_add_eq`
（二进制版逐字同构）、块传递 `carry_one_gives_bit_d` / `support_block_gives_bit_d`、
**精确界 `support_block_le_d : |S_d(x) ∪ S_d(y)| ≤ l·|S_d(x+y)|`**、
`IsBoundedByD`（`d`-进 2-bounded）与 `sparseBlockD_isBoundedBy`。
主猜想本身仍为 `OPEN`，整体分类仍为 `PARTIAL`。

## 一、本轮交付

| 模块 | 内容 |
|---|---|
| `SparseBlockD.lean`（新，549 行，22 条 lemma/theorem） | 基础层（`dDigit` / `dSupp` / `carryD` / 截断恒等式 / 逐位恒等式 / `dDigit_all_zero` / `dSupp_nonempty`）+ 机制层（`SparseBlockD` / 块传递两条 / `support_block_le_d`）+ `IsBoundedByD` / `sparseBlockD_isBoundedBy` + 显式进位代数 `dcarry_terminal` / `dcarry_no_bit` |
| `CheckSparseBlockD.lean`（新，128 行） | `d = 3, l = 2` 数值实例：`4 = 11₃`、`5 = 12₃ ∈ X_{3,2}`，`9 = 100₃ ∉`；`S₃(4) = {0,1}`、`S₃(9) = {2}`（decide）；计数实例 `|S₃(4) ∪ S₃(5)| = 2 ≤ 2·1`；11 条 `#print axioms` 仅标准三条 |

## 二、NS 2008 §4 形式化完成度（更新）

| 原文陈述 | 状态 |
|---|---|
| Theorem 4.1（2-bounded 基含任意大 Hilbert 立方） | ✅ 第三十五轮 `twoBounded_hilbertCube` |
| Corollary 4.2（2-bounded 基满足 ET 结论） | ✅ 第三十五轮 `twoBounded_hilbertCube_unbounded` |
| Corollary 4.3（机制 + 结论） | ✅ 第三十六轮 `sparseBlock_isBoundedBy` + `sparseBlock_ET` |
| Corollary 4.3（密度 `X(n) ≥ 2^{x−x/l}`，`x = log₂ n`） | ✅ 第三十七轮 `sparseBlock_count_lower` |
| Corollary 4.3 证明的 `d`-进推广（原文一句 "easily extends"） | ✅ 本轮 `support_block_le_d` + `sparseBlockD_isBoundedBy`（`d ≥ 2` 任意底数） |

## 三、诚实边界（本轮新增两条，均已写入源码 docstring）

- **进制谓词不可互换**：`IsBoundedByD`（`dSupp` 表述）与 `IsBoundedBy`
  （二进制 `binSupport` 表述）是**不同谓词**——同一集合可在一种进制下
  2-bounded 而在另一种进制下没有相应已证界。把 `d`-进 2-bounded 连接到
  Erdős–Turán 结论需要将 `TwoBounded*` 模块链（12 个模块）的支撑概念
  参数化——**后续工作**；二进制情形的完整连接已由第三十六轮机器核验。
- **`d`-进密度精确计数留作后续**：`|X_{d,l} ∩ [0,d^k)| = d^{k−⌊(k−1)/l⌋}`
  需要支撑求和恒等式 `x = Σ_{i∈S_d(x)} d^i`（系数唯一性引理），本轮未做；
  `dSupp` 非空性（`dSupp_nonempty`）已够机制层使用。
- 本轮是**文献已知结果**（NS 原文一句 "easily extends"）的**形式化**，
  **不声称新数学**。

## 四、下一步候选

| 候选 | 内容 | 挣到底性评估 |
|---|---|---|
| **D‑H（推荐）** | **`d`-进密度精确计数**：`dDigit_sum`（`x = Σ_{i<k} dDigit d x i · d^i`，截断和恒等式归纳）+ 系数唯一性 ⟹ `|X_{d,l} ∩ [0,d^k)| = d^{k−⌊(k−1)/l⌋}` | **能到底**（第 36 轮二进制版同构，把 `2` 换 `d`、加 `dDigit_sum` 与唯一性引理） |
| **D‑I（推荐）** | **TwoBounded 链支撑参数化**：把 `binSupport` 抽象为一般支撑函数 `S : ℕ → Finset ℕ`，使 `twoBounded_hilbertCube_unbounded` 对 `dSupp` 同样成立 | **能到底**（机械参数化，但涉及 12 个模块；完成后 `d`-进 2-bounded ⇒ ET 结论全线打通） |
| **D‑J** | NS 2004 一般 `(d,h)` 参数化 | 工作量大，边际收益递减 |
| ~~D‑F~~ / ~~D‑G~~ / ~~D‑E~~ | ~~NS 2008 Cor 4.3~~ / ~~密度下界~~ / ~~`d`-进推广~~ | **已完成** |

---

# 第三十九轮（2027-01-01）：`d`-进密度精确计数——D‑H 收官

## 结论先行

**第三十八轮推荐的 D‑H 已完成（零 sorry、零自定义 axiom）。**
把第三十六轮二进制密度引擎 `sparseBlock_density`
（`|X_l ∩ [0,2^k)| = 2^{k−⌊(k−1)/l⌋}`）平移到任意底数 `d ≥ 2`：

> **`sparseBlockD_density`：`|X_{d,l} ∩ [0,d^k)| = d^{k−⌊(k−1)/l⌋}`**

NS 2008 原文密度段只写二进制（`2^{x−x/l}`）；`d`-进精确计数是原文
「easily extends to `d`-adic expansions」的自然组成部分（同一计数论证），
仍属文献已知结果的形式化，**不是新数学**。主猜想仍 `OPEN`、整体仍 `PARTIAL`。

## 一、本轮交付

| 模块 | 内容 |
|---|---|
| `SparseBlockDensityD.lean`（新，411 行，6 条 lemma/theorem） | 主定理 `sparseBlockD_density` + 5 条辅助引理：`div_mul_cancel`（夹逼自证，零 axiom）、`div_mul_add_lt`、`dDigit_add_d_pow_of_ne`（平移引理）、`sparseBlockD_of_lt`、`div_eq_of_eq_mul` |
| `CheckSparseBlockDensityD.lean`（新，81 行） | `d = 3, l = 2`：`k = 0..4` 时 card `1, 3, 9, 9, 27`（`k=2`/`k=3` 相等——位 2 强制零）；`4 = 11₃`、`5 = 12₃ ∈ X_{3,2}`、`9 = 100₃ ∉`；5 条 `#print axioms` 仅标准三条 |

## 二、证明结构（递归乘积双射——比二进制版省力）

* **强制零位步**（`k−1 = l·m`）：`[d^{k−1}, d^k) ∩ X_{d,l} = ∅`
  （位 `k−1` 系数非零），filter 集合相等，card 不变；
* **自由位步**（`k−1` 非 `l·m` 型）：`X_{d,l} ∩ [0,d·d^{k−1})` 恰是
  `(c,u) ↦ c·d^{k−1} + u` 在 `range d ×ˢ X_{k−1}` 上的像——
  平移引理双向、除法引理单射、`Finset.card_product` 给
  `card(k) = d·card(k−1)`；
* **与二进制版的结构差异**：二进制用「支撑求和恒等式
  `Σ_{i∈S(x)} 2^i = x` + 支撑提取」构造双射；`d`-进系数非二元，
  支撑求和不还原原数——递归计数**完全避开系数唯一性引理**。

## 三、本轮踩坑记录（详见 BUILD_LOG 第三十九轮）

* `Nat.pow_succ`/`Nat.mul_succ` 的声明形状是 `.succ`——`rw` 的 keyed
  matching 对目标中的 `+1` 形状失败，须 `have` defeq 转换后再 `rw`；
* `rw [h]` 的重复替换：`m → m−1+1` 会波及目标内嵌套的 `m`——用
  `conv_lhs` 限定或 `calc` 显式；
* **omega 对变量除法/取模 atom 不施加非负约束**（纯黑盒）：
  `j/l = 0` 需显式 `Nat.zero_le _`、`j % l ≠ 0 → 0 < j % l` 需
  `Nat.pos_of_ne_zero`、`l*m ≥ 1` 需 `Nat.mul_pos`；
* 数学方向先纸上验证：`j−1 ≤ l*(m−1)` 在 `l ≥ 2` 时为假
  （正确是 `(j−1)/l < m ⟺ j−1 < m*l`）。

## 四、NS 2008 §4 形式化完成度（最终形态）

| 原文陈述 | 状态 |
|---|---|
| Theorem 4.1（2-bounded 基含任意大 Hilbert 立方） | ✅ 第三十五轮 |
| Corollary 4.2（2-bounded 基满足 ET 结论） | ✅ 第三十五轮 |
| Corollary 4.3（机制 + 结论） | ✅ 第三十六轮 |
| Corollary 4.3（密度 `2^{x−x/l}`，整数形式） | ✅ 第三十六/三十七轮 |
| Corollary 4.3 证明的 `d`-进推广（机制层） | ✅ 第三十八轮 |
| Corollary 4.3 的 `d`-进密度精确计数 | ✅ 本轮 |

**NS 2008 §4 的全部可形式化陈述（含 `d`-进推广的全部两个层面）至此
机器核验完毕。**

## 五、下一步候选

| 候选 | 内容 | 挣到底性评估 |
|---|---|---|
| **D‑I（推荐）** | **TwoBounded 链支撑参数化**：把 `binSupport` 抽象为一般支撑函数，使 `twoBounded_hilbertCube_unbounded` 对 `dSupp` 同样成立，打通 `d`-进 2-bounded ⇒ ET 结论全线 | **能到底**（机械参数化，但涉及 12 个模块） |
| **D‑J** | `d`-进密度下界的任意区间版本（对 `n` 而非 `d^k`，如第三十七轮 D‑G 的 `d`-进版） | **能到底**（第 37 轮同构平移） |
| **D‑K** | NS 2004 一般 `(d,h)` 参数化 | 工作量大，边际收益递减 |
| ~~D‑F~~ / ~~D‑G~~ / ~~D‑E~~ / ~~D‑H~~ | ~~NS 2008 Cor 4.3~~ / ~~密度下界~~ / ~~`d`-进推广~~ / ~~`d`-进密度~~ | **已完成** |
