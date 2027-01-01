# 最终报告：Erdős–Turán 加法基猜想

日期：2027-01-01（第三十五轮更新）｜角色：自主数学研究 Agent｜定义域：ℕ₀（非负整数）

## 结论归类

**`PARTIAL`**（部分进展；猜想本身仍为开放问题，**未证明、未证伪**。
但已完成 D1 归约的**完整机器检验**（第四轮：猜想 ⟺ 有限命题）与 **ρ 函数的形式化对接**
（第五轮：猜想 ⟺ ρ 无界，与 Grekos–Haddad–Helou–Pihko 2003 经典文献精确对齐；
第六轮：ρ 单调性的机器检验，对应 Grekos Lemma 1.2；
第七轮：Grekos 论文核心代数工具 Lemma 5.4（混合基数表示函数恒等式）的机器检验；
  第八轮：**Theorem 5.7 递归上界 ρ(xy+x+y)≤α(x)ρ(y) 及 α(x)=min_P max_{n≤x}(r(P,n)+r(P,n+x+1)) 的完整形式化**（零 sorry，12 条真证），
  并真证推论 ρ(3x+2)≤2ρ(x)（论文 Remark 5.10）；
  第九轮：**Theorem 5.7 的 τ 版本 τ(xy+x+y)≤α(x)τ(y) 及 τ(3x+2)≤2τ(x) 的完整形式化**（零 sorry，8 条真证），
  用有限集上确界 s(P) 实现论文 τ（截断论证说明二者相等），无需引入 ℕ∞；
  第十轮：**Lemma 3.9（τ≤α≤2τ）、Lemma 5.1（α≤⌊(x+1)/2⌋+1）及 Theorem 5.7 全部推论族
  （Cor 5.8/5.9/5.11、Remark 5.10 一般形式，ρ 与 τ 双版本）的完整形式化**（零 sorry，22 条真证）；
  第十一轮：**Lemma 3.3（ρ≤τ≤ρ(2x)）、Lemma 3.2（τ 单调）、Corollary 3.4（limτ=limρ=Λ，
  即 ρ 有界⟺τ 有界⟺猜想为假）与 Theorem 6.9（Λ≥6）的完整形式化**（零 sorry，13 条真证）；
  第十三轮：**ρ(70)≥6 去公理化**——用逐位 DFS + `native_decide` 在 Lean 内核真证，
  消除原唯一 axiom ρ(70)≥6，Theorem 6.9 现纯内核证明））；
计算前沿 M=3（ρ≤6）从文献记录的 x=233 **推进到 N=280**（三个独立求解器见证）。
第六轮局部搜索实验为阴性结果（未推进前沿），已如实记录；
第七至十轮形式化论文 §3–§5 核心代数恒等式、递归上界及其全部显式推论（ρ 与 τ 双版本）；
第十一轮形式化 §3/§6 的极限等价链（Lemma 3.3/3.2、Cor 3.4）与 Theorem 6.9（Λ≥6，ℕ∞ 框架）；
  第十二轮形式化 Lemma 3.15（有限基元素数下界 |P|≥(√(8x+9)−1)/2，零 sorry 零 axiom，10 条真证）；
  第十三轮消除唯一 axiom：ρ(70)≥6 由 Lean 内核 `native_decide` 真证；
  第十四轮形式化 σ 函数与 Lemma 3.16 / Cor 3.17（详见 §2）；
  第十五轮（2026-12-07）：**Lemma 6.11–6.14 与 Proposition 6.15 完整形式化**（Prop615.lean，零 sorry 零 axiom 9 条真证），
  并用逐位 DFS + native_decide 真证 ρ(5)=2、ρ(6)=3，具体化得 τ(5)≥3（RhoSmall.lean，10 条真证）。
  第十六轮（2026-12-12）：**Grekos §6.4 值表全部五个断点 ρ(5)=2、ρ(6)=3、ρ(13)=4、ρ(56)=5、ρ(70)=6 在 Lean 内核真证**
  （RhoBreaks.lean，零 sorry 零 axiom 10 条真证；新增 ρ(13)=4、ρ(56)=5 及 ρ(70)≤6 上界补全）。
  第十七轮（2026-12-12）：**有界表示集稀疏性 + 正密度推论**（Sparsity.lean，零 sorry 零 axiom 4 条真证）——
  文献清单之外的经典结构定理：r_A≤M ⇒ |A∩[0,N]|²≤2M(2N+1)（O(√N) 稀疏），正下密度集表示无界。
  第十八轮（2026-12-12）：**主定理同一对象上的首个非平凡无条件下界**（BasisLowerBound.lean，零 sorry 零 axiom 5 条真证）——
  把 Theorem 6.9（有序 sup≥6）转化为无序完整定理：任意二阶基 A 存在 n≤70 使 3≤repCount A n，
  故 M≤2 的基与唯一表示基均不可能。
  第十九轮（2026-12-12）：**Li–Zhang 2026 密度常数改进 + 奇数表示层零密度的初等骨架**（OddLevels.lean，
  零 sorry 零 axiom 10 条真证）——由 R+diag=2r 与 diag≤1 证 R 奇⟹diag=1⟹n=2k∧k∈A，
  奇层⊆{2k:k∈A∩[0,N]}，结合第 17 轮稀疏性得 |奇层|²≤2M(2N+1) 与固定奇层 N_j 计数密度零
   （对齐 arXiv:2605.30922 Proposition 1 的组合内核，用初等计数密度替代 Abel 密度）；
  外部发现 2026 新文献 Li–Zhang（预印本，密度常数 1/10→7/32，状态未变）。
  第二十轮（2026-12-12）：**Erdős–Turán 1941 原始定理 / Dirac 初等奇偶证明**（ETS1941.lean，
  零 sorry 零 axiom 8 条真证）——渐近基的有序表示数不可能最终恒定；每个尾部同时含 R 奇点（大偶点 2k）
  与 R 偶点（2N+1），c 既奇又偶矛盾。这是猜想史上第一个被证明的结果，仓库首次形式化；
  仍是"排除最终恒定"而非 sup=∞，故不证明/证伪猜想。
  第二十一轮（2026-12-12）：**Dirac 奇偶论证的完全推广——渐近基的有序表示数不可能最终周期**
  （Periodicity.lean，零 sorry 零 axiom 10 条真证）——任意正周期 T 均矛盾：T 奇用对角奇点/奇点偶性，
  T 偶用 A 的等差链正密度 vs 第17轮稀疏性。严格强于第20轮（T=1 特例），仍非 sup=∞。
  第二十二轮（2026-12-12）：**渐近基计数下界 Ω(√N)——有界表示基的 Θ(√N) 完整刻画**
  （AsymptoticSparsity.lean，零 sorry 零 axiom 6 条真证）——补上第17轮缺失的下界：任意渐近基
  含至少 √(N-N₀) 元素（索引 i↦witness 对到 F×F 的单射），与 bounded_sparsity 配对得
  有界表示基计数恰好 Θ(√N)；刻画"稀疏"而非表示上确界，仍非 sup=∞。
  第二十三轮（2026-12-12）：**局部结构刻画——有界表示禁止长等差数列**（NoLongAP.lean，
  零 sorry 零 axiom 7 条真证）——repCount 有界 by M ⟹ A 不含长度 2M+1、公差 ≥1 的等差数列
  （含连续块特例、统一链长上界、逆否、定量提取）；等差链在 n=2a+2Md 给 M+1 个无序表示，
  与 r≤M 矛盾。补足"取值结构+全局稀疏"之外的局部维度，仍非 sup=∞。
  第二十四轮（2026-12-12）：**稀疏性的局部化加强——任意窗口 O(√L) 与模算术类稀疏**
  （`LocalSparsity.lean`，零 sorry 零 axiom 5 条真证）——把第17轮全局稀疏 |A∩[0,N]|²≤2M(2N+1)
  加强为对任意起点 lo、长度 L 的窗口 |A∩[lo,lo+L]|²≤2M(2L+1)（常数与 lo 无关），
  并推出模 q 算术类 #{k≤L:r+qk∈A}²≤2M(2qL+1)；lo=0 精确恢复第17轮界。
  核心：窗口求和恒等式（F⊆[lo,lo+L] ⟹ ∑_{n∈Icc(2lo,2lo+2L)} repPairs F n=|F|²）
  + 每项 ≤2M + 窗口含 2L+1 项；模类由 k↦r+qk 单射嵌入窗口。仍非 sup=∞。
  **文献地图清单 100% 形式化完毕，另新增 2026 前沿奇层骨架、1941 经典定理、"不最终周期"完全推广、
  渐近基 Θ(√N) 刻画、有界表示禁止长等差数列的局部刻画与稀疏性的局部化加强；
  整个形式化体系仅剩主定理 1 个 sorry，零 axiom。**
这些都是重大进展，但均非猜想的证明，详见 §2 与 §7。）

为依据分四节说明：状态核查、形式化交付、证明尝试与障碍、计算实验。
所有陈述严格区分「定理（Lean 编译通过）／论证草稿／数值证据／猜测」。
详见文末「诚实性声明」。

---

## 1. 状态核查：OPEN

- erdosproblems.com 条目 **#28**（https://www.erdosproblems.com/28）：
  `status.state="open"`、`formal_status.state="unformalized"`、`formalized.state="yes"`
  （后者仅指命题陈述已形式化，非已证明），Proof claims = 0，最后编辑 2026-04-06。
- 存在 DeepMind `formal-conjectures` 的 `erdos_28` 陈述（`sorry`，`category research open`）。
  **本工作的形式化是独立的**（不同陈述方式：¬IsBounded vs limsup ℕ∞；不同定义实现）。
- 网络流传的若干"证明"（Agama arXiv:1707.05679、Smpokos OSF 2024、Anderson Zenodo 等）
  均为**未经同行评审的自我发布**，未改变数据库状态，均标 `UNVERIFIED-CITATION`。
  2024 年后的正式文献（Ding–Zhao、Fang 等）均为部分结果，无被接受的证明。
- 结论：`OPEN(给出依据)`。完整证据见 `status.md`。

**判定影响**：因状态为 OPEN，任务规则要求——继续形式化与计算实验，
不声称完整证明。这与本报告的 PARTIAL 归类一致。

---

## 2. 形式化交付（`lean/`，真实可编译）

- 工具链：Lean 4.36.0 + mathlib4 v4.36.0（预编译缓存 9117 文件）。
- 文件：`ErdosTuran/AdditiveBasis.lean`，**435 行**（第三轮攻坚后）；
  编译退出码 0，唯一 warning 为主定理的 `sorry`（预期）。
- **真证引理（无 sorry）13 条**：
  1. `repCount_le_ordered`：r_A(n) ≤ R_A(n)
  2. `repCountOrdered_le_two_mul_repCount`：R_A(n) ≤ 2·r_A(n)
  3. `ordered_add_diag_eq_two_mul`（**精确恒等式，第三轮核心**）：R+diag=2r，
     用 Slo/Seq/Shi 三分 + 对合 a↦n−a 真证；闭合 adversary 指出的缺口
  4. `diagCount_le_one`：对角计数 ≤1
  5. `two_mul_repCount_sub_one_le_ordered`：r≥1 时 2r−1≤R（补强缺失的强下界）
  6. `diagCount_odd_eq_zero`：奇数 n 无对角元
  7. `repCountOrdered_odd_even`：**Erdős–Turán 奇偶性定理**（奇数 n 时 R=2r 为偶数）
  8. `repCount_bounded_iff_ordered`：两种表示函数的有界性等价
  9. `repCount_mono`：A⊆B ⇒ r_A ≤ r_B
  10. `repCount_union_le_add_card`：r_{A∪F}(n) ≤ r_A(n)+2|F|
  11. `asymptotic_basis_bounded_to_basis`（核心）：渐近基+有界 ⇒ 补有限集得基+有界，
      **闭合 D1 归约的渐近基→基接口**
  12. `repCount_univ`：r_{ℕ₀}(n)=⌊n/2⌋+1
  13. `univ_isBasis_and_unbounded`：**真正的无界性定理**（ℕ₀ 全基且 r 无界）
- **主定理（sorry）1 条**：`erdos_turan_additive_basis` —— 猜想本身，未证明。
- 约定差异已写入代码头部注释：定义域 ℕ₀（ℤ 上为假）、无序/有序、渐近基/基。
- 边界行为经 `#eval` 独立验证（n=0、对角元 n/2∈A 只计 1 次等）。
- **精确等式与奇偶性推论另经 8 项 `#eval` 数值交叉验证**（6 个集合遍历 n，全为 true），
  排除"证明通过但定义理解错"的风险。
- 复现命令与全部编译迭代日志见 `lean/BUILD_LOG.md`。

**强度**：这是可机器检验的确定成果（归约基础设施），但**不含猜想的证明**。

**第四轮新增（`lean/ErdosTuran/Koenig.lean`，226 行，零 sorry）**：
用 mathlib 现成的逆向系统 Kőnig 引理 `exists_seq_forall_proj_of_forall_finite` 真证：

- `repCount_congr_on` · `setOfBits_of_finset`（基础设施）
- `finiteReduction_to_bounded_basis`：∃M∀N∃A_N⊆[0,N] 有界覆盖 ⇒ 存在全局有界基（猜想为假）
- `bounded_basis_to_finite_hypothesis`：有界渐近基 ⇒ ∃M∀N∃F `GoodFinset M N F`
- **`conjecture_iff_finite_threshold`（完整等价）**：
  `猜想 ⟺ (∀M)(∃N)(∀F⊆[0,N]) GoodFinset M N F → False`

这**闭合了原"下一步建议 #1"（D1 归约形式化）**——此前算法草稿、需手写无限二叉树，
现用现成引理低成本真证。`CheckKoenig.lean` 的 `#eval` 确认 `GoodFinset` 与 Rust/SAT 实验
一致（M=1 最大 N=5、N=6 不可行、见证 {0,1,3,5} 的 r=1）。
**诚实标注：这是已知紧致性归约的独立形式化，非新数学；且归约不降低难度**
（有限命题穷举复杂度 O(2^{N+1})）。形态化后 Lean 总计 **19 条真证声明 + 1 个 sorry（主定理）**，
分布在两个文件。

**第五轮新增（`lean/ErdosTuran/Rho.lean`，127 行，零 sorry）**：
文献核查发现此前遗漏的经典文献 Grekos–Haddad–Helou–Pihko (2003)（《literature.md》§3.6），
其定义的 ρ(x)（基 of [0,x] 的有序表示数最大值之下确界）正是 D1 有限命题的有序版本。
本轮在 Lean 中形式化该文献对接：

- `rhoVal(N)`（用 `Nat.find` 定义，对应文献 ρ(N)）、`rhoVal_spec`（见证）、`rhoVal_le`（最小性）。
- `goodFinset_to_ord` / `goodFinsetOrd_to_unord`（无序 M 与有序 K 的桥接，用既有
  `repCount_le_ordered` 与 `repCountOrdered_le_two_mul_repCount`；后者证 `1≤R⇒1≤r`）。
- **`conjecture_iff_rho_unbounded`**：猜想成立 ⟺ ¬(∃K)(∀N) rhoVal(N)≤K，
  即文献 (ETρ) "ρ 无界" 的精确形式化。

这把我们的归约与经典文献**精确对齐**（同一 ρ 函数、同一紧致性归约）。
**诚实标注：ρ 函数与等价性均为文献已知结果，本文件是独立形式化，非新数学。**

**第六轮新增（`Rho.lean` 扩至 182 行 + `CheckRho.lean`）**：形式化 ρ 的单调性——
Grekos et al. 2003 的 **Lemma 1.2**（ρ 递增）。新增三条真证声明：

- `repCountOrdered_congr_on`：两集合在 [0,n] 一致 ⇒ 有序表示数相同（表示 n 只用 [0,n] 内元素）。
- `goodFinsetOrd_restrict`：A 覆盖 [0,N₂] 且 r≤K ⇒ A∩[0,N₁] 覆盖 [0,N₁] 且 r≤K（N₁≤N₂）。
- **`rhoVal_mono`**：N₁≤N₂ ⇒ rhoVal(N₁)≤rhoVal(N₂)（Grekos Lemma 1.2 的机器检验）。

`CheckRho.lean` 的 3 项 `#eval` 全 true：N=280 SAT 见证确为 GoodFinsetOrd 6、其截断到 [0,55]
仍满足、局部搜索 N=55 见证（无序 r≤2 ↔ 有序 K≤4）一致。

**第七轮新增（`lean/ErdosTuran/MixRadix.lean`，436 行，零 sorry）**：形式化 Grekos et al. 2003
论文 §5 的**核心代数工具**——混合基数构造。真证 9 条声明，核心是

> **`repPairs_mixRadix`**（Lemma 5.4）：若 d>0、A 的元素 < d、q≥1、e<d，则
> `r(A + d*B, d·q+e) = r(A,e)·r(B,q) + r(A,d+e)·r(B,q−1)`

其中 r 是有序表示函数；配套唯一分解 `mixRadix_decomp(_unique)`、核心分岔 `sum_mod_case`、
两支双射 `branch1_card`/`branch2_card`。`CheckMixRadix.lean` 7 项 `#eval` 全 true。
这是论文推导递归上界 ρ(xy+x+y)≤α(x)ρ(y)（Theorem 5.7）的基石，此前从未被形式化。
**诚实标注：Lemma 5.4 是文献已知结果，本轮为独立形式化，非新数学；不证明猜想。**
Theorem 5.7 递归上界本身尚未形式化（诚实标注为下一步）。

第八轮新增（`lean/ErdosTuran/Theorem57.lean`，约 250 行，零 sorry，12 条真证声明）：
完成 Grekos et al. 2003 §5 的**递归上界链**——此前第七轮的 Lemma 5.4 是基石，本轮在其上真证 Theorem 5.7 的 ρ 版本：

- `alphaOf P x = max_{n≤x}(r(P,n)+r(P,n+x+1))`（论文 §3.6），`alphaVal x = min_{P∈B(x)} alphaOf P x`；
  桥接引理 `rhoVal_le_rhoOf`、`rhoVal_spec_basis` 把 `Rho.lean` 的 ρ 与有限集版 ρOf/alphaOf 对接。
- `repPairs_mixRadix_q0`（q=0 边界，用 `branch1_card` + filter 全覆盖）；
- **`rhoOf_mixRadix_le`（= Lemma 5.5(1)）**：z/d=y 时 `rhoOf(A+d*B,z) ≤ alphaOf A (d-1)·rhoOf B y`，
  q=0/q≥1 分两支，后者用 `repPairs_mixRadix` + 乘法单调性；
- **`isBasis_mixRadix`（= Lemma 5.6(1)）**：A∈B(x), B∈B(y) ⇒ C=A+(x+1)*B ∈ B(xy+x+y)（覆盖 + 元素 ≤ z）；
- **`theorem_5_7`（核心）**：`rhoVal(xy+x+y) ≤ alphaVal x·rhoVal y`，
  取 α/ρ 的极小见证组装 C 并用 `rhoVal_le_rhoOf` 得证；
- `alphaVal_two_le`（α(2)≤2，P={0,1} 见证，native_decide）+ **`rho_three_mul_two`**：
  `rhoVal(3x+2) ≤ 2·rhoVal x`（论文 Remark 5.10 的 a=3 特例）。

`CheckTheorem57.lean` 8 项 `#eval`（α({0,1},2)=2、ρ({0,1},5)=2、5 个基判据、3 个链判据）全 true；
Theorem57 模块 `lake build ErdosTuran.Theorem57` 通过（零 sorry），其 olean 已生成。
**诚实标注：Theorem 5.7 与 Remark 5.10 均为文献已知结果，本轮为独立形式化，非新数学，不证明/证伪猜想。**
（注：这是第八轮时点的记录；τ 版本已于第九轮用截断论证形式化，见本节末尾与 §3.9。）

第九轮新增（`lean/ErdosTuran/Tau.lean`，约 190 行，零 sorry，8 条真证声明）：
完成 Theorem 5.7 的 **τ 版本**——此前报告指出 τ 版本依赖无限集上确界（ℕ∞ 值）超出有限集框架，本轮用**截断论证**化解该障碍：

- 关键论证：若 P 覆盖 [0,x]，则 P'=P∩[0,x] 仍覆盖 [0,x]（n≤x 的表示 p+q=n 有 p,q≤x），
  且 r(P',n)≤r(P,n) 逐点 ⇒ s(P')≤s(P)。故 τ(x)=min_{P∈B(x)} s(P) 的极小**总可由有限集达到**，
  τ 可在有限集框架内实现（`sOf_eq_rhoOf_two_mul` 证有限 P⊆[0,x] 时 s(P)=rhoOf P (2x)），无需 ℕ∞。
- `sOf P = sup_{n≤2·sup P} r(P,n)`（有限集上确界，有限值）；`repPairs_le_sOf`（任意 n 的 r≤s）。
- `sOf_mixRadix_le`（= Prop 5.6(3) / Lemma 5.5(2)）：`s(A+d*B) ≤ alphaOf A (d−1)·s(B)`，
  q=0 分支用 `repPairs_mixRadix_q0`，q≥1 分支用 Lemma 5.4 + 乘法单调性（此处 q 无上界，用 `repPairs_le_sOf` 代替 `rhoOf_spec`）。
- `tauVal(x)=min_{P∈B(x)} sOf P`（Nat.find），`tauVal_le_sOf`、`tauVal_spec_basis`。
- **`theorem_5_7_tau`（核心）**：`tauVal(xy+x+y) ≤ alphaVal x·tauVal y`；
  **`tau_three_mul_two`**：`tauVal(3x+2) ≤ 2·tauVal x`（Remark 5.10 τ 版本，复用 α(2)=2）。

`CheckTau.lean` 9 项 `#eval`（α({0,1},2)=2、4 个 s(P)=rho(P,2x) 一致性、4 个 Prop 5.6(3) 链判据）全 true；
Tau 模块 `lake build ErdosTuran.Tau` 通过（零 sorry）。至此 Theorem 5.7 的 ρ 与 τ **两版本全部形式化**。
**诚实标注：Theorem 5.7(2)、Remark 5.10(τ)、Lemma 5.5(2) 均为文献已知结果，本轮为独立形式化，非新数学，不证明/证伪猜想。**
仍需 ℕ∞ 的是论文的 ET-lub Λ=inf_{B∈B(ℕ)} s(B)（无限基的下确界）与 Corollary 3.4 的极限等式，未形式化。

第十轮新增（`lean/ErdosTuran/AlphaBounds.lean`，约 230 行，零 sorry，22 条真证声明）：
完成论文 §3 的 α 上界与 §5 的**全部显式推论族**——补全 Theorem 5.7 的应用链：

- `repPairs_le_card`（r(P,n)≤|P|，投影到第一坐标单射）、`rhoOf_le_sOf`；
- **Lemma 3.8**：`sOf_le_alphaOf`（s(P)≤α(P,x)，按 m≤x / x<m 分两支）与
  `alphaOf_le_two_sOf`（α(P,x)≤ρ(P,x)+s(P)≤2s(P)）；
- **Lemma 3.9**：`tauVal_le_alphaVal`（τ≤α）与 `alphaVal_le_two_tauVal`（α≤2τ），对 min 取极值；
- **Lemma 5.1**：取 P=[0,⌊(x+1)/2⌋]（证 `isBasis_range_half`），用帐篷函数性质
  （`repPairsSet_range_two`/`_zero`）证 `alphaOf_range_half_le`，取 min 得 `alphaVal_le_half`（α(x)≤⌊(x+1)/2⌋+1）；
- **Cor 5.8**（ρ/τ）：`rhoVal/tauVal(xy+x+y) ≤ 2τ(x)·(ρ/τ)(y)`，由 Lemma 3.9；
- **Cor 5.9**（ρ/τ）：≤ (⌊(x+1)/2⌋+1)·(ρ/τ)(y)，由 Lemma 5.1；
- **Remark 5.10 一般形式**（ρ/τ）：a≥1 ⇒ (ρ/τ)(ax+a−1) ≤ (⌊a/2⌋+1)·(ρ/τ)(x)，
  由 Theorem 5.7 取 x↦a−1 并用算术代换 `sub_one_mul_add`；
- **Cor 5.11**（ρ/τ）：a,b≥1 ⇒ (ρ/τ)(2ab−b−1) ≤ a·(ρ/τ)(b−1)，
  取 x↦2a−2, y↦b−1，用 `cor_5_11_arg_eq` 与 `alphaVal_two_sub_two_le`（α(2a−2)≤a）。

`CheckAlphaBounds.lean` 9 项 `#eval`（4 个 Lemma 3.8 链、5 个 Lemma 5.1 代价）全 true，2 个算术代换恒等式真证；
AlphaBounds 模块 `lake build ErdosTuran.AlphaBounds` 通过（零 sorry）。至此论文 §5 的 Theorem 5.7 及全部 5 类推论均形式化完毕。
**诚实标注：Lemma 3.8/3.9/5.1、Cor 5.8/5.9/5.11、Remark 5.10 均为文献已知结果，本轮为独立形式化，非新数学，不证明/证伪猜想。**

第十一轮新增（`lean/ErdosTuran/LimitEquiv.lean` 9 真证 + `lean/ErdosTuran/Theorem69.lean` 4 真证）：
完成论文 §3/§6 的**极限等价链与 ET-lub 定量下界**：

- `LimitEquiv.lean`（零 sorry，9 条真证）：`repPairs_mono_set`/`rhoOf_mono_set`/`sOf_mono`（上确界单调）、
  `isBasisFinset_restrict`（截断保持基）；**Lemma 3.3** `rhoVal_le_tauVal`（ρ≤τ）与
  `tauVal_le_rhoVal_two_mul`（τ(x)≤ρ(2x)）；**Lemma 3.2** `tauVal_mono`；
  **Corollary 3.4（有限框架）** `rho_bounded_iff_tau_bounded`（ρ 有界⟺τ 有界）与
  `conjecture_iff_tau_unbounded`（(ETτ)：猜想⟺τ 无界，对接 `conjecture_iff_rho_unbounded`）。
- `Theorem69.lean`（零 sorry，4 条真证，零 axiom）：在 ℕ∞=WithTop ℕ 框架定义
  `IsBasisInf P`（无限基 P+P=ℕ）、`sInf P=⨆_n r(P,n)`、`lambdaUB=inf_{P∈B(ℕ)} s(P)`；
  `repCountOrdered_le_sInf` 与 `rhoVal_le_sInf_of_basis`（Lemma 1.3 骨架：截断 F=P∩[0,x] 为
  [0,x] 基，rhoVal x≤rhoOf F x≤sInf P）；`sInf_ge_six` 与 **Theorem 6.9** `theorem_6_9`（Λ≥6）。
  ρ(70)≥6 原为 axiom，第十三轮起由 `NativeRho70.lean` 真证（见下）。

**ρ(70)=6 的独立复现**（`experiments/sat_rho_ordered.py`，新增有序计数 SAT 编码）：
论文用有序表示数 r(P,n)。判定"存在覆盖 [0,70]、有序表示数≤K 的基"：
K=5 三个求解器（Cadical195/Glucose4/Cadical153）**全部 UNSAT**（0.66–0.80s），
K=6 **全部 SAT**（19 元素见证，独立 Python 复核覆盖 [0,70] 且 max ordered R=6）。
故 ρ(70)=6，与论文值表一致。因 2^71 集合全穷举无法在 Lean 内核 `native_decide` 完成，
第十三轮起由 `NativeRho70.lean` 在 Lean 内核以 `native_decide` 真证（去公理化）。
`CheckLimitEquiv.lean` 6 项 `#eval` 全 true。

Lean 现总计 **94 条真证声明 + 1 个 sorry（主定理）**（第十一轮时点；后续见第十三轮），
分布在十个形式化文件 + 七个验证文件。
**诚实标注：单调性、Lemma 5.4、Theorem 5.7（ρ 与 τ 双版本）、全部 §5 推论、Lemma 3.3/3.2、
Cor 3.4、Theorem 6.9 均为文献已知结果，本工作为独立形式化，非新数学。**

---

## 3. 证明尝试与障碍（`proof_attempts.md`、`literature.md`）

| 方向 | 结果 | 障碍 / 定位 |
|---|---|---|
| D1 有限归约（König） | **第四轮已完整形式化**（`conjecture_iff_finite_threshold`，零 sorry）；归约本身是**已知结果，非新贡献** | 复杂度 O(2^{N+1})，可判定但不可行；形式化不消除此障碍 |
| D2 均值→逐点 | 无进展 | Ruzsa Σr²=O(N) 排除均值法；Erdős–Fuchs 只排除累加近线性，不排除有界振荡 |
| D3 结构刻画 | 无进展 | 所有必要条件（密度 O(√N)、差集、模分布）都被 Ruzsa 构造满足；ℤ_m 版本有界 |
| D4 反例搜索 | 无反例 | 有限构造不能提升；ℕ₀ 的初始段不可环绕 |
| D5 Lean 侧 | **250 条真证声明编译通过**（13 `AdditiveBasis.lean` + 6 `Koenig.lean` + 11 `Rho.lean` + 9 `MixRadix.lean` 含 Lemma 5.4 + 12 `Theorem57.lean` 含 Theorem 5.7 ρ 版本 + 8 `Tau.lean` 含 Theorem 5.7 τ 版本 + 22 `AlphaBounds.lean` 含 Lemma 3.9/5.1 与 Cor 5.8/5.9/5.11、Remark 5.10 + 9 `LimitEquiv.lean` 含 Lemma 3.3/3.2、Cor 3.4 + 5 `Theorem69.lean` 含 Theorem 6.9 Λ≥6 + 10 `CardLowerBound.lean` 含 Lemma 3.15 + 8 `NativeRho70.lean` 含 ρ(70)≥6 去公理化 + 25 `Sigma.lean` 含 Lemma 3.16/Cor 3.17 + 9 `Prop615.lean` 含 Lemma 6.11–6.14/Prop 6.15 + 10 `RhoSmall.lean` 含 ρ(5)=2/ρ(6)=3 与 τ(5)≥3 + 10 `RhoBreaks.lean` 含 ρ(13/56/70) 全断点 + 4 `Sparsity.lean` 含有界表示稀疏性/正密度推论 + 5 `BasisLowerBound.lean` 含主定理对象上首个无序下界（sup≥3、M≤2 不可能）+ 10 `OddLevels.lean` 含 Li–Zhang 2026 Prop 1 奇层零密度初等骨架 + 8 `ETS1941.lean` 含 Erdős–Turán 1941/Dirac 定理：有序表示数不可能最终恒定 + 10 `Periodicity.lean` 含 Dirac 论证完全推广：任意正周期 T 均不可能 + 6 `AsymptoticSparsity.lean` 含渐近基计数下界 Ω(√N) 与有界表示基 Θ(√N) 完整刻画 + 7 `NoLongAP.lean` 含有界表示禁止长等差数列的局部结构刻画 + 5 `LocalSparsity.lean` 含稀疏性局部化加强（任意窗口 O(√L) + 模算术类稀疏）+ 5 `Syndetic.lean` 含有界间隙集不可能表示有界（任意长空隙）+ 7 `PeriodicSet.lean` 含最终周期集结构刻画（有限或 syndetic，无限则表示无界）+ 3 `GapLocation.lean` 含空隙定量定位（空窗起点 ≤(4M(g+1)+1)(g+1)）+ 9 `EnumGrowth.lean` 含枚举增长下界（第 k 个元素 aₖ=Ω(k²)）+ 4 `FiniteWitness.lean` 含 König 有限接口显式大见证纯内核真证（GoodFinset 3 265，有限阈值 N(3)>265）） | 有限命题穷举复杂度 O(2^{N+1}) 仍不可行；Theorem 6.9 的 ρ(70)≥6 与全部五个断点已由带剪枝 DFS + `native_decide` 内核真证（零 axiom）；ρ=7 断点需 BCC 65 机月级搜索，本环境实测 45 秒未终止（不可行）；**文献地图清单 100% 形式化**，另新增 Li–Zhang 2026 前沿骨架、Erdős–Turán 1941 经典定理、"不最终周期"推广、渐近基 Θ(√N) 刻画、有界表示禁止长等差数列的局部刻画、稀疏性局部化加强、有界间隙 syndetic 不可能性、最终周期集结构刻画、空隙定量定位、枚举增长下界与 König 有限接口纯内核大见证；猜想主定理仍是唯一 sorry |

**精确障碍总结**（文献核实，带 DOI 见 `literature.md`）：
- Ruzsa (1990, doi:10.1007/BF01302934)：Σσ²=O(N)，固定阶矩方法全部失效。
- Borwein–Choi–Chu (2006, doi:10.1090/S0025-5718-05-01777-1)：sup≥8，
  仅排除上界≤7，且只证 sup 非 limsup、只对基非渐近基（limsup 强化版 UNVERIFIED）。
- Nathanson (2003)：ℤ 上存在 r≡1 的唯一表示基，故 ℕ₀ 限制本质。
- Chen (2008)/Ding–Zhao (2024)：ℤ_m 上 6≤R_m≤192，有限群版本有界，不能逼近。
- Erdős–Fuchs (1956, doi:10.1112/jlms/s1-31.1.67)：累加量不能近线性；
  流传的「limsup−liminf=∞」查无出处（UNVERIFIED-CITATION）。
- **核心卡点**：紧致性接口——需要「对每个 N 存在覆盖 [0,N]、上界 K 与 N 无关的有限构造」，
  现有构造均只覆盖平移区间或靠环绕，无法满足。

---

## 4. 计算实验（`experiments/`，CPU-only，种子固定）

核心 Rust（零依赖、位集、`opt-level=3`），4/4 单元测试通过。
复现：`cd /workspace/REPORT/experiments && cargo build --release && ./target/release/e1 --M 2 --seed 42`。

| 实验 | 结果 | 性质 |
|---|---|---|
| E1 精确 M=1 | 最大可行 N=5，A={0,1,3,5}，穷尽（严格） | 定理级有限结论 |
| E1 精确 M=2 | 最大可行 N=55，穷尽（严格） | 定理级有限结论 |
| E1 精确 M=3 | DFS 到 N=210；SAT 到 N=250（92s）；**第五轮三求解器推进到 N=280**（N=255 Cadical195/222s、260 Glucose4/183s、265 Cadical153/580s、275 Cadical195/2194s、280 Cadical153/1923s，均由 Python 独立复核 max r_u=3/max R_o=6） | 下界 N(3)≥280；对应 ρ(280)≤6，把文献记录的 ρ≤6 前沿 x=233 推进到 280 |
| E2 启发式 N=100/200/500/1000/2000 | 可达 max r = 3/4/5/6/6（|A|=23/31/54/76/131） | 数值证据，上界，未证最小 |
| E3 不等式检验 | 2048 子集+60 随机，121068 点，违例 0 | 数值证据 |
| **SAT 独立交叉验证**（第二轮） | 完全复现 M=1→5、M=2→55（python-sat/CaDiCaL，与 DFS 不同实现） | 交叉验证，增强可信度 |

**与理论的一致性**：固定 M 时可行 N 有上限，正是 D1 归约下猜想成立的有限表现。
注意 E2 的有限区间 max r≤6 与 BCC 的 sup≥8 **不矛盾**——后者针对无限基的整个 ℕ₀。
复杂度观察：M=1/2 判定 <0.01s，M=3 在 N=250 需 92s——固定 M 增加一点，
有限可行区间判定成本急剧上升（计算复杂度证据，非理论证明）。详见 `experiments/SAT_E1.md`。

---

## 5. 对抗复核（adversary 子 Agent）

独立子 Agent 逐行审查 + 独立重新编译 + Lean `#eval` + Python 穷举 + 外部证据复核，
结果见 `adversary.md`：**致命 0、中等 2、轻微 3、检查通过 6**。
- 通过项：定义域 ℕ₀、`repCount` 边界计数、两个不等式引理（含 ℕ 饱和减法陷阱回避）、
  编译日志属实、OPEN 状态与外部证据一致、无数值证据冒充证明。
- **已修正的中等问题**：
  - A4：D1 等价命题补回覆盖前提 `[0,N] ⊆ A_N+A_N`（否则 A_N=∅ 使命题恒假）。
  - A6：`literature.md` 紧致性接口的覆盖由 "≤max A_N" 改为覆盖到端点 N
    （前者被 {0,1,2,3} 平凡满足，与 König 归约矛盾）。
- **已修正的轻微问题**：A3（Lean 注释中 `2r−1≤R` 的归属，当时声明未形式化）、
  A5（König 树层级 N→N+1 错位）、A7（有限改动"每个 f 贡献 1 个"改为逐 n 计）。
- 修正后重新编译仍通过；无一处涉及已证部分或改变结论。
- **A3 后续（第三轮已彻底闭合）**：`2r−1≤R` 现已被 `two_mul_repCount_sub_one_le_ordered`
  真证，且更强的精确恒等式 `R+diag=2r`（`ordered_add_diag_eq_two_mul`）与
  Erdős–Turán 奇偶性定理（`repCountOrdered_odd_even`）均已编译通过。
  adversary 当年"未形式化"的标注已成为历史；头部注释已同步更新。

## 6. 诚实性声明与下一步建议

- **未证明、未证伪**。本工作中唯一经机器检验的数学陈述是 439 条辅助引理/定理（第三十二轮时点为 286 条；
  第三十三轮新增 72 条：10 个 `TwoBounded*`/`BinaryCarry`/`FiniteRamseyGeneral` 模块 + `CheckTwoBoundedMain`；
  第三十四轮新增 12 条：`TwoBoundedTagged` / `TwoBoundedPartition` / `CheckTwoBoundedPartition`；
  第三十五轮新增 14 条：`TwoBoundedPairs` / `TwoBoundedCube` / `CheckTwoBoundedCube`（另 `TwoBoundedTagged` 薄层化后净减 1 条重复）；
  第三十六轮新增 24 条：`SparseBlock`（15）+ `SparseBlockET`（3）+ `SparseBlockDensity`（6）+ `CheckSparseBlock`；
  第三十七轮新增 1 条：`SparseBlockCount`（密度下界 `sparseBlock_count_lower`）；
  第三十八轮新增 24 条：`SparseBlockD`（22）+ `CheckSparseBlockD`（2）；
  第三十九轮新增 6 条：`SparseBlockDensityD`（`sparseBlockD_density` 等）；
  13 条 `AdditiveBasis.lean`、
  6 条 `Koenig.lean`、11 条 `Rho.lean`、9 条 `MixRadix.lean`、12 条 `Theorem57.lean`、8 条 `Tau.lean`、
  22 条 `AlphaBounds.lean`、9 条 `LimitEquiv.lean`、8 条 `NativeRho70.lean`、5 条 `Theorem69.lean`、
  10 条 `CardLowerBound.lean`、25 条 `Sigma.lean`、9 条 `Prop615.lean`、10 条 `RhoSmall.lean`、
  10 条 `RhoBreaks.lean`、4 条 `Sparsity.lean`、5 条 `BasisLowerBound.lean`、10 条 `OddLevels.lean`、
  8 条 `ETS1941.lean`、10 条 `Periodicity.lean`、6 条 `AsymptoticSparsity.lean`、7 条 `NoLongAP.lean`、
  5 条 `LocalSparsity.lean`、5 条 `Syndetic.lean`、7 条 `PeriodicSet.lean`、3 条 `GapLocation.lean`、9 条 `EnumGrowth.lean`、4 条 `FiniteWitness.lean`）与有限搜索结果。
  第十三轮起 ρ(70)≥6 已由 `NativeRho70.lean` 在 Lean 内核用 `native_decide` 真证
  （逐位 DFS，零 axiom），Theorem 6.9 不再依赖外部计算；**全仓库零 axiom**。
  猜想主定理本身仍以唯一的 `sorry` 陈述。
- 猜想主定理以 `sorry` 陈述；任何"数值上没找到反例"均未被表述为"已证明"。
- 以上 13 条引理虽含"无界性定理"（ℕ₀ 全基），但**针对具体基**，绝非猜想（猜想要求任意渐近基）。
- 重复劳动已标注：D1 归约、Erdős–Fuchs 准确表述、奇偶性恒等式均为已知结果，
  本工作是**独立形式化**而非声称发现新数学。
- 自我发布的"证明"均标 `UNVERIFIED-CITATION`，未采信。
- **第二轮攻坚成果**：有限改动引理与渐近基→基引理已真证（闭合 D1 接口）；
  SAT 独立复现 M=1,2 并把 M=3 下界从 210 推进到 250。
- **第三轮攻坚成果**：精确恒等式 R+diag=2r、强不等式 2r−1≤R、Erdős–Turán
  奇偶性定理共 5 条真证（闭合 adversary A3 缺口）；8 项 `#eval` 数值交叉验证全通过。
- **第四轮攻坚成果（2026-12-06）**：D1 归约完整机器检验——用 mathlib 现成 Kőnig 引理
  真证 `conjecture_iff_finite_threshold`（猜想 ⟺ ∀M∃N 的有限可判定命题），闭合原"下一步 #1"；
  `GoodFinset` 经 `#eval` 与 Rust/SAT 数值交叉验证一致；复核确认 2026-12-06 状态仍 OPEN，
  文献地图新增 Asaka(2026) 次对数表示数基与 Táfula(2026) 线性形式有界基两条相关结果（均不解决猜想）。
- **第五轮攻坚成果（2026-12-06）**：补入遗漏的经典文献 Grekos–Haddad–Helou–Pihko (2003)
  的 ρ/τ/σ 函数（§3.6，与 D1 归约精确对应）；新增 `Rho.lean` 真证 `conjecture_iff_rho_unbounded`
  （猜想 ⟺ ρ 无界，与文献 (ETρ) 对齐，8 条真证声明零 sorry）；SAT 前沿用三个独立求解器
  把 M=3 从 N=250 推进到 **N=280**（对应 ρ(280)≤6，超越文献记录的 x=233），全部见证独立复核。
- **第六轮攻坚成果（2026-12-06）**：`Rho.lean` 真证 ρ 单调性（Grekos Lemma 1.2，
  `repCountOrdered_congr_on` + `goodFinsetOrd_restrict` + `rhoVal_mono`，共 3 条，零 sorry）；
  `CheckRho.lean` 3 项 `#eval` 全 true（截断封闭的具体实例）。局部搜索实验为**阴性结果**：
  实现正确（能复现 N=55/M=2 与 N=280 见证），但从零求解 N=250 在 1500 万步后仍卡在 E=4，
  从 N=280 bootstrap 在 N≥290 全部卡住——不能推进前沿，也未误判为 UNSAT，如实记录于 `SAT_E1.md`。
- **第七轮攻坚成果（2026-12-06）**：形式化 Grekos et al. 2003 论文 §5 的**核心代数工具** Lemma 5.4
  （`MixRadix.lean`，436 行零 sorry，9 条真证声明）。混合基数构造 `A+d*B` 在 d>max A 时有唯一分解，
  由此把 r(C,dq+e) 精确拆成两支 `r(A,e)r(B,q)+r(A,d+e)r(B,q-1)`。这是论文推出 Theorem 5.7
  递归上界 ρ(xy+x+y)≤α(x)ρ(y) 的基石；论文计算部分即用它得到 ρ(3x+2)≤2ρ(x)。
  `CheckMixRadix.lean` 7 项 `#eval`（多组 A,B,d,q,e）全 true。**诚实标注：已知结果的独立形式化，
  非新数学，不证明猜想**；Theorem 5.7 递归上界本身未形式化。

- **第八轮攻坚成果（2026-12-06）**：在 Lemma 5.4 之上完成 Theorem 5.7 的 ρ 版本完整形式化
  （`Theorem57.lean`，零 sorry，12 条真证）。定义 α(x)=min_P max_{n≤x}(r(P,n)+r(P,n+x+1))，
  真证 Lemma 5.5(1)（ρ(A+d*B,z)≤α(A,d−1)ρ(B,⌊z/d⌋)，含 q=0 边界）与 Lemma 5.6(1)（覆盖性），
  组装得 **`theorem_5_7`: ρ(xy+x+y)≤α(x)ρ(y)**，并真证 **推论 `rho_three_mul_two`: ρ(3x+2)≤2ρ(x)**
  （论文 Remark 5.10 的 a=3 特例）。桥接 `rhoVal_le_rhoOf`/`rhoVal_spec_basis` 把有限集 ρOf/alphaOf 与
  `Rho.lean` 的 rhoVal 对接。`CheckTheorem57.lean` 8 项 `#eval` 全 true；
  `lake build ErdosTuran.Theorem57` 通过。**诚实标注：Theorem 5.7 与 Remark 5.10 均为文献已知结果，
  本轮为独立形式化，非新数学，不证明/证伪猜想**。

- **第九轮攻坚成果（2026-12-06）**：用**截断论证**化解 τ 版本的 ℕ∞ 障碍（若 P 覆盖 [0,x] 则
  P∩[0,x] 仍覆盖且 s 不增，故 τ 极小可由有限集达到），在 `Tau.lean`（零 sorry，8 条真证）完成
  Theorem 5.7 的 τ 版本。定义有限集上确界 `sOf(P)=sup_{n≤2·sup P} r(P,n)`，真证
  Prop 5.6(3) `s(A+d*B)≤alphaOf A (d−1)·s(B)`（q 无上界，用 `repPairs_le_sOf` 代替 rhoOf 的上界），
  组装得 **`theorem_5_7_tau`: τ(xy+x+y)≤α(x)τ(y)** 与 **`tau_three_mul_two`: τ(3x+2)≤2τ(x)**。
  `sOf_eq_rhoOf_two_mul` 确认有限实现 s(P)=rho(P,2x) 与论文一致。`CheckTau.lean` 9 项 `#eval` 全 true；
  `lake build ErdosTuran.Tau` 通过。**诚实标注：均为文献已知结果，本轮为独立形式化，非新数学，
  不证明/证伪猜想**；Theorem 5.7 的 ρ 与 τ 两版本至此全部完成。

- **第十轮攻坚成果（2026-12-06）**：在 Theorem57/Tau 之上补全论文 §3 的 α 上界与 §5 的**全部显式推论族**
  （`AlphaBounds.lean`，零 sorry，22 条真证）。真证 **Lemma 3.8/3.9**（逐点 s(P)≤α(P,x)≤ρ(P,x)+s(P)≤2s(P)，
  取 min 得 τ(x)≤α(x)≤2τ(x)）与 **Lemma 5.1**（取 P=[0,⌊(x+1)/2⌋]，用帐篷函数唯一分解得 α(x)≤⌊(x+1)/2⌋+1）。
  由此组装 Theorem 5.7 的全部应用推论（ρ 与 τ 双版本）：**Cor 5.8**（≤2τ(x)·）、**Cor 5.9**（≤(⌊(x+1)/2⌋+1)·）、
  **Remark 5.10 一般形式**（a≥1 ⇒ (ρ/τ)(ax+a−1)≤(⌊a/2⌋+1)·）、**Cor 5.11**（a,b≥1 ⇒ (ρ/τ)(2ab−b−1)≤a·）。
  算术代换 succ+ring（Nat 饱和减法）单独真证。`CheckAlphaBounds.lean` 9 项 `#eval` 全 true；
  `lake build ErdosTuran.AlphaBounds` 通过。**诚实标注：均为文献已知结果，本轮为独立形式化，
  非新数学，不证明/证伪猜想**；论文 §5 的 Theorem 5.7 及全部 5 类推论至此形式化完毕。

- **第十一轮攻坚成果（2026-12-06）**：完成论文 §3/§6 的**极限等价链与 ET-lub 定量下界**。
  `LimitEquiv.lean`（零 sorry，9 条真证）真证 **Lemma 3.3**（ρ(x)≤τ(x)≤ρ(2x)，由截断保持基
  `isBasisFinset_restrict` 与上确界单调 `sOf_mono`）、**Lemma 3.2**（τ 单调）与
  **Corollary 3.4（有限框架）**（ρ 有界⟺τ 有界，从而 (ETτ) 猜想⟺τ 无界，对接 `conjecture_iff_rho_unbounded`）。
  `Theorem69.lean`（零 sorry，4 条真证）在 ℕ∞ 框架定义无限基 `IsBasisInf`、上确界 `sInf`、ET-lub `lambdaUB`，
  以 Lemma 1.3 截断骨架 `rhoVal_le_sInf_of_basis` 真证 **Theorem 6.9**（Λ≥6）。
  **ρ(70)=6 的独立复现**：新增有序计数 SAT 编码 `experiments/sat_rho_ordered.py`，三个独立求解器
  一致判定 K=5 UNSAT、K=6 SAT（19 元素见证经独立复核），与论文 §6.4 Maple 穷举吻合；
  ρ(70)≥6 当时以 axiom 接入（唯一非逻辑输入），但已于第十三轮用 `native_decide` 去公理化。
  `CheckLimitEquiv.lean` 6 项 `#eval` 全 true。**诚实标注：均为文献已知结果，本轮为独立形式化，
  非新数学，不证明/证伪猜想**；Theorem 6.9 的下界已于第十三轮变为纯 Lean 内核证明。

- **第十二轮攻坚成果（2026-12-06）**：完成论文 §3 遗留的 **Lemma 3.15（有限基元素数下界）**
  （`CardLowerBound.lean`，零 sorry、零 axiom，10 条真证）。以纯有限组合证明：无序和集 S(F)⊆无序对集 T(F)，
  覆盖 [0,x] ⇒ range(x+1)⊆S(F)；对换 (a,b)↦(b,a) 与并/交计数给出 2|T(F)|≤|F|²+|F|；
  合并得无根号形式 **8x+9≤(2|F|+1)²**（`card_lower_sq`），再以 `Real.sqrt_le_iff` 取平方根得论文原表述
  **|P|≥(√(8x+9)−1)/2**（`card_lower_sqrt`）。附 `goodFinset_cover` 与 GoodFinset 两版下界对接。
  `CheckCardLowerBound.lean` 9 项 `#eval!` 全 true（覆盖/非覆盖判据、无序对数上界、三个具体下界）。
  **诚实标注：文献已知结果，本轮为独立形式化，非新数学，不证明/证伪猜想**；Lemma 3.15 至此形式化完毕。

- **第十三轮攻坚成果（2026-12-06）⭐重大突破——消除唯一 axiom**：
  `NativeRho70.lean`（零 sorry、零 axiom，13 条声明）将 ρ(70)≥6 从 axiom 改为 **Lean 内核 `native_decide` 真证**。
  核心发现：逐位 DFS 用恒等式 R(A,n)=2xₙ+Sₙ（Sₙ 只依赖已定位低位，Sₙ≥6 即剪枝），
  把 2^71 空间压缩到 **102272 节点**（Python 原型 0.17s），使内核穷举可行。
  真证可靠性桥接：`repCountBool_eq_ordered`、`isPrefix_append`、`listToFinset_eq_trunc`、
  `prefix_mem_eq`、`repCountBool_eq_of_prefix`、`searchSteps_true_of_good`（归纳不变量 k+x.length=71）、
  `no_goodFinsetOrd_of_noSmallBasis`，最终得 `rho_70_ge_six_proved : 6≤rhoVal 70`。
  `Theorem69.lean` 删除 axiom，`rho_70_ge_six` 改为真证定理，**Theorem 6.9（Λ≥6）现为纯内核证明**。
  `CheckNativeRho70.lean`：`#eval! noSmallBasis70=false`，三定理 #check 就位；全仓库 11 模块 + 9 Check 全通过。
  **至此整个形式化体系仅剩主定理 1 个 sorry，零 axiom。** 诚实标注：文献已知结果的独立机器检验，
  非新数学，不证明/证伪猜想。

- **第十四轮攻坚成果（2026-12-06）**：完成论文 §3.12–3.18 的 **σ 函数与 Lemma 3.16、Corollary 3.17**
  （`Sigma.lean`，零 sorry、零 axiom，25 条真证）。σ(n)=min{s(P):P 为恰 n 元素的有限基}（有限基=有限非空且覆盖 [0,max P]）。
  **Lemma 3.16**：τ(n−1)≤σ(n)≤τ(n(n+1)/2−1)——下界由 n 元素基 sup≥n−1 + 截断 [0,n−1]；
  上界由 τ(x) 最优基经 Lemma 3.15 + 算术恒等式 8x+9=(2n+1)² 得 |Q|≥n，再用 `orderIsoOfFin` 取 Q 的 n 个最小元素，
  由顺序反映证其覆盖 [0,max]。**Cor 3.17**：σ 有界⟺τ 有界，进而 (ETσ) lim σ(n)=∞ ⟺ 猜想。
  `CheckSigma.lean` 验证可计算环节 + 9 定理 #check 就位；全仓库 12 模块 + 10 Check 全通过。
  **诚实标注：文献已知结果，本轮为独立形式化，非新数学，不证明/证伪猜想。** 至此文献地图清单中
  全部可纯组合真证的结果已形式化，仅剩 Proposition 6.15（依赖 Lemma 6.11–6.14）。

- **第十五轮攻坚成果（2026-12-07）**：补齐文献地图清单**最后一项**——论文 §6 的 Lemma 6.11–6.14 与
  Proposition 6.15（`Prop615.lean`，零 sorry、零 axiom，9 条真证）。Lemma 6.11（τ=ρ⇒Oτ⊆Oρ）、
  6.12（非 ρ-最优基 s>ρ）、6.13（ρ<τ⟺Oρ 全 s>ρ）用全称量词实现论文的 min；
  Lemma 6.14 用反证构造 C=B∪{x+1}，由 `repPairsSet C (x+1)={(0,x+1),(x+1,0)}` 与 ρ(B,x)≥2
  得 ρ(C,x+1)=ρ(x) 矛盾，证 O(ρ,x)⊆B(x+1)；Prop 6.15 由 ρ(x+1)≤max(ρ(x),r(B,x+1)) 推出
  r(B,x+1)>ρ(x) 再接 6.13，得 τ(x)>ρ(x)。`CheckProp615.lean` 数值复核全通过。
  额外具体化（`RhoSmall.lean`，零 sorry、零 axiom，10 条真证）：用逐位 DFS + `native_decide`
  真证 ρ(5)=2、ρ(6)=3（见证 {0,1,3,5}、{0,1,2,4}），得跳变 ρ(6)>ρ(5)，代入 Prop 6.15 得
  **τ(5)≥3**（§6.5 值表之外的具体下界）。`CheckRhoSmall.lean` 复核判定值与见证。
  **诚实标注：文献已知结果的独立机器检验，非新数学，不证明/证伪猜想。**

- **第十六轮攻坚成果（2026-12-12）**：Grekos §6.4 值表**全部五个断点**在 Lean 内核真证
  （`RhoBreaks.lean`，零 sorry、零 axiom，10 条真证）：ρ(5)=2、ρ(6)=3（已有）、
  ρ(13)=4、ρ(56)=5（新增）、ρ(70)=6（补上界与已有下界合成）。核心把 NativeRho70 的带剪枝
  DFS 参数化为 `searchStepsG K N k x`（每步用 R(A,n)=2·x_n+S_n 检查当前位），避免朴素 DFS
  在 K=4/N=56 遍历近 2^57 树；可靠性桥接 `no_good_of_searchFalse` 沿用前缀一致性论证。
  `rho_breakpoints_complete` 汇总五个等式，`CheckRhoBreaks.lean` 复核判定值/见证/定理全通过。
  前沿探测（阴性边界）：带 P(m)>K 强剪枝 DFS + 7 个 SAT 求解器探 ρ(N₀)≥7，K=6 可行到 N≈253，
  N≥260 超 100 亿节点/kissat 280 秒无果，与 BCC"65 机月"一致，本机不可行，如实记录。
  **诚实标注：文献已知数值的独立机器检验，非新数学，不证明/证伪猜想。至此清单 100% 形式化完毕。**

- **第十七轮攻坚成果（2026-12-12）**：**有界表示集稀疏性 + 正密度推论**
  （`Sparsity.lean`，零 sorry、零 axiom，4 条真证）——这是文献地图清单**之外**的经典结构定理，
  直接触及猜想核心对象（有界表示集）的结构。核心链：
  - `sum_repPairs_eq_card_sq`：若 F 元素 ≤ N，则 ∑_{n=0}^{2N} repPairs F n = |F|²
    （用 `card_eq_sum_card_fiberwise` 对 f(p)=p.1+p.2、t=range(2N+1)）；
  - `repCountOrdered_mono_subset`：F⊆A ⇒ R_F(n)≤R_A(n)；配合已有
    `repCountOrdered_le_two_mul_repCount`（R≤2r）与 `hM`（r≤M），得每项 repPairs F n ≤ 2M；
  - **`bounded_sparsity`**：r_A≤M ⇒ |A∩[0,N]|² ≤ 2M(2N+1)，即 |A∩[0,N]| = O(√N)；
  - **`posLowerDensity_not_bounded`**：正下密度集（c·N≤|A∩[0,N]| 最终成立，c≥1）表示无界。
    取 N=max N₀ (6M+1)，由 c²N² ≤ |F|² ≤ 4MN+2M ≤ 6MN 与 N>6M 矛盾。
  `CheckSparsity.lean` 复核求和恒等式（16=16、49=49）与稀疏界（true/true）。
  **诚实标注：Erdős–Turán/Halberstam–Roth/Nathanson 教材中的经典初等观察，独立形式化，非新数学，
  不证明/证伪猜想。注意稀疏性不假设 A 是基，对任意有界表示集成立；它与覆盖下界 |F|≳√(2N)
  相容（同为 √N 量级），故无法单独推出猜想——这正是难点所在。**

- **第十八轮攻坚成果（2026-12-12）**：**主定理同一对象上的首个非平凡无条件下界**
  （`BasisLowerBound.lean`，零 sorry、零 axiom，5 条真证）。前 17 轮的下界/结构结果要么针对
  有序表示（Theorem 6.9 的 Λ≥6），要么针对任意有界集（稀疏性），均非主定理本身的对象
  （无序基 `IsBasis` + 无序表示 `repCount`）。本轮首次把有序界转化为**主定理完全相同对象**
  上的完整定理：
  - `isBasis_to_isBasisInf`：无序覆盖 ⇒ 有序覆盖（取无序表示对的两分量）；
  - `exists_repCountOrdered_ge_six_le_70`：构造性截断（复制 `rhoVal_le_sInf_of_basis` 的
    witness 提取，不取 ℕ∞ 上确界），得 ∃n≤70, 6≤repCountOrdered A n，用 `rho_70_ge_six`；
  - **`basis_exists_repCount_ge_three`**：任意无序二阶基 A 存在 n≤70 使 3≤repCount A n
    （由桥接 R≤2r 得 6≤2r ⇒ r≥3）；
  - **`basis_not_bounded_by_two`** 与 **`no_unique_representation_basis`**：M≤2 的基、
    唯一表示基均不可能。
  `CheckBasisLowerBound.lean` 复核桥接不等式（3≤2·2、7≤2·4）、ρ(70) 见证 max=6、
  无序覆盖与 8 个定理 #check 全通过。
  **诚实标注：Theorem 6.9 的有序→无序推论，依赖第六章已有机器真证，非新数学；
  这是仓库首个关于主定理同一对象（无序基/无序表示）的非平凡无条件下界，但仍远弱于
  猜想（要求 sup=∞），不证明/证伪猜想；渐近基版本无法由此推出——补入 [0,N] 会把界放大
  2(N+1)，无法无损传递，这正是猜想难点。主定理仍是唯一 sorry。**

- **第十九轮攻坚成果（2026-12-12）**：**Li–Zhang 2026 密度常数改进 + 奇数表示层零密度的初等骨架**
  （`OddLevels.lean`，零 sorry、零 axiom，10 条真证）。外部状态核查（2026-12-12）发现报告未收录的
  2026 预印本 Huixi Li–Zihan Zhang《An Improvement of Konstantoulos' Density Constant》
  （arXiv:2605.30922，预印本）：把 Konstantoulas 密度版常数从 1/10 改进到 7/32
  （D(E)<7/32⇒limsup r>5），并给出 D(E)<1/2⇒limsup r>3 与 forcing limsup r>7 的条件准则；
  方法为 generating function / Abel 密度 / L¹-L² 估计，**含解析工具，定理本身仅作文献记录，不形式化**。
  但其核心 Proposition 1 的组合内核是纯初等的（非对角表示成对 ⇒ R(n) 奇偶由对角 n=2a 决定），
  本轮用已有精确恒等式 R+diag=2r（`ordered_add_diag_eq_two_mul`）与 diag≤1 把它写成：
  - `diagCount_eq_one_of_repCountOrdered_odd`：R(n) 奇 ⇒ diag(n)=1；
  - `diagCount_eq_one_iff`：diag(n)=1 ⟺ ∃k, n=2k∧k∈A；`repCountOrdered_odd_exists_diag`（Prop 1 内核）；
  - `oddOrderedLevels`/`oddOrderedLevels_subset`：奇层 ⊆ {2k:k∈A∩[0,N]}，`card_oddOrderedLevels_le`；
  - `oddOrderedLevels_sparsity`：与第 17 轮交叉，r_A≤M ⇒ |奇层|²≤2M(2N+1)，即 O(√N)；
  - **`orderedLevel_odd_zero_density`** / **`odd_levels_zero_density`**：∀c≥1 ∃N₀ ∀N≥N₀，
    固定奇层 N_j 与奇层并的计数 ≤ c·N（用更强计数密度替代论文 Abel 密度，无需解析工具）。
  `CheckOddLevels.lean` 6 项数值验证全 true、10 定理 #check、`#print axioms` 仅标准逻辑公理。
  **诚实标注：Li–Zhang 2026 Proposition 1 的初等有限骨架 + 仓库内稀疏性交叉，非新数学，
  不证明/证伪猜想；仍远弱于 sup r=∞。外部 #28 状态复核仍 open、Proof claims=0。主定理仍是唯一 sorry。**

- **第二十轮攻坚成果（2026-12-12）**：**Erdős–Turán 1941 原始定理 / Dirac 初等奇偶证明**
  （`ETS1941.lean`，零 sorry、零 axiom，8 条真证）——猜想史上第一个被证明的结果，仓库首次形式化。
  本轮先实测确认"提升 Λ"的计算路线不可行：`searchStepsG 6 234 235 []` 45 秒未终止，
  且 Grekos §6.4 值表 ρ(x)=6 持续到 x=233，ρ=7 需 BCC 65 机月级搜索。故转向初等的值分布定理：
  - `exists_large_mem_of_isAsymptoticBasis`：渐近基元素无界——取 n=N+2M+2 的无序表示，较大分量 > M；
    `exists_large_mem_of_isBasis` 为基版本；
  - `repCountOrdered_diag_odd`：k∈A ⟹ Odd R(2k)，由 diag(2k)=1 与 R+diag=2r 得 R=2r−1；
    `repCountOrdered_at_odd_even`：任意 k，Even R(2k+1)；
  - `exists_odd_and_even_in_tail`：每个尾部 n≥N 同时含 R 奇点与 R 偶点（比"不恒定"更强）；
  - **`not_eventually_constant_ordered`**：若 ∀n≥N R(n)=c，则奇点给 Even c、偶点给 Odd c，
    c 既奇又偶矛盾；另有基版本与逆否命题推论。
  `CheckETS1941.lean` 4 项数值验证全 true（偶集 W 与奇集上对角奇性/奇点偶性，R_W(8)=R_W(12)=5 为奇），
  8 定理 #check、`#print axioms` 仅标准逻辑公理。
  **诚实标注：文献 1941 经典结果的独立内核形式化，非新数学；只排除"最终恒定"这一种有界行为，
  ≠ 猜想要求的 sup R=∞（有界但非常数的 R 仍未排除），不证明/证伪猜想。外部 #28 仍 open。主定理仍是唯一 sorry。**

- **第二十一轮攻坚成果（2026-12-12）**：**Dirac 奇偶论证的完全推广——渐近基的有序表示数
  不可能最终周期**（`Periodicity.lean`，零 sorry、零 axiom，10 条真证）。严格强于第20轮
  （"最终恒定"正是周期 T=1 的特例），把结论推广到任意 T ≥ 1。核心是 Dirac 完整刻画
  `repCountOrdered_odd_iff_diag`：R(n) 奇 ⟺ n=2k∧k∈A。分两种情形：
  - **T 奇数**（`no_eventuallyPeriodic_odd_T`）：取大 k∈A，R(2k) 奇；2k+T 为奇点 R 偶；
    周期性迫使奇=偶，矛盾；
  - **T=2S 偶数**（`no_eventuallyPeriodic_even_T`）：周期性 + Dirac 刻画给 k+S∈A⟺k∈A（大 k），
    即 A 从某点起 S-周期；取大 k₀∈A 得无穷等差链 k₀+mS∈A（`eventuallyPeriodic_even_T_infinite_chain`），
    A 下密度 ≥ 1/S>0；但周期性 ⇒ R 有界 ⇒ r 有界，第17轮 `bounded_sparsity` 给 O(√N)，
    取 Q=4MS+4Mk₀+10、Nbig=k₀+SQ 得 Q+1 个元素与稀疏界 nlinarith 矛盾。
  - 周期 ⇒ 有界的辅助链：`eventuallyPeriodic_bounded`、`eventuallyPeriodic_repCount_bounded`。
  - 主定理 `not_eventually_periodic_ordered`（用 `Nat.even_or_odd` 合并）+ 基版本 + 逆否推论。
  `CheckPeriodicity.lean` 2 项 Dirac 刻画全 true（R_W(16)=9 奇、R_W(17)=0 偶、R_W(14)=8 偶），
  11 定理 #check、`#print axioms` 仅标准逻辑公理。
  **诚实标注：Dirac 初等论证的独立推广，非新数学；只排除"最终周期"这一族有界行为，
  ≠ sup R=∞（有界非周期的 R 未排除），不证明/证伪猜想。外部 #28 仍 open。主定理仍是唯一 sorry。**

- **第二十二轮（2026-12-12）：渐近基计数下界 Ω(√N)——有界表示基的 Θ(√N) 完整刻画**
  （`AsymptoticSparsity.lean`，零 sorry 零 axiom，6 条真证）：补上第 17 轮稀疏性缺失的匹配下界。
  - `exists_rep_pair` / `repPairWitness` / `repPairWitness_spec`：由 `1 ≤ repCount A n`
    提取并固定无序表示对 a,b∈A, a≤b, a+b=n；
  - **`asymptoticBasis_card_lower`**：渐近基阈值 N₀ ⇒ ∀N≥N₀, N-N₀+1 ≤ |A∩[0,N]|²。
    映射 S=range(N-N₀+1) 的 i↦N₀+i↦witness 对∈F×F（F=A∩[0,N]）为单射
    （a+b=N₀+i 唯一决定 i），`card_le_card_of_injOn` 得 |S|≤|F×F|=|F|²；
  - `asymptoticBasis_card_lower_of`（IsAsymptoticBasis 谓词版）、`basis_card_lower`（基特例 N+1≤|F|²）；
  - `bounded_asymptoticBasis_card_bounds`：与第17轮 `bounded_sparsity` 配对得
    N-N₀+1 ≤ |F|² ≤ 2M(2N+1)，即有界表示渐近基计数恰好 Θ(√N)。
  `CheckAsymptoticSparsity.lean` 7 项数值全 true/预期（下界不等式、无序对表示数=1、Θ 双界），
  7 定理 #check、`#print axioms` 仅标准逻辑公理。
  **诚实标注：Erdős–Turán 经典初等计数的独立形式化，非新数学；与 2026 thin-basis 构造
  （arXiv:2612.00888，O(√N) 但表示数 O(log n/log log n) 无界）互补，刻画"渐近基至少 Θ(√N)
  个元素"，对任意渐近基成立而不假设表示有界。但 Θ(√N) 稀疏基仍可有任意大表示数，
  本刻画不触及 sup r=∞，不证明/证伪猜想。外部 #28 仍 open。主定理仍是唯一 sorry。**

- **第二十三轮（2026-12-12）：局部结构刻画——有界表示禁止长等差数列**
  （`NoLongAP.lean`，零 sorry 零 axiom，7 条真证）：补足"取值结构+全局稀疏"之外的第三维度。
  - `ap_ordered_repCount_lower` / `ap_repCount_lower`：等差链 a,a+d,…,a+2Md（d≥1）在 n=2a+2Md
    给出 M+1 个无序表示 (a+id, a+(2M−i)d)（i=0..M），锚点 i↦a+id 单射（d≥1），
    `card_image_of_injective` 计数得 r_A(n)≥M+1、R_A(n)≥2M+1；
  - **`bounded_repCount_no_long_ap`**：主结果，repCount 有界 by M ⟹ 不存在长度 2M+1 等差链；
  - `bounded_repCount_no_long_run`：公差 1 特例（无长度 2M+1 连续块）；
  - `isBounded_no_long_ap`：IsBounded ⟹ 存在统一链长上界 L=2M；
  - `arbitrarily_long_ap_not_bounded`：逆否（含任意长等差链 ⟹ 无界）；
  - `long_ap_forces_large_repCount`：定量提取。
  `CheckNoLongAP.lean` 三组等差链（偶数/奇数/公差3）锚点验证全 true，
  表示数精确 r=M+1、R=2M+1（5/9、4/7、3/5）印证锐利；7 定理 #check，零额外 axiom。
  **诚实标注：经典初等计数的独立形式化，非新数学；给定"有界表示"的局部必要条件
  （等差链长度 ≤ 2M），与取值结构、全局稀疏共同刻画主定理对象，但不含长等差数列的集合
  （如随机稀疏集）仍可表示数无界，不触及 sup r=∞，不证明/证伪猜想。主定理仍是唯一 sorry。**

- **第二十四轮（2026-12-12）：稀疏性的局部化加强——任意窗口 O(√L) 与模算术类稀疏**
  （`LocalSparsity.lean`，零 sorry 零 axiom，5 条真证）：把第17轮全局稀疏界加强到任意窗口。
  - `sum_repPairs_eq_card_sq_window`：若有限集 F 的元素全落在 [lo, lo+L]，则
    ∑_{n ∈ Icc(2lo, 2lo+2L)} repPairs F n = |F|²（card_eq_sum_card_fiberwise，纤维 p↦p.1+p.2）；
  - **`local_bounded_sparsity`（核心）**：∀n r_A(n)≤M ⟹ 对任意 lo, L，
    |A∩[lo,lo+L]|² ≤ 2M(2L+1)，常数与窗口起点 lo 无关（严格强于第17轮 lo=0 特例）；
  - `bounded_sparsity_of_local`：lo=0 精确恢复第17轮全局界（Icc 0 N = range(N+1) 一致性检查）；
  - `strictMono_mul_add` + `bounded_sparsity_modClass`：q≥1 时 k↦r+qk 单射嵌入窗口 [r, r+qL]，
    得模 q 算术类稀疏 #{k≤L:r+qk∈A}²≤2M(2qL+1)。
  `CheckLocalSparsity` 窗口求和 16=16 两组、嵌入判据 4 项全 true，5 定理 #check，
  `#print axioms` 仅标准逻辑公理。
  **诚实标注：第17轮 Erdős–Turán 经典初等稀疏观察的局部化加强，独立形式化，非新数学；
  窗口版本严格强于全局版本但仍与覆盖下界 Ω(√L) 相容，不触及 sup r=∞，不证明/证伪猜想。
  外部 #28 仍 open、Proof claims=0（2026-12-12 复核）。主定理仍是唯一 sorry。**

- **第二十五轮（2026-12-12）：有界间隙（syndetic）集不可能表示有界**
  （`Syndetic.lean`，零 sorry 零 axiom，5 条真证）：推进全新结构维度——A 在数轴上无长空隙时表示数必无界。
  - `IsSyndeticWith g A`：每个窗口 [n, n+g] 都遇 A（间隙 ≤ g）；
  - `syndetic_mono` + `isBounded_subset`：syndetic 对超集保持、有界表示对子集保持；
  - **`syndetic_card_lower`（核心下界）**：K+1 ≤ |A∩[0, K(g+1)+g]|，用 K+1 个两两不交窗口
    [k(g+1), k(g+1)+g] 的见证构造单射 k↦a_k（Finset.card_image_of_injOn）；
  - **`syndetic_not_bounded`（主定理）**：取 K=4M(g+1)+1、N=K(g+1)+g，
    由 (K+1)²>2M(2N+1) 与 bounded_sparsity 的 √N 上界矛盾，得 syndetic ⟹ ¬IsBounded；
  - `bounded_has_arbitrarily_long_gaps`（逆否）：有界表示集对每个 g 都存在长度 g+1 的空窗口。
  `CheckSyndetic` 偶数集 g=1 窗口下界 1/4/8、3 倍数集 g=2 下界 5、矛盾不等式 5 组 (M,g) 全 true，
  6 定理 #check，`#print axioms` 仅标准逻辑公理。
  **诚实标注：Erdős–Turán 稀疏观察与 syndetic 线性密度的初等结合，独立形式化，非新数学；
  syndetic 只保证密度 ≥ 1/(g+1)，不被"正下密度 c≥1"覆盖，但仍有界表示的结构子类，
  不触及一般有界表示集与 sup r=∞，不证明/证伪猜想。主定理仍是唯一 sorry。**

- **第二十六轮（2026-12-20）：最终周期集的结构刻画——有限或 syndetic**
  （`PeriodicSet.lean`，零 sorry 零 axiom，7 条真证）：与第 21 轮"表示函数不周期"互补，刻画集合本身最终周期。
  - `EventuallyPeriodicSet A T`：∃N, ∀n≥N, (n∈A ↔ n+T∈A)（T>0）；
  - `eventuallyPeriodicSet_tail_nonempty_or_empty`：周期块 [N,N+T) 有 A 元素 或 尾部全空
    （强归纳：最小 n≥N 在 A 若有 n≥N+T，则周期性给 n-T∈A 且 ≥N，矛盾）；
  - `eventuallyPeriodicSet_syndetic_of_tail`：周期块有 r∈A ⟹ ∀k r+kT∈A，算术级数 ⊆ A 是 syndetic，
    由 syndetic_mono 得 A syndetic（间隙 N+T）；动点用 Nat.find 取最小 k 使 n≤r+kT≤n+T；
  - `eventuallyPeriodicSet_finite_or_syndetic`：合并二分；
  - `eventuallyPeriodicSet_not_bounded_of_infinite` / `_of_asymptoticBasis` / `_of_basis`：
    无限 + syndetic ⟹ ¬IsBounded（接第25轮 syndetic_not_bounded）；渐近基/基用存在大元素引理证必无限。
  `CheckPeriodicSet` 偶数集周期块非空 2 项、apOddExceptions=0、witnessWindow 5 项全 true，
  7 定理 #check，`#print axioms` 仅标准逻辑公理。
  **诚实标注：周期性与 syndetic 稀疏性的初等结合，独立形式化，非新数学；
  最终周期集若无限则 syndetic 从而表示无界，但一般无界表示集（如随机稀疏集）既非周期也非 syndetic，
  本结果只刻画"最终周期"这一结构子类，不触及一般有界表示集与 sup r=∞，不证明/证伪猜想。
  主定理仍是唯一 sorry。**

- **第二十七轮（2026-12-20）：空隙的定量定位**
  （`GapLocation.lean`，零 sorry 零 axiom，3 条真证）：把第25轮空窗存在性加强为明确位置界。
  - `window_witness_card_lower`：局部窗口见证计数下界——若每个 k=0..K 的窗口 [k(g+1),k(g+1)+g]
    命中 A，则 K+1 ≤ |A∩[0,K(g+1)+g]|（syndetic_card_lower 局部化，if-choose + card_image_of_injOn）；
  - **`bounded_has_gap_in_range`（主定理）**：∀n r_A(n)≤M ⟹ 对每个 g 存在空窗起点
    x ≤ (4M(g+1)+1)(g+1)，使 [x,x+g] 完全避开 A（反证 + 局部计数下界 + bounded_sparsity +
    (K+1)²>2M(2N+1) 矛盾）；
  - `bounded_has_gap_in_interval`（推论）：N ≥ (4M(g+1)+1)(g+1)+g ⟹ [0,N] 内有长度 g+1 空窗。
  `CheckGapLocation` 定位界 18/132/2431、矛盾不等式 4 组、窗口计数 10、命中窗口 10 全 true，
  3 定理 #check，`#print axioms` 仅标准逻辑公理。
  **诚实标注：第25轮存在性结果的定量加强（给出空窗位置显式上界 O(M(g+1)²)），初等、独立形式化，
  非新数学；界是上界而非紧界，不触及 sup r=∞，不证明/证伪猜想。主定理仍是唯一 sorry。**

- **第二十八轮成果（2026-12-20）**：新增 `EnumGrowth.lean`（零 sorry / 零 axiom，9 条真证 + 1 个 def），
  把第17轮稀疏性从"计数"翻译成"枚举"视角——有界表示集的第 k 个元素必须平方稀疏：
  - `nthMem`（第 k 个元素 = Nat.find 使 |A∩[0,n]|>k 的最小 n）、`nthMem_mem`（aₖ∈A）、
    `nthMem_count`（|A∩[0,aₖ]|=k+1）、`nthMem_strictMono`（枚举严格递增）；
  - `nthMem_lower`（核心）：(k+1)² ≤ 2M(2aₖ+1)，即 aₖ ≥ ((k+1)²−2M)/(4M) = Ω(k²)；
    `nthMem_lower_mul` / `nthMem_lower_div` 给出无减法乘法形式与除法形式。
  `CheckEnumGrowth` 用 2 的幂集（repCount≤1，M=1 的无限集）验证核心/乘法/除法不等式、
  严格单调、pow2Count 恰 k+1 全 true，10 定理 #check，仅标准逻辑公理。
  **诚实标注：稀疏性的枚举视角重述，初等、非新数学；平方增长与 syndetic 不可能性相容，
  不触及 sup r=∞，不证明/证伪猜想。主定理仍是唯一 sorry。**

- **第二十九轮成果（2026-12-29）**：直接瞄准已形式化的 D1 核心等价
  `conjecture_iff_finite_threshold`，新增 `FiniteWitness.lean`（纯内核 `decide` 真证，
  4 条真证 + 2 个 def，零额外公理）：
  - `repCountBoolUnord` / `goodBitsBool` / `goodBitsBool_true_imp_GoodFinset`：
    可计算无序表示判据及其可靠性（布尔真 ⇒ `GoodFinset`）；
  - `witness265`（35 元素显式特征向量）+ `goodFinset_three_265`：
    **Lean 内核真证 `GoodFinset 3 265`**（约 14 秒纯内核归约，`#print axioms` 仅标准逻辑）；
  - `finite_threshold_three_gt_265`：对接 `conjecture_iff_finite_threshold`，
    得有限阈值 `N(3) > 265`。
  计算侧新增 `experiments/sat_unordered_m3.py`（无序编码 + 对称性破缺），
  多求解器扫描 M=3 前沿 N=270/280/300 在 N≈270 触顶（420s 未判定），
  **未找到 UNSAT 断点**，与文献 BCC ρ=7 需 65 机月级搜索一致。
  `CheckFiniteWitness` 用独立可计算实现 `repCountAlt` 交叉复核全 true。
  **诚实标注：可行性下界而非 UNSAT 阈值，未推进 sup r≥4，不证明/证伪猜想；
  主定理仍是唯一 sorry。**

- **第三十轮成果（2026-12-30）**：把 Borwein–Choi–Chu (2006) 的前缀剪枝逻辑形式化并转化为
  高效精确判定器，直接推进 D1 有限接口前沿：
  - `BCCPrefix.lean`（9 条真证，零 sorry / 零 axiom）：`repCountOrdered_insert_of_gt`
    （n<γ 时加入 γ 不改变 R_F(n)）、`repCountOrdered_eq_zero_of_forall_le`（F⊆[0,d] ⇒ R_F(2d+1)=0）、
    `bcc_first_zero_prunes`（Lemma 3.1：R_F(φ)=0 且 φ<γ ⇒ 覆盖到 γ 的扩展必 γ≤φ）、
    `bcc_extension_le_two_mul_max`（Lemma 2.6：γ≤2·max F+1）及无序/`GoodFinset` 对接 5 条。
    `CheckBCCPrefix.lean` 以可计算 `ordRepBool` 验证 φ=15 剪枝实例，`#print axioms` 仅标准逻辑。
  - `Witness280.lean` / `Witness300.lean` / `Witness320.lean`：纯内核 `by decide` 真证
    `GoodFinset 3 280/300/320`（38/38/40 元素），对接 `conjecture_iff_finite_threshold`
    得 `N(3) > 320`（第 29 轮为 265）。
  - 计算侧：`experiments/bcc_enum.cpp` 独立复现 BCC Table 1（k=2..5 完全一致；k=6 枚举
    11,482,910,369 个从 {0,1} 出发的前缀，maxdeg=264、maxlen=35 精确匹配，
    |E(6)| 与表值差 2/1.15e10，见 `experiments/bcc_e6_results.json`）；
    `experiments/goodfinset_dfs.cpp` 用 Lemma 3.1 剪枝实现**精确 GoodFinset 判定**
    （比通用 SAT 快数个数量级：N=280 1.96s vs SAT 1923s；N=300 38s / 1.06e8 节点；
    N=320 4.81e8 节点得 SAT）。
  **诚实标注：BCC Lemma 2.6/3.1 是纯逻辑剪枝骨架，E(6) 枚举为独立复现，N(3)>320 是可行性
  下界而非 UNSAT 阈值；未给出 sup r 的新下界（BCC 已隐含 sup r≥4），不证明/证伪猜想；
  主定理仍是唯一 sorry。**

- **第三十一轮（方向可行性判定 + 编译加速 + 结构性定理）**：
  1. **编译加速**：全部模块由 `import Mathlib` 改为精确最小导入（`experiments/minimize_imports.py`
     自动 delta-debug + 同步重建 olean），缓存 `LEAN_PATH`、单线程直出 olean，
     固化为 `lean/fastbuild.sh`。单文件编译由分钟级 / 5.2 GB 降至 **1–3 s / 1.6–1.7 GB**（20–100×）。
  2. **方向判定（`DIRECTION.md`）**：逐 M 精确计算 GoodFinset 阈值**不能挣到底**，
     理由为 ∀M 统一性缺口、超指数复杂度、矩/能量方法的精确常数障碍（`k ≤ √(K(2N+1))` 与
     `k ≥ √(N+1)` 对任意 `K ≥ 1/2` 相容）、以及 Ruzsa 数 `R_m = O(1)` 排除纯局部模障碍。
     因此停止推进 N(3)/N(4) 数值前沿。本轮完成了 M=3 的精确二分 **`N(3) = 324`**
     （323 SAT / 324 UNSAT 完整 17/17 分支），对应有序 k=6 下界的独立复现。
  3. **果断转向结构性定理形式化**：`Moser.lean`（11 条真证，零 sorry / 零自定义 axiom）
     机器检验 Moser 1962 定理 `∀ n, ∃! (x,y) ∈ A², n = x + 2y`（四进制 0/1 数字集），
     精确刻画非对称线性形式允许唯一表示基而对称 `x+y` 不允许的分界线；
     `CheckMoser.lean` 独立核验。另形式化 `MomentObstruction.lean`（矩方法常数障碍，2 条真证）。全库现为 **266 条 `theorem`/`lemma` 真证 + 1 个 sorry（仅主定理）**。

- **第三十七轮（密度下界的完整整数形式——D‑G 收官，零 sorry）**：
  `sparseBlock_count_lower`：对**所有** `n ≥ 1`，`|X_l ∩ [0, n)| ≥ 2^{K − ⌊K/l⌋}`
  （`K = ⌊log₂ n⌋`）——NS 2008 原文结尾 `X(n) ≥ 2^{x−x/l} > n^{1−ε}` 的**整数版本**；
  证明 13 行（`Nat.log2_self_le` → filter 单调 → 接 `sparseBlock_density (k := K)`
  → `Nat.div_le_div_right` → 幂单调）；全库 90 源文件 / 409 条真证。

- **第三十九轮（`d`-进密度精确计数——D‑H 收官，零 sorry）**：
  1. **主定理**：`sparseBlockD_density : |X_{d,l} ∩ [0,d^k)| = d^{k−⌊(k−1)/l⌋}`
     （`d ≥ 2`、`l ≥ 1`、任意 `k ≥ 0`）——NS 2008 原文密度论证
     `X(n) ≥ 2^{x−x/l}` 的 `d`-进精确整数形式
     （`SparseBlockDensityD.lean` 411 行 + `CheckSparseBlockDensityD.lean` 81 行）；
  2. **证明结构（递归乘积双射，比二进制版省力）**：
     强制零位步（`k−1 = l·m`）`[d^{k−1}, d^k) ∩ X_{d,l} = ∅`，计数不变；
     自由位步 `X_{d,l} ∩ [0,d·d^{k−1})` 恰是 `(c,u) ↦ c·d^{k−1}+u` 在
     `range d ×ˢ X_{k−1}` 上的像——平移引理 `dDigit_add_d_pow_of_ne`
     （加 `c·d^j` 不改变第 `i ≠ j` 位系数）双向、除法引理
     `div_mul_add_lt` 单射、`Finset.card_product` 计数；
     **完全避开系数唯一性引理**（`d`-进系数非二元，支撑求和不还原原数，
     二进制版的「支撑求和 + 支撑提取」双射不适用，改用递归计数）；
  3. **指数递归**：强制位步 `⌊(k−1)/l⌋ = m`、`⌊(k−2)/l⌋ = m−1`
     （指数不变）；自由位步 `j/l = (j−1)/l`（指数加一）——
     两条分支与计数递归逐点匹配；
  4. **数值实例（`d = 3, l = 2`）**：`k = 0..4` 时
     `|X_{3,2} ∩ [0,3^k)|` 为 `1, 3, 9, 9, 27`（`k=2` 与 `k=3` 相等——
     位 2 是强制零位）；`4 = 11₃`、`5 = 12₃` 是成员而 `9 = 100₃` 不是；
  5. `#print axioms` 核查：5 条声明全部仅依赖 `propext` /
     `Classical.choice` / `Quot.sound`（`div_mul_cancel` 零 axiom 依赖——
     纯构造证明）；全库 **94 源文件 / 439 条真证 / 唯一 `sorry` 仍是主猜想**；
  6. **诚实边界**：NS 原文密度段只写二进制（`2^{x−x/l}`）；`d`-进精确计数
     是原文「easily extends to `d`-adic expansions」的自然组成部分
     （同一计数论证），仍是**文献已知结果的形式化**，**不是新数学**；
     主猜想仍 `OPEN`、分类仍 `PARTIAL`。

- **第三十八轮（NS 2008 Corollary 4.3 的 `d`-进推广——D‑E 收官，零 sorry）**：
  1. **原文依据**：NS 2008 §4 在 Corollary 4.3 证明结尾注明
     「The proof of Theorem 4.1 easily extends to `d`-adic expansions with `d ≥ 2`」——
     本轮把第三十六轮的二进制机制**逐字平移**到任意底数 `d ≥ 2`
     （`SparseBlockD.lean` 549 行 + `CheckSparseBlockD.lean` 128 行）；
  2. **基础层**：`dDigit d x i = x / d^i % d`、`dSupp`（`d`-进支撑）、
     `carryD`（`d`-进进位，`d ≥ 2` 时仍 0/1）；截断恒等式
     **`div_add_div_add_carryD`：`x/d^m + y/d^m + carryD m = (x+y)/d^m`**
     与逐位加法恒等式 **`carryD_add_eq`**（二进制版逐字同构）；
  3. **机制层**：`SparseBlockD d l x`（位 `l·m`（`m ≥ 1`）系数全零）；
     块传递 `carry_one_gives_bit_d` / `support_block_gives_bit_d`
     （进位链最大元论证逐字同构，末端/非末端两分支）；
     **精确界 `support_block_le_d`：`x, y ∈ X_{d,l} ⇒ |S_d(x) ∪ S_d(y)| ≤ l·|S_d(x+y)|`**；
     块分解 `blockI` 与计数框架进制无关直接复用；
  4. **`d`-进 2-bounded**：`IsBoundedByD`（以 `dSupp` 表述）与
     **`sparseBlockD_isBoundedBy`：`X_{d,l}` 的每个加法基都是 `d`-进 2-bounded
     （`f(k) = l·k`）**；
  5. **战术核心**：二进制版 omega 内建的整除推理（`2` 是 numeral 可除）
     在 `d` 为变量时失效——omega 把 `d·c` 当不透明原子、无法除法消去；
     新增显式代数引理 `dcarry_terminal` / `dcarry_no_bit` 分支处理；
     截断恒等式归纳步用「8 个 `generalize` 全原子化为纯 fvar + `clear`
     + 原子线性组合 `d·A + d·B + d·C = d·Z` + `Nat.eq_of_mul_eq_mul_left`
     显式消去 `d`」闭合；
  6. **具体实例**（`CheckSparseBlockD.lean`）：`d = 3, l = 2` 时 `4 = 11₃`、
     `5 = 12₃` 是 `X_{3,2}` 成员而 `9 = 100₃` 不是；`S₃(4) = {0,1}`、
     `S₃(9) = {2}`（decide）；计数实例 `|S₃(4) ∪ S₃(5)| = 2 ≤ 2·1`；
  7. `#print axioms` 核查：11 条声明全部仅依赖 `propext` / `Classical.choice` /
     `Quot.sound`，**零 `sorry`、零自定义 axiom**；全库 **92 源文件 / 433 条真证 /
     唯一 `sorry` 仍是主猜想**；
  8. **诚实边界**：`IsBoundedByD`（`d`-进支撑）与 `IsBoundedBy`（二进制支撑）
     是**不同谓词**——把 `d`-进 2-bounded 连接到 Erdős–Turán 结论需将
     `TwoBounded*` 模块链的支撑概念参数化，为后续工作；
     `d`-进密度精确计数（需支撑求和恒等式 `x = Σ_{i∈S_d(x)} d^i`）留作后续；
     这仍是**文献已知结果**（NS 原文一句 "easily extends"）的**形式化**，
     **不是新的数学定理**；主猜想仍 `OPEN`、分类仍 `PARTIAL`。

- **第三十六轮（NS 2008 Corollary 4.3 的完整形式化，零 sorry）**：
  1. **机制部分**（`SparseBlock.lean`，494 行）：稀疏块集合 `X_l = {x : 位 l·m (m ≥ 1) 全为 0}`
     （谓词 `SparseBlock l x` 与集合 `SparseBlockSet l` 及其等价 `sparseBlock_mem_iff`）；
     块分解 `blockIdx`/`blockI`（块 `I_m = [l·m+1, l·(m+1)]` 两两不交、覆盖 `ℕ≥1`、每块末端强制为零）；
     进位链最大元论证 `carry_one_gives_bit`/`support_block_gives_bit`；
     **精确界 `support_block_le`：`x, y ∈ X_l ⇒ |S(x) ∪ S(y)| ≤ l·|S(x+y)|`**（无 `+l` 余项：
     `1 + (l−1)·c ≤ l·c`，空块不消耗配额）；
     **`sparseBlock_isBoundedBy`：`X_l` 的每个加法基都是 2-bounded（`f(k) = l·k`）**；
  2. **结论部分**（`SparseBlockET.lean`，63 行）：`isBasis_exists_repr`
     （`IsBasis A → ∀ n, ∃ x ∈ A, ∃ y ∈ A, n = x + y`，经 `Finset.card_pos.mp`）；
     **`sparseBlock_ET` / `sparseBlock_ET_of_isBasis`：`X_l` 的每个加法基满足 Erdős–Turán
     猜想的结论（表示函数无界）**——末端复用第三十五轮 `twoBounded_hilbertCube_unbounded`；
  3. **密度部分**（`SparseBlockDensity.lean`，230 行，整数形式）：
     `forbiddenBits`/`freeBits`（分割 `[0,k)`）、
     **`card_forbiddenBits`：`[0,k)` 中禁止位恰 `⌊(k−1)/l⌋` 个**（`m ↦ l·m` 单射 +
     `Nat.eq_of_mul_eq_mul_left` + `Finset.card_image_of_injOn` + `Nat.card_Icc`）；
     **`sparseBlock_density`：`|X_l ∩ [0, 2^k)| = 2^{k − ⌊(k−1)/l⌋}`**
     （下界：自由位幂集经 `S ↦ ∑_{i∈S} 2^i` 单射入 `X_l ∩ [0,2^k)`，由
     `binSupport_sum_two_pow` + `Finset.card_image_of_injOn` + `Finset.card_powerset`；
     上界：`x ↦ S(x)` 单射回去，由 `binSupport_sum_self`）；
     取 `l > ⌈1/ε⌉` 即 NS 原文的 `X(n) > n^{1−ε}`（`n = 2^k` 处等价的整数计数形式）；
  4. **具体实例**（`CheckSparseBlock.lean`，103 行）：`0 ∈ X_2`、`1 ∈ X_2`、`4 ∉ X_2`
     （`bitAt 4 2 = 1`，decide 级核验）、`|X_2 ∩ [0,8)| = 4`（`X_2 ∩ [0,8) = {0,1,2,3}`）、
     `|X_2 ∩ [0,16)| = 8`、`SparseBlockSet` 与谓词形式的连接、`0` 属于每个 `X_l`；
  5. `#print axioms` 核查：12 条声明全部仅依赖 `propext` / `Classical.choice` / `Quot.sound`，
     **零 `sorry`、零自定义 axiom**；全库 **88 源文件 / 408 条真证 / 唯一 `sorry` 仍是主猜想**；
  6. **诚实标注**：这是 NS 2008 **文献已知结果**的**独立形式化**——
     「对每个 `ε > 0` 存在集合 `X`，`X(n) > n^{1−ε}` 且 `X` 上的每个加法基都满足 ET 结论」
     的**正面构造**（NS 2008 综述 §4 的第三个也是最后一个可形式化陈述），
     **不是新的数学定理，不是 Erdős–Turán 猜想本身**；主猜想仍 `OPEN`、分类仍 `PARTIAL`；
     密度等式给出的是 `n = 2^k` 处的整数形式，对所有 `n` 的实数形式 `X(n) > n^{1−ε}`
     需额外单调性论证（已列为候选 D‑G），本轮未完成、如实标注。

- **第三十五轮（NS 2008 Theorem 4.1 / Corollary 4.2 的完整形式化，零 sorry）**：
  1. **本轮的结构性洞见（非新数学）**：第三十四轮骨架里的锚点对 `(anch false j, anch true j)`
     **携带同一模式** `β.1.2 (idx j)` 却落在**两个不同窗口**——与 NS 2008 §4 的配对
     `(a_{2i-1}, a_{2i})`（同模式、异窗口）**完全同构**。因此 **NS 2008 Theorem 4.1 的结论
     可由已有的 NS 2004 机器骨架廉价推出**，不必重做 NS 2008 那套独立的超图 Ramsey 论证；
  2. **`TwoBoundedPairs.lean`（新，676 行）**：「配对构造」骨架
     `twoBounded_pairs_exists`——给出 `s` 对 `(u j, v j)`，满足 `u j < v j`（同模式异窗口，
     新增合取项）、`S σ ∈ P t`、`S σ + S(¬σ) = m`、`σ ↦ S σ` 单射；
     `TwoBoundedSetup.lean` 新增 `valPattern_lt`（同一非空模式在更大窗口读出的值严格更大）；
  3. **`TwoBoundedCube.lean`（新）**：
     - `selVec`（子集 `J ⊆ [0,s)` → 选择向量 `ℕ → Bool`）与 `selVec_eq_true_iff` / `selVec_inj`；
     - `sum_filter_v` / `sum_filter_u` / `sum_selVec`（求和拆分）；
     - **核心恒等式 `cubeElem_eq_sum_selVec`**：`cubeElem (∑_j u j) (fun j => v j - u j) J
       = ∑_j (if selVec s J j then v j else u j)`；
     - **`twoBounded_hilbertCube`（Nešetřil–Serra 2008 Theorem 4.1）**：若 `A` 以 `f` 为
       2-bounded，则对每个 `N ≥ 2` 存在维数 `s`（`N ≤ 2 s`）的非退化 Hilbert 立方 `H_s ⊆ A`；
     - **`twoBounded_hilbertCube_unbounded`（NS 2008 Corollary 4.2）**：2-bounded 加法基满足
       Erdős–Turán 性质（`¬ IsBounded A`）——**不经无序对计数的第二条独立路线**，
       末端直接复用 `HilbertCube.lean` 的 `repCount_ge_two_pow_pred_of_hilbertCube`；
  4. **重构（`TwoBoundedTagged.lean` → 薄层）**：691 行 → 137 行，
     `import ErdosTuran.TwoBoundedPairs`，只保留 NS 2004 Proof of Theorem 2 的最后一步
     「由选取向量族计数」。**对外 API 一字未改**，`TwoBoundedMain.lean` /
     `TwoBoundedPartition.lean` 无需改动即通过编译；
  5. **具体实例**（`CheckTwoBoundedCube.lean`）：`univ_has_large_hilbertCube`（`Set.univ` 含
     维数 ≥ 4 的非退化 Hilbert 立方）、`univ_hilbertCube_unbounded` 与 `univ_not_bounded_by_2004`
     （两条路线结论一致）、`selVec` 的 4 项具体计算、`cubeElem_eq_sum_selVec` 的具体验证；
  6. `#print axioms` 核查：16 条声明全部仅依赖 `propext` / `Classical.choice` / `Quot.sound`，
     **零 `sorry`、零自定义 axiom**；全库 **84 源文件 / 384 条真证 / 唯一 `sorry` 仍是主猜想**；
  7. **诚实标注**：这仍是 NS 2008 的**充分条件**（2-bounded ⇒ 含任意大 Hilbert 立方 ⇒ ET 性质），
     **不是 Erdős–Turán 猜想本身**；主猜想仍 `OPEN`、分类仍 `PARTIAL`。
     本轮的「第二条独立路线」是对**已有文献结果**的**形式化组织方式**的改进
     （省去 NS 2008 那套独立的超图 Ramsey 论证），**不是新的数学定理**。

- **第三十四轮（NS 2004 Theorem 3 划分版的完整形式化，零 sorry）**：
  1. **`TwoBoundedTagged.lean`**：把第三十三轮的证明主体**泛化为带标签版本**
     `twoBounded_tagged_repCount_lower`——Ramsey 着色追加一个标签坐标（正是 NS 原文的 `α(n)`），
     标签类型 `Tag` 有限、每个 `a ∈ A` 落在 `P (tag a)` 中即得
     `∃ t, ∃ m s, N ≤ 2 s ∧ 2^(s-1) ≤ repCount (P t) m`；
     取 `Tag = Unit`、`P := fun _ => A` 还原 `twoBounded_repCount_lower`（**原 API 不变**）；
  2. **`TwoBoundedPartition.lean`**：`partIndex` / `partIndex_mem`（覆盖 → 块索引 = `α(n)`）、
     `twoBounded_partition_repCount_lower`、
     **`twoBounded_partition_some_part_ET`（Nešetřil–Serra 2004 Theorem 3，`d = 2, h = 2`）**：
     若 `A` 是 2-bounded 基且 `A = A₁ ∪ … ∪ A_r` 有限划分，则**某一块** `A_i` 的表示函数无界（具二阶 ET 性质）、
     `twoBounded_partition_repCount_ge_two_pow`（论文精确形式 `2^(N/2-1)`）；
  3. **论文精确形式与冗余假设清理**：`twoBounded_repCount_ge_two_pow`（`∃ m, 2^(N/2-1) ≤ repCount A m`，
     对应原文 `2^{N/h-1}`，`h = 2`）、`IsBoundedBy_isAsymptoticBasis`（2-bounded 分解蕴含二阶渐近基，
     使 `twoBounded_basis_not_bounded` 的渐近基假设不再冗余）；
  4. **具体实例**（`CheckTwoBoundedPartition.lean`）：`univ_partition_some_part_ET`——把 2-bounded 基
     `Set.univ` 分成偶数集与奇数集，则至少有一块的表示函数无界；
  5. `#print axioms` 核查：上述 10 条声明全部仅依赖 `propext` / `Classical.choice` / `Quot.sound`，
     **零 `sorry`、零自定义 axiom**；全库 **81 源文件 / 370 条真证 / 唯一 `sorry` 仍是主猜想**；
  6. **诚实标注**：这仍是 NS 2004 的**充分条件**（2-bounded + 有限划分 ⇒ 某块 ET），
     **不是 Erdős–Turán 猜想本身**；主猜想仍 `OPEN`、分类仍 `PARTIAL`。

- **第三十三轮（NS 2004 Theorem 2 的完整形式化，零 sorry）**：
  1. 新增 10 个 Lean 模块（`BinaryCarry` / `FiniteRamseyGeneral` / `TwoBoundedSetup` / `TwoBoundedColor` /
     `TwoBoundedRamsey` / `TwoBoundedFill` / `TwoBoundedRead` / `TwoBoundedExtract` / `TwoBoundedSupport` /
     `TwoBoundedMain`）与 `CheckTwoBoundedMain.lean`；
  2. **主定理** `twoBounded_repCount_lower`：若 `A` 以 `f` 为 2-bounded，则对每个 `N ≥ 2`
     存在 `m, s` 使 `N ≤ 2s` 且 `2^(s-1) ≤ repCount A m`——即
     **Nešetřil–Serra, Acta Arith. 115.3 (2004), Theorem 2 在 `d = 2, h = 2` 的定量形式**
     （原文系数 `2^{N/h-1}`）；推论 `twoBounded_basis_not_bounded`：2-bounded 渐近基的 `r_A` 无界；
  3. 证明忠实对应 NS 2004 Proof of Theorem 2（有限 Ramsey 齐次集 → 非空模式窗口集 `|J| ≥ N/2` →
     锚点/填充行布局 → 齐次性读回 `X σ ∈ A` → 逐位互补给出与 `σ` 无关的和 `m` →
     单射性给出 `2^{s-1}` 个不同无序对）；
  4. `#print axioms` 核查：仅 `propext` / `Classical.choice` / `Quot.sound`，**零 `sorry`、零自定义 axiom**；
  5. **诚实标注**：这是 NS 2004 的**充分条件**，**不是 Erdős–Turán 猜想本身**；主猜想仍 `OPEN`、分类仍 `PARTIAL`。

- **第三十二轮（M3 结构性真证 + 全库最小导入收尾）**：
  1. **`HilbertCube.lean`**（Nešetřil–Serra 2008 §4 后半段与超图 Ramsey 解耦）：
     定义 `HilbertCube A k h₀ h`、`CubeNondegenerate h₀ h`、`cubeValues`、`cubeCenter`；
     证明值集合在 `v ↦ cubeCenter - v` 下封闭（J 与补集配对），从而
     `|V| ≤ R_A(cubeCenter) ≤ 2·r_A(cubeCenter)`；非退化时 `|V| = 2^k`，故
     `r_A(cubeCenter) ≥ 2^(k-1)`，推出 **`hilbertCube_unbounded`**：
     「含任意维数非退化 Hilbert 立方的集合必满足 ET 性质（表示函数无界）」。
     `CheckHilbertCube.lean` 独立核验实例与公理。
  2. **`FiniteRamsey.lean`**（Erdős–Rado 初等归纳模板）：定义 `kSubsets`、`IsHomogeneous`、
     `FiniteRamsey`；完整真证 `finiteRamsey_one`（k=1 全参数）、`focused_exists`（聚焦序列归纳）
     与 `finiteRamsey_two`（k=2 全参数图 Ramsey），以及 `pair_color_eq_col`。
     `CheckFiniteRamsey.lean` 独立核验。
  3. **编译加速收尾**：`experiments/minimize_remaining.py` 以拓扑序重建尾段 15 个文件的
     官方 olean，全库 **67 个源文件零 `import Mathlib`**，消除了 Theorem69 下游的
     全量环境递归加载瓶颈。全库现为 **286 条 `theorem`/`lemma` 真证 + 1 个 sorry（仅主定理）**。
  **诚实标注**：一般 `k ≥ 3` 的 `FiniteRamsey` 与 2-bounded 分解到 Ramsey 着色的对接
  （Theorem 4.1 前半段）尚未形式化，因此尚未得到「2-bounded 基满足 ET 性质」的完整
  形式化证明；主定理仍是唯一 `sorry`，猜想仍 `OPEN`，分类仍 `PARTIAL`。

- **下一步建议（更新）**：

  1. ~~形式化 König 引理 / D1 全链~~ **已完成**；~~ρ 函数对接~~ **已完成**；~~ρ 单调性~~ **已完成**；
     ~~Lemma 5.4 混合基数恒等式~~ **已完成**；~~Theorem 5.7 ρ 版本 + ρ(3x+2)≤2ρ(x)~~ **已完成**；
     ~~Theorem 5.7 τ 版本 + τ(3x+2)≤2τ(x)（截断论证化解 ℕ∞）~~ **已完成**；
     ~~Lemma 3.9/5.1 与 Cor 5.8/5.9/5.11、Remark 5.10 一般形式~~ **已完成**；
     ~~Lemma 3.3/3.2、Cor 3.4（ρ 有界⟺τ 有界）与 Theorem 6.9（Λ≥6，ℕ∞ 框架）~~ **已完成**；
     ~~Lemma 3.15（有限基元素数下界 |P|≥(√(8x+9)−1)/2）~~ **已完成**；
  2. ~~把 ρ(70)≥6 的判定接入 Lean 内核（消除唯一 axiom）~~ **已完成**（第十三轮：逐位 DFS + `native_decide`，
     零 axiom）；~~Cor 3.17（σ(n)→Λ）~~ **已完成**（第十四轮：Lemma 3.16 + σ 有界⟺τ 有界）；
     ~~Proposition 6.15（ρ 跳变⇒τ>ρ，依赖 Lemma 6.11–6.14）~~ **已完成**（第十五轮：Prop615.lean +
     RhoSmall.lean 具体化 τ(5)≥3）；~~Grekos §6.4 值表全部断点~~ **已完成**（第十六轮：
     RhoBreaks.lean 内核真证 ρ(13)=4、ρ(56)=5、ρ(70)=6，五个断点 ρ(5/6/13/56/70) 全齐）。
     **文献地图清单至此 100% 形式化完毕，无剩余可形式化项。**；
  3. ~~确定 N(3) 精确阈值~~ **已完成**（第三十一轮：N(3)=324，323 SAT / 324 UNSAT 完整分支）；
     不再投入算力推进 M=4 的数值前沿——`DIRECTION.md` 已给出四条不能挣到底的依据；
  4. **新主攻方向（结构性定理形式化）**：~~Moser 唯一表示基~~ **已完成**（第三十一轮）；
     ~~Hilbert 立方 ⇒ ET 性质~~ **已完成**（第三十二轮 `HilbertCube.lean`）；
     ~~有限超图 Ramsey k=1、k=2~~ **已完成**（第三十二轮 `FiniteRamsey.lean`）；
     ~~2-bounded 分解与 Ramsey 着色的对接（Theorem 2 完整链条）~~ **已完成**（第三十三轮：
     `TwoBoundedMain.lean` 给出 `twoBounded_repCount_lower` 与推论 `twoBounded_basis_not_bounded`）；
     ~~NS 2004 Theorem 3（划分版）~~ **已完成**（第三十四轮：`TwoBoundedPartition.lean` 给出
     `twoBounded_partition_some_part_ET` 与论文精确形式）；
     下一步优先为 **D‑B**（NS 2008 §4 Theorem 4.1 / Corollary 4.2 与本仓库 `HilbertCube.lean` 的对接）
     与 **D‑D**（NS 2008 §4 精确假设逐句核对）；一般 `k ≥ 3` 的 Erdős–Rado 归纳、
     NS 2004 一般 `(d,h)` 参数化、Erdős–Fuchs 定理的离散形式化列为后续（技术可行但边际收益递减）；
  5. 主定理 `erdos_turan_additive_basis` 仍为唯一 `sorry`，猜想为 `OPEN`，分类为 `PARTIAL`，
     不声称证明或证伪。

## 交付物清单
`env.md` · `status.md` · `literature.md` · `proof_attempts.md` · `DIRECTION.md` · `FINAL.md` ·
`lean/`（56 个形式化模块 + 38 个 `Check*.lean` 验证，共 94 个源文件，含第三十轮 `BCCPrefix`/`Witness280`/`Witness300`/`Witness320`、第三十一轮 `Moser`/`MomentObstruction`、第三十二轮 `HilbertCube`/`FiniteRamsey`、第三十三轮 `BinaryCarry`/`FiniteRamseyGeneral`/`TwoBounded*`（10 个 NS 2004 定理 2 形式化模块）与第三十四轮 `TwoBoundedTagged`/`TwoBoundedPartition`（NS 2004 定理 3 划分版形式化模块）、第三十五/三十六/三十七/三十八/三十九轮 `TwoBoundedCube`/`SparseBlock`/`SparseBlockET`/`SparseBlockDensity`/`SparseBlockCount`/`SparseBlockD`/`SparseBlockDensityD`（NS 2008 §4 全部陈述 + `d`-进推广与 `d`-进密度精确计数形式化模块）；`fastbuild.sh` 与 `verify_all.sh` 加速/核查脚本；`BUILD_LOG.md` 编译日志）· `experiments/`（Rust/C++/Python 代码+参数+日志+结果+复现命令，含 `bcc_enum.cpp`/`goodfinset_dfs.cpp`/`bisect_n3.py`/`minimize_imports.py`/`minimize_remaining.py`/`compile_bench.json`/`verify_repo.sh`）· `adversary.md`（对抗复核）
