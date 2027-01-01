# Erdős–Turán 加法基猜想：状态核查报告

核查对象：设 $A\subseteq\mathbb N_0$，$r_A(n)=\#\{(a,a'):a,a'\in A,\ a\le a',\ a+a'=n\}$。若存在 $N_0$ 使 $n\ge N_0$ 时 $r_A(n)\ge 1$，则 $A$ 为二阶渐近加法基。猜想：$\limsup_n r_A(n)=\infty$。

核查日期：2026-12-05（外部复核：2026-12-30，第三十一轮再核，状态未变；
2027-01-01 第三十五轮仅推进本仓库形式化增量：新增 2 个模块（`TwoBoundedPairs` /
`TwoBoundedCube`）+ `CheckTwoBoundedCube.lean`，把
**Nešetřil–Serra 2008 Theorem 4.1 与 Corollary 4.2 的完整形式**形式化
（`twoBounded_hilbertCube`：任何 2-bounded 基含任意大的非退化 Hilbert 立方；
`twoBounded_hilbertCube_unbounded`：2-bounded 加法基满足 ET 猜想——**不经无序对计数的第二条独立路线**），
并把 `TwoBoundedTagged.lean` 重构为薄层（691 → 137 行，API 不变）；
零 sorry、公理仅标准三条；这是**文献已知结果的独立形式化**，**不改变**本猜想 `OPEN` 的判定；
2027-01-01 第三十四轮仅推进本仓库形式化增量：新增 2 个模块（`TwoBoundedTagged` /
`TwoBoundedPartition`）+ `CheckTwoBoundedPartition.lean`，把
**Nešetřil–Serra 2004 Theorem 3（划分版，`d = 2, h = 2`）的完整形式**形式化
（`twoBounded_partition_some_part_ET`：`∃ i, ¬ IsBounded (parts i)`——有限划分的某一块必具二阶 ET 性质），
并给出论文精确形式 `2^(N/2-1)` 与 `IsBoundedBy A f → IsAsymptoticBasis A`，
零 sorry、公理仅标准三条；这是**文献已知结果的独立形式化**，**不改变**本猜想 `OPEN` 的判定；
2027-01-01 第三十三轮仅推进本仓库形式化增量：新增 10 个模块 + `CheckTwoBoundedMain.lean`，
把 **Nešetřil–Serra 2004 Theorem 2（`d = 2, h = 2`）的定量形式**完整形式化
（`twoBounded_repCount_lower`：`∃ m s, N ≤ 2 s ∧ 2^(s-1) ≤ repCount A m`；推论
`twoBounded_basis_not_bounded`：2-bounded 渐近基的 `r_A` 无界），零 sorry、公理仅标准三条；
这是**文献已知结果的独立形式化**，**不改变**本猜想 `OPEN` 的判定（第三十二轮仅推进本仓库形式化增量：
`HilbertCube.lean`「非退化 Hilbert 立方 ⇒ ET 性质」与 `FiniteRamsey.lean` k=1/k=2 完整真证，
全库 67 文件零 `import Mathlib`；
`HilbertCube.lean`「非退化 Hilbert 立方 ⇒ ET 性质」与 `FiniteRamsey.lean` k=1/k=2 完整真证，
全库 67 文件零 `import Mathlib`；外部状态沿用第三十一轮核验结果，未重新访问 erdosproblems.com；
新增文献 Li–Zhang 2026 见 §二.8、Asaka 2026-12 次对数构造见 §二.7）。
第二十四轮起直接复核 erdosproblems.com/28 页面（2026-12-30 第三十一轮再核）：
仍为悬赏 $500 的开放猜想，页面最后编辑 2026-04-06，Expositions (0)、Proof claims (0)、
Comments (5)；页面标注已有 google-deepmind/formal-conjectures 的形式化陈述，但无任何证明；源数据
`teorth/erdosproblems` 的 `problems.yaml` 条目 #28 原值
`status.state="open"`、`formal_status.state="unformalized"`、`last_update="2025-08-31"`，与结论一致。

## 结论

`OPEN(给出依据)`

依据：权威数据库 erdosproblems.com 对应条目的 `status.state` 原值为 `"open"`；该站 Proof claims 为 0、无被接受的证明；MathWorld（Bloom 2026）明确写 "The problem remains open"；所有找到的"证明"均为未经评审的自我发布或仅证明变体/更弱命题。

## 一、erdosproblems.com 条目核查（逐字原值）

- 条目编号：**#28**（实际访问页面确认，未臆造）：https://www.erdosproblems.com/28
- 原问题陈述（页面原文）："If $A\subseteq \mathbb{N}$ is such that $A+A$ contains all but finitely many integers then $\limsup 1_A\ast 1_A(n)=\infty$."，悬赏 $500。
- 数据库字段原值（来源 https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml ，条目 `- number: "28"`，https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml ）：
  - `informal_status.state: "open"`，`last_update: "2025-08-31"`
  - `formal_status.state: "unformalized"`
  - `status.state: "open"`，`last_update: "2025-08-31"`
  - `formalized.state: "yes"`，`last_update: "2025-08-31"`
  - `forum.posts: 5`（无 `proof_claims` 字段，即 0）
- 网站页面字段原值：`Formalised statement?` → **"Yes"**，链接 https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/28.lean 。注意：`formalized: yes` 指**命题陈述已形式化**，`formal_status: unformalized` 指**尚无形式化证明**，二者不矛盾。
- `Proof expositions (0)`；`Proof claims (0)`：https://www.erdosproblems.com/forum/thread/28/proof-claims （原文 "No proof claims have been submitted yet."）
- 最后编辑时间：**This page was last edited 06 April 2026**：https://www.erdosproblems.com/28 ；历史页 https://www.erdosproblems.com/history/28 （当前版本 2026-04-06 09:40:48；此前 2025-10-20 版本仅删除了已移入 #1145 的 Erdős–Sárközy 段落，状态未变）。
- 评论区全部 5 条（https://www.erdosproblems.com/forum/discuss/28 ，页面注明 "All comments are the responsibility of the user. Comments appearing on this page are not verified for correctness."）：
  1. TerenceTao，17:06 05 Apr 2026：若量词展开无误，#28 与 #749 至少一个为真；#28 的反例会为每个 ε 生成 #749 的例子。
  2. BorisAlexeev，03:46 29 Nov 2025：询问"all but finitely many"能否等价改为"all"（有限扩充 A 不改变 limsup 是否有界）。
  3. Woett，08:51 29 Nov 2025：若允许 $0\in A$ 则两版本等价；但宁可保留"充分大"的表述。
  4. BorisAlexeev，12:14 29 Nov 2025：回应，并举 Goldbach/Waring 中类似的表述差异。
  5. TFBloom，15:50 29 Nov 2025：倾向对 $0\in\mathbb N$ 保持含糊，按上下文判断。
  - **结论：5 条评论中没有任何一条声称证明或反例。**

## 二、声称解决的文献（均非学界接受的证明）

以下条目均为实际读到的页面；其数学内容一律视为未经验证的主张，标 `UNVERIFIED-CITATION` 者表示未读到原文证明细节。

1. T. Agama, *An extension of the Erdős–Turán additive base conjecture via generalized circles of partition*, arXiv:1707.05679（v1 2017-07-16，v8 2024-03-08）。摘要原文："As an application we prove the Erdős–Turán additive base conjecture." https://arxiv.org/abs/1707.05679 ，DOI https://doi.org/10.48550/arXiv.1707.05679 。作者自述评论："This paper had undergone peer review but not well understood by experts."——此为作者自述，非期刊接受证明；arXiv 管理注记还标注与 arXiv:1706.09803 文本重叠。未改变 erdosproblems.com 状态。数学主张 `UNVERIFIED-CITATION`。
2. T. Agama, *On the Erdős–Turán additive base conjecture*, arXiv:2010.11857——摘要自述"formulate and prove several variants"，证明的是**变体**（额外密度/能量假设），不是原猜想。https://arxiv.org/pdf/2010.11857 。数学主张 `UNVERIFIED-CITATION`。
3. T. Agama, *On the general Erdős–Turán additive base conjecture and additive basis of large orders*, arXiv:1709.05335v8（2026-08-24 日期标注）——摘要自述证明"a weaker general version"。https://arxiv.org/html/1709.05335v8 。数学主张 `UNVERIFIED-CITATION`。
4. Konstantinos Smpokos, *A Proof of the Erdos-Turan Conjecture on Asymptotic Additive Bases*，2024-06-20，OSF/ResearchGate/Academia.edu 自助上传（0 引用）。https://osf.io/user/5p97j ，https://www.researchgate.net/profile/Konstantinos-Smpokos 。未见期刊发表或同行评审记录；未改变 erdosproblems.com 状态。数学主张 `UNVERIFIED-CITATION`。
5. Forrest M. Anderson（独立研究者），*Resolution of the Erdős–Turán Conjecture on Additive Bases — A Constructive Proof via Log-Sieve Modeling and Redundancy Collapse*，Zenodo 2025-08-29，DOI https://doi.org/10.5281/zenodo.16992384 （OpenAIRE 显示 0 引用）。同作者后续版本 *Constructive Resolution ... (n=2)...* Zenodo 2026-02-23 V3.0，https://zenodo.org/records/18753495 （页面自述 "preceding the lengthy formal peer-review process"，即未评审）。数学主张 `UNVERIFIED-CITATION`。
6. J. Pliego, *On the Erdős–Turán Conjecture and the growth of $B_2[g]$ sequences*, arXiv:2405.04154（2024-05-07），DOI https://doi.org/10.48550/arXiv.2405.04154 ——题名含 2024 年后的 "Erdős–Turán"，但内容是 $B_2[g]$ 序列的三元表示与计数下界，**不是**原猜想证明（zbMATH 亦仅收录为相关部分结果）。
7. Asaka (GitHub: Asaka-Astronage), *A thin additive basis of order two with sublogarithmic representation counts*, Palomar 登记 PALOMAR-2026-12-03-000117-v1，https://data.palomar-registry.org/entries/PALOMAR-2026-12-03-000117-v1.json 。摘要原文明确："Whether every asymptotic basis of order two has unbounded representation counts remains open." 该结果给出 $r_A(n)=O(\log n/\log\log n)$ 的**上界**并否定 Erdős 1989 的对数下界猜想，但**不否定也不证明**无界性；status 为 `"registered"`，review outcome `"neutral"`，经 Lean 核验证（Lean 4 v4.37.0-rc1）。
8. Huixi Li, Zihan Zhang（南开大学）, *An Improvement of Konstantoulas' Density Constant*, arXiv:2605.30922（2026-05-29 提交，预印本）。https://arxiv.org/abs/2605.30922 。这是 **density 版本的改进而非原猜想证明**：把 Konstantoulas 2013 的常数从 1/10 改进到 7/32（D(E)<7/32 ⇒ limsup r(n)>5，E=ℕ∖(A+A)，r 为有序表示数），另证 D(E)<1/2 ⇒ limsup r(n)>3 与 forcing limsup r(n)>7 的条件准则。方法是 generating function / Abel 密度 / L¹-L² 估计（解析方法）。预印本未评审，数学主张标 `UNVERIFIED-CITATION`；不改变 erdosproblems.com #28 的 open 状态。本仓库第十九轮形式化的是其核心 Proposition 1 的**初等有限骨架**（见 `literature.md` §3.19、`lean/ErdosTuran/OddLevels.lean`），不采纳其解析定理。

判断"声称证明 ≠ 接受证明"的证据：
- erdosproblems.com #28 的 `status.state` 仍为 `"open"`，Proof claims = 0（同上链接）。
- Wolfram MathWorld：https://mathworld.wolfram.com/Erdos-TuranAdditiveBasisConjecture.html 原文 "The problem remains open (Borwein et al. 2006, Bloom 2026)." 且对 Asaka 结果明确写 "The unboundedness question above remains open."
- zbMATH Open 检索 https://zbmath.org/?q=Erd%C5%91s-Tur%C3%A1n+additive+basis+conjecture ：2024 年后仅有 Ding–Zhao（差基，Zbl 1574.11024）与 Fang（Ruzsa 数上界，Zbl 1558.11009）等**部分结果**，无任何 2024 年后被收录的"证明"论文。
- 经典文献：Erdős–Turán 原文 DOI https://doi.org/10.1112/jlms/s1-16.4.212 ；Borwein–Choi–Chu DOI https://doi.org/10.1090/S0025-5718-05-01777-1 。

## 三、Lean 形式化与社区记录

1. **已存在陈述形式化**：Google DeepMind formal-conjectures，https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/28.lean （原始 raw 文件已读取）。定理原文：
   ```
   @[category research open, AMS 11]
   theorem erdos_28 (A : Set ℕ) (h : (A + A)ᶜ.Finite) :
       limsup (fun (n : ℕ) => (sumRep A n : ℕ∞)) atTop = (⊤ : ℕ∞) := by
     sorry
   ```
   即只有 `sorry`，`category research open`，**无证明**。这已足以避免重复"从零形式化陈述"的工作。
2. Cairn Commons 追踪页：https://cairn-commons.com/problems/erdos-28 ——"Open according to erdosproblems.com"、"Formal Conjectures marks the Lean statement erdos_28 as open"、Claims 0 / Verified 0 Disputed 0 Refuted 0。
3. AI 攻坚记录：Daniel Puri, *Untrusted Prover, Trusted Referee: 28 Lean Proofs for formal-conjectures from an AI Agent Judged by an External Checker*, Zenodo 2026-10-28，https://zenodo.org/records/23733027 ，仓库 https://github.com/danielpuri1901/erdos-lean-formalization 。经查其 v1.0.1 文件树（423 个文件）中**没有** `erdos_28` 的已接受证明（仅含无关的 `green72/28.json`），故该 AI 攻坚成果**未解决本题**。
4. Jared Wilder, *160 Erdős problem statements formalized in Lean*，https://github.com/jaredwilder/erdos-160-problem-statements-in-lean ——仓库文件树中无 28 号条目，与本题无直接关系。
5. 社区源数据库：https://github.com/teorth/erdosproblems （897 stars，可提交更新）。

## 四、检索失败/未找到的部分

- 未找到任何**经同行评审**的、证明 $\limsup r_A(n)=\infty$ 的论文（arXiv、zbMATH、DOI 检索均无）。因此本项**状态未核实**（指"证明存在性"这一命题本身未被任何可靠来源证实；猜想状态已核实为 open）。
- 未找到 Smpokos 预印本的正式发表期刊或 DOI；其数学内容**状态未核实**（已标 `UNVERIFIED-CITATION`）。
- 未找到上述 Zenodo 自我发布证明被任何数学家公开接受或引用的证据；其正确性**状态未核实**。
- 未找到 Agama 各版本的期刊发表记录；arXiv 评论仅为作者的"undegone peer review but not well understood by experts"自述，其证明正确性**状态未核实**。
- erdosproblems.com 站内搜索端点（`/search?q=` 与 `/all`）返回 404；改用搜索引擎 `site:erdosproblems.com` 与 GitHub 数据库交叉验证，已取得条目 #28，此项不影响结论。
- 未逐页阅读 Palomar 登记中的 Lean 源码与 Agama/Smpokos/Zenodo 证明全文；相关数学主张均按 `UNVERIFIED-CITATION` 处理，不构成任何证明。
