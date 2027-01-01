# Erdős–Turán 加法基猜想：已知结果地图与障碍清单（文献核查）

核查人：verifier-lit（子 Agent）｜核查日期：2026-12-05
主题设定：$A\subseteq\mathbb N_0$，$r_A(n)=\#\{(a,a'):a,a'\in A,\ a\le a',\ a+a'=n\}$；若 $A$ 为二阶渐近基则 $r_A$ 无界。

## 0. 记号陷阱（先声明，否则五条线索会互相矛盾）

- 本任务用的是**无序**表示函数 $r_A(n)$（$a\le a'$）。
- Ruzsa、Chen、Sándor–Yang、Borwein–Choi–Chu 用的是**有序**表示函数，记作 $\sigma_A(n)$ 或 $R_A(n)=\#\{(a,b)\in A^2:a+b=n\}$。
- 二者关系：$\sigma_A(n)=2r_A(n)-\mathbf 1_{\{n\text{ 偶},\,n/2\in A\}}$，故恒有 $r_A(n)\le \sigma_A(n)\le 2r_A(n)$。因此 $\sum_{n\le N}\sigma_A(n)^2=O(N)\Rightarrow\sum_{n\le N}r_A(n)^2=O(N)$；反之亦然（差常数因子）。线索 1 可以安全翻译到本任务的记号。
- 「基(basis)」= 所有 $n\ge0$ 可表示；「渐近基(asymptotic basis)」= 除有限多个 $n$ 外可表示。**这是两个不同假设**，下面会反复出问题。

## 1. 核查方法与证据等级（诚实声明）

- **A 级（我下载并逐页读了原文 PDF）**：Nathanson 2003；Sándor–Yang 2017；Sándor 2008；Lev–Sándor（有限群 Erdős–Fuchs）。
- **B 级（读了出版社/权威数据库摘要 + 逐条核对的原文卡片 + zbMATH 评论； Springer/Math.Comp. 原文 PDF 因付费墙/字体编码未能逐字读取）**：Ruzsa 1990；Chen 2008；Borwein–Choi–Chu 2005/2006；Erdős–Fuchs 1956（读的是 zbMATH 原评论、Lev–Sándor 对两定理的逐字重述与参考文献表）。
- **C 级（只读到摘要或书目）**：Ding–Zhao 2024；Sándor–Yang 2018；Montgomery–Vaughan 1990。
- 凡未真正读到原文的地方均显式标注，不把二手转述冒充原文。

---

## 2. 逐条核实结果

### 线索 1 — Ruzsa (1990)：平方均值有界 — **VERIFIED**（B 级证据）

**准确表述**（Ruzsa 原文 Theorem 2, p.146）：

> 存在 $A\subseteq\mathbb N_0$，使 $A$ 是 2 阶基（$\sigma_A(n)\ge1$ 对所有 $n\ge0$），且
> $$\sum_{n\le N}\sigma_A(n)^2=O(N).$$

原文 Theorem 1（pp.145–146）：对奇素数 $p$ 且 $\left(\frac2p\right)=-1$，存在 $A\subseteq[0,3p^2]$，$|A|\le12p$，$A+A\supseteq[2p^2,4p^2]$，$\sigma_A(n)\le288$ 对所有 $n$，$\delta_A(n)\le288$ 至多 11 个例外。
Lemma 2.2（p.147）：在 $G=\mathbb Z_p^2$ 中取 $Q_k=\{(u,ku^2)\}$（$k=3,4,6$），则 $B=Q_3\cup Q_4\cup Q_6$ 满足 $B+B=G$，$\sigma_B(g)\le18$，$\delta_B(g)\le18$（$g\ne0$）。
Remark 1.2（p.146）：$A+A$ 只覆盖一个**平移的**中间区间 $[2p^2,4p^2]$，不是初始段 $[0,cN]$；若为初始段则可拼成逐点有界基，但原文只得到较弱的 Theorem 2。

**书目**：Imre Z. Ruzsa, *A Just Basis*, Monatshefte für Mathematik **109** (1990), no. 2, 145–151. DOI [10.1007/BF01302934](https://doi.org/10.1007/BF01302934)；Zbl 0713.11009。
**出处**：出版社摘要 [NII-REO](https://reo.nii.ac.jp/oja/ART1000761429/en)；[MaRDI/zbMATH 条目](https://portal.mardi4nfdi.de/wiki/A_just_basis)（评论逐字给出 $\sum_{n\le N}\sigma(n)^2=O(N)$）；[erdosproblems 原文卡片](https://erdosproblems.ai/wiki/library/additive_bases/ruzsa_1990_just_basis) 与 [Theorem 2 卡片](https://erdosproblems.ai/wiki/library/additive_bases/ruzsa_1990_just_basis/theorem_2)（声明按印刷页逐句读过，并给出 Lemma 4.1 与证明定位 pp.149–151）。全文入口 https://eudml.org/doc/178465 对我返回 403，Springer 原文未逐字复核。

**这对证明尝试意味着什么**：由 Markov 不等式，$\#\{n\le N:\sigma(n)>t\}\le O(N/t^2)$，所以「大表示数」只能出现在密度 0 的稀薄集合上——这与 $\limsup\sigma(n)=\infty$ 完全相容。因此**任何只依赖 $\sum_{n\le N}r_A(n)^2$（或任意固定阶矩）的均值型论证都无法推出逐点无界**；Ruzsa 构造正是这条死路的见证。更致命的是 Remark 1.2：他的有限块只覆盖平移区间，无法满足后面第 5 节所说的紧致性接口。

---

### 线索 2 — Borwein–Choi–Chu：常数 ≥ 8 — **VERIFIED**（但须附关键限定；B 级证据）

**准确表述**（Theorem 1.1, pp.475–476）：设 $a_0,a_1,\dots$ 为非负整数，$f(z)=\sum_{i\ge0}a_iz^i$，$f(z)^2=\sum_{i\ge0}b_iz^i$。若 $b_i>0$ **对每个** $i\ge0$，则
$$\sup_i b_i\ge8.$$
原文自述："the maximum number of representations of any basis is $\ge8$"。这是有序表示数。

**前驱**：Grekos, Haddad, Helou, Pihko, *On the Erdős–Turán conjecture*, J. Number Theory **102** (2003), 339–352，证明 $\ge6$。

**计算细节**：Theorem 2.7（p.479）把问题归约到可行前缀多项式集合 $E(k)$ 的有限性；深度优先搜索 + Lemma 3.1 剪枝，分布在 **65 台机器约 1 个月**，得 $E(7)$ 有限且 $|E(7)|=1\,268\,361\,281\,038$，最长前缀长度 41，最大次数 328（Table 1, p.481）。

**书目**：Peter Borwein, Stephen Choi, Frank Chu, *An old conjecture of Erdős–Turán on additive bases*, Mathematics of Computation **75** (2006), no. 253, 475–484；网络首发 2005-09-09。DOI [10.1090/S0025-5718-05-01777-1](https://doi.org/10.1090/S0025-5718-05-01777-1)；Zbl 1093.11018。
**出处**：[作者公开 PDF](https://www.sfu.ca/~schoia/paper/erdos.pdf)（我下载了 PDF，但内嵌字体无 ToUnicode 映射，pdftotext/pypdf 输出乱码；定理文字经搜索索引正文片段核出）；[zbMATH](https://zbmath.org/1093.11018)；[erdosproblems 定理卡片](https://erdosproblems.ai/wiki/library/additive_bases/borwein_et_al_2005_old_conjecture_erdos_turan_additive_bases/theorem_1_1)。

**⚠ 关键限定（线索原话容易过度延伸）**：原文结论是 $\sup_i b_i\ge8$，假设是「对所有 $i$（含 $i=0$）$b_i>0$」，即覆盖**全部** $\mathbb N_0$ 的基；卡片明确指出：*The theorem bounds the supremum of the $b_i$, not their limit superior, and the paper does not state it under positivity for all but finitely many $i$.* 二手文献（Sándor–Yang 2017；Ding–Wang 2026）普遍转述为 $\limsup_{n\to\infty}R_A(n)\ge8$，并把假设放宽到渐近基；**这一强化版我未能在原文核实**，故对「$\limsup$ 版」标 **UNVERIFIED-CITATION**。erdosproblems 的 [Problem 28](https://erdosproblems.ai/wiki/problems/additive_bases/E0028) 也明确说该定理「does not decide the problem」。

**这对证明尝试意味着什么**：穷举法只能逐个排除小常数，且成本随 $k$ 爆炸（$k=7$ 已需 $10^{12}$ 量级前缀、65 机月）。它排除了「上界 ≤ 7」，**没有排除任何固定的 $K\ge8$**，更未处理渐近基与 $\limsup$。因此「把 8 再往上推」不是可规模化的证明路线。

---

### 线索 3 — Nathanson：$\mathbb Z$ 上唯一表示基 — **VERIFIED**（A 级证据，已读全文 PDF）

**准确表述**（Theorem 1）：设 $f(x)$ 满足 $\lim_{x\to\infty}f(x)=\infty$。则存在 $\mathbb Z$ 的加法基 $A$，使
$$r_A(n)=1\quad\text{对所有 }n\in\mathbb Z,\qquad A(-x,x)\le f(x)\quad\text{对所有充分大的 }x,$$
其中 $A(-x,x)=|A\cap[-x,x]|$（这里 $r_A$ 是**无序**的，$a\le a'$）。即「任意稀疏」的唯一表示基。

**构造**：$A_1=\{0,1\}$；归纳地 $|A_k|=2k$，$r_{A_k}(n)\le1\ (\forall n)$，$r_{A_k}(n)=1\ (|n|\le k)$。取 $b_k=\min\{|b|:b\notin2A_k\}$，选 $c_k\ge d_k=\max\{|a|:a\in A_k\}$，令 $A_{k+1}=A_k\cup\{b_k+3c_k,\,-3c_k\}$（或整体取相反数），则 $2A_{k+1}$ 是四个互不相交平移之并，故唯一表示性保持；$A=\bigcup_k A_k$。取贪心 $c_k=d_k$ 得 Theorem 2：
$$\frac{2\log x}{\log5}+2\Bigl(1-\frac{\log3}{\log5}\Bigr)\le A(-x,x)\le \frac{2\log x}{\log3}+2\quad(x\ge1),$$
即下界约 $(2/\log5)\log x+0.63$。Theorem 3：若 $r_A(n)\le r\ (\forall n)$ 则 $A(-x,x)\le\sqrt{8rx}$（$x\ge r$）。

**书目**：Melvyn B. Nathanson, *Unique representation bases for the integers*, Acta Arithmetica **108** (2003), 1–8；Zbl 1154.11306。
**出处**：[IMPAN 官方 PDF](https://www.impan.pl/shop/publication/transaction/download/product/83100)（已下载全文逐读）；[arXiv:math/0202137](https://arxiv.org/abs/math/0202137)。

**为什么 $\mathbb N_0$ 限制是本质的**：在 $\mathbb N_0$ 上，奇偶性论证（Erdős–Turán 用复分析证明「$r_A(n)$ 不能最终为常数」，Dirac 1951 给出更简单的证明）表明 $r_A(n)$ 为奇数当且仅当 $n=2a,\,a\in A$；奇数 $n$ 的 $r_A(n)$ 必为偶数，故 $r_A(n)\equiv1$ 在 $\mathbb N_0$ 上不可能对所有大 $n$ 成立。而 $\mathbb Z$ 上归纳步总能找到 $|b_k|$ 很小的未表示整数，正负数成对加入即可。

**这对证明尝试意味着什么**：任何不区分 $\mathbb Z$ 与 $\mathbb N_0$ 的论证（例如只用「$r_A$ 有界」这一抽象条件、或用群平移/环绕技巧）必然失败；必须使用 $\mathbb N_0$ 有最小元、无负数、初始段不可环绕这些半群性质。

---

### 线索 4 — 循环群 $\mathbb Z_m$：Ruzsa 数 $6\le R_m\le288$ — **VERIFIED**（归属需拆分；上界已被改进）

**定义**（Sándor–Yang 2017 原文）：$R_m:=\min\{r:\exists A\subseteq\mathbb Z_m,\ 1\le R_A(n)\le r\ \forall n\in\mathbb Z_m\}$，其中 $R_A$ 为**有序**计数。这是「整个群被覆盖且逐点有界」的量。

- **上界 288 属于 Chen（2008）**：Yong-Gao Chen, *The analogue of Erdős–Turán conjecture in $\mathbb Z_m$*, J. Number Theory **128** (2008), no. 9, 2573–2581. DOI [10.1016/j.jnt.2008.03.005](https://doi.org/10.1016/j.jnt.2008.03.005)；Zbl 1191.11006。结论 $R_m\le288$ 对**所有**正整数 $m$；另有 $R_{2p^2}\le48$（$p$ 素数）；关键引理 $m_1<m_2\le\frac32m_1\Rightarrow R_{m_1}\le6R_{m_2}$。译审明确指出 Ruzsa 早已证明 $R_m=O(1)$，Chen 给出显式常数。
- **下界 6 属于 Sándor–Yang（2017）**：Csaba Sándor, Quan-Hui Yang, *A lower bound of Ruzsa's number related to the Erdős–Turán conjecture*, Acta Arithmetica **180** (2017), no. 2, 161–169. DOI [10.4064/aa161227-27-4](https://doi.org/10.4064/aa161227-27-4)；Zbl 1425.11023。结论：$R_m\ge6$ 对一切 $m\ge36$；并确定 $m\le35$ 的全部值（Thm 1：$R_m=2\iff m=2,3$；$R_m=3\iff m=4,5,7$；Thm 2：$R_m=4\iff m\in\{6,8,9,10,11,12,13,14,15,19\}$，$R_m=5\iff m\in\{16,17,18,20,21,22,23,24,25,27,28,35\}$；Remark 2：$m\le35$ 时 $R_m\le6$）。所以紧凑说法是：**$m\ge36$ 时 $6\le R_m\le288$**，且 $R_1=1$。
- **上界已改进（重要更新）**：Yuchen Ding, Lilu Zhao, *A new upper bound on Ruzsa's numbers on the Erdős–Turán conjecture*, International Journal of Number Theory **20** (2024), no. 6, 1515–1523. DOI [10.1142/S179304212450074X](https://doi.org/10.1142/S179304212450074X)（**已读摘要**）：$R_m\le192$ 对所有 $m$。另有 2024 年平均版结果 $\limsup_{m\to\infty}\ell_m\le144$（Cambridge 摘要已读，作者名单未逐字核对，标 UNVERIFIED-CITATION）。
- **配套结果**：Sándor–Yang (2018), *On some properties of representation functions related to the Erdős–Turán conjecture*, European J. Combin. **71** (2018), 222–228（[机构库摘要](https://real.mtak.hu/85708/) 已读）：若 $A\subseteq G$，$|G|=m$，$R_A(g)\le5\ (\forall g)$，则 $\#\{g:R_A(g)=0\}\ge \frac m4-\sqrt{5m}$（改进 Li–Chen）。

**出处**：[Sándor–Yang 2017 原文 PDF](https://real.mtak.hu/64287/1/CsabaYang20161223.pdf)（A 级，已逐读）；[zbMATH Chen](https://zbmath.org/1191.11006)、[zbMATH Sándor–Yang](https://www.zbmath.org/1425.11023)。

**这对证明尝试意味着什么**：有限循环群版本的猜想去**不成立**——表示函数可以一致有界（$R_m\le192$）。因此「先算 $R_m$ 再令 $m\to\infty$」不能逼近 $\mathbb N_0$ 猜想：$\mathbb Z_m$ 允许环绕，$A+A$ 容易覆盖整个群；$\mathbb N_0$ 必须覆盖**初始段**，二者不可直接过渡（见第 5 节紧致性卡点）。$R_m\ge6$ 只是大 $m$ 下界，与 $\mathbb N_0$ 的 $\ge8$ 是不同命题，不要混用。

---

### 线索 5 — Erdős–Fuchs 型定理 — **PARTIALLY VERIFIED**（核心精神正确；线索给出的 $\limsup-\liminf=\infty$ 公式不成立/无出处）

**准确表述**（Erdős–Fuchs 原文两定理，按 Lev–Sándor 逐字重述 + zbMATH 原评论核对）：记 $f(n)=\#\{(i,j):a_i+a_j=n\}$（有序逐点表示数），$R(n)=\sum_{k\le n}f(k)$（累加表示数）。$A=\{a_1<a_2<\dots\}\subseteq\mathbb N_0$。

- **Theorem A（通常称 Erdős–Fuchs 定理）**：对任意 $c>0$，
  $$R(n)=cn+o\!\left(n^{1/4}\log^{-1/2}n\right)\quad\text{不可能成立。}$$
- **Theorem B**：若 $c>0$，或 $c=0$ 且 $a_k<Ck^2$，则
  $$\limsup_{n\to\infty}\frac1n\sum_{k=0}^{n}\bigl(f(k)-c\bigr)^2>0.$$

**书目**：P. Erdős and W. H. J. Fuchs, *On a problem of additive number theory*, J. London Math. Soc. **31** (1956), 67–73. DOI [10.1112/jlms/s1-31.1.67](https://doi.org/10.1112/jlms/s1-31.1.67)；Zbl 0070.04104。
**出处**：[zbMATH 原评论](https://zbmath.org/0070.04104)、[EMIS Erdős 文献库](https://www.maths.tcd.ie/EMIS/classics/Erdos/cit/07004104.htm)、[Lev–Sándor 有限群模拟 PDF](https://math.haifa.ac.il/seva/Papers/fef.pdf)（A 级，已读，逐字引用 Theorem A/B）。Montgomery–Vaughan 去掉 $\log$：*On the Erdős–Fuchs theorem*, in *A tribute to Paul Erdős*, Cambridge UP (1990), 331–338, doi:10.1017/CBO9780511983917.025（**仅读到书目**，C 级）。

**逐项判定**：
1. 「累加表示函数不能过于接近线性」— **VERIFIED**（Theorem A，注意对象是 $R(n)=\sum f(k)$，不是逐点 $f(n)$）。
2. 「表示函数在均方意义下不能过于接近常数」— **VERIFIED**（Theorem B，结论是正的 limsup 平均平方偏差，不是 $\limsup-\liminf=\infty$）。
3. 「$r_A(n)$ 不能最终为常数」— **VERIFIED**，但归属是 Erdős–Turán (1941) + Dirac (1951, J. London Math. Soc. 26, 312–313) 的奇偶性论证，不是 Erdős–Fuchs 定理本身。
4. 「$\limsup_n r_A(n)-\liminf_n r_A(n)=\infty$」— **UNVERIFIED-CITATION**：我未在任何原文/权威评论中读到该式。最接近的已核实结果是 Sándor (2008), *A note on a conjecture of Erdős–Turán*, Integers **8** (2008) A30, Zbl 1210.11017（[PDF](https://www.math.bme.hu/~csandor/Publications/ErdosTuran.pdf)，A 级已读）：若 $\limsup_{n\to\infty}R(n)=A\in\mathbb Z_{>0}$，则
   $$\liminf_{n\to\infty}R(n)\le A-2\sqrt A+1=(\sqrt A-1)^2,$$
   即间隙至少 $2\sqrt A-1$，**有限而非无穷**。
5. 有限群模拟（额外收获）：Lev–Sándor 证明若 $A\subseteq G$ 有限阿贝尔群、$\alpha=|A|/|G|$，则 $\sum_{g\in G}(r_A(g)-c)^2\ge(1-1/|G|)^{-1}\alpha^2(1-\alpha)^2|G|^2$，从而 $\max r_A-\min r_A\ge2(1-1/|G|)^{-1/2}\alpha(1-\alpha)|G|^{1/2}$，本质最优（二次差集、随机子集例子）。

**这对证明尝试意味着什么**：Erdős–Fuchs 只排除「累加量近似线性」与「均方意义下近似常数」，**不排除逐点有界但振荡**的表示函数；Sándor 的结果只允许有限的 $\limsup-\liminf$ 下界。把「Erdős–Fuchs 说明表示函数不能接近常数」直接当成「证明无界」是无效推理。

---

## 3. 障碍清单

### 3.1 已排除的路线

| 路线 | 排除依据 | 排除到什么程度 |
|---|---|---|
| 固定阶矩/均值法（$\sum_{n\le N}r_A(n)^k=O(N)$） | Ruzsa 1990 Theorem 2 | 完全排除：存在二阶矩有界的基，均值控制与逐点无界相容 |
| Erdős–Fuchs「近常数」法 | Erdős–Fuchs 1956 Theorem A/B | 只排除累加线性与均方近常数；不排除有界振荡 |
| 奇偶性/Dirac 论证 | Erdős–Turán 1941；Dirac 1951 | 只排除「最终恒定」 |
| 群论/模 $m$ 类比 | Chen 2008 $R_m\le288$；Ding–Zhao 2024 $R_m\le192$ | 完全排除：有限循环群版本有统一有界构造，不能迁移到 $\mathbb N_0$ |
| $\mathbb Z$ 上的构造与平移技巧 | Nathanson 2003 $r_A\equiv1$ | 完全排除：必须利用 $\mathbb N_0$ 无负数的半群结构 |
| 小常数穷举（$E(k)$ 有限性） | Borwein–Choi–Chu | 仅排除上界 $\le7$；不能排除任意固定 $K$，且只对覆盖全部 $\mathbb N_0$ 的基、$\sup$ 版本成立 |
| 正上密度 + Szemerédi 型工具 | （二手，MathOverflow 讨论） | 仅对正上密度集合有效；有趣的情形是零密度基 |

### 3.2 被卡住的量与接口

1. **紧致性接口（最明确的卡点）**：Nathanson/König 引理把「存在一致有界基」归约为「对任意 $N$，存在有限集 $A_N\subseteq[0,N]$ 使 $1\le r_{A_N}(n)\le K$ 对所有 $0\le n\le N$（即覆盖到区间**端点** $N$，等价于 $[0,N]\subseteq A_N+A_N$）」，且 **$K$ 与 $N$ 无关**。⚠ **覆盖必须到 $N$，不能只到 $\max A_N$**：后者是平凡真命题（取固定集 $A_N=\{0,1,2,3\}$ 对一切 $N$，$\max A_N=3$ 恒有界，$r\le2$），无法支撑 König 引理产生任意大层（adversary A6 勘误）。现有构造均不满足真正接口：Ruzsa 的有限块只覆盖**平移区间** $[2p^2,4p^2]$；$\mathbb Z_m$ 构造靠**环绕**；BCC 只给出「每个整数被覆盖且 $\sup\le7$」，既非任意长初始段、也非统一 $K$ 的族。这就是目前最实质的障碍（来源：erdosproblems #28 Current assessment；精确表述见 `proof_attempts.md` D1）。
2. **$\limsup r_A(n)$ 的已知最好下界**：$\ge8$（BCC，基 + $\sup$ 版本；$\limsup$/渐近基版本为二手转述）。再往上推需要新的穷举思想。
3. **有界情形的振幅**：若 $\limsup R_A(n)=K<\infty$，则 $\liminf R_A(n)\le(\sqrt K-1)^2$（Sándor 2008）。这个间隙是有限量，离「$\limsup=\infty$」很远。
4. **Ruzsa 数**：$6\le R_m\le192$（$m\ge36$），$m\le35$ 精确值已知；上界从 288→192 仅缓慢改进，无法趋近 1。
5. **Erdős–Fuchs 误差项**：$n^{1/4}\log^{-1/2}n$（1956），Montgomery–Vaughan 去掉 $\log$（书目级证据）。这是该类解析方法目前的最优精度。

### 3.3 已知最优常量（可直接引用）

- $8$：基的最大表示数下界（Borwein–Choi–Chu 2006），计算穷举 $|E(7)|=1\,268\,361\,281\,038$。
- $6$：先前下界（Grekos–Haddad–Helou–Pihko 2003）；也是 $R_m$（$m\ge36$）的下界（Sándor–Yang 2017）。
- $288\to192$：$R_m$ 上界（Chen 2008 → Ding–Zhao 2024）。
- $18$ / $288$：Ruzsa 1990 在 $\mathbb Z_p^2$ / 整数有限块中的表示数上界。
- $2/\log5\approx1.243$：Nathanson 唯一表示基可达到的 $\log x$ 计数系数；上界 $\sqrt{8rx}$。
- $1/4$：Erdős–Fuchs 误差项指数。

### 3.4 未解决/不可声称的内容

- 猜想本身仍为 OPEN（erdosproblems #28, **2026-12-06 复核**：erdosproblemaday.com/#28 记录数据库状态 `OPEN`、database updated 2025-08-31、`Solution in Lean: no`；MathWorld 原文 "The problem remains open"）。
- 未读原文、不得作为硬证据的项目：Borwein–Choi–Chu 原文逐字文本（字体编码问题）；Ruzsa 1990 Springer 原文；Chen 2008 原文全文；Montgomery–Vaughan 1990 章节正文；Sándor–Yang 2018 原文全文；$\limsup-\liminf=\infty$ 公式（无出处）。
- 本报告未验证任何新证明，也未声称任何部分解决。

### 3.5 2026 年新增相关结果（第四轮核查，均不解决本猜想）

- **Asaka (2026-12-03), *An Additive Basis with Sublogarithmic Representation Counts***，Palomar 登记
  `PALOMAR-2026-12-03-000117-v1`，status `registered`、review `neutral`，经 Lean 4 v4.37.0-rc1 核验。
  给出 $\mathbb N$ 上的渐近基 $A$ 满足 $r_A(n)=O(\log n/\log\log n)$，并同时满足
  $\limsup r_A(n)=\infty$。这**否定**了 Erdős 1989 的"对数下界"猜想，但**不否定也不证明**无界性
  （同一构造同时有无界 limsup）。对本题：与猜想相容，标 `VERIFIED-BOUND / 不解决主猜想`。
  MathWorld 2026 条目已收录并明确 "The unboundedness question above remains open."
- **Táfula (2026-09-11), *Bounded asymptotic bases for linear forms***，arXiv 预印本（可能未同行评审）。
  证明：对所有本原二元线性形式，除全幺形式 $x_1+x_2$ 外，对数的表示数增长下界都不成立
  （Moser/Nathanson 的幂形式已有 r≡1 的反例）。讨论中指出：对称情形 $(1,1)$ 是唯一可能成立的阈值，
  需要结构化构造或更精细的随机模型。对本题：从侧面印证 $\mathbb N_0$ 上 $x_1+x_2$ 的特殊困难，
  不涉及无界性判定，标 `UNVERIFIED-CITATION / 侧面证据`。
- 检索确认：2024 年后正式收录的仍只有 Ding–Zhao（差基）、Fang（Ruzsa 数上界）等**部分结果**，
  无任何被接受的"证明"。猜想状态未变。

### 3.6 新增线索 6 — Grekos–Haddad–Helou–Pihko (2003) 的 ρ/τ/σ 函数（第五轮，已读原文节选）

**来源**：G. Grekos, L. Haddad, C. Helou, J. Pihko, *On the Erdős–Turán conjecture*,
J. Number Theory（ScienceDirect S0022314X03001082，2003）。DOI 见该 PII。
**这是与本项目 D1 有限归约直接对应的经典文献，此前遗漏，本轮补入。**

- 记 $P[x]=P\cap[0,x]$，$P$ 是 $[0,x]$ 的基若 $[0,x]\subseteq P+P$（即我们 `GoodFinset` 的覆盖前提）。
  用**有序**表示数 $r(P,n)=\#\{(p,q)\in P^2:p+q=n\}$。定义
  $\rho(P,x)=\max_{n\le x}r(P,n)$，$\rho(x)=\min\{\rho(P,x):P\in B(x)\}$。
- **原文 6.4 的数值表**（用 Maple 穷举，注意其 ρ 为有序计数）：
  $\rho(0)=1$；$\rho(x)=2$ for $1\le x\le5$；$=3$ for $6\le x\le12$；
  $=4$ for $13\le x\le55$；$=5$ for $56\le x\le69$；**$=6$ for $70\le x\le233$**。
  原文 6.10："已知 ρ 的断点是 x=1,6,13,56,70"；并明确 6.8 注记："给出最大值的 x 上界**不一定是**该函数取该值的最大 x"（即 233 只是其计算终点，非证明的断点）。
- **等价性**：原文 §2 证明 (ET) ⟺ $\lim\rho(x)=\infty$；且 $\Lambda:=\inf_{B\in B(\mathbb N)}s(B)$（ET-lub）
  满足 $\Lambda\ge\lim\rho(x)$。这与我们 Lean 中 `conjecture_iff_finite_threshold` 是**同一归约的有序计数版本**，
  原文用 König 型紧致性，我们用 `exists_seq_forall_proj_of_forall_finite`。
- **对应到本项目**：我们的无序 $r\le3$ ⟺ 有序 $R\le6$（由 `ordered_add_diag_eq_two_mul`，
  $R=2r-\mathrm{diag}\le2r\le6$；反方向 $R\le6\Rightarrow r\le R\le6$ 但需 $\rho\le6$ 精确值）。
  故我们的 E1 M=3 可行性上界即为 $\rho(N)\le6$ 的下界证据。
- **本项目的新贡献（第五轮，2026-12-06）**：用三个独立 SAT 求解器
  （Cadical195 / Glucose4 / Cadical153）从零判定并给出见证，把 $\rho\le6$（有序）/ M=3（无序）
  的已知前沿从文献记录的 **x=233 推进到 N=265**：
  - N=255（Cadical195, 222.6s）、N=260（Glucose4, 183.4s）、N=265（Cadical153, 580.1s）均 SAT，
    见证经独立 Python 复核覆盖 [0,N]、max 无序 r=3、max 有序 R=6（见 `experiments/SAT_E1.md`）。
  - **诚实标注**：这是**增量式计算进展（文献数据的延伸），非理论突破，也不证明/证伪猜想**。
    原文 6.8 已声明 233 非证明断点，故"推进前沿"不等于"推翻文献"。N=270/275/280 正在判定中。
  - 意义：为 D1 归约中的阈值函数 $N(M)$ 提供具体数据点（$N(1){+}1=6,\ N(2){+}1=56,\ N(3){+}1\ge266$），
    与文献 ρ 断点 $\{1,6,13,56,70,\ldots\}$ 对齐。

### 3.7 第七轮：Lemma 5.4 的机器检验（2026-12-06）

在形式化层面独立验证了 Grekos–Haddad–Helou–Pihko (2003) §5 的**核心代数工具** Lemma 5.4
（`lean/ErdosTuran/MixRadix.lean`，436 行零 sorry，9 条真证声明）：

- 混合基数构造 C = A + d·B（d > max A）的每个元素有唯一分解 c = a + d·b（`mixRadix_decomp`）。
- 核心分岔 `sum_mod_case`：若 (a₁+d b₁)+(a₂+d b₂)=dq+e 且 a₁,a₂<d、e<d，则
  a₁+a₂=e 且 b₁+b₂=q，或 a₁+a₂=d+e 且 b₁+b₂=q−1。
- **`repPairs_mixRadix`（= Lemma 5.4）**：r(C,dq+e) = r(A,e)·r(B,q) + r(A,d+e)·r(B,q−1)
  （有序表示数，q≥1），由两支双射 `branch1_card`/`branch2_card` 合并而成。
- `CheckMixRadix.lean` 的 7 项 `#eval`（多组参数）全 true。

**意义与边界**：这是论文 Theorem 5.7 递归上界 ρ(xy+x+y)≤α(x)ρ(y)（进而 ρ(3x+2)≤2ρ(x)）的基石，
该上界解释了 ρ 的断点结构（文献 §6 用它在 x=233 后继续推进）。** Lemma 5.4 是文献已知结果，
本工作为独立形式化，非新数学；Theorem 5.7 本身尚未形式化，不证明/证伪猜想。**
（注：这是第七轮时点的记录；Theorem 5.7 已于第八轮形式化，见下节 §3.8。）

### 3.8 第八轮：Theorem 5.7 递归上界的机器检验（2026-12-06）

在 Lemma 5.4 之上独立形式化论文 §5 的 Theorem 5.7（ρ 版本）与 Remark 5.10（`lean/ErdosTuran/Theorem57.lean`，
零 sorry，12 条真证声明）。已核对论文原文（JNT 102(2) 2003, pp. 339–352；erdosproblems.ai 逐条卡片）：

- **α 函数**（原文 §3.6）：α(P,x)=max_{n≤x}(r(P,n)+r(P,n+x+1))，α(x)=min_{P∈B(x)} α(P,x)。
  原文 3.6 指出 α(·,x) 对 P 单调递增、α(x) 对 x 非单调；本工作形式化 αOf/alphaVal。
- **Lemma 5.5(1)**（原文 p.347）：ρ(C,z)≤α(A,d−1)ρ(B,⌊z/d⌋)，C=A+d*B, d>max A。
  形式化为 `rhoOf_mixRadix_le`：q=n/d=0 分支用 `repPairs_mixRadix_q0`，q≥1 分支用 Lemma 5.4
  + 乘法单调性，得 r(C,n)≤(r(A,e)+r(A,d+e))ρ(B,y)，再对 e≤d−1 取 max = α(A,d−1)。
- **Lemma 5.6(1)**（原文 p.348）：A∈B(x), B∈B(y), d=x+1 ⇒ C∈B(xy+x+y)。形式化为 `isBasis_mixRadix`：
  元素 c=a+db≤x+(x+1)y=z；覆盖 n=dq+e≤z 时 q≤y, e≤x，由 r(A,e)≥1,r(B,q)≥1 得 r(C,n)≥1。
- **Theorem 5.7(1)**（原文 p.348）：`rhoVal(xy+x+y) ≤ alphaVal x · rhoVal y`。取 α、ρ 的极小见证 A、B，
  组装 C，用 `rhoVal_le_rhoOf` 与 Lemma 5.5/5.6 得证。
- **Remark 5.10（a=3）**（原文 p.348）：由 α(2)=2（P={0,1} 见证）与 Theorem 5.7 取 x=2 得
  `rhoVal(3x+2) ≤ 2·rhoVal x`，形式化为 `rho_three_mul_two`。

**意义与边界**：Theorem 5.7 把 ρ 的断点结构变为可递推的上界（原文 §6 用它在 x=233 后继续推进），
是 ρ 增长的关键结构定理。**诚实标注：Theorem 5.7 与 Remark 5.10 均为文献已知结果，本工作为独立形式化，
非新数学，不证明/证伪猜想。**（注：这是第八轮时点的记录；τ 版本已于第九轮形式化，见下节 §3.9。）
`CheckTheorem57.lean` 8 项 `#eval` 全 true；`lake build ErdosTuran.Theorem57` 通过（零 sorry）。

### 3.9 第九轮：Theorem 5.7 τ 版本与截断论证（2026-12-06）

独立形式化 Theorem 5.7 的第二个结论（τ 版本）及 Prop 5.6(3)（`lean/ErdosTuran/Tau.lean`，
零 sorry，8 条真证声明）。核实原文 Proposition 5.6(3)：C=A+(x+1)*B ⇒ s(C)≤α(A,x)s(B)；
Theorem 5.7：ρ(xy+x+y)≤α(x)ρ(y) 且 τ(xy+x+y)≤α(x)τ(y)；Remark 5.10：两版本均有 ρ(ax+a−1)/τ(ax+a−1)≤([a/2]+1)·对应值。

- **截断论证（化解 ℕ∞ 障碍）**：论文 τ(x)=min_{P∈B(x)} s(P) 允许无限集 P、s(P)=sup_n r(P,n)∈ℕ∞。
  但极小总可由有限集达到：若 P 覆盖 [0,x]，令 P'=P∩[0,x]，则 n≤x 的表示 p+q=n 满足 p,q≤x，
  故 P' 仍覆盖 [0,x]；且 P'⊆P ⇒ r(P',n)≤r(P,n) ⇒ s(P')≤s(P)。因此 τ 可在有限集框架内实现，
  无需引入 ℕ∞。`sOf_eq_rhoOf_two_mul` 进一步证实有限 P⊆[0,x] 时 s(P)=rhoOf(P,2x)，与论文有限值一致。
- `sOf P=sup_{n≤2·sup P} r(P,n)`（有限集上确界）、`repPairs_le_sOf`（任意 n 的 r≤s）。
- `sOf_mixRadix_le`（= Prop 5.6(3)/Lemma 5.5(2)）：`s(A+d*B)≤alphaOf A (d−1)·s(B)`。
  与 ρ 版本 `rhoOf_mixRadix_le` 的关键差异：此处 q=n/d 无上界约束，故用 `repPairs_le_sOf B q`
  代替 `rhoOf_spec B y q`（后者依赖 q≤y）。
- **`theorem_5_7_tau`**：`tauVal(xy+x+y)≤alphaVal x·tauVal y`；
  **`tau_three_mul_two`**：`tauVal(3x+2)≤2·tauVal x`（Remark 5.10 的 a=3 τ 版本，复用 α(2)=2）。

`CheckTau.lean` 9 项 `#eval` 全 true（α({0,1},2)=2、4 个 s(P)=rho(P,2x) 一致性、4 个 Prop 5.6(3) 链判据）；
`lake build ErdosTuran.Tau` 通过（零 sorry）。**意义与边界**：至此 Theorem 5.7 的 ρ 与 τ 两版本全部形式化。
**诚实标注：均为文献已知结果，本轮为独立形式化，非新数学，不证明/证伪猜想。**
仍未形式化的是 ET-lub Λ=inf_{B∈B(ℕ)} s(B)（无限基下确界）与 Corollary 3.4 极限等式（需 ℕ∞ 框架），
已诚实标注为下一步。（注：这是第九轮时点的记录；Λ、Cor 3.4 与 Theorem 6.9 已于第十一轮形式化，见 §3.11。）

### 3.10 第十轮：α 上界与 §5 推论族的形式化（2026-12-06）

在 Theorem57/Tau 之上独立形式化论文 §3 的 α 上界与 §5 的**全部显式推论族**
（`lean/ErdosTuran/AlphaBounds.lean`，零 sorry，22 条真证声明）。核实原文（pp. 344–349）：

- **Lemma 3.8/3.9**（p. 344）：逐点 `s(P)≤α(P,x)≤ρ(P,x)+s(P)≤2s(P)`，对 B(x) 取 min 得
  `τ(x)≤α(x)≤2τ(x)`。形式化为 `sOf_le_alphaOf`（按 m≤x / x<m=n+x+1 分两支）、
  `alphaOf_le_two_sOf`、`rhoOf_le_sOf`，再取 min 得 `tauVal_le_alphaVal`、`alphaVal_le_two_tauVal`。
- **Lemma 5.1**（p. 346）：`ρ(x)≤τ(x)≤α(x)≤⌊(x+1)/2⌋+1`，原文"tests the interval N[⌊(x+1)/2⌋]"。
  取 P=[0,t], t=⌊(x+1)/2⌋（证 `isBasis_range_half`：t≤x 且 2t≥x 保证覆盖），
  用帐篷函数唯一分解 `repPairsSet_range_two`/`_zero` 证 `alphaOf_range_half_le`，取 min 得 `alphaVal_le_half`。
- **Cor 5.8/5.9**（p. 348）：分别用 Lemma 3.9（α≤2τ）与 Lemma 5.1（α≤⌊(x+1)/2⌋+1）代入 Theorem 5.7，
  得 ρ/τ(xy+x+y) 的双版本上界。
- **Remark 5.10 一般形式**（p. 348）：a≥1 时 x↦a−1, y↦x 代入 Theorem 5.7，
  算术 `sub_one_mul_add`: (a−1)x+(a−1)+x = ax+a−1，α(a−1)≤a/2+1（Lemma 5.1），得 (ρ/τ)(ax+a−1)≤(⌊a/2⌋+1)(ρ/τ)(x)。
- **Cor 5.11**（p. 349）：a,b≥1 时 x↦2a−2, y↦b−1，算术 `cor_5_11_arg_eq` + `alphaVal_two_sub_two_le`（α(2a−2)≤a），
  得 (ρ/τ)(2ab−b−1)≤a(ρ/τ)(b−1)。

`CheckAlphaBounds.lean` 9 项 `#eval` 全 true（4 个 Lemma 3.8 链、5 个 Lemma 5.1 代价）；
`lake build ErdosTuran.AlphaBounds` 通过（零 sorry）。**意义与边界**：论文 §5 的 Theorem 5.7
及全部 5 类推论至此形式化完毕，给出 ρ/τ 增长的可递推上界族。
**诚实标注：均为文献已知结果，本轮为独立形式化，非新数学，不证明/证伪猜想。**
（注：这是第十轮时点的记录；ET-lub Λ、Corollary 3.4 与 Theorem 6.9 已于第十一轮形式化，见 §3.11。）

### 3.11 第十一轮：§3/§6 极限链与 Theorem 6.9（Λ≥6）的形式化（2026-12-06）

在 LimitEquiv/Theorem57/Tau 之上形式化论文 §3 的极限等价与 §6 的 ET-lub 定量下界
（`lean/ErdosTuran/LimitEquiv.lean` 9 真证 + `lean/ErdosTuran/Theorem69.lean` 4 真证，均零 sorry）：

- **Lemma 3.3**（p. 343）：`rhoVal x ≤ tauVal x ≤ rhoVal (2x)`。左向取 τ 极小基 P 用 ρ(x)≤rhoOf(P,x)≤s(P)≤τ(x)；
  右向取 ρ(2x) 极小基并截断到 [0,x]（`isBasisFinset_restrict`），用 `sOf_mono` 得 τ(x)≤ρ(2x)。
- **Lemma 3.2**（p. 343）：τ 递增（`tauVal_mono`，同样用截断论证）。
- **Corollary 3.4**（p. 343）：`lim τ(x)=lim ρ(x)=Λ` 的有限框架实现——`rho_bounded_iff_tau_bounded`（ρ 有界⟺τ 有界），
  进而 `conjecture_iff_tau_unbounded`（(ETτ) 猜想⟺τ 无界），与 `conjecture_iff_rho_unbounded` 对接。
- **Lemma 1.3 / Theorem 6.9**（pp. 350–351）：在 ℕ∞=WithTop ℕ 框架定义无限基 `IsBasisInf P`（P+P=ℕ）、
  `sInf P=⨆_n r(P,n)`、ET-lub `lambdaUB=inf_{P∈B(ℕ)} s(P)`；`rhoVal_le_sInf_of_basis` 以截断 F=P∩[0,x]
  真证 ρ(x)≤s(P)（Lemma 1.3 骨架），取 x=70 并用 ρ(70)≥6 得 `sInf_ge_six`，取 inf 得 **`theorem_6_9`: Λ≥6**。
- **ρ(70)=6 的独立复现**：论文 §6.4 值表 `ρ(70)=6` 由 Maple 穷举得到（非手证）。
  本工作新增有序计数 SAT 编码 `experiments/sat_rho_ordered.py`：判定"存在覆盖 [0,70]、有序表示数≤K 的基"，
  K=5 三个独立求解器（Cadical195/Glucose4/Cadical153）全部 UNSAT（0.66–0.80s），K=6 全部 SAT
  （19 元素见证，独立复核覆盖 [0,70] 且 max ordered R=6）。因 2^71 全穷举无法在 Lean 内核 `native_decide`
  完成，第十一轮以**明确标注的 axiom** `rho_70_ge_six` 接入作为唯一非逻辑输入
  （注：第十三轮已用 `native_decide` 去公理化，见 §3.13）。

`CheckLimitEquiv.lean` 6 项 `#eval` 全 true；9 个模块 `lake build` 全 OK。
**意义与边界**：论文 §3 极限等价链与 §6 Theorem 6.9（Λ≥6）至此形式化，把 ρ/τ 函数族与 ET-lub 完整对接。
**诚实标注：均为文献已知结果，本轮为独立形式化，非新数学，不证明/证伪猜想；Theorem 6.9 的下界
依赖外部 SAT 计算（axiom），非纯 Lean 内核证明。**（注：axiom 已于第十三轮消除，见 §3.13；
Lemma 3.15 已于第十二轮形式化。）Cor 3.17（σ(n)→Λ）已于第十四轮形式化（见 §3.14）；仍未形式化的是
Proposition 6.15（ρ 跳变⇒τ>ρ），诚实标注为下一步。

### 3.12 第十二轮：Lemma 3.15 有限基元素数下界的形式化（2026-12-06）

在 LimitEquiv/Theorem69 之上形式化论文 §3 的 **Lemma 3.15**（`lean/ErdosTuran/CardLowerBound.lean`，
零 sorry、零 axiom，10 条真证）。核实原文（p. 344）：若 P 是 [0,x] 的基（[0,x]⊆P+P），则
$|P|\ge(\sqrt{8x+9}-1)/2$。等价无根号形式 $8x+9\le(2|P|+1)^2$、$x+1\le|P|(|P|+1)/2$。

**证明结构（纯有限组合）**：
- 无序和集 `sumsetUnord(F)={a+b:a,b∈F,a≤b}`，无序对集 `unordPairs(F)={(a,b)∈F²:a≤b}`；
  `card_sumsetUnord_le`（image 不增 card）。
- 覆盖 ⇒ `range(x+1)⊆sumsetUnord(F)`（`range_subset_sumsetUnord`，逐 n 取表示并对换排序）。
- 对换 (a,b)↦(b,a) 是 T 与上三角 U 的双射（`swap_mem_upper`/`swap_inj_on_unord`），
  T∪U=F×F、T∩U=对角、对角 card≤|F| ⇒ `two_mul_card_unordPairs_le`: 2|T|≤|F|²+|F|。
- 合并 + `nlinarith` 得 `card_lower_sq`: 8x+9≤(2|F|+1)²；`Real.sqrt_le_iff` 得 `card_lower_sqrt`
  （论文根号原表述）。另附 `goodFinset_cover` 与 GoodFinset 的无序/根号两版下界对接。

`CheckCardLowerBound.lean` 9 项 `#eval!` 全 true（覆盖/非覆盖判据、无序对数上界、三个具体下界）。
**意义与边界**：论文 §3 遗留的 Lemma 3.15（元素数下界）至此形式化，给出 ρ/τ 框架的另一条定量约束
（任何 [0,x] 基至少约 √(2x) 个元素）。**诚实标注：文献已知结果，本轮为独立形式化，非新数学，
不证明/证伪猜想。** Cor 3.17 已于第十四轮形式化（见 §3.14）；仍未形式化的是
Proposition 6.15（ρ 跳变⇒τ>ρ），诚实标注为下一步。

### 3.13 第十三轮：ρ(70)≥6 去公理化——Lean 内核 `native_decide`（2026-12-06）⭐

第十一轮为 ρ(70)=6（论文 §6.4 Maple 穷举）接入的 axiom `rho_70_ge_six` 是本项目**唯一非逻辑输入**。
本轮将其彻底消除：`lean/ErdosTuran/NativeRho70.lean`（零 sorry、零 axiom，13 条声明）
用逐位 DFS 把该有限计算内化到 Lean 内核。

**核心算法发现**：对特征向量 x（x_p=1⇔p∈A），有序表示数满足
$R(A,n)=2x_n+S_n$，其中 $S_n=\sum_{p=1}^{n-1}x_p x_{n-p}$ 只依赖已定位的低位。
故逐位决定 x_n 时可即时剪枝（S_n≥6 则两支皆不可行，R∈[1,5] 约束极强）。
Python 原型验证：2^71 空间压缩到 **102272 节点、0.17 秒**判定 K=5 UNSAT——
这使 `native_decide` 在 Lean 内核直接可算。

**形式化结构**：
- `repCountBool x n`（Finset.card 特征向量有序计数）、`searchSteps k x`（k 剩余位，两分支 append）。
- `noSmallBasis70 : Bool := searchSteps 71 []`，`example : noSmallBasis70 = false := by native_decide`。
- 可靠性桥接（均为真证）：`repCountBool_eq_ordered`、`isPrefix_append`、`listToFinset_eq_trunc`、
  `prefix_mem_eq`、`repCountBool_eq_of_prefix`、`searchSteps_true_of_good`
  （归纳不变量 k + x.length = 71：若 A 是 K=5 基则搜索必返回 true）、
  `no_goodFinsetOrd_of_noSmallBasis`、`rho_70_ge_six_proved : 6 ≤ rhoVal 70`。
- `Theorem69.lean` 删除 axiom，`rho_70_ge_six` 改为真证定理；Theorem 6.9（Λ≥6）现在纯内核证明。

`CheckNativeRho70.lean`：`#eval! noSmallBasis70 = false`，三个关键定理 #check 就位；
全仓库 11 模块 build + 9 Check 文件全通过。
**意义与边界**：外部 SAT/Maple 有限计算已完全内化为 Lean 内核可检查的穷举，
Theorem 6.9 不再依赖任何 axiom。**这是文献已知结果的独立机器检验，非新数学，不证明/证伪猜想。**
Cor 3.17 已于第十四轮形式化（见 §3.14）；仍未形式化的是 Proposition 6.15（ρ 跳变⇒τ>ρ）。

### 3.14 第十四轮：σ 函数与 Lemma 3.16 / Corollary 3.17 的形式化（2026-12-06）

在 Theorem69/LimitEquiv 之上形式化论文 §3.12–3.18 的 **σ 函数**与两条结果
（`lean/ErdosTuran/Sigma.lean`，零 sorry 零 axiom，25 条真证）。核实原文（p. 344–345）：
有限基=有限非空 P 且是 N[max P] 的基；B(#n)=恰 n 元素的有限基；σ(n)=min{s(P):P∈B(#n)}。

**Lemma 3.16**（p. 345）：τ(n−1) ≤ σ(n) ≤ τ(n(n+1)/2−1)。
- 下界：n 元素有限基 P 的 sup id ≥ n−1（card n ≤ sup+1），截断 P∩[0,n−1] 是 [0,n−1] 基且 s 不增。
- 上界：τ(x) 最优基 Q（x=n(n+1)/2−1）由 Lemma 3.15（card_lower_sq）+ 算术恒等式
  $8x+9=(2n+1)^2$ 得 |Q|≥n；用 `orderIsoOfFin` 取 Q 的 n 个最小元素 P，
  由顺序反映证 P 覆盖 [0,max P]（m≤max 的表示只用 ≤m 元素），故 P 有限基且 s(P)≤s(Q)。
- 算术恒等式用 `even_iff_two_dvd` + `Nat.even_mul_succ_self`（n(n+1) 恒偶）+ `ring` 真证。

**Corollary 3.17**（p. 345）：lim σ(n)=lim τ(n)=Λ。有限框架核心为 σ 有界⟺τ 有界
（`sigma_bounded_iff_tau_bounded`），进而 (ETσ) lim σ(n)=∞ ⟺ 猜想（`conjecture_iff_sigma_unbounded`）。

`CheckSigma.lean` 验证可计算环节（σ 见证 sOf≤n、截断覆盖、8x+9 恒等式、repPairs_range_le）
+ 9 个关键定理 #check 就位；全仓库 12 模块 build + 10 Check 文件全通过。
**意义与边界**：这是文献地图清单中最后一项可纯组合真证的结果，
当时清单内除 Proposition 6.15（依赖 Lemma 6.11–6.14 比较 ρ/τ 最优基，较难）外全部形式化。
**诚实标注：文献已知结果，本轮为独立形式化，非新数学，不证明/证伪猜想。**

### 3.15 第十五轮：Lemma 6.11–6.14 与 Proposition 6.15 的形式化（2026-12-07）⭐

补齐文献地图清单的**最后一项**：论文 §6.1/§6.8–6.15 的最优基理论与 Prop 6.15。
`lean/ErdosTuran/Prop615.lean`（零 sorry、零 axiom，9 条真证）逐字形式化 p.351：
- 最优基记号：O(ρ,x)={B∈B(x):ρ(B,x)=ρ(x)}、O(τ,x)={B∈B(x):s(B)=τ(x)}；
  本文件用全称量词实现论文的 min（有限集框架下等价），无需 Nat.find。
- **Lemma 6.11**：τ(x)=ρ(x) ⇒ O(τ,x)⊆O(ρ,x)。由 ρ(x)≤ρ(B,x)≤s(B)=τ(x)=ρ(x) 夹逼。
- **Lemma 6.12**：B∈B(x)\O(ρ,x) ⇒ ρ(x)<s(B)。非最优 ⇒ ρ(x)<ρ(B,x)≤s(B)。
- **Lemma 6.13**：ρ(x)<τ(x) ↔ ∀B∈O(ρ,x), ρ(x)<s(B)。(⇐) 用 6.12 覆盖非最优部分，
  再取 τ-极小见证 P；若 P 非 ρ-最优则 6.12 直接给 ρ(x)<s(P)≤τ(x)。
- **Lemma 6.14**：x≥1 且 ρ(x+1)>ρ(x) ⇒ O(ρ,x)⊆B(x+1)。反证：若 ρ-最优 B 不覆盖 x+1，
  则 r(B,x+1)=0，取 C=B∪{x+1}，用 `repPairsSet C (x+1)={(0,x+1),(x+1,0)}`（card=2）
  与 ρ(B,x)≥2（B 覆盖 1）得 ρ(C,x+1)=max(ρ(x),2)=ρ(x)，故 ρ(x+1)≤ρ(x)，矛盾。
- **Proposition 6.15**：x≥1 且 ρ(x+1)>ρ(x) ⇒ τ(x)>ρ(x)。由 6.14，ρ-最优 B∈B(x+1)，
  故 ρ(x+1)≤ρ(B,x+1)=max(ρ(x),r(B,x+1))，得 r(B,x+1)>ρ(x) 且 s(B)≥r(B,x+1)，再由 6.13。

配套 `lean/ErdosTuran/CheckProp615.lean` 数值复核 rhoOf 分解、C=B∪{x+1} 构造、
repPairs 基含 0/1 与 7 个关键定理 #check 就位，全通过。

**具体化（额外成果）**：`lean/ErdosTuran/RhoSmall.lean`（零 sorry、零 axiom，10 条真证）
用与 NativeRho70 相同的逐位 DFS + `native_decide` 在 Lean 内核真证 ρ(5)=2（见证 {0,1,3,5}，
穷举排除 K≤1）与 ρ(6)=3（见证 {0,1,2,4}，穷举排除 K≤2），得跳变 ρ(6)>ρ(5)，
代入 Prop 6.15 得 **τ(5)>2，即 τ(5)≥3**——这是 §6.5 值表（τ(x)=6 对 60≤x≤223）
之外的一个机器可检验的具体下界。`CheckRhoSmall.lean` 复核两个 DFS 判定值与见证。

**意义与边界**：至此文献地图清单（论文 §1–§6 全部可形式化结果）**100% 形式化完毕**。
Prop 6.15 及其具体化仍是已知结果的独立机器检验，**非新数学，不证明/证伪猜想**；
猜想主定理 `erdos_turan_additive_basis` 仍是全仓库唯一 `sorry`。

### 3.16 第十六轮：Grekos §6.4 值表全部断点内核真证（2026-12-12）⭐

Grekos et al. 2003 §6.4 用 Maple 穷举给出的值表（有序计数）明确记载 ρ 的**五个断点**：
  ρ(0)=1；ρ(x)=2 (1≤x≤5)；=3 (6≤x≤12)；=4 (13≤x≤55)；=5 (56≤x≤69)；=6 (70≤x≤233)。
仓库此前已覆盖 ρ(5)=2、ρ(6)=3（第十五轮 RhoSmall）与 ρ(70)≥6 下界（第十三轮 NativeRho70），
但 ρ(13)=4、ρ(56)=5 两个断点及 ρ(70)≤6 上界（即精确等式 ρ(70)=6）尚未纳入内核。

`lean/ErdosTuran/RhoBreaks.lean`（零 sorry、零 axiom，10 条真证）补齐全部缺口：
- **带剪枝 DFS 参数化**：把 NativeRho70 的 `searchSteps` 泛化为 `searchStepsG K N k x`，
  每步用恒等式 R(A,n)=2·x_n+S_n 立即检查当前位 R(x.length)∈[1,K]，k=0 时检查全部 [0,N)。
  朴素 DFS（RhoSmall.searchSmall 只在末端检查）在 K=4/N=56 需遍历近 2^57 树而不可行；
  带剪枝版把空间骤减，K=4/N=56 仅数千节点，`native_decide` 秒级完成。
- **可靠性桥接**：`no_good_of_searchFalse` 复制 NativeRho70 的前缀一致性论证
  （IsPrefixOf / isPrefix_append / repCountBool_eq_of_prefix），证 searchStepsG 找到任意 GoodFinsetOrd。
- **ρ(13)=4**：见证 {0,1,3,4,9,11} 给上界；`searchStepsG 3 13 14 []=false` 给下界。
- **ρ(56)=5**：见证 {0,1,3,5,6,8,14,18,24,25,34,40,44,50} 给上界；
  `searchStepsG 4 56 57 []=false` 给下界。
- **ρ(70)=6**：见证 {0,1,3,5,7,8,17,19,20,29,30,35,41,45,51,56,66} 补上界，
  与 Theorem69 已有下界 ρ(70)≥6 合成精确等式。
- **整体陈述** `rho_breakpoints_complete`：ρ(5)=2 ∧ ρ(6)=3 ∧ ρ(13)=4 ∧ ρ(56)=5 ∧ ρ(70)=6。

配套 `CheckRhoBreaks.lean` 用 #eval! 复核两个 DFS 判定值（均 false）、三个见证的最大表示数（4/5/6）
与四个关键定理 #check，全通过。

**前沿探测（诚实记录为阴性边界）**：为挑战 ρ 的下一断点（ρ(N₀)≥7，即 K=6 无解），
用同一 DFS 加 P(m)>K 强剪枝并把 7 个 SAT 求解器（cadical/glucose/kissat 等）编码对照：
K=6 可行前沿推进到 N≈253（DFS 3200 万节点 / SAT 数十秒），N≥260 超 100 亿 DFS 节点上限、
kissat 280 秒无果。这与 BCC"排除 sup≤7 需 10^12 前缀、65 机月"一致，
确定 ρ(N₀)≥7 的具体断点在本机不可行，未声称新数值结果。

**意义与边界**：Grekos §6.4 值表的全部五个断点至此在 Lean 内核真证（零 axiom）。
这些是文献已知数值的独立机器检验，**非新数学，不证明/证伪猜想**；
猜想主定理 `erdos_turan_additive_basis` 仍是全仓库唯一 `sorry`。

### 3.17 第十七轮：有界表示集稀疏性 + 正密度推论（2026-12-12）⭐

文献地图清单（Grekos et al. 2003 §1–§6）已 100% 形式化。本轮转向清单**之外**、直接触及
猜想核心对象结构的经典定理——有界表示集的稀疏性（Erdős–Turán 原始观察，见 Halberstam–Roth
《Sequences》与 Nathanson《Additive Number Theory》教材）：

`lean/ErdosTuran/Sparsity.lean`（零 sorry、零 axiom，4 条真证）：
- **`bounded_sparsity`**：若 ∃M 使 ∀n, r_A(n)≤M，则对任意 N，
  `|A∩[0,N]|² ≤ 2M(2N+1)`，即 |A∩[0,N]| = O(√N)。证明分三步：
  (1) `sum_repPairs_eq_card_sq`——F 元素 ≤N 时 ∑_{n≤2N} repPairs F n = |F|²，
  用 `Finset.card_eq_sum_card_fiberwise` 对 f(p)=p.1+p.2、t=range(2N+1)（每个有序对的和 ≤2N）；
  (2) `repCountOrdered_mono_subset`——F⊆A ⇒ R_F≤R_A，配合桥接 R_A≤2r_A≤2M；
  (3) 合并得 |F|²=∑ repPairs F n ≤ (2N+1)·2M。
- **`posLowerDensity_not_bounded`**：若 c·N≤|A∩[0,N]| 最终成立（c≥1，整数版正下密度），
  则 ¬IsBounded A。取 N=max N₀ (6M+1)，得 c²N²≤|F|²≤4MN+2M≤6MN，与 N>6M 矛盾。

配套 `CheckSparsity.lean` 复核求和恒等式（{0,1,3,5}: 16=16；range 7: 49=49）、
稀疏界（maxRep=2/4，两个 decide 均 true）与 4 个关键定理 #check，全通过。

**意义与边界**：这是文献已知的经典初等观察，独立形式化，**非新数学，不证明/证伪猜想**。
稀疏性不假设 A 是基，对任意有界表示集成立；它与 Lemma 3.15 的覆盖下界 |F|≳√(2N)
同为 √N 量级、彼此相容，因此**稀疏性本身无法单独推出猜想**——这正是 Erdős–Turán
猜想的困难所在：需要排除的是「既 √N-稀疏又能覆盖全部 [0,N] 且表示有界」的微妙结构。

### 3.18 第十八轮：主定理对象上的首个非平凡无条件下界（2026-12-12）⭐

前 17 轮的所有下界/结构结果都不是主定理本身的对象：Theorem 6.9 的 Λ≥6 是**有序**表示上确界，
Sparsity 的稀疏性针对**任意有界集**（不要求是基）。本轮首次把有序界转化为与主定理
`erdos_turan_additive_basis` **完全相同对象**（无序基 `IsBasis` + 无序表示 `repCount`）上的
完整定理。

`lean/ErdosTuran/BasisLowerBound.lean`（零 sorry、零 axiom，5 条真证）：
- **`isBasis_to_isBasisInf`**：无序覆盖 ⇒ 有序覆盖。由 repCount A n≥1 取无序 witness a≤n−a，
  有序分量 (a, n−a) 给出 IsBasisInf。
- **`exists_repCountOrdered_ge_six_le_70`**：构造性截断——复制 `rhoVal_le_sInf_of_basis`
  的 witness 提取（不取 ℕ∞ 上确界），令 F=A∩[0,70]，取达到 rhoOf F 70 的 n₀≤70，
  由 `rho_70_ge_six` 得 6≤repCountOrdered A n₀。
- **`basis_exists_repCount_ge_three`**（核心）：任意无序二阶基 A 存在 n≤70 使 3≤repCount A n。
  由桥接 repCountOrdered≤2·repCount 与 6≤2r 得 3≤r。
- **`basis_not_bounded_by_two`** / **`no_unique_representation_basis`**：M≤2 的基、
  唯一表示基（M=1）均不可能。

配套 `CheckBasisLowerBound.lean` 复核桥接不等式（(3,2,true)、(7,4,true)）、
ρ(70)=6 见证（sup=6、全覆盖 true）与 8 个关键定理 #check，全通过。

**意义与边界**：这是 Theorem 6.9 的无序推论，依赖第六章机器真证，非新数学；但它是仓库中
**第一个关于主定理同一对象的非平凡无条件下界**（此前只有有序版本），把 Λ≥6 落成
"基上无序表示 sup≥3"。仍远弱于猜想（要求 sup=∞），且**渐近基版本无法由此推出**
——`asymptotic_basis_bounded_to_basis` 补入 [0,N] 会把界放大 2(N+1)，无法无损传递，
这正是猜想的难点。主定理仍是唯一 sorry。

### 3.19 第十九轮：Li–Zhang 2026 密度常数改进 + 奇数表示层零密度的初等骨架（2026-12-12）⭐

外部状态核查（2026-12-12）发现一条此前清单未收录的 2026 预印本：
Huixi Li 与 Zihan Zhang（南开大学），*An Improvement of Konstantoulas' Density Constant*，
arXiv:2605.30922（2026-05-29 提交，预印本）。核心结果：设 A⊆ℕ，E=ℕ∖(A+A)，
D(E)=limsup |E∩[1,n]|/n 为上密度，r(n)=#{(a,b)∈A²:a+b=n} 为**有序**表示数：

- **Theorem 1**：D(E)<7/32 ⇒ limsup r(n)>5（把 Konstantoulas 2013 的 1/10 改进到 7/32）；
- **Theorem 2**：D(E)<1/2 ⇒ limsup r(n)>3；
- **Theorem 3**（条件准则）：对 N₄={n:r(n)=4} 的低 Abel 密度 δ̲₄>1/16+3D(E) ⇒ limsup r(n)>7。

方法为 generating function + Abel 密度 + L¹/L² 估计 + Cauchy–Schwarz + Parseval（解析方法），
**不含可在 Lean 中低成本形式化的环节**，故其定理本身仅作文献记录（`UNVERIFIED-CITATION`，
预印本未评审），不形式化、不声称采纳。

但其**核心创新 Proposition 1** 的组合内核是纯初等的：
> 若 R(n) 最终有界，则对每个奇 j，层 N_j={n:R(n)=j} 的 Abel 密度为零。

理由：非对角表示 n=a+b (a≠b) 成对出现 (a,b)、(b,a)，故 R(n) 的奇偶性由对角 n=2a 决定。
本轮用仓库已有的精确恒等式 R+diag=2r（`ordered_add_diag_eq_two_mul`）与 diag≤1
把这一内核形式化为**计数密度零**（强于 Abel 密度零，且只需有限组合）：

`lean/ErdosTuran/OddLevels.lean`（零 sorry、零 axiom、10 条真证）：
- `diagCount_eq_one_of_repCountOrdered_odd`：R(n) 奇 ⇒ diag(n)=1；
- `diagCount_eq_one_iff`：diag(n)=1 ⟺ ∃k, n=2k∧k∈A；
- `repCountOrdered_odd_exists_diag`：奇层的对角刻画（Prop 1 内核）；
- `oddOrderedLevels A N`={n≤2N:R(n) 奇}、`oddOrderedLevels_subset`⊆{2k:k∈A∩[0,N]}；
- `card_oddOrderedLevels_le`：|奇层|≤|A∩[0,N]|；
- `oddOrderedLevels_sparsity`：与第 17 轮交叉，r_A≤M ⇒ |奇层|²≤2M(2N+1)，即 O(√N)；
- `orderedLevel`（固定层 N_j）、`orderedLevel_odd_sparsity`、
  **`orderedLevel_odd_zero_density`** 与 **`odd_levels_zero_density`**：
  ∀c≥1 ∃N₀ ∀N≥N₀, |层∩[0,2N]|≤c·N（Prop 1 的初等有限骨架）。

配套 `CheckOddLevels.lean`：6 项数值验证全 true（三个具体集合的奇层对角判据与计数不等式），
10 个定理 #check 就位，`#print axioms` 仅显示标准逻辑公理（propext/choice/Quot.sound，零额外 axiom）。

**意义与边界（诚实标注）**：这是 Li–Zhang 2026 Proposition 1 的**初等有限骨架**——用更强的
计数密度结论替代其 Abel 密度结论，完全避开解析工具；与第 17 轮稀疏性的交叉是仓库内部组合。
属文献 2026 新结果的独立形式化，非新数学，**不证明/证伪 Erdős–Turán 猜想**。
它触及"有界表示集的结构"这一核心，但仍远弱于猜想（sup r=∞）；主定理仍是唯一 sorry。
外部数据库状态未变：erdosproblems.com #28 仍 `status="open"`、Proof claims=0（2026-12-12 复核）。

### 3.20 第二十轮：Erdős–Turán 1941 原始定理（Dirac 初等奇偶证明）⭐

本轮转向猜想史上**第一个被证明的结果**，且此前仓库完全未覆盖：

> **Erdős–Turán (1941)**：渐近二阶基 A 的有序表示数 R_A(n) 不可能从某项起恒定。
> Dirac 的初等证明（见 Grekos et al. 2003 引言、erdosproblems.com #28）：
> R_A(n) 为奇 ⟺ n=2a 且 a∈A；否则 R_A(n) 为偶。

外部核查（2026-12-12）同时确认两条边界事实，解释了为何本轮不走"提升 Λ"的计算路线：
- erdosproblems.com #28 仍 `status="open"`、Proof claims=0；
- Grekos §6.4 值表 ρ(x)=6 持续到 x=233；ρ=7 的断点需 BCC 的 65 机月级搜索
  （本环境下 `searchStepsG 6 234 235 []` 45 秒仍未终止，实测不可行）。

`lean/ErdosTuran/ETS1941.lean`（零 sorry、零 axiom、8 条真证）：
- `exists_large_mem_of_isAsymptoticBasis`：渐近基元素无界——取 n=N+2M+2 的无序表示，
  较大分量 n-a ≥ n/2 > M（用 `repCount` witness 提取）；`exists_large_mem_of_isBasis` 为基版本；
- `repCountOrdered_diag_odd`：k∈A ⟹ Odd R(2k)，由 `diagCount_eq_one_iff`（diag(2k)=1）
  与 `ordered_add_diag_eq_two_mul`（R+1=2r，r≥1 由方程自身推出）得 R=2r−1；
- `repCountOrdered_at_odd_even`：任意 k，Even R(2k+1)（复用 `repCountOrdered_odd_even`）；
- `exists_odd_and_even_in_tail`：每个尾部 n≥N 同时含 R 奇点（大偶点 2k）与 R 偶点（2N+1）——
  比"不恒定"更强的**值分布**定理；
- **`not_eventually_constant_ordered`**：若 ∀n≥N, R(n)=c，则尾部奇点给 Even c、偶点给 Odd c，
  c 既奇又偶矛盾；`not_eventually_constant_ordered_basis` 与 `eventually_constant_ordered_not_basis`
  为两个推论形式。

配套 `CheckETS1941.lean`：4 项数值验证全 true（偶集 W={0,2,4,6,8,10} 与奇集上
对角点 R 奇、奇点 R 偶；R_W(8)=R_W(12)=5 为奇），8 个定理 #check 就位，
`#print axioms` 仅标准逻辑公理（propext/choice/Quot.sound）。

**意义与边界（诚实标注）**：这是关于主定理对象（渐近基 + 有序表示数）的第一条**取值结构**定理，
比第 17/19 轮的"稀疏性/零密度"更强地触及表示函数本身。但它只排除"最终恒定"这一种有界行为，
**不等于**猜想要求的 sup R=∞（有界但非常数的 R 仍未被排除），故不证明/证伪 Erdős–Turán 猜想；
主定理仍是唯一 sorry，零 axiom。属文献 1941 经典结果的独立内核形式化，非新数学。

### 3.21 第二十一轮：渐近基表示数不可能最终周期（Dirac 奇偶论证的完全推广）⭐

第 20 轮证明 R_A 不可能"最终恒定"——这恰是周期 T=1 的特例。本轮把它推广到
**任意正周期 T ≥ 1**：不存在 T ≥ 1 与 N₀ 使 ∀ n ≥ N₀, R_A(n+T) = R_A(n)。

核心是 Dirac 完整刻画（本轮形式化为 `repCountOrdered_odd_iff_diag`）：
> R_A(n) 为奇数 ⟺ n = 2k 且 k ∈ A。

正向由第 19 轮 `repCountOrdered_odd_exists_diag`（Li–Zhang Prop 1 内核），
反向由第 20 轮 `repCountOrdered_diag_odd`。两种情形分别处理：

- **T 奇数**：取大 k∈A 使 2k≥N₀。R(2k) 奇（对角在 A），但 2k+T 为奇点，
  R(2k+T) 偶；周期性 R(2k+T)=R(2k) 迫使奇=偶，矛盾（`no_eventuallyPeriodic_odd_T`）。
- **T=2S 偶数**：周期性 R(2(k+S))=R(2k) 配合 Dirac 刻画给出
  k+S∈A ⟺ k∈A（一切大 k，`eventuallyPeriodic_even_T_mem_periodic`），
  即 A 从某点起以 S 为周期。取大 k₀∈A 得整条无穷等差链 k₀+mS∈A
  （`eventuallyPeriodic_even_T_infinite_chain`），故 A 有下密度 ≥ 1/S > 0。
  另一方面周期性 ⇒ R 最终有界（`eventuallyPeriodic_bounded`）⇒ r 全局有界
  （`eventuallyPeriodic_repCount_bounded`）⇒ 第 17 轮 `bounded_sparsity` 给
  |A∩[0,N]| = O(√N)，与正线性下密度矛盾（`no_eventuallyPeriodic_even_T`，
  取 Q=4MS+4Mk₀+10、Nbig=k₀+SQ，链给 Q+1 个元素，nlinarith 得矛盾）。

主定理 `not_eventually_periodic_ordered` 用 `Nat.even_or_odd` 合并两种情形，
另有基版本与逆否推论。`lean/ErdosTuran/Periodicity.lean`（零 sorry、零 axiom、10 条真证）。

配套 `CheckPeriodicity.lean`：2 项 Dirac 刻画数值验证全 true（偶集 W 与奇集）；
R_W(16)=9（奇，k=8∈W）、R_W(17)=0（偶）、R_W(14)=8（偶，k=7∉W 故 diag=0）
完整印证刻画；11 个定理 #check、`#print axioms` 仅标准逻辑公理。

**意义与边界（诚实标注）**：严格强于第 20 轮（T=1 特例），是主定理对象上更强的
取值结构定理。但仍只排除"最终周期"这一族有界行为——有界但非周期的 R 未被排除，
**不等于** sup R=∞，故不证明/证伪 Erdős–Turán 猜想；主定理仍是唯一 sorry，零 axiom。
属 Dirac 初等论证的独立推广，非新数学。外部 #28 状态未变：仍 `status="open"`、Proof claims=0。

### 3.22 第二十二轮：渐近基计数下界 Ω(√N)——有界表示基的 Θ(√N) 完整刻画 ⭐

第 17 轮 `Sparsity.lean` 只证明了有界表示的**上界** `|A∩[0,N]|² ≤ 2M(2N+1)`（O(√N)），
缺少匹配的下界。本轮补上关于主定理对象的结构性定理：任意**渐近基**（不假设表示有界）
必须含至少 √(N-N₀) 量级元素。两者配对给出：

> 有界表示的渐近基，其计数函数恰好 Θ(√N)。

`lean/ErdosTuran/AsymptoticSparsity.lean`（零 sorry、零 axiom、6 条真证）：
- `exists_rep_pair`：由 `1 ≤ repCount A n` 提取无序对 p=(a,b)，a,b∈A, a≤b, a+b=n；
- `repPairWitness` / `repPairWitness_spec`：Classical.choose 固定 witness 对并刻画其性质；
- **`asymptoticBasis_card_lower`**：渐近基阈值 N₀ ⇒ ∀N≥N₀, N-N₀+1 ≤ |A∩[0,N]|²。
  证明核心：索引集 S=range(N-N₀+1)，i↦N₀+i∈[N₀,N]，再映到 witness 对 (a,b)∈F×F
  （F=A∩[0,N]，因 a,b≤n≤N）；此映射单射（a+b=N₀+i 决定 i），由
  `card_le_card_of_injOn` 得 |S|≤|F×F|=|F|²；
- `asymptoticBasis_card_lower_of`：IsAsymptoticBasis 谓词版；
- `basis_card_lower`：完整基特例 N+1 ≤ |A∩[0,N]|²；
- `bounded_asymptoticBasis_card_bounds`：与第 17 轮 `bounded_sparsity` 配对的 Θ 双界。

配套 `CheckAsymptoticSparsity.lean`：7 项数值验证全 true/预期（三个下界不等式、A={0,2,3}
上 n=5 与 A={0,1,4} 上 n=8 的无序对表示数均为 1、Θ 双界），7 定理 #check，
`#print axioms` 仅标准逻辑公理（propext/choice/Quot.sound）。

**意义与边界（诚实标注）**：这是 Erdős–Turán 经典初等计数的独立形式化，非新数学。
它与 2026 年 thin-basis 构造（arXiv:2612.00888 等，O(√N) 稀疏但表示数 O(log n/log log n)
无界）互补——本下界对**任意**渐近基成立，不要求表示有界，故刻画的是"渐近基至少 Θ(√N)
个元素"。但它**不证明、不证伪** Erdős–Turán 猜想：Θ(√N) 稀疏基完全可以有任意大的
表示数（猜想恰恰断言 sup r=∞），本刻画丝毫未触及表示函数的上确界。主定理仍是唯一 sorry，
零 axiom。外部 #28 状态未变：仍 `status="open"`、Proof claims=0（2026-12-12 复核）。

### 3.23 第二十三轮：有界表示禁止长等差数列——局部结构刻画 ⭐

此前仓库对主定理对象的刻画有两个维度：
- **取值结构**（第 20/21 轮）：有序表示数不可能最终恒定、不可能最终周期（Dirac 奇偶论证）；
- **全局稀疏**（第 17/22 轮）：有界表示基 |A∩[0,N]|=O(√N)，任意渐近基 Ω(√N)，合为 Θ(√N)。

本轮补上第三个维度——**局部结构**：有界表示函数禁止长等差数列。

> 若 A 的（无序）表示数全局有界 by M，则 A 不含长度 2M+1、公差 d≥1 的等差数列
> a, a+d, …, a+2Md。特别地不含长度 2M+1 的连续整数块。

证明纯初等：取 n=2a+2Md。等差链给出 M+1 个**无序**表示
(a+id, a+(2M−i)d)，i=0..M（i≤M ⟹ 前者 ≤ 后者）；第一分量互异（d≥1），
故 r_A(n)≥M+1，与 r_A(n)≤M 矛盾。有序版本同理给 R_A(n)≥2M+1，与
`repCountOrdered ≤ 2·repCount` 一致。

`lean/ErdosTuran/NoLongAP.lean`（零 sorry、零 axiom、7 条真证）：
- `ap_ordered_repCount_lower`：等差链 ⟹ R_A(2a+2Md) ≥ 2M+1；
- `ap_repCount_lower`：等差链 ⟹ r_A(2a+2Md) ≥ M+1；
- `bounded_repCount_no_long_ap`：**主结果**，有界 by M ⟹ 不存在长度 2M+1 等差链；
- `bounded_repCount_no_long_run`：公差 1 特例（无长连续块）；
- `isBounded_no_long_ap`：IsBounded ⟹ 存在统一链长上界 L=2M；
- `arbitrarily_long_ap_not_bounded`：逆否（含任意长等差链 ⟹ 无界）；
- `long_ap_forces_large_repCount`：定量提取。

关键算术用 `Nat.sub_add_cancel` + `nlinarith` 处理 a+id 与 a+(2M−i)d 的配对，
`card_image_of_injective`（d≥1 保证 i↦a+id 单射）做锚点计数。

配套 `CheckNoLongAP.lean`：三组等差链（偶数链 {0,2,…,16}、奇数链 {1,3,…,13}、
公差3链 {1,4,7,10,13}）锚点验证全 true；表示数精确为 r=M+1、R=2M+1
（5/9、4/7、3/5），印证下界锐利；7 定理 #check，`#print axioms` 仅标准逻辑公理。

**意义与边界（诚实标注）**：经典初等计数的独立形式化，非新数学。它给出"有界表示"的
局部必要条件（A 的等差链长度 ≤ 2M），与取值结构、全局稀疏共同刻画主定理对象，
但仍**不证明/证伪** Erdős–Turán 猜想——不含长等差数列的集合（如随机稀疏集）完全可能
表示数无界，本刻画不触及 sup r=∞。主定理仍是唯一 sorry，零 axiom。
外部 #28 状态未变：`status="open"`、Proof claims=0（2026-12-12 复核）；
2026 thin-basis 预印本（arXiv:2612.00888）只反驳 Erdős 1989 对数下界，其表示数仍无界，与 #28 无关。

---

## 第三十轮文献复核（2026-12-30）：是否存在此前被忽略的已证原文

针对"或许已有前人证明"的可能性，重新按关键词与权威库复核：

- erdosproblems.com/28（2026-12-30 实际访问）：页面仍为 **$500 悬赏开放问题**，
  "This page was last edited 06 April 2026"，Expositions (0)、Proof claims (0)、
  Comments (5)（Tao、Alexeev、Woett、TFBloom 的讨论，无一声称证明）。
- MathWorld（Bloom 2026）原文："The problem remains open (Borwein et al. 2006, Bloom 2026)"；
  对 Asaka (2026) 明确写 "The unboundedness question above remains open"。
- 2026-12 多家问题追踪库（math.maclabs.studio、edgepedia、shoal.club、aixiv.online、
  GitHub 1337isnot1337/solved-conjectures#1533）一致记为 open：
  已知最好下界仍为 **有序 limsup ≥ 8**（Grekos–Haddad–Helou–Pihko 2003 / Borwein–Choi–Chu 2006），
  "即便排除 lim sup ≤ 10 也仍未解决"；AlphaProof Nexus（arXiv:2605.22763，Science 2026）
  在 353 个形式化 Erdős 问题中解决的 9 题**不含 #28**。
- 2026-12 的新近相关结果均**不解决 #28**：
  Asaka Astronage（Hexagon 2612.00888v1 / aiXiv:2612.02964）构造
  $1\le r_A(n)\le C\log n/\log\log n$ 的稀薄渐近基，反驳 Erdős 1989 对数下界猜想，
  但表示数仍无界；Li–Zhang（arXiv:2605.30922）改进密度版本常数；
  1337isnot1337 的 Ruzsa Problem 2.8 端点工作（2026-12-12）明确与 #379/#28 区分，
  且自述"无独立评审或 Lean 验证"。
- **结论**：未发现任何此前已发表、经评审或机器验证的 #28/#379 完整证明；
  本轮不放弃独立研究，也不声称解决。

---

## 第三十一轮文献补充（2026-12-30）：结构性路线与对称/非对称分界

本轮为判定「逐 M 数值前沿不能挣到底」并转向结构性方法，补读以下原文：

- **Nešetřil–Serra 2008 综述**《On a conjecture of Erdős and Turán for additive basis》
  （[PDF](https://kam.mff.cuni.cz/~kamserie/serie/clanky/2008/s891.pdf)，A 级已读全文）：
  - §4 Theorem 4.1 / Corollary 4.2：若基 `A` 是 **2-bounded**（存在 `f` 使每个 `n=x+y` 的表示
    满足二进制支撑 `|S(x)∪S(y)| ≤ f(|S(n)|)`），则 `A` 含任意大 Hilbert 立方，因而满足 ET 性质
    （表示函数无界）。证明用 k-子集超图 Ramsey 着色；可推广到 d 进制（d-bounded）。
    Corollary 4.3：对任意 ε>0 存在 `X ⊂ ℕ` 且 `X(n)>n^{1-ε}`，使所有 `A⊆X` 的基均为 2-bounded。
  - §5 Theorem 5.1（Erdős 1964 / Nešetřil–Rödl 1985）：乘法半群 `(ℕ⁺, ×)` 满足 ET 性质。
    Theorem 5.2 / Corollary 5.3：反对称有限集 `R` 的直积 `R^N`（含 `(ℕ^N,+)`）满足 ET 性质。
    群 `(ℤ,+)` 与之相反：存在 `A⊂ℤ` 使 `r_A(x)=1` 对所有 `x`（Nathanson 唯一表示基）。
  - §6 Moser 1962：当 `a=1, b>1` 时存在唯一集合 `A` 使每个正整数唯一写成 `x + by`；
    Cilleruelo–Rue 2008：当 `a>b>1` 时 `r_{A;a,b}` 不能最终恒定。
    故非对称线性形式可以有唯一表示基，`a=b=1` 的对称性是 ET 猜想的本质困难。
  - §7 Problem 7.1 / 7.4：基的有限分拆与 s-ET（2-bounded 版本）仍开放。
- 本轮 Lean 形式化 `Moser.lean` 对应 §6 的 Moser 1962 构造（四进制 0/1 数字集，`x+2y` 唯一表示）。

---

## 第三十三轮文献补充（2027-01-01）：Nešetřil–Serra 2004 原文核对与 Theorem 2 的定量形式

本轮下载并逐段核对 NS 2004 原文（IMPAN 官方 PDF：`https://www.impan.pl/shop/en/publication/transaction/download/product/83685?download.pdf`），把它形式化进仓库：

- **J. Nešetřil, O. Serra, *The Erdős–Turán property for a class of bases*, Acta Arith. 115(3) (2004), 245–254.**（zbMATH: **Zbl 1062.11008**；本仓库所用 offprint 排版页 245–254，MSCS 2000: 11B13, 11B75；收稿 2003-10-31，修回 2004-02-16）
  - **定义**（原文 §1）：`S(n) ⊂ ℕ₀` 为 `n` 的二进制支撑（`n = Σ_{i∈S(n)} 2^i`）；`A ⊂ ℕ` 称为 **bounded**，若存在函数 `f` 使每个 `n ∈ A+A` 存在 `x, y ∈ A` 满足 `n = x+y` 且 `|S(x) ∪ S(y)| ≤ f(|S(n)|)`。原文举例：若 `A` 每个元素的二进制展开无两个相邻的 1，则 `A` 是 bounded（`f(n) = n`）。
  - **Theorem 1**（即 `(2,2)` 情形）：`A` 是 bounded 的二阶渐近基 ⇒ `lim sup r_A(n) = ∞`。
  - **Theorem 2**（一般 `(d,h)`）：设 `A` 是 `h` 阶（`h ≥ 2`）渐近基且 `d ≥ 2`；若 `A` 是 `(d,h)`-bounded，则 `A` 具有 `h`-Erdős–Turán 性质。
  - **Theorem 3**：若 `A = A₁ ∪ … ∪ A_r` 是 `(d,h)`-bounded 的 `h` 阶渐近基的有限划分，则某个部分具有 `h`-ET 性质。
  - **Proof of Theorem 2 的定量结论**（原文 p.249–250）：
    > We may therefore assume that `S_d(a₁)` intersects `s ≥ N/h` of the intervals …
    > Choose a subset `S = {z₁ < … < z_{2s}} ⊂ Y₀` of cardinality `2s` …
    > Therefore, we get `2^{s−1} ≥ 2^{N/h−1}` different expressions of `m = x(U) + x(S\U)` …
    > `m ∈ N` which admits at least `2^{N/h−1}` different expressions as a sum of two [elements of `A`]
  - **与本仓库形式化的对应**：`d = h = 2` 时原文系数 `2^{N/h−1}` 即 `2^{N/2−1}`；本仓库
    `lean/ErdosTuran/TwoBoundedMain.lean` 的 `twoBounded_repCount_lower` 给出
    `∃ m s, N ≤ 2 s ∧ 2^(s-1) ≤ repCount A m`，与原文逐项对应（`s ≥ N/2` 由
    `hitCount_ge_half` 给出），推论 `twoBounded_basis_not_bounded` 即原文 Theorem 1 的结论形式。
  - **计数口径差异（诚实标注）**：原文 `r_A(n)` 统计**有序**对；本仓库 `repCount` 统计**无序**对。
    原文的「different expressions」本身即无序对，故本仓库形式化的是原文结论的**无序版本**（更细的粒度），
    二者相容：`repCount ≤ repCountOrdered`。
  - **定位**：这是 NS 2008 综述 §4 Theorem 4.1 / Corollary 4.2（2-bounded ⇒ 含任意大 Hilbert 立方 ⇒ ET 性质）
    的**定量前驱版本**；两篇证明路线不同（2004 用二进制支撑模式着色 + 有限 Ramsey，2008 用 Hilbert 立方 + 超图 Ramsey）。
    本轮形式化的是 2004 版，**不改变** Erdős–Turán 猜想本身的 `OPEN` 状态。


---

## 第三十四轮文献补充（2027-01-01）：NS 2004 Proof of Theorem 3 的逐句核对与形式化

本轮把 NS 2004 的 **Theorem 3（划分版）** 完整形式化进仓库，并逐句核对其 Proof of Theorem 3 与本仓库证明的对应关系。

### 一、原文 Proof of Theorem 3（Acta Arith. 115(3) (2004), 249–250，逐句核对）

> **Proof of Theorem 3.** The proof is similar to the above proof of Theorem 2. Given `n` and `τ(n) = (a₁, …, a_h)`
> consider the following coloring of `S(n)`:
> > `c₀(S(n)) = (c(S(n)); α(n))`,
> > where `c(S(n))` is the coloring given in (2) and `α(n) = i` if `a₁ ∈ A_i`.
> By the same argument as in the proof of Theorem 2, for each `N > 0` there is an infinite set `Y₀ ⊂ N`
> such that all its `N`-subsets have the same color `β₀ = (β₁, …, β_N ; α)`, where `α = α(N)` identifies
> the set of the partition which the corresponding `a₁` belongs to. Hence, there is a positive integer `m ∈ N`
> which admits at least `2^{N/h−1}` different expressions as a sum of two elements in `A_{α(N)}`.
> Since `A` is partitioned into a finite number of parts, there are infinitely many values of `N`
> with the same value `α(N)`.

### 二、逐句 → Lean 对应表

| 原文元素 | 本仓库对应物 |
|---|---|
| 着色 `c(S(n))`（窗口位模式） | `twoBoundedColor`（`TwoBoundedColor.lean`）：`(Bool × (Fin N → Finset (Fin (B+1))))` |
| 追加坐标 `α(n) = i if a₁ ∈ A_i` | `taggedColTotal`（`TwoBoundedTagged.lean`）：`ColorType N B × Tag`，`tag = partIndex` |
| `α = α(N)` 齐次性 | `hcolσ`：Ramsey 齐次集使**所有**被读回元素的标签相同 |
| 「`m` admits `2^{N/h−1}` different expressions as a sum of two elements in `A_{α(N)}`」 | `twoBounded_partition_repCount_lower`：`2^(s-1) ≤ repCount (parts i) m`，`s ≥ N/2` |
| 「`A` is partitioned into a finite number of parts ⇒ infinitely many `N` with the same `α(N)`」 | `twoBounded_partition_some_part_ET`：反证——若每块有界则取统一上界 `M`，与 `2^(N/2-1) → ∞` 矛盾 |

### 三、若干需要诚实标注的细节

1. **计数口径**：与第三十三轮一致——原文 `r_A(n)` 为有序计数，本仓库 `repCount` 为无序计数；
   原文「different expressions」即无序对，故本仓库形式化的是原文结论的**无序版本**（更细粒度），二者相容。
2. **原文用 `α(n) = i if a₁ ∈ A_i`（首元素）**：本仓库的对应物是 `partIndex`，它作用于**被读回的元素**
   （即 2-bounded 分解中被选中的那个加数 `colorA`）。因为齐次性使「被选中的加数」在所有 `N`-子集上一致，
   这与原文「`α(n)` 在齐次集上取同一值」的结构完全平行。
3. **本仓库比原文更弱的假设**：只需**覆盖**（`∀ a ∈ A, ∃ i, a ∈ parts i`），**不需要**各块互不相交。
   原文写的是 partition（含互斥）；弱化不影响结论，属于精确性改进。
4. **本仓库用反证法代替「无穷多个 `N` 取同一 `α(N)`」**：原文用抽屉原理（无限鸽笼），
   Lean 侧等价地表述为「若每块都有界 ⇒ 存在统一上界 ⇒ 与 `2^(N/2-1)` 无界矛盾」，
   在有限划分的语境下两者等价，且反证形式更便于机器核验。
5. **定位不变**：Theorem 3 仍是 NS 2004 的**文献已知结果**（原文明证），本仓库工作是**独立形式化**，
   **不声称新数学**，**不改变** Erdős–Turán 猜想本身的 `OPEN` 状态。

---

## 第三十五轮文献补充（2027-01-01）：Nešetřil–Serra 2008 综述 §4 逐句核对与 Theorem 4.1 的形式化

本轮下载并逐句核对 NS 2008 综述原文（作者 offprint：`https://kam.mff.cuni.cz/~kamserie/serie/clanky/2008/s891.pdf`），
把 **Theorem 4.1 / Corollary 4.2** 完整形式化进仓库。

### 一、文献条目

- **J. Nešetřil, O. Serra, *On a conjecture of Erdős and Turán for additive basis*, J. Number Theory 122 (2008), 891–898.**
  - 综述性质：作者自述「We survey some results related to this still wide open conjecture,
    some of them suggesting a positive answer and some in the opposite direction.」
  - 与 NS 2004（Acta Arith. 115(3)）的关系：§4 是 2004 结果的**综述与再包装**，
    用 Hilbert 立方给出结构性解释，并推广到 `d`-进位。

### 二、§4 原文逐句摘录与核对（本轮依据）

> **Definition（(4.3)）**：An additive basis `A` is 2–bounded if there is a function `f : ℕ → ℕ`
> such that, **for each n**, there are `x, y ∈ A` verifying
> `n = x+y` and `|S(x) ∪ S(y)| ≤ f(|S(n)|)`.

**核对结论**：与本仓库 `lean/ErdosTuran/TwoBoundedSetup.lean` 的

```lean
def IsBoundedBy (A : Set ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ n, ∃ x ∈ A, ∃ y ∈ A, n = x + y ∧ (binSupport x ∪ binSupport y).card ≤ f (binSupport n).card
```

**完全一致**（`S` 即 `binSupport`）。

> **Theorem 4.1.** Any 2–bounded base contains arbitrarily large Hilbert cubes.

> **Corollary 4.2 ([22]).** A 2–bounded additive basis verifies the ET conjecture.

> Proof（Theorem 4.1）：`l = f(k)`；取等差数列 `P`（首项 `l`、公差 `l`、长度 `r = r(k, 2k, k^{2l+1})`）；
> 对每个 `k`-子集 `U ⊂ P` 着色：由 `|S(x) ∪ S(y)| ≤ l` 得 `S(x) ∪ S(y) ⊂ ⋃_{u∈U} [u−l+1, u]`；
> 记 `x_i = (x_{i1}, …, x_{il})` 为窗口位向量，`x_U = (x_1, …, x_k)`；
> 由于 `P` 的元素互距 `l`，`x_U` 或 `y_U` 中至少一半的 `l`-元组非全零；
> 故 `k`-子集至多 `k^{2l+1}` 色；Ramsey 得齐次集 `Z ⊂ P`，`|Z| = 2k`，公共颜色
> `α = ((α_{1,1}, …, α_{1,l}), …, (α_{k,1}, …, α_{k,l}))`。
> 令 `z₁ < … < z_{2k}` 为 `Z` 的元素，`a_i = Σ_{j=1}^{l} α_{⌈i/2⌉,j} 2^{z_i−l+j}`（`1 ≤ i ≤ 2k`）。
> 因 `Z` 的元素互距至少 `l`，`S(a_1), …, S(a_{2k})` 两两不交。
> 令 `A' = {a_1,a_2} + {a_3,a_4} + ⋯ + {a_{2k−1},a_{2k}}`。
> 则 `A' ⊆ A`；且由着色定义，至少 `k/2` 个 `{a_{2i−1}, a_{2i}}` 不同于 `{0}`。
> 故 `A'` 是 Hilbert 立方（`h_0 = a_1 + a_3 + ⋯ + a_{2k−1}`，`h_i = a_{2i} − a_{2i−1}`，`i > 0`），
> 其基数 `|A'| = 2^{k/2}`。

> **Corollary 4.3.** For every `ε > 0` there is a set `X ⊂ ℕ` with `X(n) > n^{1−ε}`
> such that every additive basis `A ⊂ X` is 2–bounded. In particular `A` verifies the ET–Conjecture.
> Proof. 令 `l` 为正整数，`X` 为满足 `x_{lm} = 0`（`m ≥ 1`）的整数 `x = Σ_{i≥0} x_i 2^i` 的集合。
> 对 `x, x' ∈ X` 与每个区间 `I_m = [lm+1, l(m+1)]`，若 `(S(x) ∩ S(y)) ∩ I_m` 非空，
> 则 `S(x+y) ∩ I_m` 亦非空。因此 `|S(x) ∪ S(x')| ≤ l|S(x + x')|`，
> 故每个基 `A ⊂ X` 是 `d`-bounded。取 `l > ⌈1/ε⌉` 则
> `X(n) ≥ 2^{x−x/l} > 2^{x(1−ε)} = n^{1−ε}`，其中 `x = log₂ n`。

> （§4 末）「The proof of Theorem 4.1 easily extends to `d`-adic expansions with `d ≥ 2`.
> In this case the support `S_d(x)` of an element `x = Σ_{i≥0} x_i d^i` is the set of indices
> for which `x_i` is nonzero, and the ET conjecture holds `d`-bounded basis
> (verifying (4.3) with `S_d` in the place of `S`).」

### 三、原文证明机制 → 本仓库 Lean 的逐项对应

| NS 2008 §4 原文 | 本仓库 Lean（`TwoBoundedCube.lean` / `TwoBoundedPairs.lean`） |
|---|---|
| `l = f(k)`，等差数列 `P`，`k`-子集按窗口位向量着色 | `TwoBoundedColor` / `twoBoundedColor`（NS 2004 骨架里**同一个**着色机制） |
| 公共颜色 `α = ((α_{1,1},…),(α_{k,l}))` | `β.1.2 i = patternAt B (apF B L i) a`（非空窗口模式集） |
| `a_i = Σ_j α_{⌈i/2⌉,j} 2^{z_i−l+j}` | `u j = valPattern B (apF B L (anch false j)) (β.1.2 (idx j))`、`v j = valPattern B (apF B L (anch true j)) (β.1.2 (idx j))` |
| 锚点对 `{a_{2i−1}, a_{2i}}`（同模式、异窗口） | `(anch false j, anch true j)` 携带**同一模式** `β.1.2 (idx j)` 却落在**两个不同窗口**；`u j < v j` 由 `valPattern_lt` + `apF_strictMono` 给出 |
| `A' = {a_1,a_2} + {a_3,a_4} + ⋯` | `h0 := ∑_j u j`，`h j := v j − u j` |
| `h_0 = a_1 + a_3 + ⋯ + a_{2k−1}` | `h0 = ∑_j u j` |
| `h_i = a_{2i} − a_{2i−1}` | `h j = v j − u j` |
| `A' ⊆ A` | `HilbertCube A s h0 h`；`selVec` 把子集 `J ⊆ [0,s)` 编码成选择向量，`S (selVec s J) ∈ A` |
| `\|A'\| = 2^{k/2}`（非退化） | `CubeNondegenerate h0 h`（由骨架单射性 `σ ↦ S σ` 经 `selVec_inj` 得到） |

### 四、三个定理的本仓库对应物

| 原文 | 本仓库声明 | 文件 |
|---|---|---|
| **Theorem 4.1** | `twoBounded_hilbertCube : IsBoundedBy A f → N ≥ 2 → ∃ s h0 h, N ≤ 2*s ∧ HilbertCube A s h0 h ∧ CubeNondegenerate h0 h` | `TwoBoundedCube.lean` |
| **Corollary 4.2** | `twoBounded_hilbertCube_unbounded : IsBoundedBy A f → ¬ IsBounded A` | `TwoBoundedCube.lean` |
| **Corollary 4.3**（机制部分） | `sparseBlock_isBoundedBy : (∀ a ∈ A, SparseBlock l a) → (∀ n, ∃ x ∈ A, ∃ y ∈ A, n = x+y) → IsBoundedBy A (fun k => l*k)`；精确界 `support_block_le : |S(x)∪S(y)| ≤ l·|S(x+y)|` | `SparseBlock.lean` |
| **Corollary 4.3**（结论部分） | `sparseBlock_ET`：`X_l` 的每个加法基满足 ET 猜想结论（`¬ IsBounded A`） | `SparseBlockET.lean` |
| **Corollary 4.3**（密度部分，整数形式） | `sparseBlock_density : |X_l ∩ [0, 2^k)| = 2^{k − ⌊(k−1)/l⌋}` | `SparseBlockDensity.lean` |
| **Corollary 4.3 证明的 `d`-进推广**（原文一句 "easily extends"） | `support_block_le_d : |S_d(x)∪S_d(y)| ≤ l·|S_d(x+y)|`；`sparseBlockD_isBoundedBy : IsBoundedByD d A (fun k => l*k)` | `SparseBlockD.lean` |
| **Corollary 4.3 的 `d`-进密度精确计数**（"easily extends" 的计数部分） | `sparseBlockD_density : |X_{d,l} ∩ [0,d^k)| = d^{k−⌊(k−1)/l⌋}` | `SparseBlockDensityD.lean` |

### 五、需要诚实标注的细节

1. **定义域差异**：NS 2004 原文的 bounded 定义只要求对 `n ∈ A + A` 成立；
   NS 2008 的 (4.3) 与本仓库 `IsBoundedBy` 都要求对**每个** `n` 成立。
   本仓库采用**更强**的假设，故结论仍正确；两者不冲突。
2. **计数口径**：NS 2008 的 `r_A(n)` 统计**无序**对（`a ≤ a'`），与本仓库 `repCount` **一致**；
   而 NS 2004 的 `r_A` 是有序计数。两篇原文的计数口径不同，本仓库已在相应文件中分别标注。
3. **本轮的关键发现（结构性洞见，非新数学）**：NS 2008 §4 的配对构造与本仓库
   NS 2004 骨架里的锚点对**同构**，因此 Theorem 4.1 的结论可由已有骨架**廉价推出**，
   无需重做 NS 2008 那套独立的超图 Ramsey 论证。这是对**已有文献结果**的形式化组织方式的改进，
   **不构成新的数学定理**，**不改变** Erdős–Turán 猜想本身的 `OPEN` 状态。
4. **位置**：NS 2008 是**综述**，其 Theorem 4.1 的证明内容即 NS 2004 [22] 的论证
   （Corollary 4.2 明确标注「([22])」）。本仓库形式化的是该论证的 Hilbert 立方版本。

## 第三十六轮文献补充（2027-01-01）：Nešetřil–Serra 2008 Corollary 4.3 的完整形式化

### 一、原文（逐句核对，接第三十五轮 §4 核对）

> **Corollary 4.3.** For every `ε > 0` there is a set `X ⊂ ℕ` with `X(n) > n^{1−ε}`
> such that every additive basis `A ⊂ X` is 2–bounded. In particular `A` verifies
> the ET–Conjecture.

原文证明思路（§4）：取 `l > ⌈1/ε⌉`，令 `X = X_l = {x ∈ ℕ : x` 的二进制展开在
位置 `l·1, l·2, l·3, …`（从 0 数起）全为 0`}`。

1. **2-bounded 部分**：若 `x, y ∈ X_l`，把位按块 `I_m = [l·m+1, l·(m+1)]` 划分；
   每块末端 `l·(m+1)` 在 `X_l` 中强制为零，故 `S(x) ∪ S(y)` 的每个块至多 `l−1` 个元素；
   非空块在 `S(x+y)` 中必有元素（进位链论证），故
   `|S(x) ∪ S(y)| ≤ 1 + (l−1)·|S(x+y)| ≤ l·|S(x+y)|`。
2. **密度部分**：`X(n) ≥ 2^{x−x/l} > 2^{x(1−ε)} = n^{1−ε}`，其中 `x = log₂ n`。

### 二、本仓库形式化对应（全部零 sorry、公理仅标准三条）

| 原文成分 | 本仓库声明 | 文件 |
|---|---|---|
| `X_l` 的定义 | `SparseBlock l x`（谓词形式：`∀ m ≥ 1, l·m ∉ binSupport x`）/ `SparseBlockSet l`（集合形式） | `SparseBlock.lean` |
| `|S(x) ∪ S(y)| ≤ l·|S(x+y)|`（精确界） | `support_block_le` | `SparseBlock.lean` |
| 「每个基 `A ⊂ X_l` 是 2-bounded，界 `f(k) = l·k`」 | `sparseBlock_isBoundedBy` | `SparseBlock.lean` |
| 「In particular `A` verifies the ET–Conjecture」 | `sparseBlock_ET` / `sparseBlock_ET_of_isBasis`（接第三十五轮 `twoBounded_hilbertCube_unbounded`） | `SparseBlockET.lean` |
| `X(n) > n^{1−ε}` 的整数形式 `|X_l ∩ [0, 2^k)| = 2^{k − ⌊(k−1)/l⌋}` | `sparseBlock_density` + `card_forbiddenBits`（禁止位恰 `⌊(k−1)/l⌋` 个）+ `card_freeBits_add` | `SparseBlockDensity.lean` |
| 具体实例 | `0, 1 ∈ X_2`、`4 ∉ X_2`、`|X_2 ∩ [0,8)| = 4`、`|X_2 ∩ [0,16)| = 8` | `CheckSparseBlock.lean` |

### 三、诚实标注

1. **密度等式的整数形式**：NS 原文的 `X(n) > n^{1−ε}` 涉及实数幂与 `log₂`；
   本仓库 `sparseBlock_density` 给出其在 `n = 2^k` 处的**整数计数**形式
   `2^{k − ⌊(k−1)/l⌋}`，取 `l > ⌈1/ε⌉` 时 `k − ⌊(k−1)/l⌋ ≥ k(1−ε)` 逐点成立，
   故两者在 `n = 2^k` 处等价。完整实数版本需 Mathlib 实数幂基础设施，
   当前全库零 `import Mathlib`，暂以整数形式给出（数学内容等价、完全机器可核验）。
2. **这仍是文献已知结果的形式化**，**不是新的数学定理**；
   **不改变** Erdős–Turán 猜想本身的 `OPEN` 状态（主猜想唯一 `sorry` 仍在
   `AdditiveBasis.lean:434`）。
3. 至此 NS 2008 综述 §4 的**全部三个可形式化陈述**（Theorem 4.1、Corollary 4.2、
   Corollary 4.3）在本仓库均为**机器核验真证**。

## 第三十七轮文献补充（2027-01-01）：Corollary 4.3 密度下界的完整整数形式

### 一、原文（接第三十六轮核对）

> By choosing `l > ⌈1/ε⌉` we have `X(n) ≥ 2^{x−x/l} > 2^{x(1−ε)} = n^{1−ε}`
> where `x = log₂ n`.

### 二、本仓库形式化对应

| 原文成分 | 本仓库声明 | 文件 |
|---|---|---|
| `X(n) ≥ 2^{x−x/l}`（`x = log₂ n`，对所有 `n`） | `sparseBlock_count_lower : |X_l ∩ [0,n)| ≥ 2^{K − ⌊K/l⌋}`（`K = ⌊log₂ n⌋`，`n ≥ 1`） | `SparseBlockCount.lean` |

机制：`2^K ≤ n`（core `Nat.log2_self_le`）⟹ `[0,2^K) ⊆ [0,n)` ⟹ filter 单调
⟹ `sparseBlock_density (k := K)` 的精确值 ⟹ `(K−1)/l ≤ K/l` ⟹ 幂单调。
`Nat.log2` 取自 Lean 4 core（`Init/Data/Nat/Lemmas.lean`：`log2_self_le` /
`lt_log2_self` / `log2_lt` / `log2_eq_iff`），无需 Mathlib。

### 三、诚实标注

1. **整数形式与原文实数式的关系**：`2^{K−⌊K/l⌋} ≥ 2^{K−K/l} = 2^{K(1−1/l)}`；
   取 `l > 1/ε` 时 `K(1−1/l) > K(1−ε)`，故本仓库下界超过 `2^{K(1−ε)}`——
   原文 `n^{1−ε} = 2^{x(1−ε)}`（`x = log₂ n` 实数）的整数对应物在
   `K = ⌊x⌋` 处逐点被覆盖。完整实数指数版本仍需 Mathlib 实数幂（当前全库
   零 `import Mathlib`），如实标注。
2. 这是**文献已知结果**的**形式化**，**不构成新数学**；**不改变**主猜想的
   `OPEN` 状态（唯一 `sorry` 仍在 `AdditiveBasis.lean:434`）。

## 第三十八轮文献补充（2027-01-01）：Corollary 4.3 证明的 `d`-进推广

### 一、原文（接第三十六/三十七轮核对）

NS 2008 综述 §4 在 Corollary 4.3 的证明结尾注明：

> The proof of Theorem 4.1 easily extends to `d`-adic expansions with `d ≥ 2`.

### 二、本仓库形式化对应（第三十八轮 `SparseBlockD.lean`）

| 原文成分（`d`-进） | 本仓库声明 | 文件 |
|---|---|---|
| `d`-进位系数与支撑 | `dDigit d x i = x / d^i % d`；`dSupp d x`（`mem_dSupp_iff` / `dSupp_nonempty`） | `SparseBlockD.lean` |
| `d`-进加法进位（`d ≥ 2` 时仍 0/1） | `carryD` + `carryD_le_one` | `SparseBlockD.lean` |
| 截断恒等式（二进制 `div_add_div_add_carry` 同构） | `div_add_div_add_carryD : x/d^m + y/d^m + carryD d x y m = (x+y)/d^m` | `SparseBlockD.lean` |
| 逐位加法恒等式（二进制 `carry_add_eq` 同构） | `carryD_add_eq : dx + dy + c = dDigit d (x+y) m + d·carryD d x y (m+1)` | `SparseBlockD.lean` |
| 块传递（`(S_d(x)∪S_d(y)) ∩ I_m ≠ ∅ ⇒ S_d(x+y) ∩ I_m ≠ ∅`） | `carry_one_gives_bit_d` / `support_block_gives_bit_d`（进位链最大元论证逐字同构） | `SparseBlockD.lean` |
| `|S(x)∪S(y)| ≤ l·|S(x+y)|` 的 `d`-进版 | `support_block_le_d`（精确界；块分解 `blockI` 与计数框架直接复用） | `SparseBlockD.lean` |
| 2-bounded 的 `d`-进解释 | `IsBoundedByD`（`dSupp` 表述）；`sparseBlockD_isBoundedBy : X_{d,l}` 的每个基是 `d`-进 2-bounded（`f(k) = l·k`） | `SparseBlockD.lean` |

### 三、诚实标注

1. **进制谓词不可互换**：`IsBoundedByD`（`dSupp` 表述）与 `IsBoundedBy`
   （二进制 `binSupport` 表述）是**不同谓词**。把 `d`-进 2-bounded 连接到
   Erdős–Turán 结论需要将 `TwoBounded*` 模块链的支撑概念参数化——后续工作
   （二进制情形的完整连接已由第三十六轮 `SparseBlockET.lean` 机器核验）。
2. `d`-进密度精确计数（`|X_{d,l} ∩ [0,d^k)| = d^{k−⌊(k−1)/l⌋}`）需要
   支撑求和恒等式 `x = Σ_{i∈S_d(x)} d^i`，本轮未做，如实标注为后续。
3. 这是**文献已知结果**（NS 原文一句 "easily extends"）的**形式化**，
   **不构成新数学**；**不改变**主猜想的 `OPEN` 状态（唯一 `sorry` 仍在
   `AdditiveBasis.lean:434`）。

## 第三十九轮文献补充（2027-01-01）：`d`-进密度精确计数

### 一、原文（接第三十八轮核对）

NS 2008 综述 §4 在 Corollary 4.3 证明结尾给出密度估计（二进制）：

> By choosing `l > ⌈1/ε⌉` we have `X(n) ≥ 2^{x−x/l} > 2^{x(1−ε)} = n^{1−ε}`
> where `x = log₂ n`；The proof of Theorem 4.1 easily extends to
> `d`-adic expansions with `d ≥ 2`.

### 二、本仓库形式化对应（第三十九轮 `SparseBlockDensityD.lean`）

| 原文成分（`d`-进计数） | 本仓库声明 | 文件 |
|---|---|---|
| `X_{d,l} ∩ [0,d^k)` 的精确计数 | `sparseBlockD_density : |X_{d,l} ∩ [0,d^k)| = d^{k−⌊(k−1)/l⌋}`（`d ≥ 2`、`l ≥ 1`） | `SparseBlockDensityD.lean` |
| 自由位参数化（`d^{#free}` 个元素） | 递归乘积双射：`(c,u) ↦ c·d^j + u` 在 `range d ×ˢ X_j` 上的像；平移引理 `dDigit_add_d_pow_of_ne` | `SparseBlockDensityD.lean` |
| 禁止位计数 `⌊(k−1)/l⌋` | 指数递归：强制位步不变（`⌊(k−1)/l⌋ = m`、`⌊(k−2)/l⌋ = m−1`）、自由位步加一（`j/l = (j−1)/l`） | `SparseBlockDensityD.lean` |
| 数值实例 | `d = 3, l = 2`：`k = 0..4` 时 card `1, 3, 9, 9, 27`；`4 = 11₃`、`5 = 12₃ ∈ X_{3,2}`、`9 = 100₃ ∉` | `CheckSparseBlockDensityD.lean` |

### 三、诚实标注

1. NS 原文密度段只写二进制（`2^{x−x/l}`）；`d`-进精确计数是原文
   「easily extends to `d`-adic expansions」的自然组成部分（同一计数
   论证，把底数 `2` 换 `d`、自由位每个取 `d` 种系数），仍属**文献已知
   结果的形式化**，**不构成新数学**。
2. 证明结构与二进制版不同：二进制用「支撑求和恒等式
   `Σ_{i∈S(x)} 2^i = x` + 支撑提取」双射；`d`-进系数非二元、支撑求和
   不还原原数，改用**递归乘积双射**（强制零位步计数不变、自由位步计数
   乘 `d`），完全避开系数唯一性引理。
3. **不改变**主猜想的 `OPEN` 状态（唯一 `sorry` 仍在
   `AdditiveBasis.lean:434`）；整体分类仍 `PARTIAL`。
