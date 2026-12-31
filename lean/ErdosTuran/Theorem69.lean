import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import ErdosTuran.LimitEquiv
import ErdosTuran.NativeRho70

noncomputable section
open Classical
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# Grekos et al. 2003, Theorem 6.9（p. 350）：Λ ≥ 6

记 ℕ={0,1,…}，r(P,n) 为**有序**表示数，s(P)=sup_n r(P,n)∈ℕ∞，
B(ℕ)={P⊆ℕ : P+P=ℕ}，ET-lub Λ=inf_{P∈B(ℕ)} s(P)。Theorem 6.9 断言 Λ≥6，
即每个阶为二的基 P 都有某个有序表示数 ≥6。

论文证明（§6.4, pp. 349–350）三步：
1. ρ 递增（Lemma 1.2，本工作 `rhoVal_mono`）；
2. ρ(70)=6（**Maple 穷举**，论文 §6.4 值表）；
3. Λ ≥ lim ρ(x)（Lemma 1.3，截断论证）。

本文件形式化第 3 步骨架与结论组装：对任意无限基 P，令 F=P∩[0,x]，
则 F 是 [0,x] 的有限基，rhoVal x ≤ rhoOf F x ≤ sInf P（逐项 ≤ s(P) 上确界）——
取 x=70 并用 ρ(70)≥6 得 s(P)≥6，再对 P 取下确界得 Λ≥6。

## 诚实标注（关键）

ρ(70)=6 的下界（K=5 不可行）在论文中是 Maple 计算机穷举，非手证；
本工作中由 `experiments/sat_rho_ordered.py` 用三个独立 SAT 求解器
（Cadical195/Glucose4/Cadical153）一致判定 K=5 UNSAT、K=6 SAT 并复核见证。
本文件第十二轮起通过 `NativeRho70.lean` 用逐位 DFS（约 10^5 节点）
在 Lean 内核以 `native_decide` 真证 ρ(70)≥6，消除了原 axiom。
Theorem 6.9 现在所有逻辑步骤均为真证（零 sorry、零 axiom）。
这是文献已知结果的独立形式化，非新数学，不证明/证伪 Erdős–Turán 猜想。
-/

namespace ErdosTuran

/-- 无限基（论文 B(ℕ)）：P⊆ℕ 且 P+P=ℕ，即每个 n 有 P 中两元素（有序）表示。 -/
def IsBasisInf (P : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ p ∈ P, ∃ q ∈ P, p + q = n

/-- s(P)=sup_n r(P,n)（论文，取值 ℕ∞=WithTop ℕ）。 -/
noncomputable def sInf (P : Set ℕ) : ℕ∞ :=
  ⨆ n : ℕ, (repCountOrdered P n : ℕ∞)

/-- 对每个 n，r(P,n) ≤ s(P)（作为 ℕ∞）。 -/
lemma repCountOrdered_le_sInf (P : Set ℕ) (n : ℕ) :
    (repCountOrdered P n : ℕ∞) ≤ sInf P := by
  unfold sInf
  exact le_iSup (fun n : ℕ => (repCountOrdered P n : ℕ∞)) n

/-- **Lemma 1.3 骨架**：任意无限基 P 与任意 x，rhoVal x ≤ sInf P。
    截断 F=P∩[0,x] 是 [0,x] 的有限基；rhoVal x≤rhoOf F x；
    取 rhoOf 的达到项 n₀≤x，repPairs F n₀=repCountOrdered P n₀≤s(P) 上确界。 -/
lemma rhoVal_le_sInf_of_basis {P : Set ℕ} (hP : IsBasisInf P) (x : ℕ) :
    (rhoVal x : ℕ∞) ≤ sInf P := by
  let F : Finset ℕ := (Finset.range (x + 1)).filter (fun a => a ∈ P)
  have hF_basis : IsBasisFinset F x := by
    constructor
    · intro a ha
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    · intro n hn
      rcases hP n with ⟨p, hpP, q, hqP, hpq⟩
      have hnp : n - p = q := by omega
      -- 先证 P 在 [0,x] 截断与 P 在 [0,n] 一致，再证 repCountOrdered P n ≥ 1
      have hc : ∀ a ≤ n, (a ∈ (↑F : Set ℕ)) = (a ∈ P) := by
        intro a hale
        apply propext
        constructor
        · intro ha
          exact (Finset.mem_filter.mp ha).2
        · intro ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha⟩
      have hrep_congr := repCountOrdered_congr_on hc (n := n)
      rw [← repCountOrdered_eq_repPairs]
      rw [hrep_congr]
      unfold repCountOrdered
      apply Finset.card_pos.mpr
      refine ⟨p, ?_⟩
      rw [Finset.mem_filter]
      constructor
      · exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (by omega))
      · constructor
        · exact hpP
        · rw [hnp]
          exact hqP
  have hrho_le_rhoOf : rhoVal x ≤ rhoOf F x := rhoVal_le_rhoOf hF_basis
  -- 取 rhoOf F x = sup_{n≤x} repPairs F n 的达到项
  obtain ⟨n₀, hn₀mem, hsup⟩ := Finset.exists_mem_eq_sup
    (Finset.range (x + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos x)⟩
    (fun n => repPairs F n)
  have hn₀le : n₀ ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₀mem)
  -- F 与 P 在 [0,n₀] 一致
  have hc : ∀ a ≤ n₀, (a ∈ (↑F : Set ℕ)) = (a ∈ P) := by
    intro a hale
    apply propext
    constructor
    · intro ha
      exact (Finset.mem_filter.mp ha).2
    · intro ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha⟩
  have hrepF : repPairs F n₀ = repCountOrdered P n₀ := by
    rw [← repCountOrdered_eq_repPairs]
    exact repCountOrdered_congr_on hc (n := n₀)
  have hrhoOf_eq : rhoOf F x = repCountOrdered P n₀ := by
    unfold rhoOf
    rw [hsup]
    exact hrepF
  have hfinal : (rhoOf F x : ℕ∞) ≤ sInf P := by
    rw [hrhoOf_eq]
    exact repCountOrdered_le_sInf P n₀
  exact (ENat.natCast_le_natCast.mpr hrho_le_rhoOf).trans hfinal

/-- ρ(70) ≥ 6：原为论文 §6.4 Maple 穷举/外部 SAT axiom，现由 `NativeRho70.lean`
    以 Lean 内核 `native_decide` 真证（逐位 DFS，零 axiom）。见 `experiments/sat_rho_ordered.py`。 -/
lemma rho_70_ge_six : 6 ≤ rhoVal 70 := rho_70_ge_six_proved

/-- 任意无限基 P 的 s(P) ≥ 6（Theorem 6.9 的点态形式）。 -/
lemma sInf_ge_six (P : Set ℕ) (hP : IsBasisInf P) : (6 : ℕ∞) ≤ sInf P := by
  have h := rhoVal_le_sInf_of_basis hP 70
  exact (ENat.natCast_le_natCast.mpr rho_70_ge_six).trans h

/-- ET-lub Λ = inf_{P∈B(ℕ)} s(P)。 -/
noncomputable def lambdaUB : ℕ∞ :=
  ⨅ (P : {P : Set ℕ // IsBasisInf P}), sInf P.1

/-- **Theorem 6.9**：Λ ≥ 6。 -/
theorem theorem_6_9 : (6 : ℕ∞) ≤ lambdaUB := by
  unfold lambdaUB
  apply le_iInf
  intro P
  exact sInf_ge_six P.1 P.2

end ErdosTuran
