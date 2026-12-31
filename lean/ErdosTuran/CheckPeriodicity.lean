import ErdosTuran.Periodicity
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Cases
import Mathlib.Tactic.CongrExclamation

/-!
# Periodicity.lean（渐近基表示数不最终周期）数值交叉验证

1. 用可计算 Finset 版有序表示数复核 Dirac 完整刻画：
   R(n) 为奇 ⟺ ∃k, n=2k ∧ k∈A。
2. 复核"周期假设"的核心矛盾机制：若 R 有周期 T，则平移保持 R 的奇偶；
   但对偶集 A，取大 k∈A 时 R(2k) 奇而 R(2k+1) 偶，奇偶随 n 奇偶交替——
   故任何奇周期 T 立即矛盾（T 奇时 2k+T 为奇点）。
3. 关键定理 #check 与零 axiom 检查。
-/

namespace ErdosTuran

/-- 有序表示数（可计算，Finset 版）。 -/
def ordRep (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card

/-- 复核 Dirac 刻画：对所有 n≤2K+1，R(n) 奇 ⟺ (n 偶 ∧ n/2∈A)。 -/
def checkDiracAll (A : Finset ℕ) (K : ℕ) : Bool :=
  decide (∀ n ∈ Finset.range (2 * K + 2),
    Odd (ordRep A n) ↔ (n % 2 = 0 ∧ n / 2 ∈ A))

def W : Finset ℕ := {0, 2, 4, 6, 8, 10, 12, 14, 16}

#eval! checkDiracAll W 12
#eval! checkDiracAll ({0, 1, 3, 5, 7, 9} : Finset ℕ) 12

-- 展示偶集上 R(2k)=k+1（奇当 k 偶）与 R(2k+1)=0（偶）的交替结构
#eval! ordRep W 16   -- 2k, k=8：R=9 奇
#eval! ordRep W 17   -- 奇点：R=0 偶
#eval! ordRep W 14   -- 2k, k=7：R=8 偶（k∉A 时diag=0）

-- 关键定理就位
#check repCountOrdered_odd_iff_diag
#check EventuallyConstant
#check EventuallyPeriodic
#check eventuallyPeriodic_bounded
#check eventuallyPeriodic_repCount_bounded
#check no_eventuallyPeriodic_odd_T
#check eventuallyPeriodic_even_T_mem_periodic
#check eventuallyPeriodic_even_T_infinite_chain
#check no_eventuallyPeriodic_even_T
#check not_eventually_periodic_ordered
#check not_eventually_periodic_ordered_basis

-- 零 axiom 检查
#print axioms not_eventually_periodic_ordered
#print axioms repCountOrdered_odd_iff_diag

end ErdosTuran