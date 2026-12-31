import ErdosTuran.ETS1941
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
# ETS1941.lean（Erdős–Turán 1941 / Dirac 定理）的数值交叉验证

1. 用可计算 Finset 版有序表示数复核奇偶律：
   - k∈A ⟹ R_A(2k) 为奇；
   - R_A(2k+1) 为偶。
2. 复核无界 witness 引理：对渐近基 A，取 n=N+2M+2 的较大表示分量 > M。
3. 关键定理 #check 与零 axiom 检查。
-/

namespace ErdosTuran

/-- 有序表示数（可计算，Finset 版）。 -/
def ordRep (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card

/-- 复核：k∈A ⟹ R(2k) 为奇。 -/
def checkDiagOdd (A : Finset ℕ) (K : ℕ) : Bool :=
  decide (((Finset.range (K + 1)).filter
    (fun k => k ∈ A && ¬ Odd (ordRep A (2 * k)))).card = 0)

/-- 复核：所有 n≤2K 的奇数点 R(2k+1) 为偶。 -/
def checkOddPointEven (A : Finset ℕ) (K : ℕ) : Bool :=
  decide (((Finset.range (K + 1)).filter
    (fun k => ¬ Even (ordRep A (2 * k + 1)))).card = 0)

-- 具体集合 W={0,2,4,6,8,10}（偶集，类似 1941 论证里的对角结构）
def W : Finset ℕ := {0, 2, 4, 6, 8, 10}

-- 对角奇性：k∈W ⟹ R_W(2k) 奇
#eval! checkDiagOdd W 10
-- 奇点偶性：所有 k，R_W(2k+1) 偶（W 全偶，奇点无表示 R=0，偶）
#eval! checkOddPointEven W 10
-- 另一集合
#eval! checkDiagOdd ({0, 1, 3, 5, 7} : Finset ℕ) 7
#eval! checkOddPointEven ({0, 1, 3, 5, 7} : Finset ℕ) 7

-- 展示 R_W(2k) 的奇偶交替（W 全偶时 2k 表示为偶对，K=4 应给奇数值）
#eval! ordRep W 8
#eval! ordRep W 12

-- 关键定理就位
#check exists_large_mem_of_isAsymptoticBasis
#check exists_large_mem_of_isBasis
#check repCountOrdered_diag_odd
#check repCountOrdered_at_odd_even
#check exists_odd_and_even_in_tail
#check not_eventually_constant_ordered
#check not_eventually_constant_ordered_basis
#check eventually_constant_ordered_not_basis

-- 零 axiom 检查（应只依赖标准逻辑公理）
#print axioms not_eventually_constant_ordered
#print axioms exists_odd_and_even_in_tail

end ErdosTuran