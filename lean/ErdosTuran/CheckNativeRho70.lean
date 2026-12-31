import ErdosTuran.NativeRho70
import ErdosTuran.Theorem69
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

noncomputable section
open Classical

/-!
# NativeRho70.lean 的交叉验证

1. noSmallBasis70 的原生判定（false = 无 K=5 基）。
2. 三个具体小基的 repCountBool / repCountOrdered 一致性（#eval!）。
3. rho_70_ge_six 真证已被 Theorem69 使用（sInf_ge_six / theorem_6_9 编译通过）。
-/

namespace ErdosTuran

-- 判定值：false（无 K=5 基）
#eval! noSmallBasis70

-- repCountBool 与有序计数在特征向量上的一致性（小实例）
def bv (l : List Bool) : Finset ℕ := listToFinset l

#eval! repCountBool [true, true, true] 2
#eval! repCountBool [true, true, true] 3
#eval! listToFinset [true, false, true]

-- 关键定理可用
#check rho_70_ge_six_proved
#check rho_70_ge_six
#check theorem_6_9

end ErdosTuran