import ErdosTuran.RhoBreaks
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
# CheckRhoBreaks：ρ 断点 13/56/70 穷举判定的独立复核

用 `native_decide` 确认带剪枝 DFS 的判定值，用 #eval! 复核显式见证的最大表示数，
用 #check 确认五个断点的精确等式与整体陈述就位。
-/

namespace ErdosTuran

-- 带剪枝 DFS 穷举判定值：K 不足时 false（断点下界）
#eval! searchStepsG 3 13 14 []   -- false：ρ(13)≥4
#eval! searchStepsG 4 56 57 []   -- false：ρ(56)≥5
example : searchStepsG 3 13 14 [] = false := by native_decide
example : searchStepsG 4 56 57 [] = false := by native_decide

-- 显式见证复核（有序表示数上界 repPairs）
#eval! (Finset.range 14).sup (fun n => repPairs ({0, 1, 3, 4, 9, 11} : Finset ℕ) n)  -- ≤4
#eval! (Finset.range 57).sup (fun n => repPairs
  ({0, 1, 3, 5, 6, 8, 14, 18, 24, 25, 34, 40, 44, 50} : Finset ℕ) n)              -- ≤5
#eval! (Finset.range 71).sup (fun n => repPairs
  ({0, 1, 3, 5, 7, 8, 17, 19, 20, 29, 30, 35, 41, 45, 51, 56, 66} : Finset ℕ) n)  -- ≤6

-- 关键定理就位
#check rhoVal_13_eq_four
#check rhoVal_56_eq_five
#check rhoVal_70_eq_six
#check rho_breakpoints_complete

end ErdosTuran