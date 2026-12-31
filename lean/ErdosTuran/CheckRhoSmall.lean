import ErdosTuran.RhoSmall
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
# CheckRhoSmall：ρ(5)=2 / ρ(6)=3 穷举判定的独立复核

用 `native_decide` 直接确认两个 DFS 判定值，并交叉验证显式见证的表示数；
用 #check 确认 ρ 值与 Prop 6.15 具体化定理就位。
-/

namespace ErdosTuran

-- DFS 穷举判定值
#eval! smallBasisExists 1 5   -- false：ρ(5)≥2
#eval! smallBasisExists 2 6   -- false：ρ(6)≥3
example : smallBasisExists 1 5 = false := by native_decide
example : smallBasisExists 2 6 = false := by native_decide

-- 显式见证复核（{0,1,3,5} 对 [0,5]，{0,1,2,4} 对 [0,6]）
#eval! (Finset.range 6).sup (fun n => repPairs ({0, 1, 3, 5} : Finset ℕ) n)  -- 2
#eval! (Finset.range 7).sup (fun n => repPairs ({0, 1, 2, 4} : Finset ℕ) n)  -- 3

-- 关键定理就位
#check rhoVal_5_eq_two
#check rhoVal_6_eq_three
#check rho_jump_at_5
#check tau_5_gt_two

end ErdosTuran