import ErdosTuran.BasisLowerBound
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
# BasisLowerBound.lean 的 #eval / 定理交叉验证

1. 桥接不等式 R(A,n) ≤ 2r(A,n) 在若干具体 (A,n) 上复核；
2. ρ(70)=6 的见证（无序/有序表示上界）复核；
3. isBasis→isBasisInf 转换的核心：无序表示 witness ⇒ 有序 witness 计算复核；
4. 关键定理 #check 就位。
-/

namespace ErdosTuran

/-- 有序表示数（可计算，Finset 版）。 -/
def ordRep (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card

/-- 无序表示数（可计算，Finset 版）。 -/
def unordRep (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A ∧ a ≤ n - a)).card

-- 桥接 R ≤ 2r：对若干 A, n，输出 (R, r, R≤2r)
#eval! (ordRep ({0, 1, 3, 5} : Finset ℕ) 6, unordRep ({0, 1, 3, 5} : Finset ℕ) 6,
  decide (ordRep ({0, 1, 3, 5} : Finset ℕ) 6 ≤ 2 * unordRep ({0, 1, 3, 5} : Finset ℕ) 6))
#eval! (ordRep (Finset.range 7) 6, unordRep (Finset.range 7) 6,
  decide (ordRep (Finset.range 7) 6 ≤ 2 * unordRep (Finset.range 7) 6))

-- ρ(70)=6 上界见证：{0,1,3,5,7,8,17,19,20,29,30,35,41,45,51,56,66}
-- 每点有序表示数 ∈ [1,6]，最大恰为 6
def w70 : Finset ℕ := {0, 1, 3, 5, 7, 8, 17, 19, 20, 29, 30, 35, 41, 45, 51, 56, 66}
#eval! (Finset.range 71).sup (fun n => ordRep w70 n)
#eval! decide (∀ n ∈ Finset.range 71, 1 ≤ ordRep w70 n ∧ ordRep w70 n ≤ 6)

-- isBasis→isBasisInf 转换复核：w70 覆盖 [0,70]（无序 ≥1），故有序 witness 存在
#eval! decide (∀ n ∈ Finset.range 71, 1 ≤ unordRep w70 n)

-- 关键定理就位
#check isBasis_to_isBasisInf
#check exists_repCountOrdered_ge_six_le_70
#check basis_exists_repCount_ge_three
#check basis_not_bounded_by_two
#check no_unique_representation_basis
#check rho_70_ge_six
#check sInf_ge_six
#check theorem_6_9

end ErdosTuran