import ErdosTuran.PeriodicSet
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
# 第26轮数值交叉验证：最终周期集结构刻画

验证：
1. 偶数集是最终周期 T=2 的（尾部周期块 [N,N+2) 含元素），构造的算术级数 r+kT 落在集合内；
2. syndetic 间隙界 N+T 覆盖第一个空窗位置；
3. 二分中"尾部全空"分支对应有限集（此处用有限截断说明）；
4. 与 syndetic_not_bounded 的衔接：周期集若 syndetic 则有界表示不可能。
全部为有限布尔判定，输出 true。
-/

namespace ErdosTuran

/-- 有限截断的偶数集（尾部按 T=2 周期延拓）。 -/
def evenSetFin : Finset ℕ := (Finset.range 200).filter (fun n => n % 2 = 0)

-- 偶数集：取 N=0, T=2，周期块 [0,2) 含 r=0
def blockNonempty (N T : ℕ) (A : Finset ℕ) : Bool :=
  ((Finset.range T).filter (fun k => N + k ∈ A)).card > 0

#eval! blockNonempty 0 2 evenSetFin   -- true
#eval! blockNonempty 10 2 evenSetFin  -- true（10 是偶数）

/-- 算术级数 r+kT 落在偶数集合内的例外个数（对 k ≤ K 验证）。 -/
def apOddExceptions (r T K : ℕ) : ℕ :=
  ((Finset.range (K + 1)).filter (fun k => (r + k * T) % 2 != 0)).card

-- r=0, T=2：所有 0+2k 是偶数，例外数应为 0
#eval! apOddExceptions 0 2 19

/-- 动点性质：n>r 时存在 k 使 n ≤ r+kT ≤ n+T（取最小 k = ⌈(n-r)/T⌉）。 -/
def witnessWindow (r T n : ℕ) : Bool :=
  let k := if n ≤ r then 0 else (n - r + T - 1) / T
  let a := r + k * T
  n ≤ a ∧ a ≤ n + T

#eval! witnessWindow 0 2 7
#eval! witnessWindow 0 2 8
#eval! witnessWindow 1 2 9
#eval! witnessWindow 1 3 10
#eval! witnessWindow 5 4 23

-- 定理签名可检查
#check EventuallyPeriodicSet
#check eventuallyPeriodicSet_tail_nonempty_or_empty
#check eventuallyPeriodicSet_syndetic_of_tail
#check eventuallyPeriodicSet_finite_or_syndetic
#check eventuallyPeriodicSet_not_bounded_of_infinite
#check eventuallyPeriodicSet_not_bounded_of_asymptoticBasis
#check eventuallyPeriodicSet_not_bounded_of_basis

-- 公理检查：应仅为标准逻辑公理
#print axioms eventuallyPeriodicSet_not_bounded_of_asymptoticBasis
#print axioms eventuallyPeriodicSet_not_bounded_of_basis

end ErdosTuran