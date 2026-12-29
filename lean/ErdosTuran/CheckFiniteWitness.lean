import Mathlib
import ErdosTuran.FiniteWitness

/-!
# 第29轮数值交叉验证：König 有限接口的显式大见证

对 witness265（35 个元素，N=265）复核：
1. 覆盖与界：goodBitsBool 3 265 witness265 = true；
2. M=2 下同一见证不满足（说明界 3 非平凡）；
3. 元素个数 35，若干点的无序表示数；
4. 主模块定理签名与公理检查。
-/

namespace ErdosTuran

#eval! witness265.length                         -- 266
#eval! (boolListToFinset witness265).card        -- 35
#eval! goodBitsBool 3 265 witness265             -- true
#eval! goodBitsBool 2 265 witness265             -- false
#eval! repCountBoolUnord witness265 0            -- 1
#eval! repCountBoolUnord witness265 265          -- <= 3
#eval! repCountBoolUnord witness265 530          -- 未必 <= 3（有限接口只约束 [0,265]）

/-- 独立实现：用 range(n+1) + a ≤ n−a 枚举无序对（不经过 n/2 技巧），
    以交叉验证 `repCountBoolUnord` 的正确性。 -/
def repCountAlt (x : List Bool) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a =>
    a < x.length ∧ n - a < x.length ∧ a ≤ n - a ∧
    x.getD a false = true ∧ x.getD (n - a) false = true)).card

/-- 逐点覆盖与表示数上界的独立布尔复核：所有 n ≤ N 满足 1 ≤ r ≤ M。 -/
def coverAndBoundOk (M N : ℕ) (x : List Bool) : Bool :=
  (List.range (N + 1)).all (fun n =>
    decide (1 ≤ repCountAlt x n ∧ repCountAlt x n ≤ M))

/-- 两种独立实现逐点一致的布尔复核。 -/
def implAgree (N : ℕ) (x : List Bool) : Bool :=
  (List.range (N + 1)).all (fun n =>
    decide (repCountAlt x n = repCountBoolUnord x n))

#eval! coverAndBoundOk 3 265 witness265   -- true
#eval! coverAndBoundOk 2 265 witness265   -- false
#eval! implAgree 265 witness265           -- true

#check ErdosTuran.repCountBoolUnord_eq_repCount
#check ErdosTuran.goodBitsBool_true_imp_GoodFinset
#check ErdosTuran.goodFinset_three_265
#check ErdosTuran.finite_threshold_three_gt_265

#print axioms ErdosTuran.goodFinset_three_265
#print axioms ErdosTuran.finite_threshold_three_gt_265

end ErdosTuran
