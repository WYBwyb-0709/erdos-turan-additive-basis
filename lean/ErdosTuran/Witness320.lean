import Mathlib
import ErdosTuran.FiniteWitness
import ErdosTuran.Koenig

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-!
# M = 3 有限接口直到 N = 320 的显式见证（第三十轮）

来源：experiments/goodfinset_dfs.cpp
BCC Lemma 3.1 剪枝的精确 DFS（experiments/goodfinset_dfs.cpp，前缀 0,1,2,3,5，4.81e8 节点）得到。
Python 独立复核：40 个元素，覆盖 [0,320]，∀ n ≤ 320 有 1 ≤ r_A(n) ≤ 3
（有序表示数上界 6）。纯内核 `by decide` 真证，零额外公理。
诚实标注：可行性下界，不是 UNSAT 阈值，不证明/证伪猜想；主定理仍是唯一 sorry。
-/

namespace ErdosTuran

/-- 40 个元素、长度 321 的显式特征向量。 -/
def witness320 : List Bool := [
  true, true, true, true, false, true, true, false, true, true, false, false,
  false, false, false, false, false, true, false, false, true, false, true, false,
  false, false, false, false, true, true, false, false, false, false, false, false,
  false, false, false, false, true, false, false, false, false, false, false, true,
  false, false, false, false, false, true, false, false, false, true, false, false,
  false, false, false, false, false, false, false, false, false, true, false, false,
  false, false, false, false, false, false, false, false, false, false, false, true,
  false, false, false, false, false, false, true, false, false, false, false, false,
  false, false, false, true, false, false, false, false, false, false, false, true,
  false, false, false, false, false, false, false, false, false, true, false, false,
  false, false, false, false, false, false, false, false, false, false, false, true,
  false, false, false, false, false, false, false, false, false, true, false, false,
  false, false, false, false, false, false, false, false, true, false, false, false,
  false, false, false, false, false, false, true, false, false, false, false, false,
  false, false, false, false, true, false, false, false, false, false, false, false,
  false, false, true, false, false, false, false, false, false, false, false, false,
  false, true, false, false, false, false, false, false, false, false, false, true,
  false, false, false, false, false, false, false, false, false, false, false, false,
  false, true, false, false, false, false, false, false, false, false, false, true,
  false, false, false, false, false, false, false, false, false, true, false, false,
  false, false, false, false, false, false, false, false, true, false, false, false,
  false, false, false, false, false, false, true, false, false, false, false, false,
  false, false, false, false, true, false, false, false, false, false, false, false,
  false, false, false, true, false, false, false, false, false, false, false, false,
  false, true, false, false, false, false, false, false, false, false, false, false,
  false, false, false, true, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false
]

/-- 内核真证：判定器返回 true。 -/
example : goodBitsBool 3 320 witness320 = true := by decide

/-- 内核真证：witness320.length = 321。 -/
example : witness320.length = 321 := by decide

/-- **M=3 有限接口直到 N=320 可行的 Lean 内核真证**。 -/
theorem goodFinset_3_320 :
    ∃ F : Finset ℕ, GoodFinset 3 320 F := by
  refine ⟨boolListToFinset witness320, ?_⟩
  exact goodBitsBool_true_imp_GoodFinset (by decide) (by decide)

/-- 对接 `conjecture_iff_finite_threshold`：有限阈值必须严格大于 320。 -/
theorem finite_threshold_3_gt_320 :
    ¬ (∀ F : Finset ℕ, GoodFinset 3 320 F → False) := by
  obtain ⟨F, hF⟩ := goodFinset_3_320
  intro h
  exact h F hF

end ErdosTuran
