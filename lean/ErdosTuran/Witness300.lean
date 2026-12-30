import Mathlib
import ErdosTuran.FiniteWitness
import ErdosTuran.Koenig

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-!
# M = 3 有限接口直到 N = 300 的显式见证（第三十轮）

BCC Lemma 3.1 剪枝的精确 DFS（experiments/goodfinset_dfs.cpp，1.06e8 节点 / 38 s）
得到，Python 独立复核：38 个元素，覆盖 [0,300]，∀ n ≤ 300 有 1 ≤ r_A(n) ≤ 3
（有序 ≤ 6）。纯内核 `by decide` 真证，零额外公理；把内核已证前沿由 265 推进到 300。
诚实标注：可行性下界，不是 UNSAT 阈值，不证明/证伪猜想。
-/

namespace ErdosTuran

/-- 38 元素、长度 301 的显式特征向量。 -/
def witness300 : List Bool := [
  true, true, true, true, true, true, false, true, false, true, false, false,
  true, false, false, false, false, false, false, true, false, false, false, false,
  true, false, false, false, false, false, true, false, false, true, true, false,
  false, false, false, false, true, false, false, false, false, false, false, false,
  false, true, false, false, false, true, false, false, false, false, false, false,
  false, false, false, false, false, false, false, true, false, false, false, false,
  false, true, false, false, false, false, false, false, false, true, false, false,
  false, false, false, false, false, false, false, false, true, false, false, false,
  false, false, false, false, false, false, false, false, false, true, false, false,
  false, false, false, false, false, false, false, false, false, false, true, false,
  false, false, false, true, false, false, false, false, false, false, false, true,
  false, false, false, false, false, false, false, false, true, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, true, false, false, false, false, false, false, false, true, false,
  false, false, false, false, false, false, false, false, false, false, true, false,
  false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, true, false, false, false, false, false, false, false, true, false,
  false, false, false, false, false, false, false, false, false, true, false, false,
  false, false, false, false, false, false, false, false, false, false, true, false,
  false, false, false, false, false, false, false, false, false, false, false, true,
  false, false, false, false, false, false, false, false, false, false, false, false,
  true, false, false, false, false, false, false, false, false, false, false, false,
  false, true, false, false, false, false, false, false, false, false, false, false,
  false, false, true, false, false, false, false, false, false, false, false, false,
  false, false, false, true, false, false, false, false, false, false, false, false,
  false
]

/-- 内核真证：判定器在 witness300 上返回 true。 -/
example : goodBitsBool 3 300 witness300 = true := by decide

/-- 内核真证：witness300.length = 301。 -/
example : witness300.length = 301 := by decide

/-- **M=3 有限接口直到 N=300 可行的 Lean 内核真证**。 -/
theorem goodFinset_three_300 :
    ∃ F : Finset ℕ, GoodFinset 3 300 F := by
  refine ⟨boolListToFinset witness300, ?_⟩
  exact goodBitsBool_true_imp_GoodFinset (by decide) (by decide)

/-- 对接 `conjecture_iff_finite_threshold`：M=3 的有限阈值必须严格大于 300。 -/
theorem finite_threshold_three_gt_300 :
    ¬ (∀ F : Finset ℕ, GoodFinset 3 300 F → False) := by
  obtain ⟨F, hF⟩ := goodFinset_three_300
  intro h
  exact h F hF

end ErdosTuran
