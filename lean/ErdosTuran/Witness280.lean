import Mathlib
import ErdosTuran.FiniteWitness
import ErdosTuran.Koenig

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-!
# M = 3 有限接口直到 N = 280 的显式见证（第三十轮）

CaDiCaL153 独立求解（1923.081 s）得到，Python 独立复核：
38 个元素，覆盖 [0,280]，∀ n ≤ 280 有 1 ≤ r_A(n) ≤ 3（有序 ≤ 6）。
纯内核 `by decide` 真证，零额外公理；把内核已证前沿由 265 推进到 280。
诚实标注：这是可行性下界，不是 UNSAT 阈值，不证明/证伪猜想。
-/

namespace ErdosTuran

/-- 38 元素、长度 281 的显式特征向量。 -/
def witness280 : List Bool := [
  true, true, false, true, true, true, false, false, true, true, true, true,
  false, false, false, false, false, false, false, false, true, false, false, false,
  true, true, false, false, false, false, false, false, false, false, true, false,
  false, false, false, false, false, true, false, false, false, false, true, false,
  false, false, false, false, false, true, false, false, true, false, false, false,
  false, false, false, false, true, false, false, false, false, false, false, false,
  false, false, false, true, false, false, false, false, false, false, false, false,
  true, false, false, false, false, false, false, true, false, false, false, false,
  false, false, false, false, false, false, true, false, false, false, false, false,
  false, false, false, true, false, false, false, false, false, false, false, true,
  false, false, false, false, false, false, false, false, false, false, false, false,
  false, true, false, false, false, false, false, false, false, false, false, false,
  false, false, true, false, false, false, false, false, false, false, false, false,
  false, false, false, true, true, false, false, false, false, false, false, false,
  false, false, false, false, false, true, false, false, false, false, false, false,
  false, false, false, false, false, false, false, true, false, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, true, false, false, false, false, false, false,
  false, false, false, false, false, false, true, false, false, false, false, false,
  false, false, false, true, false, false, false, false, true, false, false, false,
  false, false, false, false, false, false, false, false, false, true, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, true, false, false, false, false, false, false, false, false, false,
  false, false, false, true, true
]

/-- 内核真证：判定器在 witness280 上返回 true。 -/
example : goodBitsBool 3 280 witness280 = true := by decide

/-- 内核真证：witness280.length = 281。 -/
example : witness280.length = 281 := by decide

/-- **M=3 有限接口直到 N=280 可行的 Lean 内核真证**。 -/
theorem goodFinset_three_280 :
    ∃ F : Finset ℕ, GoodFinset 3 280 F := by
  refine ⟨boolListToFinset witness280, ?_⟩
  exact goodBitsBool_true_imp_GoodFinset (by decide) (by decide)

/-- 对接 `conjecture_iff_finite_threshold`：M=3 的有限阈值必须严格大于 280。 -/
theorem finite_threshold_three_gt_280 :
    ¬ (∀ F : Finset ℕ, GoodFinset 3 280 F → False) := by
  obtain ⟨F, hF⟩ := goodFinset_three_280
  intro h
  exact h F hF

end ErdosTuran
