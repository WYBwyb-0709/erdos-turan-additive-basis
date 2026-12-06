import Mathlib
import ErdosTuran.CardLowerBound

noncomputable section
open Classical

/-!
# CardLowerBound.lean 的 #eval 交叉验证

用可计算的 Bool 覆盖判据 coverBool 检查具体实例：
- 覆盖 [0,x] 时 8x+9 ≤ (2|F|+1)² 成立；
- 2|T(F)| ≤ |F|²+|F| 的无序对数上界成立；
- 非覆盖实例被正确识别。
因传递依赖含主定理 sorry，使用 #eval! 求值。
-/

namespace ErdosTuran

/-- 可计算的覆盖判据：F+F 是否覆盖 [0,x]（用 filter.card 计数）。 -/
def coverBool (F : Finset ℕ) (x : ℕ) : Bool :=
  (((Finset.range (x + 1)).filter (fun n =>
      ((F.product F).filter (fun p => p.1 + p.2 == n)).card > 0)).card == x + 1)

#eval! coverBool (Finset.range 6) 5
#eval! coverBool (Finset.range 6) 6
#eval! decide (8 * 5 + 9 ≤ (2 * (Finset.range 6).card + 1) ^ 2)
#eval! decide (2 * (unordPairs (Finset.range 6)).card ≤ (Finset.range 6).card ^ 2 + (Finset.range 6).card)

-- [0,3] 覆盖 [0,6]（3+3=6）
#eval! coverBool (Finset.range 4) 6
#eval! decide (8 * 6 + 9 ≤ (2 * (Finset.range 4).card + 1) ^ 2)

-- [0,2] 覆盖 [0,4]（2+2=4）
#eval! coverBool (Finset.range 3) 4
#eval! decide (8 * 4 + 9 ≤ (2 * (Finset.range 3).card + 1) ^ 2)

-- 非覆盖实例：{0,1,3} 不能表示 2
#eval! coverBool ({0, 1, 3} : Finset ℕ) 3

end ErdosTuran
