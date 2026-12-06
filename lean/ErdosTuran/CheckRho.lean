import Mathlib
import ErdosTuran.Rho

noncomputable section
open Classical

/-!
# ρ 单调性的数值交叉验证

用 SAT 找到的有限基见证（N=280, M=3，即有序表示数 ≤ 6）验证：
`goodFinsetOrd_restrict` 的具体实例——把见证截断到 [0,55] 后仍覆盖 [0,55]
且有序表示数 ≤ 6。这是形式化定义与 SAT 实验一致性的机器检验，不证明主猜想。

注：rhoVal 用 Nat.find，不可计算，故不 #eval；这里验证其底层布尔判据。
-/

namespace ErdosTuran

/-- 可计算版有序表示数（与 repCountOrdered 定义一致）。 -/
def repCountOrderedFin (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card

/-- 可计算版 GoodFinsetOrd 判据。 -/
def checkOrd (K N : ℕ) (A : Finset ℕ) : Bool :=
  decide (((∀ a ∈ A, a ≤ N) ∧
    (∀ n ≤ N, 1 ≤ repCountOrderedFin A n ∧ repCountOrderedFin A n ≤ K)))

-- N=280 的 SAT 见证（有序表示数最大 6）
def witness280 : Finset ℕ :=
  {0, 1, 3, 4, 5, 8, 9, 10, 11, 20, 24, 25, 34, 41, 46, 53, 56, 64,
   75, 84, 91, 102, 111, 119, 133, 146, 159, 160, 173, 187, 209, 222,
   231, 236, 249, 266, 279, 280}

#eval checkOrd 6 280 witness280                           -- true
#eval checkOrd 6 55 (witness280.filter (fun a => a ≤ 55))  -- true（截断封闭实例）
-- 局部搜索 N=55 的见证是无序 r≤2，对应有序 K≤4（goodFinset_to_ord）
#eval checkOrd 4 55 ({0,1,2,4,5,7,11,16,19,24,32,40,45,53,55} : Finset ℕ) -- true

end ErdosTuran
