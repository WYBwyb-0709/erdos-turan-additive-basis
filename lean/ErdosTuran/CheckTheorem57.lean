import Mathlib
import ErdosTuran.Theorem57

noncomputable section
open Classical

/-!
# Theorem 5.7 递归上界的数值交叉验证

rhoVal/alphaVal 用 Nat.find，不可计算；故验证**证明链的可计算环节**：
对具体见证 A∈B(x), B∈B(y)，令 C=A+(x+1)*B, z=xy+x+y，计算核对
  1. C ∈ B(z)                            （Lemma 5.6(1)）
  2. rhoOf C z ≤ alphaOf A x * rhoOf B y  （Lemma 5.5/5.6(2)）
  3. alphaOf ({0,1}) 2 = 2                （推论 5.10 的 α 值）
用本地可计算判据（展开 Finset/Nat 结构，避免 Classical Decidable 传播）。
rhoOf/alphaOf 经 Theorem57 传递依赖主定理的 sorry，故其值用 #eval! 强制求值
（底层求值的定义本身不含 sorry）。这些数值全 true，与 Theorem 5.7 零 sorry
的形式化证明一致。
-/

namespace ErdosTuran

/-- 本地可计算有序表示对数（与 repPairs 定义一致）。 -/
def repPairsFin (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((A.product A).filter (fun p : ℕ × ℕ => p.1 + p.2 = n)).card

/-- 可计算版 B(x) 判据。 -/
def checkBasisFin (P : Finset ℕ) (x : ℕ) : Bool :=
  decide (((∀ a ∈ P, a ≤ x) ∧ (∀ n ≤ x, 1 ≤ repPairsFin P n)))

/-- 可计算版 Lemma 5.6/5.5 链判据（rhoOf/alphaOf 经 #eval! 求值）。 -/
def chainCheckFin (A B : Finset ℕ) (x y : ℕ) : Bool :=
  let z := x * y + x + y
  let C := mixRadix A B (x + 1)
  checkBasisFin C z && decide (rhoOf C z ≤ alphaOf A x * rhoOf B y)

-- α({0,1},2)=2；ρ({0,1},5)=2
#eval! alphaOf ({0, 1} : Finset ℕ) 2   -- 2
#eval! rhoOf ({0, 1} : Finset ℕ) 5     -- 2

-- 见证：A={0,1}∈B(2); B={0,1,3,5}∈B(5)
#eval checkBasisFin ({0, 1} : Finset ℕ) 2           -- true
#eval checkBasisFin ({0, 1, 3, 5} : Finset ℕ) 5     -- true
-- Lemma 5.6/5.5 链：x=2,y=5 → z=17, C=A+3*B
#eval! chainCheckFin ({0, 1} : Finset ℕ) ({0, 1, 3, 5} : Finset ℕ) 2 5   -- true

-- 另一组：A={0,1,2}∈B(3); B={0,1,3,5}∈B(5)
#eval checkBasisFin ({0, 1, 2} : Finset ℕ) 3         -- true
#eval! chainCheckFin ({0, 1, 2} : Finset ℕ) ({0, 1, 3, 5} : Finset ℕ) 3 5   -- true

-- x=1: A={0,1}∈B(1)
#eval! chainCheckFin ({0, 1} : Finset ℕ) ({0, 1} : Finset ℕ) 1 1   -- true

end ErdosTuran
