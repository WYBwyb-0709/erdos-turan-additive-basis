import Mathlib
import ErdosTuran.AlphaBounds

noncomputable section
open Classical

/-!
# α 上界与 Theorem 5.7 推论族的数值交叉验证

alphaVal/tauVal/rhoVal 用 Nat.find，不可计算；故验证**证明链的可计算环节**：
  1. 对具体 P∈B(x)：sOf P ≤ alphaOf P x ≤ 2·sOf P        （Lemma 3.8）
  2. alphaOf ([0,⌊(x+1)/2⌋]) x ≤ ⌊(x+1)/2⌋+1              （Lemma 5.1 代价）
  3. 算术代换等式（Remark 5.10 / Cor 5.11）
sOf/alphaOf/rhoOf 经传递依赖主定理 sorry，故用 #eval! 强制求值（底层定义不含 sorry）。
这些数值全 true，与 AlphaBounds.lean 零 sorry 的形式化证明一致。
-/

namespace ErdosTuran

/-- 可计算版 Lemma 3.8 链判据。 -/
def chainCheck38 (P : Finset ℕ) (x : ℕ) : Bool :=
  decide (sOf P ≤ alphaOf P x ∧ alphaOf P x ≤ 2 * sOf P)

/-- 可计算版 Lemma 5.1 代价判据。 -/
def checkHalf (x : ℕ) : Bool :=
  decide (alphaOf (Finset.range ((x + 1) / 2 + 1)) x ≤ (x + 1) / 2 + 1)

-- Lemma 3.8：对若干 P∈B(x)
-- P={0,1}∈B(1),B(2)
#eval! chainCheck38 ({0, 1} : Finset ℕ) 1   -- true
#eval! chainCheck38 ({0, 1} : Finset ℕ) 2   -- true
-- P={0,1,2}∈B(3)
#eval! chainCheck38 ({0, 1, 2} : Finset ℕ) 3  -- true
-- P={0,1,3,5}∈B(5)
#eval! chainCheck38 ({0, 1, 3, 5} : Finset ℕ) 5  -- true

-- Lemma 5.1 代价：alphaOf([0,⌊(x+1)/2⌋], x) ≤ ⌊(x+1)/2⌋+1
#eval! checkHalf 0   -- true
#eval! checkHalf 1   -- true
#eval! checkHalf 2   -- true
#eval! checkHalf 5   -- true
#eval! checkHalf 10  -- true

-- 算术代换等式（定理本体，非 #eval）
example (a x : ℕ) (ha : 1 ≤ a) : (a - 1) * x + (a - 1) + x = a * x + a - 1 :=
  sub_one_mul_add a x ha
example (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (2 * a - 2) * (b - 1) + (2 * a - 2) + (b - 1) = 2 * a * b - b - 1 :=
  cor_5_11_arg_eq a b ha hb

end ErdosTuran
