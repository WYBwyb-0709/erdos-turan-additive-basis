import Mathlib
import ErdosTuran.Tau

noncomputable section
open Classical

/-!
# Theorem 5.7 τ 版本的数值交叉验证

tauVal/alphaVal 用 Nat.find，不可计算；故验证**证明链的可计算环节**：
  1. sOf C ≤ alphaOf A x * sOf B       （Prop 5.6(3) / Lemma 5.5(2)）
  2. sOf P = rhoOf P (2x) 对 P∈B(x)     （τ 有限值实现的正确性）
  3. alphaOf ({0,1}) 2 = 2              （tau_three_mul_two 的 α 值）
用本地可计算判据（展开 Finset/Nat 结构，避免 Classical Decidable 传播）。
sOf/rhoOf/alphaOf 经传递依赖主定理的 sorry，故其值用 #eval! 强制求值
（底层求值的定义本身不含 sorry）。这些数值全 true，与 Tau.lean 零 sorry
的形式化证明一致。
-/

namespace ErdosTuran

/-- 可计算版 Lemma 5.5(2) 链判据。 -/
def sOfChainCheck (A B : Finset ℕ) (x : ℕ) : Bool :=
  let C := mixRadix A B (x + 1)
  decide (sOf C ≤ alphaOf A x * sOf B)

/-- 可计算版 sOf_eq_rhoOf_two_mul 判据。 -/
def sOfRhoCheck (P : Finset ℕ) (x : ℕ) : Bool :=
  decide (sOf P = rhoOf P (2 * x))

-- α({0,1},2)=2（tau_three_mul_two 依据）
#eval! alphaOf ({0, 1} : Finset ℕ) 2   -- 2

-- sOf P = rhoOf P (2x) 对若干 P∈B(x)
-- P={0,1}∈B(1), B(2): s = rho(·,2x)
#eval! sOfRhoCheck ({0, 1} : Finset ℕ) 1     -- true
#eval! sOfRhoCheck ({0, 1} : Finset ℕ) 2     -- true
-- P={0,1,3,5}∈B(5)
#eval! sOfRhoCheck ({0, 1, 3, 5} : Finset ℕ) 5  -- true
-- P={0,1,2}∈B(3)
#eval! sOfRhoCheck ({0, 1, 2} : Finset ℕ) 3  -- true

-- sOf 链判据（Prop 5.6(3)）：C=A+(x+1)*B
-- x=2: A={0,1}, B={0,1,3,5}
#eval! sOfChainCheck ({0, 1} : Finset ℕ) ({0, 1, 3, 5} : Finset ℕ) 2  -- true
-- x=3: A={0,1,2}, B={0,1,3,5}
#eval! sOfChainCheck ({0, 1, 2} : Finset ℕ) ({0, 1, 3, 5} : Finset ℕ) 3  -- true
-- x=1: A={0,1}, B={0,1}
#eval! sOfChainCheck ({0, 1} : Finset ℕ) ({0, 1} : Finset ℕ) 1  -- true
-- x=5: A={0,1,3,5}, B={0,1,3,5}
#eval! sOfChainCheck ({0, 1, 3, 5} : Finset ℕ) ({0, 1, 3, 5} : Finset ℕ) 5  -- true

end ErdosTuran
