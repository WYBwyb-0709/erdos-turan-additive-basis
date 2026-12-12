import Mathlib
import ErdosTuran.Sparsity

noncomputable section
open Classical

/-!
# Sparsity.lean 的 #eval 交叉验证

1. 求和恒等式 ∑_{n≤2N} repPairs F n = |F|² 在具体有限集上成立；
2. 稀疏性界 |F|² ≤ 2M(2N+1) 对有界表示集成立（取 M 为实测最大表示数）；
3. 关键定理 #check 就位。
-/

namespace ErdosTuran

/-- 可计算的无序表示数：p ∈ A×A, a≤a', a+a'=n。 -/
def repCountUnordFin (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((A.product A).filter (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ p.1 + p.2 = n)).card

/-- 有限集 A 在 [0, N] 上的最大无序表示数。 -/
def maxRepFin (A : Finset ℕ) (N : ℕ) : ℕ :=
  (Finset.range (N + 1)).sup (fun n => repCountUnordFin A n)

-- 求和恒等式：F = {0,1,3,5}, N=6（元素 ≤ 6）
#eval! (∑ n ∈ Finset.range (2 * 6 + 1), repPairs ({0, 1, 3, 5} : Finset ℕ) n)
#eval! ({0, 1, 3, 5} : Finset ℕ).card ^ 2

-- 求和恒等式：F = range 7, N=6
#eval! (∑ n ∈ Finset.range (2 * 6 + 1), repPairs (Finset.range 7) n)
#eval! (Finset.range 7).card ^ 2

-- 稀疏性界：A={0,1,3,5}, N=6, M=maxRep=3（实测）
-- |F|²=16 ≤ 2*3*(2*6+1)=78
#eval! maxRepFin ({0, 1, 3, 5} : Finset ℕ) 6
#eval! decide ((({0, 1, 3, 5} : Finset ℕ).filter (fun a => a ≤ 6)).card ^ 2 ≤
  2 * maxRepFin ({0, 1, 3, 5} : Finset ℕ) 6 * (2 * 6 + 1))

-- 稀疏性界：A=range 7, N=6, M=maxRep=4
#eval! maxRepFin (Finset.range 7) 6
#eval! decide (((Finset.range 7).filter (fun a => a ≤ 6)).card ^ 2 ≤
  2 * maxRepFin (Finset.range 7) 6 * (2 * 6 + 1))

-- 关键定理就位
#check repCountOrdered_mono_subset
#check sum_repPairs_eq_card_sq
#check bounded_sparsity
#check posLowerDensity_not_bounded

end ErdosTuran
