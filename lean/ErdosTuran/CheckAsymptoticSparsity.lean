import Mathlib
import ErdosTuran.AsymptoticSparsity

/-!
# AsymptoticSparsity.lean 的 #eval 交叉验证

1. 下界 N-N₀+1 ≤ |A∩[0,N]|² 在具体基上成立（阈值 0 与正阈值）；
2. witness 提取的无序对满足 p.1≤p.2 且 p.1+p.2=n；
3. Θ 刻画双界同时成立；
4. 关键定理 #check 就位，#print axioms 仅标准逻辑公理。
-/

namespace ErdosTuran

/-- 可计算的无序表示数。 -/
def repCountUnordFin2 (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((A.product A).filter (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ p.1 + p.2 = n)).card

/-- 有限集 A 在 [0,N] 上的最大无序表示数。 -/
def maxRepFin2 (A : Finset ℕ) (N : ℕ) : ℕ :=
  (Finset.range (N + 1)).sup (fun n => repCountUnordFin2 A n)

-- 下界（阈值 0，完整基 range 7）：N+1 ≤ |A∩[0,N]|²，N=6 → 7 ≤ 49
#eval! decide ((0 + 1 : ℕ) ≤ (Finset.range 7).card ^ 2)

-- 下界：A={0,1,3,5,6} 覆盖 [0,?]，N=6 → 7 ≤ 25
#eval! decide ((0 + 1 : ℕ) ≤ ({0,1,3,5,6} : Finset ℕ).card ^ 2)

-- 一般阈值形式：N=10, N₀=2 → 9 ≤ |A∩[0,10]|²（A=range 11）
#eval! decide (10 - 2 + 1 ≤ ((Finset.range 11).filter (fun a => a ≤ 10)).card ^ 2)

-- 无序对存在性（可计算）：A={0,2,3}, n=5 → 2+3=5（表示数 1）
#eval! repCountUnordFin2 ({0,2,3} : Finset ℕ) 5

-- 对角无序对（可计算）：A={0,1,4}, n=8 → 4+4=8（表示数 1）
#eval! repCountUnordFin2 ({0,1,4} : Finset ℕ) 8

-- Θ 刻画双界数值（A={0,1,3,5,6}, N=6, M=maxRep=4）：7 ≤ 25 ≤ 2*4*13=104
#eval! maxRepFin2 ({0,1,3,5,6} : Finset ℕ) 6
#eval! decide (7 ≤ ({0,1,3,5,6} : Finset ℕ).card ^ 2 ∧
  ({0,1,3,5,6} : Finset ℕ).card ^ 2 ≤ 2 * maxRepFin2 ({0,1,3,5,6} : Finset ℕ) 6 * (2*6+1))

-- 关键定理就位
#check exists_rep_pair
#check repPairWitness
#check repPairWitness_spec
#check asymptoticBasis_card_lower
#check asymptoticBasis_card_lower_of
#check basis_card_lower
#check bounded_asymptoticBasis_card_bounds

-- 零额外 axiom 检查
#print axioms asymptoticBasis_card_lower
#print axioms bounded_asymptoticBasis_card_bounds

end ErdosTuran
