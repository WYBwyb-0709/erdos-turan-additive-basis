import Mathlib
import ErdosTuran.OddLevels

/-!
# OddLevels.lean 的数值交叉验证与定理就位检查

1. 用可计算的 Finset 版有序表示数复核「R 奇 ⟹ n=2k ∧ k∈A」；
2. 复核奇层 ⊆ {2k : k∈A∩[0,N]} 与计数不等式在若干具体集合上成立；
3. 复核固定奇层稀疏界；
4. 关键定理与零 axiom 检查。
-/

namespace ErdosTuran

/-- 有序表示数（可计算，Finset 版）。 -/
def ordRep (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card

/-- 可计算的奇层。 -/
def oddLevelsF (A : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.range (2 * N + 1)).filter (fun n => Odd (ordRep A n))

/-- 复核：奇层每个 n 都是 2k 且 k∈A。 -/
def checkOddDiag (A : Finset ℕ) (N : ℕ) : Bool :=
  decide (((oddLevelsF A N).filter (fun n => ¬ (n % 2 = 0 ∧ n / 2 ∈ A))).card = 0)

/-- 复核：|奇层| ≤ |A∩[0,N]|。 -/
def checkOddCard (A : Finset ℕ) (N : ℕ) : Bool :=
  decide ((oddLevelsF A N).card ≤ ((Finset.range (N + 1)).filter (fun a => a ∈ A)).card)

-- 三个具体集合上的验证
#eval! checkOddDiag ({0, 1, 3, 5} : Finset ℕ) 20
#eval! checkOddDiag (Finset.range 7) 20
#eval! checkOddDiag ({0, 2, 5, 9, 13} : Finset ℕ) 25
#eval! checkOddCard ({0, 1, 3, 5} : Finset ℕ) 20
#eval! checkOddCard (Finset.range 7) 20
#eval! checkOddCard ({0, 2, 5, 9, 13} : Finset ℕ) 25

-- 奇层具体计数（展示 O(√N) 稀疏：|奇层| 远小于 N）
#eval! (oddLevelsF ({0, 1, 3, 5} : Finset ℕ) 20).card
#eval! (oddLevelsF (Finset.range 7) 20).card

-- 关键定理就位
#check diagCount_eq_one_of_repCountOrdered_odd
#check diagCount_eq_one_iff
#check repCountOrdered_odd_exists_diag
#check oddOrderedLevels_subset
#check card_oddOrderedLevels_le
#check oddOrderedLevels_sparsity
#check orderedLevel_odd_subset
#check orderedLevel_odd_sparsity
#check orderedLevel_odd_zero_density
#check odd_levels_zero_density

-- 零 axiom 检查（应只依赖 Classical.choice / Quot.sound / propext 等逻辑公理）
#print axioms orderedLevel_odd_zero_density
#print axioms odd_levels_zero_density

end ErdosTuran

