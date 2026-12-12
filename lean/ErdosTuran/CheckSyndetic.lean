import Mathlib
import ErdosTuran.Syndetic

/-!
# 第25轮数值交叉验证：syndetic 稀疏矛盾

验证两件事：
1. syndetic_card_lower 的计数环节：偶数集 (g=1) 的前 K+1 个不交窗口下界成立。
2. 主定理选取的常数 K = 4M(g+1)+1、N = K(g+1)+g 确实满足
   2M(2N+1) < (K+1)²（矛盾不等式），对多组 (M,g)。
全部为有限布尔判定，输出 true。
-/

namespace ErdosTuran

/-- 剩余窗口计数：|A ∩ [0, K(g+1)+g]|（A 以 Finset 给出）。 -/
def syndLower (g K : ℕ) (A : Finset ℕ) : ℕ :=
  ((Finset.range (K * (g + 1) + g + 1)).filter (fun a => a ∈ A)).card

/-- 偶数集（作为有限截断，覆盖所有验证窗口）。 -/
def evensFin : Finset ℕ := (Finset.range 200).filter (fun n => n % 2 = 0)

-- 偶数集间隙 g=1：K+1 个窗口各含一个偶数，下界恰为 K+1
#eval! syndLower 1 0 evensFin   -- 1
#eval! syndLower 1 3 evensFin   -- 4
#eval! syndLower 1 7 evensFin   -- 8
#eval! 1 ≤ syndLower 1 0 evensFin
#eval! 4 ≤ syndLower 1 3 evensFin
#eval! 8 ≤ syndLower 1 7 evensFin

-- 3 的倍数集间隙 g=2
def multiples3Fin : Finset ℕ := (Finset.range 200).filter (fun n => n % 3 = 0)
#eval! syndLower 2 4 multiples3Fin  -- 5
#eval! 5 ≤ syndLower 2 4 multiples3Fin

/-- 主定理的矛盾不等式在多组 (M,g) 上成立。 -/
def gapIneq (M g : ℕ) : Bool :=
  let K := 4 * M * (g + 1) + 1
  let N := K * (g + 1) + g
  decide (2 * M * (2 * N + 1) < (K + 1) ^ 2)

#eval! gapIneq 0 0
#eval! gapIneq 1 1
#eval! gapIneq 2 3
#eval! gapIneq 5 10
#eval! gapIneq 12 2

-- 定理签名可检查
#check IsSyndeticWith
#check syndetic_mono
#check isBounded_subset
#check syndetic_card_lower
#check syndetic_not_bounded
#check bounded_has_arbitrarily_long_gaps

-- 公理检查：应仅为标准逻辑公理
#print axioms syndetic_not_bounded
#print axioms bounded_has_arbitrarily_long_gaps

end ErdosTuran
