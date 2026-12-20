import Mathlib
import ErdosTuran.EnumGrowth

/-!
# 第28轮数值交叉验证：枚举增长下界

用 2 的幂集 A = {2^k}（n 的二进制表示唯一 ⟹ repCount A n ≤ 1，
是满足有界表示前提 M=1 的无限集），其第 k 个元素 aₖ = 2^k。
验证：
1. 核心不等式 (k+1)² ≤ 2M(2aₖ+1)（M=1, aₖ=2^k）对多组 k；
2. 乘法形式 (k+1)² ≤ 4M·aₖ + 2M；
3. 除法形式 ((k+1)²−2M)/(4M) ≤ aₖ；
4. 严格单调 2^k < 2^(k+1) 与计数：2 的幂在 [0,2^k] 恰有 k+1 个。
全部为有限布尔判定，输出 true。
-/

namespace ErdosTuran

/-- 第 k 个 2 的幂。 -/
def pow2Nth (k : ℕ) : ℕ := 2 ^ k

/-- 核心不等式 (k+1)² ≤ 2M(2a+1)，返回 Bool。 -/
def enumCore (M k a : ℕ) : Bool := decide ((k + 1) ^ 2 ≤ 2 * M * (2 * a + 1))

-- M=1, a=2^k
#eval! enumCore 1 0 (pow2Nth 0)   -- 1 ≤ 6
#eval! enumCore 1 1 (pow2Nth 1)   -- 4 ≤ 10
#eval! enumCore 1 2 (pow2Nth 2)   -- 9 ≤ 18
#eval! enumCore 1 5 (pow2Nth 5)   -- 36 ≤ 66
#eval! enumCore 1 10 (pow2Nth 10) -- 121 ≤ 2050

/-- 乘法形式 (k+1)² ≤ 4M·a + 2M。 -/
def enumMul (M k a : ℕ) : Bool := decide ((k + 1) ^ 2 ≤ 4 * M * a + 2 * M)

#eval! enumMul 1 0 (pow2Nth 0)
#eval! enumMul 1 5 (pow2Nth 5)
#eval! enumMul 2 10 (pow2Nth 10)

/-- 除法形式 ((k+1)²−2M)/(4M) ≤ a。 -/
def enumDiv (M k a : ℕ) : Bool := decide (((k + 1) ^ 2 - 2 * M) / (4 * M) ≤ a)

#eval! enumDiv 1 0 (pow2Nth 0)
#eval! enumDiv 1 5 (pow2Nth 5)
#eval! enumDiv 1 10 (pow2Nth 10)

/-- 严格单调：2^k < 2^(k+1)。 -/
def pow2StrictMono (k : ℕ) : Bool := decide (2 ^ k < 2 ^ (k + 1))

#eval! pow2StrictMono 0
#eval! pow2StrictMono 5
#eval! pow2StrictMono 20

/-- 2 的幂在 [0, 2^k] 中恰有 k+1 个：{2^j | j≤k}。 -/
def pow2Count (k : ℕ) : ℕ :=
  ((Finset.range (2 ^ k + 1)).filter (fun n => n ≥ 1 && (n &&& (n - 1)) = 0)).card

#eval! pow2Count 0   -- {1} = 1
#eval! pow2Count 3   -- {1,2,4,8} = 4
#eval! pow2Count 5   -- 6

def pow2CountOk (k : ℕ) : Bool := decide (pow2Count k = k + 1)
#eval! pow2CountOk 0
#eval! pow2CountOk 3
#eval! pow2CountOk 5

-- 主模块定理签名可加载
#check ErdosTuran.exists_nthMem_bound
#check ErdosTuran.nthMem
#check ErdosTuran.nthMem_spec
#check ErdosTuran.nthMem_le_of_count_gt
#check ErdosTuran.nthMem_mem
#check ErdosTuran.nthMem_count
#check ErdosTuran.nthMem_strictMono
#check ErdosTuran.nthMem_lower
#check ErdosTuran.nthMem_lower_mul
#check ErdosTuran.nthMem_lower_div

#print axioms ErdosTuran.nthMem_lower
#print axioms ErdosTuran.nthMem_lower_div

end ErdosTuran
