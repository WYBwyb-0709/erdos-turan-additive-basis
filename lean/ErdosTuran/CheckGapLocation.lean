import ErdosTuran.GapLocation
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ENat.Basic

/-!
# 第27轮数值交叉验证：空隙的定量定位

验证：
1. 定位界 bound(M,g) = (4M(g+1)+1)(g+1) 对多组 (M,g) 的具体值；
2. 主定理矛盾不等式 (K+1)² > 2M(2N+1)（K=4M(g+1)+1, N=K(g+1)+g）在多组成立；
3. 局部窗口见证计数下界：偶数集 g=1、K=K(M,g) 时 K+1 ≤窗口计数。
全部为有限布尔判定，输出 true。
-/

namespace ErdosTuran

/-- 定位界 (4M(g+1)+1)(g+1)。 -/
def gapBound (M g : ℕ) : ℕ := (4 * M * (g + 1) + 1) * (g + 1)

#eval! gapBound 1 1   -- (4*1*2+1)*2 = 18
#eval! gapBound 2 3   -- (4*2*4+1)*4 = 132
#eval! gapBound 5 10  -- (4*5*11+1)*11 = 2431

/-- 主定理矛盾不等式。 -/
def gapBadIneq (M g : ℕ) : Bool :=
  let K := 4 * M * (g + 1) + 1
  let N := K * (g + 1) + g
  decide (2 * M * (2 * N + 1) < (K + 1) ^ 2)

#eval! gapBadIneq 1 1
#eval! gapBadIneq 2 3
#eval! gapBadIneq 5 10
#eval! gapBadIneq 12 2

/-- 局部窗口见证计数：偶数集 g=1，窗口 [k*2, k*2+1] 各含一个偶数。 -/
def evenSetFin : Finset ℕ := (Finset.range 300).filter (fun n => n % 2 = 0)

def windowHitCount (g K : ℕ) (A : Finset ℕ) : ℕ :=
  ((Finset.range (K * (g + 1) + g + 1)).filter (fun a => a ∈ A)).card

-- M=1,g=1 ⟹ K=9，窗口上界 K*2+2=20，偶数集有 10 个偶数 0..18，下界 K+1=10
#eval! windowHitCount 1 9 evenSetFin
#eval! 10 ≤ windowHitCount 1 9 evenSetFin

-- 各窗口起点 k*2 命中偶数集：统计"命中窗口数"是否等于 K+1
def hitWindowCount (g K : ℕ) (A : Finset ℕ) : ℕ :=
  ((Finset.range (K + 1)).filter (fun k =>
    ((Finset.Icc (k * (g + 1)) (k * (g + 1) + g)).filter (fun a => a ∈ A)).card > 0)).card

#eval! hitWindowCount 1 9 evenSetFin   -- 10（K+1 个窗口全命中）
#eval! hitWindowCount 1 9 evenSetFin == 10

-- 定理签名可检查
#check window_witness_card_lower
#check bounded_has_gap_in_range
#check bounded_has_gap_in_interval

-- 公理检查：应仅为标准逻辑公理
#print axioms bounded_has_gap_in_range
#print axioms bounded_has_gap_in_interval

end ErdosTuran